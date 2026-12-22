module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.RowWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Push

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the row pushed into the last chunk

Past the result's bump (`AtRow`), the op's table (`rowTable`: `Xor`'s `0` at `1488(%rsp)`, `Mul`'s
`1` at `1520(%rsp)`) with `n` rows not a multiple of `CHUNK`: `push_last` pushes the step's row into
the last chunk (`RowWalksAt`, either table) and reaches the back edge (`RowPost`), as `Deref`'s
`push_inChunk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverAsm.Model.Execute (Mem maxCells emitOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (LeanIsaInstruction)

@[expose] public section

/-- The op's table in the `RowSet`: `Xor`'s `0` (`1488(%rsp)`), `Mul`'s `1` (`1520(%rsp)`). -/
def rowTable (isXor : Bool) : Nat := if isXor then 0 else 1

/-- **Past the result's bump**: `XRun`, the op, the run as at the entry, the `Mem` `xp` bumped at
`ac`. -/
structure AtRow [Host] (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool)
    (a b cc : Nat) (xp : Mem GPow) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  mem : s.mem = (xp.bump (s0.r.fp + cc)).2

/-! ## The op's row -/

/-- **The op's row**: its table, three counts, the row's fields `pc`, `fp`, the counts, `br`. -/
theorem ins_row {isXor : Bool} {a b cc : Nat} {ins : LeanIsaInstruction}
    (h : OpIns (arithOp isXor a b cc) ins) :
    tableOf ins = rowTable isXor ∧ countsOf ins = 3 ∧
      ∀ (e : ProverAsm.Model.Trace.Emit) cs br, e.ins = ins → rowFields e cs br =
        [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat)] ++
          (List.range cs.length).map (fun i ↦ (8 + 4 * i, 4, cs.getD i 0)) ++
          [(8 + 4 * cs.length, 4, br)] := by
  cases isXor <;> cases ins <;> simp only [arithOp, OpIns, Bool.false_eq_true, ite_true,
    ite_false] at h <;> exact ⟨rfl, rfl, fun e cs br he ↦ by simp only [rowFields, he]⟩

/-- `emitOf` of the op: the pc, `fp` and the program's instruction. -/
theorem emit_arith (prog : LeanVM.Semantics.LeanIsaProgram) (x : Mem GPow)
    (r : ProverAsm.Model.Execute.Run) (isXor : Bool) (a b cc : Nat) :
    (emitOf prog x r (arithOp isXor a b cc)).pc = UInt32.ofNat r.pc ∧
      (emitOf prog x r (arithOp isXor a b cc)).fp = UInt32.ofNat r.fp ∧
      (emitOf prog x r (arithOp isXor a b cc)).ins = ProverAsm.Model.Trace.insAt prog r.pc := by
  cases isXor <;> exact ⟨rfl, rfl, rfl⟩

/-- The table's 32 bytes, a frame slot. -/
theorem rows_slot (c : Ctx) (j : Nat) :
    c.rows + BitVec.ofNat 64 (32 * j) = c.slot (1488 + 32 * j) := by
  simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The push into the last chunk -/

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 m : MachineData}

/-- **The push into the last chunk** (`i0`, the walks `RowWalksAt` of the op's table): its `n`
rows not a multiple of `CHUNK`, R13 its chunks' pointer, RBX their count; the last chunk's header,
its length below `CHUNK` (no `grow_one`), the row's six `u32`s, the chunk's length and the row count
one more, in place; the back edge `5720` (`RowPost`). -/
theorem push_last (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {isXor : Bool}
    {i0 i1 i2 : Nat} (hW : RowWalksAt i0 i1 i2 (1488 + 32 * rowTable isXor)) {a b cc : Nat}
    {xp : Mem GPow} {s : LS} (h : AtRow c s0 L m0 isXor a b cc xp s m) {n : Nat}
    (hn : RowsAt m.dmem (c.rows + BitVec.ofNat 64 (32 * rowTable isXor))
      (tableHdr s0.rh (rowTable isXor)) n)
    (hmod : n % chunkRows ≠ 0)
    (h13 : reg m .r13 = (tableHdr s0.rh (rowTable isXor)).outer.ptr)
    (hbx : reg m .rbx = BitVec.ofNat 64 (tableHdr s0.rh (rowTable isXor)).chunks.length) :
    Eventually (step1 Host.exe) (fun st ↦ RowPost c k s0 L m0 isXor a b cc xp st ∨ AtStop st)
      ⟨m, Host.addrOf (k + i0)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (arithOp isXor a b cc) with he
  obtain ⟨hEpc, hEfp, hEins⟩ := emit_arith c.prog s0.mem s0.r isXor a b cc
  obtain ⟨-, hc3, hrowf⟩ := ins_row h.op.ins
  have hon := h.run.on
  have H := hon.held
  obtain ⟨hr, hks, hes, hrh, -⟩ := h.same
  rw [← hrh] at hn h13 hbx
  set j := rowTable isXor with hjdef
  have hj : j < 6 := by rw [hjdef]; cases isXor <;> decide
  have hsz : rowBytes.getD j 0 = 24 := by rw [hjdef]; cases isXor <;> rfl
  set T := tableHdr s.rh j with hT
  have hl : s.rh.length = 6 := H.rows.1
  have hjl : j < s.rh.length := by omega
  have hTj : T = s.rh[j] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hjl]
  have hbound : 24 * n ≤ 2 ^ 64 := hsz ▸ H.rows_le hj hn
  have hn0 := hn
  obtain ⟨hout, hn24, hlen, hch⟩ := hn
  set kk := n / chunkRows with hkk
  have hlenk : T.chunks.length = kk + 1 := by rw [hlen, hkk]; unfold chunkRows at *; omega
  have hkl : kk < T.chunks.length := by omega
  obtain ⟨hcapk, hhdrk⟩ := hch kk hkl
  set ch := T.chunks[kk] with hchdef
  have hmin : min chunkRows (n - chunkRows * kk) = n % chunkRows := by
    rw [hkk]; unfold chunkRows at *; omega
  rw [hmin] at hhdrk
  have hocap : kk + 1 ≤ T.outer.cap.toNat := hlenk ▸ hout.2.2.2
  have hoc0 : T.outer.cap ≠ 0 := fun h0 ↦ by simp [h0] at hocap
  have hcc0 : ch.cap ≠ 0 := fun h0 ↦ by simp [h0, chunkRows] at hcapk
  have hk64 : kk + 1 < 2 ^ 64 := by rw [hkk]; unfold chunkRows; omega
  have hr16 : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  -- The chunks' `Vec`'s block `O` and the last chunk's `C`, blocks of the loop.
  set O : Region := (T.outer.ptr, 24 * T.outer.cap.toNat) with hO
  set C : Region := (ch.ptr, 24 * ch.cap.toNat) with hC
  have hOx : O ∈ (s.rh[j]).outer.block 24 := by
    rw [← hTj]; simp only [VecHdr.block, hoc0, ite_false, hO, List.mem_singleton]
  have hCx : C ∈ (s.rh[j]).chunks.flatMap (·.block (rowBytes.getD j 0)) := by
    rw [← hTj, hsz]
    exact List.mem_flatMap.mpr ⟨ch, List.getElem_mem hkl, by
      simp only [VecHdr.block, hcc0, ite_false, hC, List.mem_singleton]⟩
  have hOr : O ∈ rowSetBlocks s.rh := mem_rowSetBlocks hl hj (List.mem_append_left _ hOx)
  have hCr : C ∈ rowSetBlocks s.rh := mem_rowSetBlocks hl hj (List.mem_append_right _ hCx)
  have hrpw : (rowSetBlocks s.rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    H.disj.2.sublist (E3.rowSet_sublist c s)
  have hOC : Apart O.1 O.2 C.1 C.2 := rowSet_apart hl hrpw hj hj hOx (.inr hCx)
  have hfixB : ∀ {bl : Region}, bl ∈ rowSetBlocks s.rh → ∀ r ∈ c.fixedRegs,
      Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl (LS.mem_blocks.2.2.2.1 hbl)).symm
  have hliveO := H.live O (LS.mem_blocks.2.2.2.1 hOr)
  have hliveC := H.live C (LS.mem_blocks.2.2.2.1 hCr)
  -- The last chunk's header `hdr` in `O`, the row `row` in `C`.
  have hleO : 24 * kk + 24 ≤ O.2 := by simp only [hO]; omega
  have hleC : 24 * (n % chunkRows) + 24 ≤ C.2 := by simp only [hC]; rw [hcapk]; omega
  set hdr := T.outer.ptr + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := ch.ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) with hrow
  have hnwH : NoWrap hdr 24 := sub_noWrap hliveO.2.2 hleO (by decide)
  have hnwR : NoWrap row 24 := sub_noWrap hliveC.2.2 hleC (by decide)
  have hHR : Apart hdr 24 row 24 := sub_apart hliveO.2.2 hleO (by decide)
    (sub_apart hliveC.2.2 hleC (by decide) hOC.symm).symm
  obtain ⟨⟨S0, hwk0, hmem1, hrsp1, hbx1, hbp1, h13a⟩,
    ⟨S1, S1', l, hwk1, hmem2, hrsp2, h15b, hbxb, h13b, hbpb⟩,
    ⟨S2, hwk2, hw3, hrsp3, hrdi3, hwc, hwl, hw0, hw4, hwr⟩⟩ := hW
  -- `i0`: the last chunk's header.
  have hwf0 : (c.env m [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm0 : Match (c.env m [] [] 0) E3.Set.sNone m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  refine walk_then hpl hwk0 hwf0 ⟨trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf0 hmem1
  have hrun1 := h.run.same h0 hd1 (rsp_R hm1 hrsp1) hm1.df
  have hon1 := hrun1.on
  have hrbx1 : reg st1.data .rbx = hdr :=
    (hm1.regs .rbx _ hbx1).trans (lastHdr_eval hk64 h13 (by rw [← hlenk]; exact hbx))
  have hrbp1 : reg st1.data .rbp =
      BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2 := by
    have hx : (c.env m [] [] 0).regs .rbx = BitVec.ofNat 64 (kk + 1) := by rw [← hlenk]; exact hbx
    refine (hm1.regs .rbp _ hbp1).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  have h13_1 : reg st1.data .r13 = T.outer.ptr := (reg_kept hm1 h13a).trans h13
  -- `i1`: the last chunk's length against its capacity.
  set env1 := c.env st1.data [(hdr, 24)] [] (Host.addrOf (k + i2)).toBitVec with henv1
  have hwf1 : env1.WFRo := hon1.env_wf
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact ⟨by rw [hd1]; exact sub_mapped hliveO.2.1 hleO, hnwH⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr))
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hb5 : env1.base 5 = hdr := E1.env_base5
  have hm1' : Match env1 E4.Deref.s5335 st1.data := hon1.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st1.data .rbx = env1.base 5 + BitVec.ofInt 64 0
      rw [hb5, hrbx1]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show E4.Deref.endA.eval env1 = env1.base 5 + BitVec.ofInt 64 24
      rw [hb5]; exact endA_eval h13_1 hrbp1)
  have hlen5 : env1.load 5 16 8 = BitVec.ofNat 64 (n % chunkRows) := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; exact hhdrk.2.2.1
  have hcap5 : env1.load 5 0 8 = BitVec.ofNat 64 chunkRows := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1, ← hcapk]; simpa using hhdrk.1
  have hne5 : fullC.eval env1 = true := by
    simp only [fullC, SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlen5, hcap5,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [E1.toNat_ofNat_lt (by unfold chunkRows at *; omega),
      E1.toNat_ofNat_lt (by unfold chunkRows; omega)] at this
    omega
  refine walk_then hpl hwk1 hwf1 ⟨trivial, rfl, trivial⟩ hpc1 hm1'
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, fun st2 ⟨_, hc, _⟩ ↦ Bool.noConfusion (hne5.symm.trans hc.1),
      trivial⟩
  -- `i2`: the row.
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwf1 hmem2
  have hrun2 := hrun1.same h0 hd2 (rsp_R hm2 hrsp2) hm2.df
  have hon2 := hrun2.on
  have hdm : st2.data.dmem = m.dmem := hd2.trans hd1
  set env2 := c.env st2.data [(hdr, 24), (row, 24)] [] 0 with henv2
  have hwf2 : env2.WFRo := hon2.env_wf
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by rw [hdm]; exact sub_mapped hliveO.2.1 hleO, hnwH⟩
      · exact ⟨by rw [hdm]; exact sub_mapped hliveC.2.1 hleC, hnwR⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr)
      · exact sub_apart hliveC.2.2 hleC (by decide) (hfixB hCr r hr))
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at he he' hj
      · subst he; subst he'; exact hHR
      · subst he; subst he'; exact hHR.symm)
  have hb5' : env2.base 5 = hdr := E1.env_base5
  have hb6' : env2.base 6 = row :=
    Env.base_eq (show (c.fixedRegs ++ [(hdr, 24), (row, 24)])[6]? = some (row, 24) from rfl)
  have h13_2 : reg st2.data .r13 = T.outer.ptr := (reg_kept hm2 h13b).trans h13_1
  have hrbp2 := (reg_kept hm2 hbpb).trans hrbp1
  have hrbx2 : reg st2.data .rbx = hdr := by
    refine (hm2.regs .rbx _ hbxb).trans ?_
    show env1.base 5 + BitVec.ofInt 64 0 = hdr
    rw [hb5]; simp
  have hr15 : reg st2.data .r15 = BitVec.ofNat 64 (n % chunkRows) :=
    (hm2.regs .r15 _ h15b).trans hlen5
  have hptr6 : env2.load 5 8 8 = ch.ptr := by
    rw [E1.load_of_wordAt (v := ch.ptr.toNat) (by
      rw [hb5']; show WordAt st2.data.dmem _ _ _; rw [hdm]; exact hhdrk.2.1)]
    simp
  have hm2' : Match env2 E4.Deref.s5340 st2.data := hon2.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st2.data .rbx = env2.base 5 + BitVec.ofInt 64 0
      rw [hb5', hrbx2]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show E4.Deref.endA.eval env2 = env2.base 5 + BitVec.ofInt 64 24
        rw [hb5']; exact endA_eval h13_2 hrbp2
      · show E4.Deref.rowA.eval env2 = env2.base 6 + BitVec.ofInt 64 0
        rw [hb6']; exact rowA_eval hptr6 hr15)
  refine walk_then hpl hwk2 hwf2 ⟨trivial, trivial⟩ hpc2 hm2'
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  -- The table's slot `t`, its row count at `t + 24`.
  set t := 1488 + 32 * j with ht
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hon2.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hFB : frameBytes = 2696 := rfl
  have hrows : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 := R_add c.R 1496 1488 rfl
  have htA : c.rows + BitVec.ofNat 64 (32 * j) = c.slot t := rows_slot c j
  have hA1 : c.rows + BitVec.ofNat 64 (32 * j) + 24#64 = c.R - 8#64 + BitVec.ofNat 64 (t + 32) := by
    rw [htA, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, c.slot_add]
  have hA1r : c.R - 8#64 + BitVec.ofNat 64 (t + 32) = c.rows + BitVec.ofNat 64 (32 * j + 24) := by
    rw [hrows, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hb0r : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r : env2.regions[5]? = some (hdr, 24) := rfl
  have hb6r : env2.regions[6]? = some (row, 24) := rfl
  have hn1 : n + 1 < 2 ^ 64 := by
    have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hmod (by rw [h]; rfl)
    exact Nat.lt_of_lt_of_le (by omega : n + 1 < 24 * n) hbound
  have hcnt8 : WordAt st2.data.dmem (c.slot (t + 24)) 8 n := by
    rw [hdm, c.slot_shift, ← htA]; exact hn24
  have hcntv : (Sym.bin .add .W64 (.load 0 (t + 32) 8) (.lit 1)).eval env2 =
      BitVec.ofNat 64 (n + 1) := by
    have hl : env2.load 0 (t + 32) 8 = BitVec.ofNat 64 n := slot_load (o := t + 24) hcnt8
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [BitVec.ofNat_add]
  have hcntW : WordAt st3.data.dmem (c.R - 8#64 + BitVec.ofNat 64 (t + 32)) 8 (n + 1) := by
    have := wordAt_of_write hm3 hb0r (o := t + 32) (n := 8) (by omega) hwc
      (by rw [hcntv, E1.toNat_ofNat_lt hn1]; exact hn1)
    rwa [hcntv, E1.toNat_ofNat_lt hn1] at this
  have hr15' : env2.regs .r15 = BitVec.ofNat 64 (n % chunkRows) := hr15
  have hlv : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval env2 =
      BitVec.ofNat 64 (n % chunkRows + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr15']
    rw [BitVec.ofNat_add]
  have hl64 : n % chunkRows + 1 < 2 ^ 64 := by unfold chunkRows at *; omega
  have hclenW : WordAt st3.data.dmem (hdr + 16#64) 8 (n % chunkRows + 1) := by
    have := wordAt_of_write hm3 hb5r (o := 16) (n := 8) (by decide) hwl
      (by rw [hlv, E1.toNat_ofNat_lt hl64]; exact hl64)
    rwa [hlv, E1.toNat_ofNat_lt hl64] at this
  -- The row's fields: the pc, `fp`, and three values and a fourth the code computes.
  have hpc32 : s0.r.pc < 2 ^ 32 := E1.wordAt_lt hrun2.pc
  have hfpW : WordAt st2.data.dmem (c.slot 92) 4 s0.r.fp := hr ▸ hon2.held.fp
  have hfp32 : s0.r.fp < 2 ^ 32 := E1.wordAt_lt hfpW
  have hepc : e.pc.toNat = s0.r.pc := by
    rw [hEpc]; exact Nat.mod_eq_of_lt hpc32
  have hefp : e.fp.toNat = s0.r.fp := by
    rw [hEfp]; exact Nat.mod_eq_of_lt hfp32
  have hv0 : (Sym.load 0 28 4).eval env2 = BitVec.ofNat 64 s0.r.pc := slot_load (o := 20) hrun2.pc
  have hv4 : (Sym.load 0 100 4).eval env2 = BitVec.ofNat 64 s0.r.fp := slot_load (o := 92) hfpW
  obtain ⟨v8, h8⟩ := hwr 8 (by simp)
  obtain ⟨v12, h12⟩ := hwr 12 (by simp)
  obtain ⟨v16, h16⟩ := hwr 16 (by simp)
  obtain ⟨v20, h20⟩ := hwr 20 (by simp)
  let cs : List Nat := [((Sym.un .trunc .W32 v8).eval env2).toNat,
    ((Sym.un .trunc .W32 v12).eval env2).toNat, ((Sym.un .trunc .W32 v16).eval env2).toNat]
  let br : Nat := ((Sym.un .trunc .W32 v20).eval env2).toNat
  have hrf : rowFields e cs br = [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0),
      (12, 4, cs.getD 1 0), (16, 4, cs.getD 2 0), (20, 4, br)] := by
    rw [hrowf e cs br hEins]; rfl
  have hra : rowAddr T (rowBytes.getD j 0) n = row := by
    rw [hsz]
    show (T.chunks.getD (n / chunkRows) ⟨0, 0⟩).ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) = row
    rw [← hkk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  have hfs : ∀ f ∈ rowFields e cs br, WordAt st3.data.dmem
      (rowAddr T (rowBytes.getD j 0) n + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
    rw [hrf, hra]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · have := wordAt_of_write hm3 hb6r (o := 0) (n := 4) (by decide)
        (fun i hi ↦ by rw [Nat.zero_add]; exact hw0 i hi)
        (by rw [hv0, E1.toNat_ofNat_lt (by omega)]; exact hpc32)
      rwa [hv0, E1.toNat_ofNat_lt (by omega), ← hepc] at this
    · have := wordAt_of_write hm3 hb6r (o := 4) (n := 4) (by decide) hw4
        (by rw [hv4, E1.toNat_ofNat_lt (by omega)]; exact hfp32)
      rwa [hv4, E1.toNat_ofNat_lt (by omega), ← hefp] at this
    · exact wordAt_of_write hm3 hb6r (o := 8) (n := 4) (by decide) h8 (Set.trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 12) (n := 4) (by decide) h12 (Set.trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 16) (n := 4) (by decide) h16 (Set.trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 20) (n := 4) (by decide) h20 (Set.trunc_lt _)
  -- What the leaf wrote: the row count, the chunk's length, the row.
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 := hm3.sameOutside_within hwf2 hw3
  have hin3 : ∀ p, LeafW c st2.data [(hdr, 24), (row, 24)] [] 0
      [(0, t + 32, t + 40), (5, 16, 24), (6, 0, 24)] p →
      InRange (c.R - 8#64 + BitVec.ofNat 64 (t + 32)) 8 p ∨ InRange (hdr + 16#64) 8 p ∨
        InRange row 24 p := by
    rintro p ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at h1 h2
    · rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inl ((inRange_off_iff hnwF (by omega)).2 ⟨h1, by omega⟩)
    · rw [hb5r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inl ((inRange_off_iff hnwH (by decide)).2 ⟨h1, by omega⟩))
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inr ((inRange_nw_iff hnwR).2 ⟨by omega, by omega⟩))
  have hW : ∀ p, LeafW c st2.data [(hdr, 24), (row, 24)] [] 0
      [(0, t + 32, t + 40), (5, 16, 24), (6, 0, 24)] p → RowW c s p := by
    intro p hw
    rcases hin3 p hw with h | h | h
    · rw [hA1r] at h
      exact .inl (Hints.inRange_sub (o := 32 * j + 24) (N := 8) (M := 192) (by omega) h)
    · exact .inr ⟨O, hOr, Hints.inRange_sub (o := 24 * kk) (N := 24) hleO
        (Hints.inRange_sub (o := 16) (N := 8) (M := 24) (by decide) h)⟩
    · exact .inr ⟨C, hCr, Hints.inRange_sub (o := 24 * (n % chunkRows)) (N := 24) hleC h⟩
  have hreg : ∀ p, LeafW c st2.data [(hdr, 24), (row, 24)] [] 0
      [(0, t + 32, t + 40), (5, 16, 24), (6, 0, 24)] p → InRegions (s.regions c) p := by
    intro p hw
    rcases hW p hw with hp | ⟨b, hb, hpb⟩
    · exact ⟨_, List.mem_append_left _ List.mem_cons_self, (rows_frame (c := c) hnwF hp).1⟩
    · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb), hpb⟩
  -- The push, in place.
  have H2 := hon2.held
  have hRB : ∀ bl ∈ rowSetBlocks s.rh, Apart c.rows 192 bl.1 bl.2 := fun bl hbl ↦ by
    rw [hrows]; exact sub_apart hnwF (by decide) (by decide) (hfixB hbl _ hF).symm
  have hdisj : Disjoint ((c.rows, 192) :: rowSetBlocks s.rh) := by
    refine ⟨fun r hr ↦ ?_, List.Pairwise.cons hRB (H2.disj.2.sublist (E3.rowSet_sublist c s))⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · show NoWrap c.rows 192
      rw [hrows]; exact sub_noWrap hnwF (by decide) (by decide)
    · exact H2.disj.1 r ((E3.rowSet_sublist c s).subset hr)
  have hrp : RowPushed st2.data.dmem st3.data.dmem c.rows s.rh s.rh j (rowFields e cs br) :=
    RowPushed.of_inChunk H2.rows hj (by rw [hdm]; exact hn0) hmod hdisj
      (by rw [hA1]; exact hcntW) hclenW hfs
      fun p h1 h2 h3 ↦ hs3 p fun hw ↦ by
        rcases hin3 p hw with h | h | h
        · exact h1 (by rw [hA1]; exact h)
        · exact h2 h
        · exact h3 (by rw [hra, hsz]; exact h)
  have hrps : RowsPushed st2.data.dmem st3.data.dmem c.rows s.rh s.rh e :=
    ⟨cs, br, by rw [hEins, hc3]; rfl, by rw [hEins, (ins_row h.op.ins).1]; exact hrp⟩
  have hon3 := hon2.of_rows (rsp_R hm3 hrsp3) (hm3.df.trans hon2.df) hk3 hs3
    (fun p hw ↦ .inr (hW p hw)) hrps rfl
  have hst3 : Step c s { s with es := s.es ++ [e], rh := s.rh } [] st2.data st3.data :=
    Step.of_rows hon2 hk3 hs3 hreg rfl
  have hslot : ∀ p, slotBytes c p → st3.data.dmem.get? p = st2.data.dmem.get? p := fun p hp ↦
    hs3 p fun hw ↦ (H2.rowW_off (hW p hw)).2.2.2.2.2.2.2.1 hp
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hslot p hp).trans (hrun2.keeps p hp),
    { s with es := s.es ++ [e], rh := s.rh, r := { s.r with pc := s0.r.pc + 1 } },
    hon3.withPc (s0.r.pc + 1),
    (Step.trans h0 hon2 hrun2.step hst3).withR { s.r with pc := s0.r.pc + 1 },
    h.mem, by rw [hr], hks, by rw [hes],
    (hm3.regs .rdi _ hrdi3).trans hv0,
    wordAt_keep hrun2.steps fun p hp ↦ hs3 p fun hw ↦
      H2.rowW_not_slot (o := 1232) (n := 8) (by decide) (by decide) (by decide) (hW p hw) hp⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
