module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Bump

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the row pushed into the last chunk

From `3976` (the `Srow` table's `n` rows not a multiple of `CHUNK`: the last chunk has room), the
walks `wLast` and `wRow` push the step's row in place and reach the back edge `5720`
(`set_push`, `PushPost`). The last chunk is never full there (`n % CHUNK < CHUNK`), so
`grow_one<Srow>` (3984) is excluded.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Op Mem maxCells emitOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host]

/-- **At the back edge** (`5720`) after the push: the loop in `s'`, a `Step` from the entry `m0`
in `s0`, the fixed locals kept; the `Mem` `x`, the run's pc one more, the step `e` handed; EDI the
pc, the step count's slot. -/
def PushPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (e : ProverAsm.Model.Trace.Emit)
    (x : Mem GPow) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 5720) ∧ KeepsSlots c m0 st.data ∧
    ∃ s' : LS, On c s' L st.data ∧ Step c s0 s' [] m0 st.data ∧ s'.mem = x ∧
      s'.r = { s0.r with pc := s0.r.pc + 1 } ∧ s'.ks = s0.ks ∧ s'.es = s0.es ++ [e] ∧
      reg st.data .rdi = BitVec.ofNat 64 s0.r.pc ∧ WordAt st.data.dmem (c.slot 1232) 8 s0.r.steps

end

/-! ## The addresses the row's walks form -/

public section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem ofNat_succ (x : Nat) : BitVec.ofNat 64 (x + 1) = BitVec.ofNat 64 x + 1 := by
  rw [BitVec.ofNat_add]; rfl

omit [Kraken.Labels] in
theorem ofNat_24 (x : Nat) : BitVec.ofNat 64 (24 * x) = 24 * BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_mul]; rfl

/-- **The last chunk's header** (`3976`): with `kk + 1` chunks at `P`, RBX `P + 24 kk`. -/
theorem lastHdr_eval {P : BitVec 64} {kk : Nat} (hk : kk + 1 < 2 ^ 64)
    (h12 : env.regs .r12 = P) (hbx : env.regs .rbx = BitVec.ofNat 64 (kk + 1)) :
    (Sym.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)))
      (.bin .add .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64
        (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8)))
        (.lit 18446744073709551592)) (.reg .rbx)).eval env = P + BitVec.ofNat 64 (24 * kk) := by
  have hne : BitVec.ofNat 64 (kk + 1) ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [E1.toNat_ofNat_lt hk] at this
    simp at this
  have hc : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hbx,
      BitVec.and_self]
    simpa using hne
  show (if _ then _ else _) = _
  simp only [hc, ↓reduceIte]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h12, hbx]
  rw [ofNat_24, ofNat_succ, show BitVec.ofNat 64 18446744073709551592 = -24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

/-- The end of the chunks' headers (`endA`): `P + 24 (kk + 1)`, `24` past the last. -/
theorem endA_eval {P : BitVec 64} {kk : Nat} (h12 : env.regs .r12 = P)
    (h13 : env.regs .r13 = BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2) :
    endA.eval env = P + BitVec.ofNat 64 (24 * kk) + BitVec.ofInt 64 24 := by
  simp only [endA, Sym.eval, BinOp.apply, low_W64, ext_W64, h12, h13]
  rw [ofNat_24, ofNat_succ, show BitVec.ofInt 64 24 = 24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

/-- The row (`rowA`): the chunk's pointer `Q` plus `16` times its length `r`. -/
theorem rowA_eval {Q : BitVec 64} {r : Nat} (hq : env.load 5 8 8 = Q)
    (hr : env.load 5 16 8 = BitVec.ofNat 64 r) :
    rowA.eval env = Q + BitVec.ofNat 64 (16 * r) + BitVec.ofInt 64 0 := by
  simp only [rowA, Sym.eval, BinOp.apply, low_W64, ext_W64, hq, hr]
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
    show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

/-- A 32-bit truncation fits four bytes. -/
theorem trunc_lt (x : Sym) : ((Sym.un .trunc .W32 x).eval env).toNat < 256 ^ 4 := by
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- A 32-bit truncation: the value's low 32 bits. -/
theorem trunc_eval (x : Sym) : ((Sym.un .trunc .W32 x).eval env).toNat = (x.eval env).toNat % 2 ^ 32 := by
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

end

/-! ## The push into the last chunk -/

public section

variable [Host] {k : Nat} {c : Ctx} {s s' : LS} {L : Nat} {m0 m : MachineData}

omit [Host] in
/-- A byte `b` past `R` is byte `b + 8` of region `0`. -/
theorem R_add (R : BitVec 64) (a b : Nat) (h : a = b + 8) :
    R + BitVec.ofNat 64 b = R - 8#64 + BitVec.ofNat 64 a := by
  subst h; rw [BitVec.ofNat_add]; abel

/-- RSP `.ptr 0 8`: `R`. -/
theorem rsp_R {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hm : Match (c.env m ex ro ret) S st) (h : S.reg .rsp = some (.ptr 0 8)) : rspOf st = c.R := by
  show st.regs.get64 .rsp = _
  rw [hm.regs .rsp _ h]
  exact (eval_ptr (show (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) from rfl)
    8).trans (BitVec.sub_add_cancel _ _)

/-- **The push into the last chunk** (`3976`): after the bump (`PostSt`, the `Mem` `x`), the `Srow`
table's `n` rows not a multiple of `CHUNK`, R12 its chunks' pointer, RBX their count, R14 the cell's
count before the bump and `1264` the bytecode count before (`hcs`, `hbr`: the steps' counts):
the last chunk's header, its length below `CHUNK` (no `grow_one`), the row's four `u32`s, the
chunk's length and the row count one more, in place; the back edge `5720` (`PushPost`). -/
theorem set_push (hpl : Placed ExecuteMem.code k) (hP : PostSt c s L m0 s' m)
    (hit : IterLocals c s.r.pc s.r.steps s.r.fp m.dmem)
    (hmod : ∀ n, WordAt m.dmem (c.slot 1576) 8 n → n % chunkRows ≠ 0)
    (hbx : ∀ v, WordAt m.dmem (c.slot 1568) 8 v → reg m .rbx = BitVec.ofNat 64 v)
    (h12 : ∀ v, WordAt m.dmem (c.slot 1560) 8 v → reg m .r12 = BitVec.ofNat 64 v)
    {o : Nat} {kv : E} (hins : OpIns (.set o kv) (ProverAsm.Model.Trace.insAt c.prog s.r.pc))
    (hcs : [(reg m .r14).toNat % 2 ^ 32] = rowCounts (emitOf c.prog s.mem s.r (.set o kv)) (esCnt s.es))
    (hbr : (s.r.bytecodeCount s.r.pc - 1) % 2 ^ 32 = esBc s.es s.r.pc) :
    Eventually (step1 Host.exe) (fun st ↦
      PushPost c k s L m0 (emitOf c.prog s.mem s.r (.set o kv)) s'.mem st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + 3976)⟩ := by
  set e := emitOf c.prog s.mem s.r (.set o kv) with he
  have h0 := hP.on0
  have hon := hP.on
  have H := hon.held
  obtain ⟨hr, hks, hes, hrh, -⟩ := hP.same
  set T := tableHdr s'.rh 2 with hT
  have hl : s'.rh.length = 6 := H.rows.1
  have hT2 : T = s'.rh[2] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hl]
  -- Table `2`'s rows: the `RowSet`'s third `Rows`, at slot `1552`.
  have hrows64 : c.rows + BitVec.ofNat 64 (32 * 2) = c.slot 1552 := by
    simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl
  obtain ⟨n, hn⟩ := hon.rowsAt (j := 2) (by decide)
  rw [hrows64] at hn
  have hbound : 16 * n ≤ 2 ^ 64 := H.rows_le (j := 2) (by decide) hn
  have hn0 := hn
  obtain ⟨hout, hn24, hlen, hch⟩ := hn
  have hmodn : n % chunkRows ≠ 0 := hmod n (by
    rw [show (1576 : Nat) = 1552 + 24 from rfl, c.slot_shift]; exact hn24)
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
  -- The registers the bump left: the chunks' pointer and count.
  have hP12 : reg m .r12 = T.outer.ptr := by
    rw [h12 _ (by rw [show (1560 : Nat) = 1552 + 8 from rfl, c.slot_shift]; exact hout.2.1)]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hPbx : reg m .rbx = BitVec.ofNat 64 (kk + 1) := by
    rw [← hlenk]
    exact hbx _ (by rw [show (1568 : Nat) = 1552 + 16 from rfl, c.slot_shift]; exact hout.2.2.1)
  -- The chunks' `Vec`'s block `O` and the last chunk's `C`, blocks of the loop.
  set O : Region := (T.outer.ptr, 24 * T.outer.cap.toNat) with hO
  set C : Region := (ch.ptr, 16 * ch.cap.toNat) with hC
  have hOx : O ∈ (s'.rh[2]).outer.block 24 := by
    rw [← hT2]; simp only [VecHdr.block, hoc0, ite_false, hO, List.mem_singleton]
  have hCx : C ∈ (s'.rh[2]).chunks.flatMap (·.block (rowBytes.getD 2 0)) := by
    rw [← hT2]
    exact List.mem_flatMap.mpr ⟨ch, List.getElem_mem hkl, by
      simp only [VecHdr.block, hcc0, ite_false, hC, List.mem_singleton]; rfl⟩
  have hOr : O ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl (j := 2) (by decide) (List.mem_append_left _ hOx)
  have hCr : C ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl (j := 2) (by decide) (List.mem_append_right _ hCx)
  have hrpw : (rowSetBlocks s'.rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    H.disj.2.sublist (rowSet_sublist c s')
  have hOC : Apart O.1 O.2 C.1 C.2 :=
    rowSet_apart hl hrpw (i := 2) (j := 2) (by decide) (by decide) hOx (.inr hCx)
  have hfixB : ∀ {bl : Region}, bl ∈ rowSetBlocks s'.rh → ∀ r ∈ c.fixedRegs,
      Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl (LS.mem_blocks.2.2.2.1 hbl)).symm
  have hliveO := H.live O (LS.mem_blocks.2.2.2.1 hOr)
  have hliveC := H.live C (LS.mem_blocks.2.2.2.1 hCr)
  -- The last chunk's header `hdr` in `O`, the row `row` in `C`.
  have hleO : 24 * kk + 24 ≤ O.2 := by simp only [hO]; omega
  have hleC : 16 * (n % chunkRows) + 16 ≤ C.2 := by simp only [hC]; rw [hcapk]; omega
  set hdr := T.outer.ptr + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := ch.ptr + BitVec.ofNat 64 (16 * (n % chunkRows)) with hrow
  have hnwH : NoWrap hdr 24 := sub_noWrap hliveO.2.2 hleO (by decide)
  have hnwR : NoWrap row 16 := sub_noWrap hliveC.2.2 hleC (by decide)
  have hHR : Apart hdr 24 row 16 := sub_apart hliveO.2.2 hleO (by decide)
    (sub_apart hliveC.2.2 hleC (by decide) hOC.symm).symm
  -- `3976`: the last chunk's header.
  have hwf0 : (c.env m [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm0 : Match (c.env m [] [] 0) sNone m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmem1, hrsp1, hbx1, h131, h121, h141⟩ := last_leaf
  refine walk_then hpl wLast hwf0 ⟨trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf0 hmem1
  have hrs1 : rspOf st1.data = c.R := rsp_R hm1 hrsp1
  have hon1 : On c s' L st1.data := hon.congr hd1 (hrs1.trans hon.rsp.symm) hm1.df
  have hrbx1 : reg st1.data .rbx = hdr :=
    (hm1.regs .rbx _ hbx1).trans (lastHdr_eval hk64 hP12 hPbx)
  have hr131 : reg st1.data .r13 =
      BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2 := by
    refine (hm1.regs .r13 _ h131).trans ?_
    show (c.env m [] [] 0).regs .rbx + _ = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c.env m [] [] 0).regs .rbx = reg m .rbx from rfl, hPbx]
  have hr121 : reg st1.data .r12 = T.outer.ptr := (hm1.regs .r12 _ h121).trans hP12
  -- `3981`: the last chunk's length against its capacity, and the row.
  set env1 := c.env st1.data [(hdr, 24), (row, 16)] [] 0 with henv1
  have hwf1 : env1.WFRo := hon1.env_wf
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by rw [hd1]; exact sub_mapped hliveO.2.1 hleO, hnwH⟩
      · exact ⟨by rw [hd1]; exact sub_mapped hliveC.2.1 hleC, hnwR⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr)
      · exact sub_apart hliveC.2.2 hleC (by decide) (hfixB hCr r hr))
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at he he' hj
      · subst he; subst he'; exact hHR
      · subst he; subst he'; exact hHR.symm)
  have hb5 : env1.base 5 = hdr := E1.env_base5
  have hb6 : env1.base 6 = row :=
    Env.base_eq (show (c.fixedRegs ++ [(hdr, 24), (row, 16)])[6]? = some (row, 16) from rfl)
  have hlen5 : env1.load 5 16 8 = BitVec.ofNat 64 (n % chunkRows) := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; exact hhdrk.2.2.1
  have hcap5 : env1.load 5 0 8 = BitVec.ofNat 64 chunkRows := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1, ← hcapk]; simpa using hhdrk.1
  have hptr5 : env1.load 5 8 8 = ch.ptr := by
    rw [E1.load_of_wordAt (v := ch.ptr.toNat) (by
      rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; exact hhdrk.2.1)]
    simp
  have hne5 : (SBool.not (.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8))).eval env1 = true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlen5, hcap5, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [E1.toNat_ofNat_lt (by unfold chunkRows at *; omega),
      E1.toNat_ofNat_lt (by unfold chunkRows; omega)] at this
    omega
  have hm1' : Match env1 s3981 st1.data := hon1.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st1.data .rbx = env1.base 5 + BitVec.ofInt 64 0
      rw [hb5, hrbx1]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show endA.eval env1 = env1.base 5 + BitVec.ofInt 64 24
        rw [hb5]; exact endA_eval hr121 hr131
      · show rowA.eval env1 = env1.base 6 + BitVec.ofInt 64 0
        rw [hb6]; exact rowA_eval hptr5 hlen5)
  obtain ⟨hw3, hcw, hlw, hw0, hw4, hw8, hw12, hrsp3, hrdi3⟩ := row_leaf
  refine walk_then hpl wRow hwf1 ⟨trivial, trivial, trivial⟩ hpc1 hm1'
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, hc, _⟩ ↦ Bool.noConfusion (hne5.symm.trans hc.1),
      trivial⟩
  -- The row's words.
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hon1.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hrows : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 := R_add c.R 1496 1488 rfl
  have hA1 : c.rows + BitVec.ofNat 64 (32 * 2) + 24#64 = c.R - 8#64 + BitVec.ofNat 64 1584 := by
    rw [hrows64]; exact c.slot_add 1552 24
  have hA1r : c.R - 8#64 + BitVec.ofNat 64 1584 = c.rows + BitVec.ofNat 64 88 := by
    rw [hrows, BitVec.add_assoc]; rfl
  have hb0r : env1.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r : env1.regions[5]? = some (hdr, 24) := rfl
  have hb6r : env1.regions[6]? = some (row, 16) := rfl
  have hn1 : n + 1 < 2 ^ 64 := by
    have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hmodn (by rw [h]; rfl)
    exact Nat.lt_of_lt_of_le (by omega : n + 1 < 16 * n) hbound
  have hcnt8 : WordAt st1.data.dmem (c.slot 1576) 8 n := by
    rw [hd1, show (1576 : Nat) = 1552 + 24 from rfl, c.slot_shift]; exact hn24
  have hcntv : (Sym.bin .add .W64 (.load 0 1584 8) (.lit 1)).eval env1 = BitVec.ofNat 64 (n + 1) := by
    have hl : env1.load 0 1584 8 = BitVec.ofNat 64 n := slot_load (o := 1576) hcnt8
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [BitVec.ofNat_add]
  have hcntW : WordAt st3.data.dmem (c.R - 8#64 + BitVec.ofNat 64 1584) 8 (n + 1) := by
    have := wordAt_of_write hm3 hb0r (o := 1584) (n := 8) (by decide) hcw
      (by rw [hcntv, E1.toNat_ofNat_lt hn1]; exact hn1)
    rwa [hcntv, E1.toNat_ofNat_lt hn1] at this
  have hlv : (Sym.bin .add .W64 (.load 5 16 8) (.lit 1)).eval env1 =
      BitVec.ofNat 64 (n % chunkRows + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlen5]
    rw [BitVec.ofNat_add]
  have hl64 : n % chunkRows + 1 < 2 ^ 64 := by unfold chunkRows at *; omega
  have hclenW : WordAt st3.data.dmem (hdr + 16#64) 8 (n % chunkRows + 1) := by
    have := wordAt_of_write hm3 hb5r (o := 16) (n := 8) (by decide) hlw
      (by rw [hlv, E1.toNat_ofNat_lt hl64]; exact hl64)
    rwa [hlv, E1.toNat_ofNat_lt hl64] at this
  -- The row's fields: the pc, `fp`, the count before and the bytecode count.
  obtain ⟨i1, i2, hI⟩ : ∃ a b, ProverAsm.Model.Trace.insAt c.prog s.r.pc = .setConstant a b := by
    revert hins
    cases ProverAsm.Model.Trace.insAt c.prog s.r.pc <;> simp [OpIns]
  have hEins : e.ins = .setConstant i1 i2 := by rw [he]; simp only [emitOf]; exact hI
  have hpc32 : s.r.pc < 2 ^ 32 := E1.wordAt_lt hit.1
  have hfpW : WordAt st1.data.dmem (c.slot 92) 4 s.r.fp := hr ▸ hon1.held.fp
  have hfp32 : s.r.fp < 2 ^ 32 := E1.wordAt_lt hfpW
  have hepc : e.pc.toNat = s.r.pc := by
    rw [he]; simp only [emitOf]; exact Nat.mod_eq_of_lt hpc32
  have hefp : e.fp.toNat = s.r.fp := by
    rw [he]; simp only [emitOf]; exact Nat.mod_eq_of_lt hfp32
  have hv0 : (Sym.load 0 28 4).eval env1 = BitVec.ofNat 64 s.r.pc :=
    slot_load (o := 20) (by rw [hd1]; exact hit.1)
  have hv4 : (Sym.load 0 100 4).eval env1 = BitVec.ofNat 64 s.r.fp := slot_load (o := 92) hfpW
  let v8 : Sym := .un .trunc .W32 (.reg .r14)
  let v12 : Sym := .un .trunc .W32 (.load 0 1272 8)
  let cs : List Nat := [(v8.eval env1).toNat]
  let br : Nat := (v12.eval env1).toNat
  -- The counts: R14 the cell's (kept by `wLast`), `1264` the pc's, the steps' counts before.
  have hcsE : cs = rowCounts e (esCnt s'.es) := by
    rw [hes, ← hcs]
    have hr14 : (Sym.reg .r14).eval env1 = reg m .r14 := hm1.regs .r14 _ h141
    show [((Sym.un .trunc .W32 (.reg .r14)).eval env1).toNat] = _
    rw [trunc_eval, hr14]
  have hbrE : br = esBc s'.es e.pc.toNat := by
    rw [hepc, hes, ← hbr]
    have h64 : s.r.bytecodeCount s.r.pc - 1 < 2 ^ 64 := by
      have := E1.wordAt_lt hP.count; simpa using this
    have hl : (Sym.load 0 1272 8).eval env1 = BitVec.ofNat 64 (s.r.bytecodeCount s.r.pc - 1) :=
      slot_load (o := 1264) (by rw [hd1]; exact hP.count)
    show ((Sym.un .trunc .W32 (.load 0 1272 8)).eval env1).toNat = _
    rw [trunc_eval, hl, E1.toNat_ofNat_lt h64]
  have hrf : rowFields e cs br = [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0),
      (12, 4, br)] := by
    simp only [rowFields, hEins]; rfl
  have hra : rowAddr T (rowBytes.getD 2 0) n = row := by
    show (T.chunks.getD (n / chunkRows) ⟨0, 0⟩).ptr + BitVec.ofNat 64 (16 * (n % chunkRows)) = row
    rw [← hkk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  have hfs : ∀ f ∈ rowFields e cs br, WordAt st3.data.dmem
      (rowAddr T (rowBytes.getD 2 0) n + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
    rw [hrf, hra]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · have := wordAt_of_write hm3 hb6r (o := 0) (n := 4) (by decide) hw0
        (by rw [hv0, E1.toNat_ofNat_lt (by omega)]; exact hpc32)
      rwa [hv0, E1.toNat_ofNat_lt (by omega), ← hepc] at this
    · have := wordAt_of_write hm3 hb6r (o := 4) (n := 4) (by decide) hw4
        (by rw [hv4, E1.toNat_ofNat_lt (by omega)]; exact hfp32)
      rwa [hv4, E1.toNat_ofNat_lt (by omega), ← hefp] at this
    · exact wordAt_of_write hm3 hb6r (o := 8) (n := 4) (by decide) hw8 (trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 12) (n := 4) (by decide) hw12 (trunc_lt _)
  -- What the leaf wrote: the row count, the chunk's length, the row.
  have hk3 : Kept st1.data.dmem st3.data.dmem := hm3.kept_ro hwf1
  have hs3 := hm3.sameOutside_within hwf1 hw3
  have hin3 : ∀ p, LeafW c st1.data [(hdr, 24), (row, 16)] [] 0
      [(0, 1584, 1592), (5, 16, 24), (6, 0, 16)] p →
      InRange (c.R - 8#64 + BitVec.ofNat 64 1584) 8 p ∨ InRange (hdr + 16#64) 8 p ∨
        InRange row 16 p := by
    rintro p ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at h1 h2
    · rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inl ((inRange_off_iff hnwF (by decide)).2 ⟨h1, by omega⟩)
    · rw [hb5r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inl ((inRange_off_iff hnwH (by decide)).2 ⟨h1, by omega⟩))
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inr ((inRange_nw_iff hnwR).2 ⟨by omega, by omega⟩))
  have hW : ∀ p, LeafW c st1.data [(hdr, 24), (row, 16)] [] 0
      [(0, 1584, 1592), (5, 16, 24), (6, 0, 16)] p → RowW c s' p := by
    intro p hw
    rcases hin3 p hw with h | h | h
    · rw [hA1r] at h
      exact .inl (Hints.inRange_sub (o := 88) (N := 8) (M := 192) (by decide) h)
    · exact .inr ⟨O, hOr, Hints.inRange_sub (o := 24 * kk) (N := 24) hleO
        (Hints.inRange_sub (o := 16) (N := 8) (M := 24) (by decide) h)⟩
    · exact .inr ⟨C, hCr, Hints.inRange_sub (o := 16 * (n % chunkRows)) (N := 16) hleC h⟩
  have hreg : ∀ p, LeafW c st1.data [(hdr, 24), (row, 16)] [] 0
      [(0, 1584, 1592), (5, 16, 24), (6, 0, 16)] p → InRegions (s'.regions c) p := by
    intro p hw
    rcases hW p hw with hp | ⟨b, hb, hpb⟩
    · exact ⟨_, List.mem_append_left _ List.mem_cons_self, (rows_frame (c := c) hnwF hp).1⟩
    · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb), hpb⟩
  -- The push, in place.
  have hrp : RowPushed st1.data.dmem st3.data.dmem c.rows s'.rh s'.rh 2 (rowFields e cs br) :=
    RowPushed.of_inChunk hon1.held.rows (by decide) (by rw [hrows64, hd1]; exact hn0) hmodn
      hon1.rowsDisj (by rw [hA1]; exact hcntW) hclenW hfs
      fun p h1 h2 h3 ↦ hs3 p fun hw ↦ by
        rcases hin3 p hw with h | h | h
        · exact h1 (by rw [hA1]; exact h)
        · exact h2 h
        · exact h3 (by rw [hra]; exact h)
  have hrps : RowsPushed st1.data.dmem st3.data.dmem c.rows s'.rh s'.rh (esCnt s'.es) (esBc s'.es) e := by
    unfold RowsPushed
    rw [← hcsE, ← hbrE, hEins]
    exact hrp
  have hon3 := hon1.of_rows (rsp_R hm3 hrsp3) (hm3.df.trans hon1.df) hk3 hs3
    (fun p hw ↦ .inr (hW p hw)) hrps rfl hon1.held.rowsForm
  have hst3 : Step c s' { s' with es := s'.es ++ [e], rh := s'.rh } [] m st3.data :=
    (Step.of_rows hon1 hk3 hs3 hreg rfl).congr hd1.symm (hon.rsp.trans hrs1.symm)
  have hslot : ∀ p, slotBytes c p → st3.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hs3 p fun hw ↦ (hon1.held.rowW_off (hW p hw)).2.2.2.2.2.2.2.1 hp).trans
      (congrArg (·.get? p) hd1)
  have hit3 : WordAt st3.data.dmem (c.slot 1232) 8 s.r.steps :=
    wordAt_keep (show WordAt st1.data.dmem _ _ _ by rw [hd1]; exact hit.2.2.2.1) fun p hp ↦ hs3 p fun hw ↦
      hon1.held.rowW_not_slot (o := 1232) (n := 8) (by decide) (by decide) (by decide) (hW p hw) hp
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hslot p hp).trans (hP.keeps p (.inl hp)),
    { s' with es := s'.es ++ [e], rh := s'.rh, r := { s'.r with pc := s.r.pc + 1 } },
    hon3.withPc (s.r.pc + 1),
    (Step.trans h0 hon hP.step hst3).withR { s'.r with pc := s.r.pc + 1 },
    rfl, by rw [hr], hks, by rw [hes],
    (hm3.regs .rdi _ hrdi3).trans hv0, hit3⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
