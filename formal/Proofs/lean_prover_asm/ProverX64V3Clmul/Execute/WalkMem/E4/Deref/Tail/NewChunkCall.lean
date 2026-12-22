module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.NewChunk
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.ChunkCall
public import ProverAsm.Runtime.X64.GrowOneDrowVec
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the calls of the push into a new chunk

From `5309` (the `Drow` table's `n` rows a multiple of `CHUNK`, after the bumps):

- `w5309`: `malloc(CHUNK · 24)`, its precondition `newChunkPushOk`'s first part;
- `w5314`: a null result goes to 8304, `handle_error`'s call (`Set`'s `wNull`), a stop; the chunks'
  `Vec` full, `grow_one(&table.0)` (`RawVec<Vec<Drow>>`'s, `GrowOneSpecFor`), its precondition
  `newChunkPushOk`'s second part;
- from `5322`, the header and the row (`at5322`), its end `newChunkPushOk`'s (`hdrFinish`).

`newChunkOk` proves `NewChunkOk` from `malloc`'s and `grow_one`'s contracts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverAsm.Model.Execute (emitOf)
open ProverAsm.Statement.RawVec (GrowOneSpecFor GrowOnePostFor RawVecAt)
open ProverAsm.Runtime.X64.GrowOneDrowVec (drowVecGrowOneSym)
open LeanVM.Semantics (DerefMode)

@[expose] public section

variable [Host]

/-- **The push into a new chunk** (`5309`): the `Drow` table's `n` rows a multiple of `CHUNK`, the
loop after the bumps (`Bumped`); the back edge `5720` (`TailPost`) or a stop. -/
def NewChunkOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L m0 (s s' : LS) a2 a3 m n o1 o2 o3 mode,
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 →
    Bumped c s0 L m0 (derefBumps s.mem a2 a3) s' m →
    RowsAt m.dmem (c.slot 1584) (tableHdr s0.rh 3) n → n % chunkRows = 0 →
    OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc) →
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AtStop st) ⟨m, Host.addrOf (k + 5309)⟩

variable {k : Nat} {c : Ctx} {s0 s s' : LS} {L : Nat} {m0 m : MachineData}

omit [Host] in
/-- The `Drow` table's chunk's bytes: `Drow` (24 bytes) times `CHUNK`, the code's
`movl $393216, %edi`. -/
theorem deref_chunkBytes : rowBytes.getD 3 0 * chunkRows = 393216 := rfl

omit [Host] in
/-- **A frame word off the `Drow` table, carried** by `FrameKept`. -/
theorem FrameKept.slotWord (hnw : NoWrap (c.R - 8#64) frameBytes) {x y : MachineData}
    (hf : FrameKept c x y) {o n v : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hout : o + n ≤ 1584 ∨ 1616 ≤ o) (hw : WordAt x.dmem (c.slot o) n v) :
    WordAt y.dmem (c.slot o) n v :=
  wordAt_keep hw fun p hp ↦ hf p (slot_above hnw hle hn hp) (slot_not_tbl3 hnw hle hn hout hp)

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- **`malloc`'s null test**: RAX `0`. -/
theorem null_eval' (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
    false) : env.regs .rax ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h

omit [Host] in
/-- **The chunks' `Vec`'s test** (`cmp 1584(%rsp), %rbx`): its length `l` against its capacity
`cp`, both words. -/
theorem full_eval' {l cp : Nat} (hl : env.load 0 1608 8 = BitVec.ofNat 64 l)
    (hc : env.load 0 1592 8 = BitVec.ofNat 64 cp) (hl64 : l < 2 ^ 64) (hc64 : cp < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.load 0 1608 8) (.load 0 1592 8))).eval env = !decide (l = cp) := by
  show (!CmpOp.apply .eq .W64 (env.load 0 1608 8) (env.load 0 1592 8)) = _
  rw [hl, hc]
  simp only [CmpOp.apply, low_W64]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rwa [E1.toNat_ofNat_lt hl64, E1.toNat_ofNat_lt hc64] at this
  · rintro rfl; rfl

end

/-- **From the new chunk's header, after the calls** (`5322`): after `malloc`'s return `m2` (a
chunk `cp ≠ 0`) and, the chunks' `Vec` full, `grow_one`'s (`M5`, `newChunkPushOk`'s
alternatives), at `x` (`M5`'s memory, RSP `R`, the frame above `R` as at `m` but the `Drow`
table): the table's `RawVecInner` `o'`, of room for one more chunk, its block mapped, not wrapping,
apart from the fixed regions and the chunk; the row count `n`, RBX the chunks' count, R15 the
chunk. The back edge with the row pushed (`TailPost`), or a stop. -/
theorem hdrFinish (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {a2 a3 : Nat}
    (hb : Bumped c s0 L m0 (derefBumps s.mem a2 a3) s' m) {o1 o2 o3 : Nat} {mode : DerefMode}
    (hins : OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)) {n : Nat}
    (hn : RowsAt m.dmem (tableAddr c 3) (tableHdr s'.rh 3) n) (hmod : n % chunkRows = 0)
    {m1 m2 M5 x : MachineData} (hsl1 : SpillLeaf c s' m m1) (hce1 : CallEntry c m1)
    (hrdi1 : reg m1 .rdi = BitVec.ofNat 64 (rowBytes.getD 3 0 * chunkRows)) {σ1 : RtState}
    (hal : Allocated c.rt c.S s'.σ σ1 m1 m2 (reg m2 .rax) (rowBytes.getD 3 0 * chunkRows)
      (MallocAligned (rowBytes.getD 3 0 * chunkRows)))
    (hrax : reg m2 .rax ≠ 0) (hrsp2 : rspOf m2 = c.R) (hdf2 : m2.df = false)
    (hM5 : M5 = m2 ∨ ∃ m3 : MachineData, SpillLeaf c s' m2 m3 ∧ CallEntry c m3 ∧
      reg m3 .rdi = tableAddr c 3 ∧
      (tableHdr s'.rh 3).outer.cap.toNat = (tableHdr s'.rh 3).chunks.length ∧
      GrowOnePostFor 24 8 c.rt c.S σ1 (tableHdr s'.rh 3).outer m3 M5 ∧ rspOf M5 = c.R)
    (hd : x.dmem = M5.dmem) (hk2 : Kept m2.dmem x.dmem) (hk : Kept m.dmem x.dmem)
    (hfk : FrameKept c m x) (hcnt : WordAt x.dmem (tbl3 c + 24#64) 8 n)
    (hrsp : rspOf x = c.R) (hdf : x.df = false) {o' : VecHdr} (hraw : RawVecAt x.dmem (tbl3 c) o')
    (hlt : (tableHdr s'.rh 3).chunks.length < o'.cap.toNat)
    (hO : Mapped x.dmem o'.ptr (24 * o'.cap.toNat) ∧ NoWrap o'.ptr (24 * o'.cap.toNat) ∧
      (∀ r ∈ c.fixedRegs, Apart o'.ptr (24 * o'.cap.toNat) r.1 r.2) ∧
      Apart o'.ptr (24 * o'.cap.toNat) (reg m2 .rax) (rowBytes.getD 3 0 * chunkRows))
    (hbx : reg x .rbx = BitVec.ofNat 64 (tableHdr s'.rh 3).chunks.length)
    (h15 : reg x .r15 = reg m2 .rax) :
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AtStop st) ⟨x, Host.addrOf (k + 5322)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode) with he
  have hon := hb.run.on
  have hnw := hon.frame_noWrap
  have hit := hb.run.iter
  have hr : s'.r = s0.r := hb.same.1
  obtain ⟨-, -, hCm, hCnw, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by decide)
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ hon.held.fp
  obtain ⟨⟨i1, i2, i3, i4, hI⟩, -, -⟩ := emit_deref (c := c) (s0 := s0) hins (E1.wordAt_lt hit.1)
    (E1.wordAt_lt hfpW)
  have htabOf : tableOf e.ins = 3 := by rw [hI]; rfl
  refine at5322 hpl h0 hb.run hb.same hb.mem hins (by rw [← tableAddr_three]; exact hn) hrsp hdf hk
    hfk hraw hcnt hlt hO.1 hO.2.1 hO.2.2.1 (fun i hi ↦ hk2 _ (hCm i hi)) hCnw
    (fun r hr ↦ hCap r (List.mem_append_left _ hr)) hO.2.2.2 hbx h15
    (hfk.slotWord hnw (o := 20) (by decide) (by decide) (by decide) hit.1)
    (hfk.slotWord hnw (o := 92) (by decide) (by decide) (by decide) hfpW)
    fun cs br m' hcs hrsp' hdf' hk' hvec hag hnewH hcnt' hfs hchg ↦ ?_
  obtain ⟨-, hNC⟩ := newChunkPushOk c.rt c.S c s' L m m1 3 n e cs br rfl rfl hon (by decide) htabOf
    (by rw [hI]; exact hcs) hn hmod hsl1 hce1 hrdi1
  exact (hNC σ1 m2 hal hrax hrsp2 hdf2).2 M5 m' hM5 hrsp' hdf' (by rw [← hd]; exact hk') o' hvec
    (fun i hi ↦ by rw [← hd]; exact hag i hi) hnewH hcnt' hfs (fun p hp ↦ hchg p (by rwa [hd]))

/-- **The push into a new chunk** (`5309`), from `malloc`'s and `grow_one`'s contracts:
`malloc`, `grow_one` if the chunks' `Vec` is full, the header and the row; the back edge
(`TailPost`), or a stop (`malloc`'s null result, `grow_one`'s). -/
theorem newChunkOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hgo : GrowOneSpecFor drowVecGrowOneSym 24 8 rt S) : NewChunkOk K rt S := by
  intro k hpl c s0 L m0 s s' a2 a3 m n o1 o2 o3 mode _ hrt hS h0 hb hrows hmod hins
  subst hrt hS
  set e := emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode) with he
  have hon := hb.run.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have hit := hb.run.iter
  obtain ⟨hr, -, -, hrh, -⟩ := hb.same
  have hn : RowsAt m.dmem (tableAddr c 3) (tableHdr s'.rh 3) n := by
    rw [hrh, tableAddr_three]; exact hrows
  set T := tableHdr s'.rh 3 with hT
  set len := T.chunks.length with hlen
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ H.fp
  obtain ⟨⟨i1, i2, i3, i4, hI⟩, -, -⟩ := emit_deref (c := c) (s0 := s0) hins (E1.wordAt_lt hit.1)
    (E1.wordAt_lt hfpW)
  have htabOf : tableOf e.ins = 3 := by rw [hI]; rfl
  -- `5309`: `malloc`'s call, through its GOT slot.
  have hmS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgw, hgnw, -⟩ := hon.rt.2.2.2.2.1.1 "malloc" hmS
  set ret1 := (Host.addrOf (k + 5314)).toBitVec
  have hwf : (c.env m [(gotAddr "malloc", 8)] [5] ret1).WFRo := hon.env_wf
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hgw.1, hgnw⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact (Hints.apart_of_notIn (c.fixedRegs_pos r hr) (by decide) (hon.fixed_noWrap hr)
        (H.got r (List.mem_append_left _ hr) "malloc" hmS)).symm)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hm : Match (c.env m [(gotAddr "malloc", 8)] [5] ret1) s5309 m := hon.handler_match
    (fun l hl ↦ by simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5)
    (by simp) (by simp)
    (fun w hw i hi ↦ by
      simp only [List.mem_singleton] at hw; subst hw
      show m.dmem.get? ((c.env m [(gotAddr "malloc", 8)] [5] ret1).base 5 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [E1.env_base5, Nat.zero_add]
      dsimp only
      rw [Hints.get?_of_wordAt hgw hi, Hints.byteOf_eq'])
    (by simp)
  obtain ⟨hw1, hrsp1, hrdi1⟩ := l5309
  refine walk_then hpl w5309 hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hsl1, hce1⟩ := hon.spillLeaf_of_match hwf hm1 hrsp1 hw1 (by decide)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm1.df.trans hon.df)
  have hrdi1' : reg st1.data .rdi = BitVec.ofNat 64 (rowBytes.getD 3 0 * chunkRows) := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs .rdi _ hrdi1, deref_chunkBytes]
    rfl
  have hs1 : SameOutside m.dmem st1.data.dmem
      (LeafW c m [(gotAddr "malloc", 8)] [5] ret1 [(0, 0, 8)]) :=
    hm1.sameOutside_within hwf hw1
  -- `newChunkPushOk`'s call premises; its row's counts are the push's, `[0, 0, 0]` stands in.
  obtain ⟨hpre, hNC⟩ := newChunkPushOk c.rt c.S c s' L m st1.data 3 n e [0, 0, 0] 0 rfl rfl hon
    (by decide) htabOf (by rw [hI]; rfl) hn hmod hsl1 hce1 hrdi1'
  refine call_leaf hpc1 (hmal s'.σ) hpre fun st2 hpc2 hrsp2 ⟨⟨σ1, hal⟩, hdf2⟩ ↦ ?_
  have hN : (reg st1.data .rdi).toNat = rowBytes.getD 3 0 * chunkRows := by rw [hrdi1']; decide
  rw [hN] at hal
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hce1.1]; exact BitVec.sub_add_cancel _ _
  obtain ⟨hk2, hfr21⟩ := hon.malloc_frame hsl1 hce1 hal.1
  have hfrA : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hfr21 p hp).trans (hs1 p (not_leafW_ret hnw hp))
  -- A machine of `st2`'s memory, RSP `R`: a walk's environment from it.
  have mk : ∀ (x : MachineData) (rt : BitVec 64), x.dmem = st2.data.dmem → rspOf x = c.R →
      (c.env x [] [] rt).WFRo ∧ Match (c.env x [] [] rt) sNone x := fun x rt hd hrx ↦ by
    have hF : FrameAt c s' L x :=
      FrameAt.of_kept hon hrx (by rw [hd]; exact hk2) fun p hp _ ↦ by rw [hd]; exact hfrA p hp
    exact ⟨hon.env_wf_mapped hF.mapped (by simp) (by simp) (by simp),
      hF.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  -- The table's words at `st2`, as at `m`.
  have wk2 : ∀ {q N v : Nat}, q + 8 + N ≤ frameBytes → 0 < N →
      WordAt m.dmem (c.slot q) N v → WordAt st2.data.dmem (c.slot q) N v := fun hle hN hw ↦
    wordAt_keep hw fun p hp ↦ hfrA p (slot_above hnw hle hN hp)
  have hvO := hn.1
  rw [tableAddr_three] at hvO
  have hcapW := wk2 (q := 1584) (by decide) (by decide) hvO.1
  have hlenW := wk2 (q := 1600) (N := 8) (by decide) (by decide)
    (by rw [show (1600 : Nat) = 1584 + 16 from rfl, c.slot_shift]; exact hvO.2.2.1)
  have hptrW : WordAt st2.data.dmem (tbl3 c + 8#64) 8 T.outer.ptr.toNat := by
    have h1 := wk2 (q := 1592) (N := 8) (by decide) (by decide)
      (by rw [show (1592 : Nat) = 1584 + 8 from rfl, c.slot_shift]; exact hvO.2.1)
    rwa [show (1592 : Nat) = 1584 + 8 from rfl, c.slot_shift] at h1
  have e1608 : tbl3 c + 24#64 = c.slot 1608 := (c.slot_shift 1584 24).symm
  have hcntW : WordAt st2.data.dmem (tbl3 c + 24#64) 8 n := by
    rw [e1608]
    exact wk2 (q := 1608) (by decide) (by decide) (by rw [← e1608, ← tableAddr_three]; exact hn.2.1)
  have hcap64 : T.outer.cap.toNat < 2 ^ 64 := T.outer.cap.isLt
  have hlen64 : len < 2 ^ 64 := by have := E1.wordAt_lt hlenW; simpa using this
  -- `5314`: `malloc`'s result.
  set ret2 := (Host.addrOf (k + 5322)).toBitVec
  obtain ⟨hwf2, hm2⟩ := mk st2.data ret2 rfl hrsp2'
  obtain ⟨hmem0, hrsp0, hmemB, hrspB, hbxB, h15B, hwA, hrspA, hrdiA, hbxA, h15A⟩ := l5314
  have hl1608 : (c.env st2.data [] [] ret2).load 0 1608 8 = BitVec.ofNat 64 len :=
    slot_load (o := 1600) hlenW
  have hl1592 : (c.env st2.data [] [] ret2).load 0 1592 8 = BitVec.ofNat 64 T.outer.cap.toNat :=
    slot_load (o := 1584) hcapW
  have hfull := full_eval' hl1608 hl1592 hlen64 hcap64
  have hfrB : ∀ {x : MachineData}, x.dmem = st2.data.dmem → FrameKept c m x := fun hd p hp _ ↦ by
    rw [hd]; exact hfrA p hp
  refine walk_then hpl w5314 hwf2 ⟨trivial, trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun sN ⟨hmN, _, hpcN⟩ ↦ ?_, fun sB ⟨hmB, hcB, hpcB⟩ ↦ ?_, fun sA ⟨hmA, hcA, hpcA⟩ ↦ ?_,
      trivial⟩
  · -- Null: `handle_error`, a stop.
    obtain ⟨hwfN, hmN'⟩ := mk sN.data (Host.addrOf (k + 8309)).toBitVec
      (hmN.dmem_eq_ro hwf2 hmem0) (rsp_R hmN hrsp0)
    refine walk_then hpl Set.wNull hwfN ⟨rfl, trivial⟩ hpcN hmN' ⟨fun st ⟨_, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ (.inr (hpc.call_stop fun st h ↦ ⟨_, by simp [stopEntries], h⟩))
  · -- The chunks' `Vec` has room: the header.
    have hrax : reg st2.data .rax ≠ 0 := null_eval' hcB.2.1
    have hne : len ≠ T.outer.cap.toNat := by
      have h1 := hfull.symm.trans hcB.1
      simpa using h1
    have hdB : sB.data.dmem = st2.data.dmem := hmB.dmem_eq_ro hwf2 hmemB
    have hcapB : len < T.outer.cap.toNat := lt_of_le_of_ne hvO.2.2.2 hne
    have hc0 : T.outer.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcapB; simp at hcapB
    have hOb : (T.outer.ptr, 24 * T.outer.cap.toNat) ∈ s'.blocks := by
      have hj : 3 < s'.rh.length := by rw [H.rows.1]; decide
      have hT3 : T = s'.rh[3] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hj]
      exact LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks H.rows.1 (j := 3) (by decide)
        (by rw [← hT3]; exact List.mem_append_left _ (by
          rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hc0)]
          exact List.mem_singleton_self _)))
    have hliveO := H.live _ hOb
    obtain ⟨-, -, -, -, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by decide)
    have hfixO : ∀ r ∈ c.fixedRegs, Apart T.outer.ptr (24 * T.outer.cap.toNat) r.1 r.2 := by
      intro r hr
      have hp := H.disj.2
      unfold LS.regions at hp
      exact ((List.pairwise_append.mp hp).2.2 r hr _ hOb).symm
    rw [state_eta hpcB]
    exact hdrFinish hpl h0 hb hins hn hmod hsl1 hce1 hrdi1' hal hrax hrsp2' hdf2 (M5 := st2.data)
      (.inl rfl) hdB (fun p hp ↦ by rw [hdB]; exact hp) (fun p hp ↦ by rw [hdB]; exact hk2 p hp)
      (hfrB hdB) (by rw [hdB]; exact hcntW) (rsp_R hmB hrspB) (hmB.df.trans hdf2) (o' := T.outer)
      (by rw [hdB]; exact ⟨hcapW, hptrW⟩) hcapB
      ⟨fun i hi ↦ by rw [hdB]; exact hk2 _ (hliveO.2.1 i hi), hliveO.2.2, hfixO,
        (hCap _ (List.mem_append_right _ hOb)).symm⟩
      ((hmB.regs .rbx _ hbxB).trans hl1608) (hmB.regs .r15 _ h15B)
  · -- The chunks' `Vec` full: `grow_one`.
    have hrax : reg st2.data .rax ≠ 0 := null_eval' hcA.2.1
    have heq : T.outer.cap.toNat = len := by
      have h1 := hfull.symm.trans hcA.1
      have h2 : len = T.outer.cap.toNat := by simpa using h1
      exact h2.symm
    obtain ⟨hsl3, hce3⟩ := hon.spillLeaf_of_match hwf2 hmA hrspA hwA (by decide)
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hmA.df.trans hdf2)
    have hb0 : (c.env st2.data [] [] ret2).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have hrdi3 : reg sA.data .rdi = tableAddr c 3 := by
      rw [tableAddr_three]
      exact (hmA.regs .rdi _ hrdiA).trans ((eval_ptr hb0 (1584 + 8)).trans (slot_eq c 1584))
    have hs3 : SameOutside st2.data.dmem sA.data.dmem (LeafW c st2.data [] [] ret2 [(0, 0, 8)]) :=
      hmA.sameOutside_within hwf2 hwA
    have hgpre := (hNC σ1 st2.data hal hrax hrsp2' hdf2).1 sA.data hsl3 hce3 hrdi3 heq
    refine call_leafS hpcA (hgo σ1 T.outer) hgpre (fun st4 hpc4 hrsp4 hpost ↦ ?_)
      fun st h ↦ .done _ (.inr h)
    have hrsp4' : rspOf st4.data = c.R := by rw [hrsp4, hce3.1]; exact BitVec.sub_add_cancel _ _
    obtain ⟨hfr43, o', hraw, hcap', hOm, hOnw, hOfix, hOC⟩ :=
      hon.grow_ret hsl1 hal hrax (by decide) hsl3 hce3 hrdi3 hpost
    have hpost' := hpost
    obtain ⟨_, _, hrt2, -, -, -, -, -, -, -, -, -, -, hdf4⟩ := hpost'
    have hsv : ∀ r : Reg64, calleeSaved r = true → reg st4.data r = reg sA.data r :=
      fun r hr ↦ hrt2.1.1 r hr
    have hk24 : Kept st2.data.dmem st4.data.dmem := fun p hp ↦ hrt2.1.2 p (hmA.kept_ro hwf2 p hp)
    -- The frame above `R`: `grow_one` wrote only the table's first 16 bytes there.
    have hfr4 : ∀ p, InRange c.R walkFrame p → ¬ InRange (tableAddr c 3) 16 p →
        st4.data.dmem.get? p = m.dmem.get? p := fun p hp ht ↦
      (hfr43 p hp ht).trans ((hs3 p (not_leafW_ret hnw hp)).trans (hfrA p hp))
    have hcnt4 : WordAt st4.data.dmem (tbl3 c + 24#64) 8 n := by
      rw [e1608]
      refine wordAt_keep (by rw [← e1608, ← tableAddr_three]; exact hn.2.1) fun p hp ↦
        hfr4 p (slot_above hnw (o := 1608) (by decide) (by decide) hp) fun ht ↦ ?_
      rw [tableAddr_three] at ht
      have h1 := slot_range hnw (o := 1608) (n := 8) (by decide) (by decide) hp
      have h2 := slot_range hnw (o := 1584) (n := 16) (by decide) (by decide) ht
      omega
    rw [state_eta hpc4]
    exact hdrFinish hpl h0 hb hins hn hmod hsl1 hce1 hrdi1' hal hrax hrsp2' hdf2 (M5 := st4.data)
      (.inr ⟨sA.data, hsl3, hce3, hrdi3, heq, hpost, hrsp4'⟩) rfl hk24
      (fun p hp ↦ hk24 p (hk2 p hp))
      (fun p hp ht ↦ hfr4 p hp fun h ↦ ht (by rw [tableAddr_three] at h; exact inRange_mono (by decide) h))
      hcnt4 hrsp4' hdf4 (by rw [← tableAddr_three]; exact hraw)
      (by
        rw [hcap']
        show len < max (2 * T.outer.cap.toNat) 4
        rw [heq]; exact lt_max_iff.mpr (by omega)) ⟨hOm, hOnw, hOfix, hOC⟩
      ((hsv .rbx rfl).trans ((hmA.regs .rbx _ hbxA).trans hl1608))
      ((hsv .r15 rfl).trans (hmA.regs .r15 _ h15A))

end

#guard_axioms newChunkOk

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
