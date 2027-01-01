module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Value
import ProverX64V3Clmul.Execute.Ends.Basic
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write's put loop

From the put loop's head (6411, `PutAt i`), cell `base + i` of the cells' block: its word, the
`i`th of `place_value`'s, staged at `1968(%rsp)` (`headPOk`) and put (`E2.put_cellG` with
`putP`); then the cell's count bumped (`bumpPOk`), on to the head with `PutAt (i + 1)` or past the
last cell (6538). `Mem::grow` past the put and the page's panic at 8326 are dead (the cell is below
`used`, its page in the table). A failed put leaves its error at the result at 8219; the handler
frees its three blocks there (`put_frees`, to the error exit 7658).

- `put_body`: one cell; `put_run`: the loop to 6538, all `n` cells put (`placedWrite`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop ev_at stopLeaf pageLtC)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load cellEx cellEx_base5 cellEx_base6 entry_eval
  cell_eval)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (lt_used_put slot_notLim)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (bumpLim rsp_R)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (leaf_word walkOk walkOk_spec missAll)
open ProverX64V3Clmul.Execute.SegWalk (LimbsAt WordE handed_byte)
open ProverX64V3Clmul.Execute.SegRun (ErrAt pageCells walkResBytes)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverAsm.Model.Execute (Mem maxCells maxSteps Fault)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Trace (readCountsN)

@[expose] public section

/-! ## The model -/

/-- **A failed cell fails the write.** -/
theorem placedWrite_error_le {T : Type} {base : Nat} {ws : List (K × K)} {m : Mem T} {j : Nat}
    {f : Fault} (h : E5.placedWrite base ws m j = .error f) :
    ∀ {n}, j ≤ n → E5.placedWrite base ws m n = .error f := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [E5.placedWrite_succ, ih]; rfl

/-! ## Temporary blocks -/

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **A temporary block's prefix** is one. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.prefix {s : LS} {m : MachineData}
    {b : BitVec 64} {N N' : Nat} (h : TempSafe c s m (b, N)) (h0 : 0 < N') (hle : N' ≤ N) :
    TempSafe c s m (b, N') :=
  ⟨h0, fun p hp ↦ h.2 p (Nat.lt_of_lt_of_le hp hle)⟩

/-- **A temporary block is none of a step's new blocks.** -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.not_mem_new {s s' : LS}
    {eb : List Region} {m m' : MachineData} (h : Step c s s' eb m m') {b : Region}
    (hb : TempSafe c s m b) : b ∉ eb := fun he ↦ by
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := Hints.inRange_off0 hb.1
  obtain ⟨hm, ho, -, hreg, -, -⟩ := hb.2 _ hin
  rcases h.handed b (List.mem_append_right _ he) with h0 | hd
  · exact TempSafe.not_block hb h0
  · rcases (handed_byte hd hin).1 with h1 | h1 | h1
    · exact ho h1
    · exact not_isNone_of_isSome hm h1
    · obtain ⟨r, hr, hp⟩ := h1
      exact hreg ⟨r, List.mem_append_right _ hr, hp⟩

/-! ## The checks' pieces -/

omit [Host] in
/-- `t < used`, the negation of `used ≤ t`. -/
theorem aboveS_eval [Kraken.Labels] {env : Env} (t : Sym) :
    (aboveS t).eval env = !(usedS t).eval env := by
  simp only [aboveS, usedS, SBool.eval, Bool.not_or]

omit [Host] in
/-- The leaf took `used ≤ t` to be `b`, in either test. -/
theorem usedIs_eval [Kraken.Labels] {env : Env} {lf : Leaf} (hcs : CondsOk env lf.conds)
    {up b : Bool} {t : Sym} (h : usedIs up lf t b = true) : (usedS t).eval env = b := by
  cases up
  · exact condIs_eval hcs h
  · have := condIs_eval hcs h
    rw [aboveS_eval] at this
    cases b <;> simpa using this

/-- A leaf that stops at a directive is no call. -/
theorem retOk_at {env : Env} {lf : Leaf} {i : Nat} (h : lf.stop = .at i) : lf.stop.RetOk env k := by
  rw [h]; trivial

/-- The frame words the put loop carries, `(offset, bytes)`: `keepOffsQ`, then `n` (`424`), the
prior words' pointer (`448`), the cells' capacity `4` (`744`), the cells' pointer (`48`),
`place_value`'s pointer (`720`) and capacity (`968`), the fills (`2176 + 8 t`). -/
def putOffs : List (Nat × Nat) :=
  keepOffsQ ++ [(424, 8), (448, 8), (744, 8), (48, 8), (720, 8), (968, 8)] ++
    (List.range 4).map fun t ↦ (2176 + 8 * t, 8)

omit [Host] in
theorem putOffs_frame : ∀ w ∈ putOffs, w.1 + 8 + w.2 ≤ frameBytes ∧ 0 < w.2 ∧
    (w.1 + w.2 ≤ 464 ∨ 568 ≤ w.1) := by
  decide

/-- The head's frame writes. -/
def headLim : List (Nat × Nat × Nat) :=
  [(0, 104, 112), (0, 120, 128), (0, 136, 144), (0, 1976, 2000)]

omit [Host] in
theorem headLim_miss : putOffs.all (fun w ↦ headLim.all fun q ↦
    decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true := by
  decide +kernel

omit [Host] in
theorem lim2_miss : putOffs.all (fun w ↦ putP.lim2.all fun q ↦
    decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true := by
  decide +kernel

omit [Host] in
theorem bump_miss : ∀ i < 3, putOffs.all (fun w ↦ missAll (bumpLim ++ cntP i) [8, 32] w.1 w.2) =
    true := by
  decide +kernel

omit [Host] in
/-- The bump of cell `i` writes no other written cell's count's slot. -/
theorem bump_miss_cw : ∀ i < 3, ∀ t < 3, t ≠ i →
    missAll (bumpLim ++ cntP i) [8, 32] (2276 + 4 * t) 4 = true := by
  decide

omit [Host] in
theorem cntP_ff : ∀ i < 3, frameFree false [5] (cntP i) = true := by decide

omit [Host] in
theorem putOffs_mem : (424, 8) ∈ putOffs ∧ (448, 8) ∈ putOffs ∧ (744, 8) ∈ putOffs ∧
    (48, 8) ∈ putOffs ∧ (720, 8) ∈ putOffs ∧ (968, 8) ∈ putOffs ∧ (20, 4) ∈ putOffs ∧
    (72, 8) ∈ putOffs ∧ (1232, 8) ∈ putOffs ∧ (1264, 8) ∈ putOffs := by
  simp [putOffs, keepOffsQ]

omit [Host] in
theorem keepOffs_put : ∀ w ∈ keepOffsQ, w ∈ putOffs := fun _ hw ↦
  List.mem_append_left _ (List.mem_append_left _ hw)

/-- **The words `putOffs` kept** from `m` to `m'`. -/
def KeepsPut (c : Ctx) (m m' : MachineData) : Prop :=
  ∀ w ∈ putOffs, ∀ v, WordAt m.dmem (c.slot w.1) w.2 v → WordAt m'.dmem (c.slot w.1) w.2 v

omit [Host] in
theorem KeepsPut.trans {m1 m2 m3 : MachineData} (h1 : KeepsPut c m1 m2) (h2 : KeepsPut c m2 m3) :
    KeepsPut c m1 m3 := fun w hw v h ↦ h2 w hw v (h1 w hw v h)

/-! ## The frees after a failed put -/

/-- A byte of the result is none of a leaf's return address. -/
theorem res_notLim {s : LS} {m : MachineData} (hon : On c s L m) {env : Env}
    (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) {p : BitVec 64}
    (hp : InRange c.res walkResBytes p) : ¬ limW env [(0, 0, 8)] p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [List.mem_singleton] at hq
  subst hq
  dsimp only at hb h1 h2
  rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine hon.res_not_frame hp ?_
  rw [ProverX64V3Clmul.Runtime.inRange_iff hon.frame_noWrap]
  have : frameBytes = 2696 := rfl
  omega

omit [Host] in
/-- Two apart regions, the first not empty, are distinct. -/
theorem ne_of_apart {a b : BitVec 64} {na nb : Nat} (hpos : 0 < na) (hab : Apart a na b nb) :
    (a, na) ≠ (b, nb) := fun he ↦ by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  unfold Apart at hab; omega

/-- `place_value`'s capacity is not `0`. -/
theorem capZ_false {m : MachineData} {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {cap : Nat} (w968 : WordAt m.dmem (c.slot 968) 8 cap) (hcap : cap ≠ 0) :
    capZ.eval (c.env m ex ro ret) = false := by
  show CmpOp.apply .eq .W64 ((c.env m ex ro ret).load 0 976 8) (BitVec.ofNat 64 0) = false
  rw [show (c.env m ex ro ret).load 0 976 8 = _ from slot_load (o := 968) w968]
  have hc64 : cap < 2 ^ 64 := E1.wordAt_lt w968
  simp only [CmpOp.apply, low_W64]
  refine decide_eq_false fun he ↦ ?_
  have := congrArg BitVec.toNat he
  rw [E1.toNat_ofNat_lt hc64] at this
  simp at this; omega

/-- A free's walk's environment: `free`'s GOT slot as region `5`. -/
theorem free_match {s : LS} {m : MachineData} (hon : On c s L m) {n : Nat} {rbx : Bool}
    (w424 : WordAt m.dmem (c.slot 424) 8 n) (w744 : WordAt m.dmem (c.slot 744) 8 4)
    (hrbx : rbx = true → reg m .rbx = BitVec.ofNat 64 4) {ret : BitVec 64} :
    Match (c.env m [(gotAddr "free", 8)] [5] ret) (sFree n rbx) m := by
  have hfS : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  refine hon.handler_match (fun l hl ↦ ?_) (by simp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
    (by simp)
  · simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5
  · cases rbx
    · simp at hp
    · simp only [↓reduceIte, List.mem_singleton] at hp
      subst hp
      exact hrbx rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact got_bytes hon hfS i hi
    · show m.dmem.get? ((c.env m [(gotAddr "free", 8)] [5] ret).base 0 +
        BitVec.ofNat 64 (432 + i)) = _
      rw [E1.env_base0]
      exact slot_byte w424 (x := BitVec.ofNat 64 n) (E1.toNat_ofNat_lt (E1.wordAt_lt w424)) hi
    · show m.dmem.get? ((c.env m [(gotAddr "free", 8)] [5] ret).base 0 +
        BitVec.ofNat 64 (752 + i)) = _
      rw [E1.env_base0]
      exact slot_byte w744 (x := BitVec.ofNat 64 4) rfl hi

omit [Host] in
/-- A free call's leaf: back at `i`, `free(rdi)`, the return address the only write. -/
theorem freeCall_spec {i : Nat} {rdi : Sym} {lf : Leaf} (h : freeCall i rdi lf = true) :
    lf.stop = .call "free" i ∧ writesWithin lf.S [(0, 0, 8)] = true ∧
      lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some rdi := by
  simp only [freeCall, Bool.and_eq_true, isStop, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **The frees after a failed put** (8219 to the error exit 7658): `free` of `place_value`'s
block, of the prior words' and of the cells', the error at the result kept; or a stop. -/
theorem put_frees (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S) {s0 : LS}
    {m0 : MachineData} (h0 : On c s0 L m0) {n cap : Nat} {cb pw pv : BitVec 64}
    {eb : List Region} {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 8219))
    (hon : On c s L st.data)
    (hst : Step c s0 s ([(cb, 16), (pw, 16 * n), (pv, 16 * cap)] ++ eb) m0 st.data)
    (hks : KeepsSlots c m0 st.data) {ft : Nat} (herr : ErrFor c st.data.dmem eb ft)
    (hfresh : ∀ b ∈ eb, b ∉ s.blocks)
    (hT : ∀ b ∈ [(cb, 16), (pw, 16 * n), (pv, 16 * cap)],
      TempSafe c s st.data b ∧ NoWrap b.1 b.2 ∧ b ∉ eb)
    (hap : [(cb, 16), (pw, 16 * n), (pv, 16 * cap)].Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hn : 2 ≤ n ∧ n < 4) (hcap : n ≤ cap)
    (w424 : WordAt st.data.dmem (c.slot 424) 8 n) (w744 : WordAt st.data.dmem (c.slot 744) 8 4)
    (w720 : WordAt st.data.dmem (c.slot 720) 8 pv.toNat)
    (w968 : WordAt st.data.dmem (c.slot 968) 8 cap)
    (w448 : WordAt st.data.dmem (c.slot 448) 8 pw.toNat)
    (w48 : WordAt st.data.dmem (c.slot 48) 8 cb.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ ErrOut c k s0 L m0 ft st' ∨ FailStop c.Wide st') st := by
  have hnw := hon.frame_noWrap
  have hfS : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hn4 := hn.2
  obtain ⟨hTc, hnc, hce⟩ := hT _ List.mem_cons_self
  obtain ⟨hTw, hnwp, hwe⟩ := hT _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hTv, hnv, hve⟩ :=
    hT _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hap
  obtain ⟨⟨hacw, hacv⟩, hawv⟩ := hap
  have hcw := ne_of_apart (by decide) hacw
  have hcv := ne_of_apart (by decide) hacv
  have hwv := ne_of_apart (by omega) hawv
  have hfr0 : ∀ q ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], q.1 = 0 ∧ q.2.2 ≤ frameBytes := by decide
  -- A frame word kept by a free's leaf and the free (`[(0, 0, 8)]` its only write).
  have kf : ∀ {m m' : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64},
      (∀ p, InRange c.R walkFrame p → ¬ limW (c.env m ex ro ret) [(0, 0, 8)] p →
        m'.dmem.get? p = m.dmem.get? p) →
      ∀ {o v : Nat}, o + 16 ≤ frameBytes →
        WordAt m.dmem (c.slot o) 8 v → WordAt m'.dmem (c.slot o) 8 v :=
    fun {_ _ _ _ _} hfr' {o v} hle hw ↦ wordAt_keep hw fun p hp ↦
      hfr' p (E3.slot_above hnw hle (by decide) hp)
      (slot_notLim rfl hnw (by decide) hle (by decide)
        (by simp) hp)
  -- 8219: `place_value`'s block.
  set env1 := c.env st.data [(gotAddr "free", 8)] [5] (Host.addrOf (k + 8224)).toBitVec
    with henv1
  have hwf1 : env1.WFRo := got_wf hon hfS _
  obtain ⟨lv1, hw1, hok1⟩ := walkOk_spec (freeE_ok n hn4 hn.1).1
  have hokL1 : ∀ lf ∈ lv1, free1Ok 8224 lf = true := fun lf hlf ↦ List.all_eq_true.mp hok1 lf hlf
  have hcapZ : capZ.eval env1 = false := capZ_false w968 (by omega)
  refine walk_cases hpl hw1 hwf1 (fun lf hlf ↦ ?_) hpc (free_match hon w424 w744 (by simp))
    fun lf hlf st1 ⟨hm1, hcs1, hpc1⟩ ↦ ?_
  · have h := hokL1 lf hlf
    simp only [free1Ok, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨-, h⟩, -⟩ | ⟨-, h⟩
    · rw [(freeCall_spec h).1]; rfl
    · simp only [isStop, decide_eq_true_eq] at h; exact retOk_at h
  have h := hokL1 lf hlf
  simp only [free1Ok, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨-, h⟩, -⟩ | ⟨hz, -⟩
  swap
  · exfalso
    have := (condIs_eval hcs1 hz).symm.trans hcapZ
    exact absurd this (by decide)
  obtain ⟨hs1, hww1, hrsp1, hrdi1⟩ := freeCall_spec h
  rw [hs1] at hpc1
  have hrdi1' : reg st1.data .rdi = pv := by
    refine (hm1.regs .rdi _ hrdi1).trans ?_
    rw [show (Sym.load 0 728 8).eval env1 = _ from slot_load (o := 720) w720, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have he1 : ([(cb, 16), (pw, 16 * n), (pv, 16 * cap)] ++ eb).erase (pv, 16 * cap) =
      [(cb, 16), (pw, 16 * n)] ++ eb := by
    simp only [List.cons_append, List.nil_append]
    rw [List.erase_cons_tail (by simpa using hcv), List.erase_cons_tail (by simpa using hwv),
      List.erase_cons_head]
  refine On.free_leaf hfree h0 hon hst hwf1 hm1 hrsp1 hww1 (by decide) hfr0 hpc1
    (b := (pv, 16 * cap)) (by simp) hTv hnv
    (by rw [he1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨Ne.symm hcv, Ne.symm hwv⟩, hve⟩) hrdi1'
    fun st2 σ2 hpc2 hon2 hst2 kl2 _ _ hfr2 htmp2 hres2 ↦ ?_
  rw [he1] at hst2
  obtain ⟨hTw2, hkw2⟩ := htmp2 _ hTw hnwp hawv
  obtain ⟨hTc2, hkc2⟩ := htmp2 _ hTc hnc hacv
  have k2 := fun {o v : Nat} ↦ kf (m := st.data) (m' := st2.data) hfr2 (o := o) (v := v)
  -- 8224: the prior words' block.
  set env2 := c.env st2.data [(gotAddr "free", 8)] [5] (Host.addrOf (k + 8230)).toBitVec
    with henv2
  have hwf2 : env2.WFRo := got_wf hon2 hfS _
  obtain ⟨lv2, hw2, hok2⟩ := walkOk_spec (freeE_ok n hn4 hn.1).2.1
  have hokL2 : ∀ lf ∈ lv2, freeCall 8230 (.load 0 456 8) lf = true := fun lf hlf ↦
    List.all_eq_true.mp hok2 lf hlf
  refine walk_cases hpl hw2 hwf2 (fun lf hlf ↦ by rw [(freeCall_spec (hokL2 lf hlf)).1]; rfl)
    hpc2 (free_match hon2 (k2 (by decide) w424) (k2 (by decide) w744) (by simp))
    fun lf hlf st3 ⟨hm3, _, hpc3⟩ ↦ ?_
  obtain ⟨hs3, hww3, hrsp3, hrdi3⟩ := freeCall_spec (hokL2 lf hlf)
  rw [hs3] at hpc3
  have hrdi3' : reg st3.data .rdi = pw := by
    refine (hm3.regs .rdi _ hrdi3).trans ?_
    rw [show (Sym.load 0 456 8).eval env2 = _ from
      slot_load (o := 448) (k2 (by decide) w448), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have he2 : ([(cb, 16), (pw, 16 * n)] ++ eb).erase (pw, 16 * n) = [(cb, 16)] ++ eb := by
    simp only [List.cons_append, List.nil_append]
    rw [List.erase_cons_tail (by simpa using hcw), List.erase_cons_head]
  refine On.free_leaf hfree h0 hon2 hst2 hwf2 hm3 hrsp3 hww3 (by decide) hfr0 hpc3
    (b := (pw, 16 * n)) (by simp) hTw2 hnwp
    (by rw [he2]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨Ne.symm hcw, hwe⟩) hrdi3'
    fun st4 σ4 hpc4 hon4 hst4 kl4 _ _ hfr4 htmp4 hres4 ↦ ?_
  rw [he2] at hst4
  obtain ⟨hTc4, -⟩ := htmp4 _ hTc2 hnc hacw
  have k4 := fun {o v : Nat} ↦ kf (m := st2.data) (m' := st4.data) hfr4 (o := o) (v := v)
  -- 8230: the cells' block.
  set env4 := c.env st4.data [(gotAddr "free", 8)] [5] (Host.addrOf (k + 8236)).toBitVec
    with henv4
  have hwf4 : env4.WFRo := got_wf hon4 hfS _
  obtain ⟨lv4, hw4, hok4⟩ := walkOk_spec (freeE_ok n hn4 hn.1).2.2.1
  have hokL4 : ∀ lf ∈ lv4, freeCall 8236 (.load 0 56 8) lf = true := fun lf hlf ↦
    List.all_eq_true.mp hok4 lf hlf
  refine walk_cases hpl hw4 hwf4 (fun lf hlf ↦ by rw [(freeCall_spec (hokL4 lf hlf)).1]; rfl)
    hpc4 (free_match hon4 (k4 (by decide) (k2 (by decide) w424))
      (k4 (by decide) (k2 (by decide) w744)) (by simp))
    fun lf hlf st5 ⟨hm5, _, hpc5⟩ ↦ ?_
  obtain ⟨hs5, hww5, hrsp5, hrdi5⟩ := freeCall_spec (hokL4 lf hlf)
  rw [hs5] at hpc5
  have hrdi5' : reg st5.data .rdi = cb := by
    refine (hm5.regs .rdi _ hrdi5).trans ?_
    rw [show (Sym.load 0 56 8).eval env4 = _ from
      slot_load (o := 48) (k4 (by decide) (k2 (by decide) w48)),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine On.free_leaf hfree h0 hon4 hst4 hwf4 hm5 hrsp5 hww5 (by decide) hfr0 hpc5
    (b := (cb, 16)) (by simp) hTc4 hnc
    (by rw [List.cons_append, List.erase_cons_head]; exact hce) hrdi5'
    fun st6 σ6 hpc6 hon6 hst6 kl6 _ _ _ _ hres6 ↦ ?_
  rw [List.cons_append, List.erase_cons_head] at hst6
  -- 8236: on to the error exit.
  set env6 := c.env st6.data [] [] 0 with henv6
  have hwf6 : env6.WFRo := hon6.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm6 : Match env6 E5.Pre.sNone st6.data := hon6.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨lv6, hw6, hok6⟩ := walkOk_spec (freeE_ok n hn4 hn.1).2.2.2
  refine walk_cases hpl hw6 hwf6 (fun lf hlf ↦ ?_) hpc6 hm6 fun lf hlf st7 ⟨hm7, _, hpc7⟩ ↦ ?_
  · have h := List.all_eq_true.mp hok6 lf hlf
    simp only [Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    exact retOk_at h.1.1
  have h := List.all_eq_true.mp hok6 lf hlf
  simp only [Bool.and_eq_true, isStop, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hs7, hmem7⟩, hrsp7⟩ := h
  rw [hs7] at hpc7
  obtain ⟨hd7, -, -, hon7⟩ := hon6.leaf_quiet hwf6 hm7 hmem7 hrsp7
  have hst7 : Step c s0 { { { s with σ := σ2 } with σ := σ4 } with σ := σ6 } eb m0 st7.data :=
    hst6.then_fixed hon6 (fun p hp ↦ by rw [hd7]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd7]) (fun _ h ↦ h.elim)
  -- The result: kept by the frees.
  have hres : ∀ p, InRange c.res walkResBytes p → st7.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ by
      rw [hd7, hres6 p hp, show st5.data.dmem.get? p = st4.data.dmem.get? p from
        hm5.sameOutside_within hwf4 hww5 p (res_notLim hon4 rfl hp), hres4 p hp,
        show st3.data.dmem.get? p = st2.data.dmem.get? p from
          hm3.sameOutside_within hwf2 hww3 p (res_notLim hon2 rfl hp), hres2 p hp,
        show st1.data.dmem.get? p = st.data.dmem.get? p from
          hm1.sameOutside_within hwf1 hww1 p (res_notLim hon rfl hp)]
  refine .done _ (.inl ⟨hpc7, fun p hp ↦ ?_, _, eb, hon7, hst7,
    herr.of_agree (ProverX64V3Clmul.Execute.Ends.errAt_of_agree herr.1 hres) hres, hfresh⟩)
  rw [hd7, kl6 p (.inl hp), kl4 p (.inl hp), kl2 p (.inl hp)]
  exact hks p hp

/-! ## The loop -/

/-- **One cell of the put loop** (6411): from `PutAt i`, `i < n`, `PutAt (i + 1)` at the head
(`i + 1 < n`) or at 6538 (`i + 1 = n`); a failed put, its frees and the error exit, `n` cells' write
failing; or a stop. -/
theorem put_body (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData} {sP : LS}
    {base n : Nat} {ws : List (K × K)} {fills : Vector UInt64 4} {i : Nat} {cb pw pv : BitVec 64}
    {cap : Nat} {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 6411)) (hi : i < n)
    (h : PutAt c s0 L m0 md sP base n ws fills i cb pw pv cap s st.data)
    {R : MachineState → Prop} {F : Prop}
    (hgo : ∀ (st' : MachineState) (s' : LS),
      (st'.pc = Host.addrOf (k + 6411) ∧ i + 1 < n ∨ st'.pc = Host.addrOf (k + 6538) ∧ i + 1 = n) →
      PutAt c s0 L m0 md sP base n ws fills (i + 1) cb pw pv cap s' st'.data →
      Eventually (step1 Host.exe) R st')
    (herr : ∀ (st' : MachineState) (f : Fault), E5.placedWrite base ws sP.mem n = .error f →
      ErrOut c k s0 L m0 (SegWalk.faultTag f) st' → Eventually (step1 Host.exe) R st')
    (hF : ∀ f, E5.placedWrite base ws sP.mem n = .error f → F) (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hR := h.run
  have hon := hR.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  obtain ⟨hile, hn2, hn3, hncap⟩ := h.le
  obtain ⟨m424, m448, m744, m48, m720, m968, m20, m72, m1232, m1264⟩ := putOffs_mem
  have hn4 : n < 4 := by omega
  have hi3 : i < 3 := by omega
  have hcbm : (cb, 16) ∈ [(cb, 16), (pw, 16 * n), (pv, 16 * cap)] := List.mem_cons_self
  have hpvm : (pv, 16 * cap) ∈ [(cb, 16), (pw, 16 * n), (pv, 16 * cap)] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hTc := hR.temp _ hcbm
  have hnc := hR.nowrap _ hcbm
  have hTv := hR.temp _ hpvm
  have hnv := hR.nowrap _ hpvm
  have hTv' : TempSafe c s st.data (pv, 16 * n) := hTv.prefix (by omega) (by omega)
  have hnv' : NoWrap pv (16 * n) := by
    have := hnv; unfold NoWrap at this ⊢; dsimp only at this; omega
  have ha : base + i < maxCells := by have := h.hb; omega
  have ha32 : base + i < 2 ^ 32 := by unfold maxCells at ha; omega
  -- 6411: word `i` staged, cell `i` to EDX.
  set env := c.env st.data [(cb, 16), (pv, 16 * n)] [5, 6] 0 with henv
  have hb5 : env.regions[5]? = some (cb, 16) := rfl
  have hb6 : env.regions[6]? = some (pv, 16 * n) := rfl
  have hwf : env.WFRo := hon.env_wf (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨fun j hj ↦ (hTc.2 _ (Hints.inRange_off0 hj)).1, hnc⟩
      · exact ⟨fun j hj ↦ (hTv'.2 _ (Hints.inRange_off0 hj)).1, hnv'⟩)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact TempSafe.fixed_apart hon hTc
      · exact TempSafe.fixed_apart hon hTv')
    fun j j' e e' hj hro he he' ↦ by
      rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp_all
  have hm : Match env (sHead n i) st.data := by
    refine hon.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h.rbp.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
    · exact h.rbx.trans (eval_ptr hb6 _).symm
    · exact h.r12
    · exact h.r13
    · exact h.rcx
  have hcl : (cellLd 5 i).eval env = BitVec.ofNat 64 (base + i) :=
    E1.load_of_wordAt (by rw [Env.base_eq hb5]; exact h.cells i hi)
  have hu : env.load 2 736 8 = BitVec.ofNat 64 s.mem.used := E3.mem_load (o := 736) H.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hus : (usedS (cellLd 5 i)).eval env = decide (s.mem.used ≤ base + i) :=
    E4.Deref.Modes.usedLe_eval hu hcl hu64 (by omega)
  obtain ⟨lv, hw, hok⟩ := walkOk_spec (headP_ok n hn4 hn2 i hi)
  have hokL : ∀ lf ∈ lv, headPOk n i lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  refine walk_cases hpl hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  · have h := hokL lf hlf
    simp only [headPOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h.1.1.1.1.1.1.1.1.1.1.1.1.1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact retOk_at h1
  have hl := hokL lf hlf
  simp only [headPOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq,
    beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hX, hww⟩, w120⟩, w136⟩, w104⟩, w1976⟩, w1984⟩, w1992⟩, hrsp1⟩, hrdx1⟩,
    hrbp1⟩, hr121⟩, hr131⟩, hrbx1⟩ := hl
  obtain ⟨hR1, keep1, hblk1⟩ := hR.slotLeaf h0 hwf hm1 (x := st1.data) rfl (rsp_R hm1 hrsp1) rfl
    hww (by decide) (by decide) (by decide)
  have hon1 := hR1.on
  have kHead : KeepsPut c st.data st1.data := fun w hw' v hv ↦
    keep1 (putOffs_frame w hw').1 (putOffs_frame w hw').2.1 (List.all_eq_true.1 headLim_miss w hw')
      hv
  -- The word: `place_value`'s `i`th, at `1968(%rsp)`, its limbs at `128` and `96`.
  have hwi : i < ws.length := by rw [h.wlen]; exact hi
  set v : E := E.ofLimbs (ws.getD i (0, 0)).1 (ws.getD i (0, 0)).2 0 with hvd
  have hgd : ws.getD i (0, 0) = ws[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwi]; rfl
  have hL : ∀ q : K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  have hl0 : (Sym.load 6 (16 * i) 8).eval env = BitVec.ofNat 64 v.c0.lane.toNat := by
    refine E1.load_of_wordAt ?_
    rw [Env.base_eq hb6, hvd, hgd]
    exact (h.words i hwi).1
  have hl1 : (Sym.load 6 (16 * i + 8) 8).eval env = BitVec.ofNat 64 v.c1.lane.toNat := by
    refine E1.load_of_wordAt ?_
    rw [Env.base_eq hb6, hvd, hgd]
    exact (h.words i hwi).2
  have hv2 : v.c2.lane.toNat = 0 := rfl
  have hv : WordE st1.data.dmem (c.slot 1968) v := by
    refine ⟨leaf_word hm1 (o := 1968) (by decide) w1976 hl0 (hL _), ?_, ?_⟩
    · show WordAt _ (c.slot 1968 + BitVec.ofNat 64 8) _ _
      rw [← c.slot_shift]; exact leaf_word hm1 (o := 1976) (by decide) w1984 hl1 (hL _)
    · show WordAt _ (c.slot 1968 + BitVec.ofNat 64 16) _ _
      rw [← c.slot_shift, hv2]
      exact leaf_word hm1 (o := 1984) (by decide) w1992 rfl (by decide)
  have he0 : putP.e0.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 v.c0.lane.toNat :=
    slot_load (o := 128) (leaf_word hm1 (o := 128) (by decide) w136 hl0 (hL _))
  have he8 : putP.e8.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 v.c1.lane.toNat :=
    slot_load (o := 96) (leaf_word hm1 (o := 96) (by decide) w104 hl1 (hL _))
  have he16 : putP.e16.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 v.c2.lane.toNat := by
    rw [hv2]; rfl
  have hrdx' : reg st1.data .rdx = BitVec.ofNat 64 (base + i) := (hm1.regs .rdx _ hrdx1).trans hcl
  have hrbp' : reg st1.data .rbp = c.ma := E4.Deref.Tail.reg_ma hm1 hrbp1
  have hrbx' : reg st1.data .rbx = pv + BitVec.ofNat 64 (16 * i) :=
    (hm1.regs .rbx _ hrbx1).trans (eval_ptr hb6 _)
  have hPS : E2.PutSt c false s L st1.data putP.rs st1.data s st1.data putP.eo :=
    ⟨hon1, hon1, Step.of_fixed hon1 (fun _ hp ↦ hp) (W := fun _ ↦ False) (fun _ _ ↦ rfl)
      (fun _ hp ↦ hp.elim), fun _ _ ↦ rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl,
      fun _ _ _ ↦ rfl⟩
  have hput := fun i' hi' ↦ E2.put_cellG k hpl c hG hC hSp putP false putP_walks.toPutCore
    putP_walks.tail s s L st1.data st1.data hPS (base + i) v ha hrdx' hrdx' (fun _ ↦ hrbp') hv hv
    he0 he8 he16 i' hi'
  have hP : Eventually (step1 Host.exe)
      (E2.PutPostF c k false s L st1.data putP putP.eo putP.tE st1.data s (base + i) v) st1 := by
    rcases hX with ⟨hs1, hc⟩ | ⟨hs1, hc⟩
    · rw [hs1] at hpc1
      have h1 := (condIs_eval hcs hc).symm.trans hus
      exact ev_at hpc1 (hput 6510 (.inr ⟨rfl, of_decide_eq_true h1.symm, putP_grow⟩))
    · rw [hs1] at hpc1
      have h1 := (condIs_eval hcs hc).symm.trans hus
      exact ev_at hpc1 (hput 6426 (.inl ⟨rfl, Nat.lt_of_not_le (of_decide_eq_false h1.symm)⟩))
  -- The model's step `i`.
  have hstepi : ∀ {r : Except Fault (Mem ProverAsm.Model.Hints.GPow)},
      (s.mem.putCounted (base + i) v).map (·.2) = r → E5.placedWrite base ws sP.mem (i + 1) = r :=
    fun hr ↦ by
      rw [E5.placedWrite_succ, h.mem, ← hr]
      rfl
  have hmodE : ∀ {f}, s.mem.put (base + i) v = .error f → E5.placedWrite base ws sP.mem n = .error f := fun hf ↦ by
    refine placedWrite_error_le (hstepi ?_) hi
    rw [ProverAsm.Model.Execute.Mem.putCounted, hf]
    rfl
  refine hP.bind ?_
  rintro st2 ⟨hpp, hfr⟩
  rcases hfr with hs2 | hfo
  · exact hstop st2 (hs2.imp (And.imp_left fun ⟨f, hf⟩ ↦ hF f (hmodE hf)))
  rcases hpp with hs2 | ⟨hpc2, hkl, s', eb, f, hon', hst', herr', hfresh, hputE, -, -⟩ |
    ⟨hpc2, s', hPS', hputO, hrm, hrk, -⟩
  · exact hstop st2 (hs2.imp (And.imp_left fun ⟨f, hf⟩ ↦ hF f (hmodE hf)))
  · -- The put failing: the frees, the error exit.
    have hfo := hfo rfl
    have kfo : ∀ w ∈ putOffs, ∀ v, WordAt st1.data.dmem (c.slot w.1) w.2 v →
        WordAt st2.data.dmem (c.slot w.1) w.2 v := fun w hw' v hv ↦
      wordAt_keep hv fun p hp ↦ hfo p (E3.slot_above hnw (putOffs_frame w hw').1
        (putOffs_frame w hw').2.1 hp)
        (E5.Pre.slot_off_slot hnw (putOffs_frame w hw').1 (putOffs_frame w hw').2.1
          (o' := 464) (n' := 104) (by decide) (by decide)
          (by have := (putOffs_frame w hw').2.2; omega) hp)
        (slot_notLim rfl hnw (by decide) (putOffs_frame w hw').1 (putOffs_frame w hw').2.1
          (List.all_eq_true.1 lim2_miss w hw') hp)
    have kAll : ∀ w ∈ putOffs, ∀ v, WordAt st.data.dmem (c.slot w.1) w.2 v →
        WordAt st2.data.dmem (c.slot w.1) w.2 v := fun w hw' v hv ↦ kfo w hw' v (kHead w hw' v hv)
    have hmod := hmodE hputE
    refine (put_frees hpl hfree h0 (n := n) (cap := cap) (cb := cb) (pw := pw) (pv := pv) hpc2 hon'
      (Step.trans_eb h0 hon1 hR1.step hst' fun b hb ↦
        ⟨TempSafe.not_block (hR1.temp b hb), (hR1.temp b hb).1⟩)
      (fun p hp ↦ (hkl p (.inl hp)).trans (hR1.keeps p hp)) herr' hfresh
      (fun b hb ↦ ⟨(TempSafe.of_step hon' hst' (hR1.temp b hb)).1, hR1.nowrap b hb,
        TempSafe.not_mem_new hst' (hR1.temp b hb)⟩) hR1.apart ⟨hn2, hn4⟩ hncap
      (kAll _ m424 _ h.w424) (kAll _ m744 _ h.w744) (kAll _ m720 _ h.w720)
      (kAll _ m968 _ h.w968) (kAll _ m448 _ h.w448)
      (kAll _ m48 _ h.w48)).bind fun st3 h3 ↦ h3.elim (herr st3 f hmod) fun h ↦ hstop st3 (h.with (hF f hmod))
  -- The put's continuation (6461 or 6530): the bump.
  have hon2 := hPS'.on
  have H2 := hon2.held
  set a := base + i with hadef
  have hlt : a < s'.mem.used := lt_used_put hputO
  have hpg : a < pageCells * s'.mem.pages := Nat.lt_of_lt_of_le hlt H2.mem.mem.usedLe
  have hpgi : a / pageCells < s'.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hreg2 : ∀ x ∈ putP.rs, reg st2.data x = reg st1.data x := hPS'.regs
  have hrdx2 : reg st2.data .rdx = BitVec.ofNat 64 a := (hreg2 .rdx (by simp [putP])).trans hrdx'
  have kPut : KeepsPut c st1.data st2.data := fun w hw' v hv ↦
    hPS'.frame.wordAt hnw (putOffs_frame w hw').1
      (show w.1 + w.2 ≤ 464 ∨ 464 + 104 ≤ w.1 by have := (putOffs_frame w hw').2.2; omega) hv
  have hR2 : PRun c s0 L m0 [(cb, 16), (pw, 16 * n), (pv, 16 * cap)] s' st2.data :=
    hR1.next h0 hon2 hPS'.step (fun p hp ↦ hPS'.keeps p (.inl hp)) (kPut _ m20 _ hR1.pc)
      (kPut _ m72 _ hR1.program) (kPut _ m1232 _ hR1.steps)
      (kPut _ m1264 _ hR1.count)
  set ret := (Host.addrOf (k + 8326)).toBitVec with hret
  set envB := c.env st2.data (cellEx s'.hm a) [5] ret with henvB
  have hwfB : envB.WFRo := E3.On.cell_wf hon2 hpg _
  have hrdxB : (Sym.reg .rdx).eval envB = BitVec.ofNat 64 a := hrdx2
  have hrdxP : (Sym.reg .rdx).eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 a := hrdx'
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hb5B := cellEx_base5 (c := c) (s := s') st2.data a [5] ret
  have hb6B := cellEx_base6 (c := c) (s := s') st2.data a [5] ret
  have hptrB : envB.load 2 8 8 = s'.hm.pt.ptr :=
    (E3.mem_load (o := 8) H2.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : envB.load 5 0 8 = s'.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5B, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H2.mem.mem.pages.ptr _ hpgi
  have w112 : WordAt st2.data.dmem (c.slot 112) 8 (16 * (n - i)) :=
    hPS'.frame.wordAt hnw (o := 112) (n := 8) (by decide) (.inl (by decide))
      (leaf_word hm1 (o := 112) (by decide) w120 rfl (by omega))
  have hmB : Match envB (sBump n i) st2.data := by
    refine hon2.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (fun w hw' j hj ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hrk (.r15, .bin .shr .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 16))
          (by simp [putP])).trans ((E2.pageS_evalS hrdxP ha32).trans
          (E2.pageS_evalS hrdxB ha32).symm)
      · exact (hrk (.r14, .un (.zext .W16) .W32 (.reg .rdx)) (by simp [putP])).trans
          ((E2.low16_evalS hrdxP).trans (E2.low16_evalS hrdxB).symm)
      · exact (hrm .rbp (by simp [putP])).trans ((eval_ptr (show envB.regions[2]? =
          some (c.ma, memBytes) from rfl) 0).trans (BitVec.add_zero _)).symm
      · exact (hreg2 .r12 (by simp [putP])).trans (hm1.regs .r12 _ hr121)
      · exact (hreg2 .r13 (by simp [putP])).trans (hm1.regs .r13 _ hr131)
    · simp only [List.mem_singleton] at hw'
      subst hw'
      show st2.data.dmem.get? (envB.base 0 + BitVec.ofNat 64 (120 + j)) = _
      rw [E1.env_base0]
      exact slot_byte w112 (x := BitVec.ofNat 64 (16 * (n - i))) (E1.toNat_ofNat_lt (by omega)) hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (E2.ptAS (.reg .rdx)).eval envB = envB.base 5 + BitVec.ofInt 64 0
        rw [hb5B, hz]
        exact entry_eval hptrB (E2.pageS_evalS hrdxB ha32)
      · show (E2.cellAS 5 (.reg .rdx)).eval envB = envB.base 6 + BitVec.ofInt 64 0
        rw [hb6B, hz]
        exact cell_eval hpgp (E2.low16_evalS hrdxB) (Nat.mod_lt _ (by decide))
  -- The counts: `put` keeps them, the bump raises the largest by one at most.
  have hsc := ProverAsm.Model.Execute.Mem.sameCounts_put hputO
  have hcle' : s'.mem.CountsLe := h.cnt.1.put hputO
  have hms : maxSteps = 134217728 := by decide
  have hcnt : (s'.mem.cells a).count + 1 < 2 ^ 32 := by
    have h1 := hcle' a
    have h2 := h.cnt.2
    have h3 := h.steps
    rw [hsc.2] at h1
    rw [hms] at h3
    omega
  have hu2 : envB.load 2 736 8 = BitVec.ofNat 64 s'.mem.used :=
    E3.mem_load (o := 736) H2.mem.mem.used
  have hu264 : s'.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H2.mem.mem.used; simpa using this
  have hus2 : (usedS (.reg .rdx)).eval envB = false :=
    (E4.Deref.Modes.usedLe_eval hu2 hrdxB hu264 (by omega)).trans (decide_eq_false (by omega))
  have hbump : ∀ (up : Bool) (ip : Nat), st2.pc = Host.addrOf (k + ip) →
      walkOk [6411, 6538, 6532] ip (sBump n i) (bumpPOk up n i) = true →
      Eventually (step1 Host.exe) R st2 := by
    intro up ip hpcB hwk
    obtain ⟨lvB, hwB, hokB⟩ := walkOk_spec hwk
    have hokB' : ∀ lf ∈ lvB, bumpPOk up n i lf = true := fun lf hlf ↦
      List.all_eq_true.mp hokB lf hlf
    refine walk_cases hpl hwB hwfB (fun lf hlf ↦ ?_) hpcB hmB fun lf hlf st3 ⟨hm3, hcs3, hpc3⟩ ↦ ?_
    · have h := hokB' lf hlf
      simp only [bumpPOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
      rcases h with (⟨-, h1⟩ | ⟨h1, -⟩) | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
      · exact retOk_at h1
      · unfold stopLeaf at h1
        split at h1
        · rename_i l j' he
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          rw [he, h1.2]; rfl
        · cases h1
      · split at h1 <;> exact retOk_at (of_decide_eq_true h1)
    have hl2 := hokB' lf hlf
    simp only [bumpPOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_range] at hl2
    rcases hl2 with (⟨hgrow, -⟩ | ⟨-, hpgc⟩) |
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hst3, hnog⟩, hww2⟩, h6⟩, h2⟩, hcw4⟩, hrsp2⟩, hr122⟩, hr132⟩, hrcx2⟩, hrbx2⟩,
        hrbp2⟩
    · -- `Mem::grow`: dead, the cell below `used`.
      exact absurd ((usedIs_eval hcs3 hgrow).symm.trans hus2) (by decide)
    · -- The page past the table: dead.
      exfalso
      have hlen : envB.load 2 16 8 = BitVec.ofNat 64 s'.mem.pages :=
        E3.mem_load (o := 16) H2.mem.mem.pages.len
      have hp64 : s'.mem.pages < 2 ^ 64 := by
        have := E1.wordAt_lt H2.mem.mem.pages.len; simpa using this
      have hpq : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
      have hlt' : (pageLtC (.reg .rdx)).eval envB = true := by
        show CmpOp.apply .ult .W64 (Sym.eval envB (.bin .shr .W32 (.un .trunc .W32 (.reg .rdx))
          (.lit 16))) (envB.load 2 16 8) = true
        rw [E2.pageS_evalS hrdxB ha32, hlen]
        simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
          E1.toNat_ofNat_lt hpq, E1.toNat_ofNat_lt hp64]
        simpa using hpgi
      have := condIs_eval hcs3 hpgc
      rw [hlt'] at this
      cases this
    -- The bump.
    obtain ⟨hon3, hst3', hkl3, -⟩ := hon2.bumpLeafW hlt hcnt hm3 (lim0 := cntP i) hww2 h6 h2
      (fun q hq ↦ by
        simp only [cntP, List.mem_singleton] at hq
        subst hq
        exact ⟨rfl, by have : frameBytes = 2696 := rfl; dsimp only; omega⟩)
      (cntP_ff i hi3) rfl rfl (rsp_R hm3 hrsp2)
    have kBump : KeepsPut c st2.data st3.data := fun w hw' v hv ↦
      hon2.slot_kept hwfB hm3 hww2 (by simp) (putOffs_frame w hw').1 (putOffs_frame w hw').2.1
        (List.all_eq_true.1 (bump_miss i hi3) w hw') hv
    have kAll : KeepsPut c st.data st3.data := (kHead.trans kPut).trans kBump
    -- The written cells' counts: cell `i`'s, the count before the bump, to `2276 + 4 i`; the
    -- others kept.
    have hcj : WordAt st3.data.dmem (c.slot (2276 + 4 * i)) 4 (s'.mem.cells a).count := by
      have hc6 : (Sym.load 6 24 4).eval envB = BitVec.ofNat 64 (s'.mem.cells a).count :=
        hon2.cell_count hlt _
      have := E3.wordAt_of_write hm3 (show envB.regions[0]? = some (c.R - 8#64, frameBytes) from rfl)
        (o := 2276 + 4 * i + 8) (n := 4) (by have : frameBytes = 2696 := rfl; omega)
        (fun t ht ↦ by rw [show 2276 + 4 * i + 8 + t = 2284 + 4 * i + t by omega]; exact hcw4 t ht)
        (by rw [hc6, E1.toNat_ofNat_lt (by omega)]; omega)
      rwa [hc6, E1.toNat_ofNat_lt (by omega), WalkMem.slot_eq] at this
    have kcw : ∀ t < 3, t ≠ i → ∀ v, WordAt st.data.dmem (c.slot (2276 + 4 * t)) 4 v →
        WordAt st3.data.dmem (c.slot (2276 + 4 * t)) 4 v := fun t ht hne v hv ↦ by
      have hle : 2276 + 4 * t + 8 + 4 ≤ frameBytes := by have : frameBytes = 2696 := rfl; omega
      have h1 := keep1 hle (by decide) (by simp only [List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega) hv
      have h2' := hPS'.frame.wordAt hnw hle (Or.inr (show 464 + 104 ≤ 2276 + 4 * t by omega)) h1
      exact hon2.slot_kept hwfB hm3 hww2 (by simp) hle (by decide) (bump_miss_cw i hi3 t ht hne) h2'
    have hR3 : PRun c s0 L m0 [(cb, 16), (pw, 16 * n), (pv, 16 * cap)]
        { s' with mem := (s'.mem.bump a).2 } st3.data :=
      hR2.next h0 hon3 hst3' (fun p hp ↦ hkl3 p (.inl hp)) (kBump _ m20 _ hR2.pc)
        (kBump _ m72 _ hR2.program) (kBump _ m1232 _ hR2.steps)
        (kBump _ m1264 _ hR2.count)
    have kb : ∀ b ∈ [(cb, 16), (pw, 16 * n), (pv, 16 * cap)], ∀ p, InRange b.1 b.2 p →
        st3.data.dmem.get? p = st.data.dmem.get? p := fun b hb p hp ↦ by
      rw [(TempSafe.of_step hon3 hst3' (hR2.temp b hb)).2 p hp,
        (TempSafe.of_step hon2 hPS'.step (hR1.temp b hb)).2 p hp]
      exact hblk1 b hb p hp
    have hrbx2' : reg st2.data .rbx = pv + BitVec.ofNat 64 (16 * i) :=
      (hreg2 .rbx (by simp [putP])).trans hrbx'
    have w48 : WordAt st2.data.dmem (c.slot 48) 8 cb.toNat :=
      (kHead.trans kPut) (48, 8) m48 _ h.w48
    refine hgo st3 _ ?_ ⟨hR3, ?_, ?_, ?_, h.steps, ?_, ?_, h.hb, h.wlen,
      fun i' hi' ↦ wordAt_keep (h.cells i' hi') fun p hp ↦ kb _ hcbm p
        (inRange_sub hnc (N := 16) (o := 4 * i') (n := 4) (by omega) (by decide) hp).1,
      fun j hj ↦ ?_, kAll _ m424 _ h.w424, kAll _ m448 _ h.w448,
      kAll _ m744 _ h.w744, kAll _ m48 _ h.w48, kAll _ m720 _ h.w720,
      kAll _ m968 _ h.w968,
      fun t ht ↦ kAll _ (List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)) _
        (h.fills t ht), ?_, ?_, hm3.regs .r12 _ hr122, hm3.regs .r13 _ hr132, ?_, ?_, ?_⟩
    · split at hst3
      · rename_i hlt1; rw [of_decide_eq_true hst3] at hpc3; exact .inl ⟨hpc3, hlt1⟩
      · rename_i hlt1; rw [of_decide_eq_true hst3] at hpc3; exact .inr ⟨hpc3, by omega⟩
    · obtain ⟨h1, h2', h3, h4, h5⟩ := hPS'.same
      exact ⟨h1.trans h.same.1, h2'.trans h.same.2.1, h3.trans h.same.2.2.1,
        h4.trans h.same.2.2.2.1, h5.trans h.same.2.2.2.2⟩
    · refine hstepi ?_
      rw [ProverAsm.Model.Execute.Mem.putCounted, hputO]
      rfl
    · refine ⟨hcle'.bump a, ?_⟩
      have h1 := ProverAsm.Model.Execute.Mem.bump_counts s'.mem a
      have h2' := hcle' a
      have h3 := h.cnt.2
      show (s'.mem.bump a).2.counts ≤ _
      rw [h1, hsc.2]
      rw [hsc.2] at h2'
      omega
    · exact h.keep.trans fun w hw' v hv ↦ kAll w (keepOffs_put w hw') v hv
    · exact ⟨by omega, hn2, hn3, hncap⟩
    · have hk : ∀ {o v : Nat}, o + 8 ≤ 16 * cap → WordAt st.data.dmem (pv + BitVec.ofNat 64 o) 8 v →
          WordAt st3.data.dmem (pv + BitVec.ofNat 64 o) 8 v := fun ho hw' ↦
        wordAt_keep hw' fun p hp' ↦ kb _ hpvm p
          (inRange_sub hnv (N := 16 * cap) (o := _) (n := 8) ho (by decide) hp').1
      have := h.wlen
      exact ⟨hk (by omega) (h.words j hj).1, hk (by omega) (h.words j hj).2⟩
    · refine (hm3.regs .rbp _ hrbp2).trans ?_
      rw [show (Sym.load 0 56 8).eval envB = _ from slot_load (o := 48) w48, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    · show st3.data.regs.get64 .rbx = _
      rw [hm3.regs .rbx _ hrbx2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st2.data .rbx) = _
      rw [hrbx2']
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 16 * i + 16 = 16 * (i + 1) by ring]
    · rw [show n - (i + 1) = n - i - 1 by omega]
      exact hm3.regs .rcx _ hrcx2
    · -- Cell `i`'s count appended: the counts after the first `i` bumps at `base + i`.
      have hl : (readCountsN ((List.range i).map (base + ·)) sP.mem.cnt).length = i := by
        rw [readCountsN_length, List.length_map, List.length_range]
      have hcnt' : s'.mem.cnt = s.mem.cnt := ProverAsm.Model.Execute.Mem.cnt_put hputO
      intro t ht
      rw [List.range_succ, List.map_append, List.map_singleton, readCountsN_snoc, getD_append, hl]
      by_cases hti : t = i
      · subst hti
        rw [ite_eq_right (by omega), Nat.sub_self]
        show WordAt _ _ _ (bumps ((List.range t).map (base + ·)) sP.mem.cnt (base + t))
        rw [← h.mcnt, ← hcnt']
        exact hcj
      · rcases Nat.lt_or_gt_of_ne hti with hlt' | hgt
        · rw [ite_eq_left hlt']
          exact kcw t ht hti _ (h.cw t ht)
        · rw [ite_eq_right (by omega), getD_of_length_le _ (by simp; omega)]
          have := h.cw t ht
          rw [getD_of_length_le _ (by rw [hl]; omega)] at this
          exact kcw t ht hti _ this
    · show (s'.mem.bump a).2.cnt = _
      rw [List.range_succ, List.map_append, List.map_singleton, bumps_snoc, bump_cnt,
        ProverAsm.Model.Execute.Mem.cnt_put hputO, h.mcnt]
  rcases hpc2 with hpc2 | hpc2
  · exact hbump false 6461 hpc2 (bumpN_ok n hn4 hn2 i hi)
  · exact hbump true 6530 hpc2 (bumpN2_ok n hn4 hn2 i hi)

/-- **The put loop to its end** (6411 to 6538): `PutAt n`; or a failed put's frees and the error
exit, the write failing; or a stop. -/
theorem put_run (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData} {sP : LS}
    {base n : Nat} {ws : List (K × K)} {fills : Vector UInt64 4} {cb pw pv : BitVec 64}
    {cap : Nat} {R : MachineState → Prop} {F : Prop}
    (hgo : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 6538) →
      PutAt c s0 L m0 md sP base n ws fills n cb pw pv cap s' st'.data →
      Eventually (step1 Host.exe) R st')
    (herr : ∀ (st' : MachineState) (f : Fault), E5.placedWrite base ws sP.mem n = .error f →
      ErrOut c k s0 L m0 (SegWalk.faultTag f) st' → Eventually (step1 Host.exe) R st')
    (hF : ∀ f, E5.placedWrite base ws sP.mem n = .error f → F) (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    ∀ d i, n - i = d + 1 → ∀ {s : LS} {st : MachineState}, st.pc = Host.addrOf (k + 6411) →
      PutAt c s0 L m0 md sP base n ws fills i cb pw pv cap s st.data →
      Eventually (step1 Host.exe) R st := by
  intro d
  induction d with
  | zero =>
    intro i hi s st hpc P
    refine put_body hpl hfree hG hC hSp h0 hpc (by omega) P (fun st' s' hc P' ↦ ?_) herr hF hstop
    rcases hc with ⟨-, hlt⟩ | ⟨hpc', heq⟩
    · omega
    · rw [heq] at P'; exact hgo st' s' hpc' P'
  | succ d ih =>
    intro i hi s st hpc P
    refine put_body hpl hfree hG hC hSp h0 hpc (by omega) P (fun st' s' hc P' ↦ ?_) herr hF hstop
    rcases hc with ⟨hpc', -⟩ | ⟨-, heq⟩
    · exact ih (i + 1) (by omega) hpc' P'
    · omega

end

#guard_axioms placedWrite_error_le
#guard_axioms put_frees
#guard_axioms put_body
#guard_axioms put_run

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
