module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Inverse.Value
public import ProverX64V3Clmul.Execute.WalkMem.E1.Model
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.CellEntry
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuotKit
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Inverse` handler (x86-64): `HintOk`

`hintOk_inverse`: from `HintPre` at the handler's entry (`.LBB484_36`, `jtTarget 0 14 = 312`),
`HintPost`. The value's cell `fp + value` (`E2.cell_entry`): past `MAX_CELLS`, `ExecError::new`
and the error exit (`oom_exit`); else its word `v` (`E2.get_word`), the destination's cell
`fp + dst` (past `MAX_CELLS`, the error exit), then `v = 0` (`zero_step`, the word `0`) or
`F192::inv` inlined (`inv_step`: `m`, the norm, `F64::inv` as a call on the `Mem`, `t`), the word
staged at `1024(%rsp)` and put at `fp + dst` (`put_at`, `putI`, `put_cell`).

The callees are hypotheses: `Mem`'s grow, conflict and spread, `ExecError::new`, and `F64::inv`'s
contract with its stack within the callees' (`invStack ≤ S`), as `E3.Xor.quotOk` takes them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.Inverse

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (PutSt AtCellAt GotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (VLanes vlanes_of vecOk_of vreg_eval invPre_of
  memCallPost_inv laneF word_zero_iff or3_eq_zero ofNat_laneNat opF invLabel lkWords
  alignSlots vLanes)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverAsm.FieldE (F192 mul mulBase inv64)
open ProverAsm.Model.Execute (Mem Fault maxCells runHint)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

/-! ## The model -/

/-- The word `Inverse` puts: `v⁻¹`, `0` at `0`. -/
@[expose] public def invOf (v : E) : E := if v = 0 then 0 else v⁻¹

/-- **`Inverse`' result** past the value's check, its word `v`: `invOf v` put at `fp + d`, or
`OutOfMemory` past `MAX_CELLS`. -/
@[expose] public def resOf (x : Mem GPow) (fp d : Nat) (v : E) : Except Fault (Mem GPow) :=
  if fp + d < maxCells then x.put (fp + d) (invOf v) else .error .outOfMemory

theorem bind_pure_map {ε α β : Type} (e : Except ε α) (r : β) :
    (do let a ← e; pure (a, r)) = e.map (·, r) := by
  cases e <;> rfl

theorem if_pos_eq {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem if_neg_eq {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-- A word's lanes, read back as an `F192`, are the word. -/
theorem toE_laneF (v : E) : (laneF v).toE = v := rfl

/-- A word's `ofNat` of its `toNat`. -/
theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Arithmetic -/

section
variable [Kraken.Labels] {env : Env}

/-- `used ≤ dst`, R13 `dst`. -/
theorem growZ_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : env.regs .r13 = BitVec.ofNat 64 a) (hcl : a < 2 ^ 32) :
    growZ.eval env = decide (used ≤ a) := by
  have ht : (Sym.un .trunc .W32 (.reg .r13)).eval env = BitVec.ofNat 64 a := trunc_eval hc hcl
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 (.reg .r13)).eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) ((Sym.un .trunc .W32 (.reg .r13)).eval env)) = _
  rw [ht, hu]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  by_cases h : used = a
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 a) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- `dst < used`, R13 `dst`. -/
theorem lookC_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : env.regs .r13 = BitVec.ofNat 64 a) (hcl : a < 2 ^ 32) :
    lookC.eval env = decide (a < used) := by
  have h := growZ_eval hu hul hc hcl
  have e : lookC.eval env = !(growZ.eval env) := by
    simp only [lookC, growZ, SBool.eval, Bool.not_or]
  rw [e, h]
  by_cases hh : used ≤ a
  · rw [decide_eq_true hh, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false hh, decide_eq_true (by omega)]; rfl

/-- **The zero test** of the word `v`, its lanes in R15, RBX, R14. -/
theorem zeroC_eval {v : E} (h0 : env.regs .r15 = v.c0.lane.toBitVec)
    (h1 : env.regs .rbx = v.c1.lane.toBitVec) (h2 : env.regs .r14 = v.c2.lane.toBitVec) :
    BI.zeroC.eval env = decide (v = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .or .W64 (env.regs .rbx)
    (env.regs .r15)) (env.regs .r14)) (BitVec.ofNat 64 0) = _
  rw [h0, h1, h2]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, word_zero_iff]
  exact or3_eq_zero _ _ _

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {vv dd : Nat}

/-- **The put of `w` at `a`** (from `2318`, the lookup, or `3123`, `Mem::grow`'s block): RBX and
R13 `a`, the word at `1024(%rsp)` and in RBP, R14, R15; `EndAt` of `s1`'s `put`. -/
theorem put_at (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S) {s1 : LS} {st : MachineState}
    (h : PutSt c true s L m [] st.data s1 st.data) {a : Nat} (ha : a < maxCells) {w : E}
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 a) (hr13 : reg st.data .r13 = BitVec.ofNat 64 a)
    (hv : WordE st.data.dmem (c.slot 1024) w)
    (h0 : reg st.data .rbp = BitVec.ofNat 64 w.c0.lane.toNat)
    (h1 : reg st.data .r14 = BitVec.ofNat 64 w.c1.lane.toNat)
    (h2 : reg st.data .r15 = BitVec.ofNat 64 w.c2.lane.toNat)
    (hi : (st.pc = Host.addrOf (k + putI.iL) ∧ a < s1.mem.used) ∨
      (st.pc = Host.addrOf (k + putI.iG) ∧ s1.mem.used ≤ a)) :
    Eventually (step1 Host.exe) (EndAt c k s L m (s1.mem.put a w)) st := by
  obtain ⟨d1, pc1⟩ := st
  have hPS : PutSt c true s L m putI.rs d1 s1 d1 :=
    ⟨h.on0, h.on, h.step, h.keeps, h.same, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hput1 : ∀ {j : Nat}, (j = putI.iL ∧ a < s1.mem.used) ∨ (j = putI.iG ∧ s1.mem.used ≤ a) →
      Eventually (step1 Host.exe) (E2.PutPost c k true s L m putI d1 s1 a w)
        ⟨d1, Host.addrOf (k + j)⟩ := fun hi' ↦
    E2.put_cell k hpl c hG hC hSp putI true putI_walks.toPutLookWalks s s1 L m d1 hPS a w ha
      hrbx hr13 (fun h ↦ absurd h (by decide)) hv hv h0 h1 h2 _
      (hi'.imp_right fun h ↦ ⟨h.1, h.2, putI_walks⟩)
  have hrun : Eventually (step1 Host.exe) (E2.PutPost c k true s L m putI d1 s1 a w) ⟨d1, pc1⟩ := by
    rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
    · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
    · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
  refine hrun.mono fun st2 hpost ↦ ?_
  rcases hpost with hstop | ⟨hpc2, kl2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
    ⟨hpc2, s'', hPS2, hputO, -, -, -⟩
  · exact .inr hstop
  · exact .inl ⟨kl2, .inr ⟨hpc2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩⟩
  · obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
    exact .inl ⟨hPS2.keeps, .inl ⟨hpc2.elim id id, s'', hPS2.on, hPS2.step, hputO, hr2,
      ⟨hks2, hes2, hrh2, hhk2⟩⟩⟩

/-- **A leaf that wrote within `lim`** keeps `PutSt`, at the leaf's machine. -/
theorem PutSt.leaf {s1 : LS} {m1 m0' : MachineData} {rs0 : List Reg64}
    (h : PutSt c true s L m rs0 m0' s1 m1)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m1 ex ro ret).WFRo)
    {S : SState} {m' : MachineData} (hm : Match (c.env m1 ex ro ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hok : frameFree true ro lim = true) :
    PutSt c true s L m [] m' s1 m' := by
  obtain ⟨hon1, kl1, hst1⟩ := h.on.leaf hwf hm hrsp hw hok
  exact ⟨h.on0, hon1, Step.trans h.on0 h.on h.step hst1, h.keeps.trans kl1, h.same,
    fun _ hx ↦ absurd hx List.not_mem_nil, fun _ _ _ ↦ rfl⟩

/-- **The word's lanes staged** at `1024(%rsp)` by a leaf's writes. -/
theorem staged {m1 m' : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {S : SState} (hm : Match (c.env m1 ex ro ret) S m') {e0 e1 e2 : Sym} {w : E}
    (hw0 : ∀ i < 8, findWrite 0 (1032 + i) S.mem = some (e0, i))
    (hw1 : ∀ i < 8, findWrite 0 (1040 + i) S.mem = some (e1, i))
    (hw2 : ∀ i < 8, findWrite 0 (1048 + i) S.mem = some (e2, i))
    (h0 : e0.eval (c.env m1 ex ro ret) = w.c0.lane.toBitVec)
    (h1 : e1.eval (c.env m1 ex ro ret) = w.c1.lane.toBitVec)
    (h2 : e2.eval (c.env m1 ex ro ret) = w.c2.lane.toBitVec) :
    WordE m'.dmem (c.slot 1024) w := by
  have w0 := E3.Set.spill_word hm (o := 1024) (by decide) hw0
  have w1 := E3.Set.spill_word hm (o := 1032) (by decide) hw1
  have w2 := E3.Set.spill_word hm (o := 1040) (by decide) hw2
  rw [h0] at w0; rw [h1] at w1; rw [h2] at w2
  have e8 : c.slot 1024 + 8#64 = c.slot 1032 := by unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
  have e16 : c.slot 1024 + 16#64 = c.slot 1040 := by unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
  exact ⟨w0, by rw [e8]; exact w1, by rw [e16]; exact w2⟩

/-- **The word zero** (from `2307`): `0` staged and put at `a` (R13). -/
theorem zero_step (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S) {s1 : LS} {st : MachineState}
    (h : PutSt c true s L m [] st.data s1 st.data) (hpc : st.pc = Host.addrOf (k + 2307)) {a : Nat}
    (ha : a < maxCells) (hr13 : reg st.data .r13 = BitVec.ofNat 64 a) :
    Eventually (step1 Host.exe) (EndAt c k s L m (s1.mem.put a 0)) st := by
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  have Hh := h.on.held
  have hul : s1.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sZero st.data :=
    h.on.handler_match (regs := []) (ws := []) (al := []) (labs := []) (bd := alignSlots [1024])
      (by simp) (fun q hq ↦ by
        simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact E4.Deref.On.slot_align h.on (o := 1024) (by decide) (by decide))
      (by simp) (by simp) (by simp)
  have hgrow := growZ_eval (env := env) (E3.mem_load (o := 736) Hh.mem.mem.used) hul hr13 ha32
  obtain ⟨hww, hff, hrsp, hw0, hw1, hw2, hrbp, hr14, hr15, hrbx, hr13'⟩ := wZ_leaf
  have z : ∀ q : K, q = 0 → q.lane.toBitVec = 0#64 := by rintro q rfl; rfl
  have key : ∀ st1 : MachineState, Match env wZ.S0 st1.data →
      ((st1.pc = Host.addrOf (k + putI.iL) ∧ a < s1.mem.used) ∨
        (st1.pc = Host.addrOf (k + putI.iG) ∧ s1.mem.used ≤ a)) →
      Eventually (step1 Host.exe) (EndAt c k s L m (s1.mem.put a 0)) st1 := by
    intro st1 hm1 hi
    have P1 := PutSt.leaf h hwf hm1 hrsp hww hff
    have hz : ∀ q : K, q = 0 → BitVec.ofNat 64 q.lane.toNat = 0#64 := by rintro q rfl; rfl
    refine put_at hpl hG hC hSp P1 ha ((hm1.regs .rbx _ hrbx).trans (trunc_eval hr13 ha32))
      ((hm1.regs .r13 _ hr13').trans hr13)
      (staged hm1 hw0 hw1 hw2 (z _ (by simp)).symm (z _ (by simp)).symm (z _ (by simp)).symm)
      ((hm1.regs .rbp _ hrbp).trans (hz _ (by simp)).symm)
      ((hm1.regs .r14 _ hr14).trans (hz _ (by simp)).symm)
      ((hm1.regs .r15 _ hr15).trans (hz _ (by simp)).symm) hi
  refine walk_then hpl wZ hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inr ⟨hpc1, by
        have h' : growZ.eval env = true := hc1
        rw [hgrow] at h'; exact of_decide_eq_true h'⟩),
      fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ key st1 hm1 (.inl ⟨hpc1, by
        have h' : growZ.eval env = false := hc1
        rw [hgrow] at h'; have := of_decide_eq_false h'; omega⟩), trivial⟩

/-- **The inverse** (from `1383`, `m` computed): the norm, `F64::inv` as a call on the `Mem`
(`1411`), then `t` (`1412`), staged and put at `a` (R13). -/
theorem call_step (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ c.S) {s1 : LS} {st : MachineState}
    (h : PutSt c true s L m [] st.data s1 st.data) (hpc : st.pc = Host.addrOf (k + 1383)) {a : Nat}
    (ha : a < maxCells) (hr13 : reg st.data .r13 = BitVec.ofNat 64 a) {kF mF : F192}
    (hmF : mF = mul kF.frobenius kF.frobenius.frobenius)
    (hV7 : VLanes st.data .mm7 [mF.c0, mF.c1]) (hrsi : reg st.data .rsi = mF.c2)
    (hV0 : VLanes st.data .mm0 [kF.c0]) (hrbx : reg st.data .rbx = kF.c1)
    (hr14 : reg st.data .r14 = kF.c2)
    (hV6 : VLanes st.data .mm6
      [BitVec.ofNat 64 Field.Powers.gSpillLo, BitVec.ofNat 64 Field.Powers.gSpillHi]) :
    Eventually (step1 Host.exe)
      (EndAt c k s L m (s1.mem.put a (ProverAsm.FieldE.inv inv64 kF).toE)) st := by
  have ha32 : a < 2 ^ 32 := by unfold maxCells at ha; omega
  have hon := h.on
  have hnw := hon.frame_noWrap
  /- 1383 → `F64::inv`'s call: the norm's `c0`, `m` at `96(%rsp)` and `112(%rsp)`. -/
  set envB := c.env st.data [] [] (Host.addrOf (k + 1412)).toBitVec with henvB
  have hwfB : envB.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hv0 : (Sym.vreg .mm0 0).eval envB = kF.c0 := vreg_eval hV0 rfl (by decide)
  have hv70 : (Sym.vreg .mm7 0).eval envB = mF.c0 := vreg_eval hV7 rfl (by decide)
  have hv71 : (Sym.vreg .mm7 1).eval envB = mF.c1 := vreg_eval hV7 rfl (by decide)
  have hmB : Match envB sInvB st.data := by
    refine E3.Xor.Match.withV (hon.handler_match (regs := []) (ws := []) (al := []) (labs := [])
      (bd := alignSlots [96, 112]) (by simp) (fun q hq ↦ ?_) (by simp) (by simp)
      (by simp)) fun p hp ↦ ?_
    · simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact E4.Deref.On.slot_align hon (o := 96) (by decide) (by decide)
      · exact E4.Deref.On.slot_align hon (o := 112) (by decide) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact vecOk_of hV0 (by simp only [List.map_cons, List.map_nil]; rw [hv0])
      · exact vecOk_of hV7 (by simp only [vLanes, List.map_cons, List.map_nil]; rw [hv70, hv71])
      · exact vecOk_of hV6 rfl
  have hkC : kOfC envB = kF := by
    show (⟨(Sym.vreg .mm0 0).eval envB, reg st.data .rbx, reg st.data .r14⟩ : F192) = _
    rw [hv0, hrbx, hr14]
  have hmC : mOfC envB = mF := by
    show (⟨(Sym.vreg .mm7 0).eval envB, (Sym.vreg .mm7 1).eval envB, reg st.data .rsi⟩ : F192) = _
    rw [hv70, hv71, hrsi]
  obtain ⟨hwB, hfB, hrspB, hrdiB, h104B, h120B, h128B, hkB⟩ := wB_leaf
  refine walk_then hpl wB hwfB ⟨rfl, trivial⟩ hpc hmB ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hrdi1 : reg st1.data .rdi = BI.rdiT.eval envB := hm1.regs .rdi _ hrdiB
  have hI : ProverX64V3Clmul.Runtime.SpecAt (Kraken.Labels.label! invLabel) st1.data
      (Field.Inv.InvPre st1.data ∧ MemCallPre c.rt c.S s1.σ c.ma s1.hm s1.mem s1.tb st1.data) ProverX64V3Clmul.Runtime.AllocAbort
      (fun d ↦ Field.Inv.InvPost st1.data d ∧ MemCallPre c.rt c.S s1.σ c.ma s1.hm s1.mem s1.tb st1.data) := fun hP ↦
    (hInv _ hP.1).mono fun _ h ↦ .inl ⟨h.1, h.2.1, h.2.2, hP.2⟩
  unfold invLabel at hI
  have w104 := E3.Set.spill_word hm1 (o := 96) (by decide) h104B
  have w120 := E3.Set.spill_word hm1 (o := 112) (by decide) h120B
  have w128 := E3.Set.spill_word hm1 (o := 120) (by decide) h128B
  rw [show (Sym.reg .rsi).eval envB = mF.c2 from hrsi] at w104
  rw [hv70] at w120
  rw [hv71] at w128
  refine E2.memCallE hon hwfB hm1 hrspB hwB (hl := true) hfB hpc1 hI
    (fun _ _ _ _ PC ↦ ⟨invPre_of PC hIS, PC⟩) (Wc := InRange 0 0)
    (ret' := fun x eb _ d ↦ x = s1.mem ∧ eb = [] ∧ reg d .rax = inv64 (reg st1.data .rdi))
    (fun m' hq ↦ ⟨s1.mem, [], memCallPost_inv hq.2 hIS hq.1 ⟨rfl, rfl, hq.1.1⟩⟩)
    (fun p hp ↦ absurd hp (Nat.not_lt_zero _)) (fun st h ↦ .done _ (.inr h)) ?_
  intro st2 hpc2 x' eb σ' hm' tb' hon2 hstep2 ⟨hx', heb, hrax2⟩ _ hkeep hsv hfr _
  subst hx' heb
  set s2 : LS := { s1 with σ := σ', mem := s1.mem, hm := hm', tb := tb' } with hs2
  have kl2 : KeepsLocals c true st.data st2.data := fun p hp ↦
    (hfr p (E3.local_above hnw hp) (Nat.not_lt_zero _)).trans (hkeep p hp)
  have up : ∀ {o v : Nat}, o + 8 + 8 ≤ frameBytes → WordAt st1.data.dmem (c.slot o) 8 v →
      WordAt st2.data.dmem (c.slot o) 8 v := fun hle hw ↦
    wordAt_keep hw fun p hp ↦ hfr p (E3.slot_above hnw hle (by decide) hp) (Nat.not_lt_zero _)
  have P2 : PutSt c true s L m [] st2.data s2 st2.data :=
    ⟨h.on0, hon2, Step.trans h.on0 hon h.step hstep2, h.keeps.trans kl2, h.same,
      fun _ hx ↦ absurd hx List.not_mem_nil, fun _ _ _ ↦ rfl⟩
  have hcs : ∀ y ∈ keepI, calleeSaved y = true := by decide
  have hr13' : reg st2.data .r13 = BitVec.ofNat 64 a :=
    (hsv.1 .r13 (hcs _ (by simp [keepI]))).trans ((E2.keeps_reg hm1 hkB (by simp [keepI])).trans hr13)
  have hrax : reg st2.data .rax = inv64 (mul kF mF).c0 := by
    rw [hrax2, hrdi1, rdiI_eval, hkC, hmC]
  /- 1412 → 2318 or 3123: `t = m · n⁻¹`, staged. -/
  have hon2' : On c s2 L st2.data := hon2
  set envC := c.env st2.data [(addrOf lcpi0Label, 16)] [5] 0 with henvC
  have hb5C : envC.regions[5]? = some (addrOf lcpi0Label, 16) := rfl
  have hwfC : envC.WFRo := E3.Xor.On.val_wf hon2' 0
  have hmC' : Match envC sInvC st2.data := by
    refine hon2'.handler_match (regs := []) (ws := lkWords 5) (al := [])
      (labs := [(lcpi0Label, 5)]) (bd := alignFact 5 16 :: alignSlots [112, 1024]) (fun l hl ↦ ?_)
      (fun q hq ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (hon2'.lk_ws (Env.base_eq hb5C))
      (fun _ h ↦ absurd h List.not_mem_nil)
    · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb5C
    · simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hon2'.lk_align (Env.base_eq hb5C)
      · exact E4.Deref.On.slot_align hon2' (o := 112) (by decide) (by decide)
      · exact E4.Deref.On.slot_align hon2' (o := 1024) (by decide) (by decide)
  have hmE : mOfEnv envC = mF := by
    show (⟨envC.load 0 (112 + 8) 8, envC.load 0 (120 + 8) 8, envC.load 0 (96 + 8) 8⟩ : F192) = _
    rw [E3.slot_load (up (by decide) w120), E3.slot_load (up (by decide) w128),
      E3.slot_load (up (by decide) w104), ofNat_toNat64, ofNat_toNat64,
      ofNat_toNat64]
  set tF : F192 := opF BI.tT envC with htFdef
  have htF : tF = mulBase mF (reg st2.data .rax) := by rw [htFdef, tI_eval, hmE]; rfl
  have hinv : tF = ProverAsm.FieldE.inv inv64 kF := by rw [htF, hrax, hmF]; rfl
  set w : E := (ProverAsm.FieldE.inv inv64 kF).toE with hw
  have hwl : laneF w = tF := by rw [hw, E3.Xor.laneF_toE, hinv]
  have l0 : (BI.tT 0).eval envC = w.c0.lane.toBitVec := by
    rw [show (BI.tT 0).eval envC = tF.c0 from rfl, ← hwl]; rfl
  have l1 : (BI.tT 1).eval envC = w.c1.lane.toBitVec := by
    rw [show (BI.tT 1).eval envC = tF.c1 from rfl, ← hwl]; rfl
  have l2 : (BI.tT 2).eval envC = w.c2.lane.toBitVec := by
    rw [show (BI.tT 2).eval envC = tF.c2 from rfl, ← hwl]; rfl
  have Hh := hon2'.held
  have hul : s1.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  have hlook := lookC_eval (env := envC) (E3.mem_load (o := 736) Hh.mem.mem.used) hul hr13' ha32
  obtain ⟨hwC, hfC, hrspC, hw0, hw1, hw2, hrbpC, hr14C, hr15C, hrbxC, hr13C⟩ := wC_leaf
  have key : ∀ st3 : MachineState, Match envC wC.S0 st3.data →
      ((st3.pc = Host.addrOf (k + putI.iL) ∧ a < s1.mem.used) ∨
        (st3.pc = Host.addrOf (k + putI.iG) ∧ s1.mem.used ≤ a)) →
      Eventually (step1 Host.exe) (EndAt c k s L m (s1.mem.put a w)) st3 := by
    intro st3 hm3 hi
    have P3 := PutSt.leaf P2 hwfC hm3 hrspC hwC hfC
    refine put_at hpl hG hC hSp P3 ha ((hm3.regs .rbx _ hrbxC).trans (trunc_eval hr13' ha32))
      ((hm3.regs .r13 _ hr13C).trans hr13') (staged hm3 hw0 hw1 hw2 l0 l1 l2)
      ((hm3.regs .rbp _ hrbpC).trans (l0.trans (ofNat_laneNat _).symm))
      ((hm3.regs .r14 _ hr14C).trans (l1.trans (ofNat_laneNat _).symm))
      ((hm3.regs .r15 _ hr15C).trans (l2.trans (ofNat_laneNat _).symm)) hi
  refine walk_then hpl wC hwfC ⟨trivial, trivial, trivial⟩ hpc2 hmC'
    ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ key st3 hm3 (.inl ⟨hpc3, by
        have h' : lookC.eval envC = true := hc3
        rw [hlook] at h'; exact of_decide_eq_true h'⟩),
      fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ key st3 hm3 (.inr ⟨hpc3, by
        have h' : lookC.eval envC = false := hc3
        rw [hlook] at h'; exact Nat.not_lt.mp (of_decide_eq_false h')⟩), trivial⟩

/-- **The word and the destination** (from `1306`, past `Mem::get`): the destination's cell
`fp + dd`: past `MAX_CELLS`, the error exit; else the word zero or not, put there. -/
theorem word_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ c.S) (H : HintPre c s L i n hp sp (.inverse vv dd) sid m)
    {v : E} {st : MachineState} (hG1 : GotWord c k 1306 m v st) :
    Eventually (step1 Host.exe) (EndAt c k s L m (resOf s.mem s.r.fp dd v)) st := by
  obtain ⟨hpc, hd, hrsp, hdf, hrbp, hr14, hwv, hrax⟩ := hG1
  have hon : On c s L st.data := H.on.congr hd hrsp hdf
  have P0 : PutSt c true s L m [] st.data s st.data :=
    ⟨H.on, hon, Step.of_fixed H.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim), fun p _ ↦ by rw [hd],
      ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ hx ↦ absurd hx List.not_mem_nil, fun _ _ _ ↦ rfl⟩
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hF : WordAt m.dmem (hintAt hp i + 8#64) 4 dd := H.hint.1.2
  have hdLt : dd < 2 ^ 32 := by have := lt_of_wordAt hF; simpa using this
  set env := c.env st.data [(reg st.data .rax, 24), (hintAt hp i, 40)] [5, 6] 0 with henv
  have hb5 : env.regions[5]? = some (reg st.data .rax, 24) := rfl
  have hb6 : env.regions[6]? = some (hintAt hp i, 40) := rfl
  have hint_ok : (Mapped st.data.dmem (hintAt hp i) 40 ∧ NoWrap (hintAt hp i) 40) ∧
      ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2 := by
    rw [hd]; exact H.hint_ok
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hd]; exact hrax
      · exact hint_ok)
    (fun j hj ↦ by simp at hj; interval_cases j <;> simp)
  have hb2 : (Sym.ptr 2 0).eval env = c.ma :=
    (eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans (BitVec.add_zero _)
  have hm : Match env sWordI st.data := by
    refine hon.handler_match (regs := [(.rax, .ptr 5 0), (.rbp, .ptr 2 0)])
      (ws := [⟨0, 104, 8, .ptr 6 0⟩]) (al := []) (labs := []) (bd := [])
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ?_ ?_
      (fun _ h ↦ absurd h List.not_mem_nil)
    · intro p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
      · exact hrbp.trans (H.rbp.trans hb2.symm)
    · intro w hw j hj
      simp only [List.mem_singleton] at hw
      subst hw
      rw [Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame), hd]
      exact slot_byte H.w96 (((eval_ptr hb6 0).trans (BitVec.add_zero _)).symm ▸ rfl) hj
  have hint4 : ∀ {o v' : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) 4 v' →
      env.load 6 o 4 = BitVec.ofNat 64 v' := fun hw ↦
    WalkMem.load_of_wordAt (Env.base_eq hb6) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hw)
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    E3.slot_load (o := 48) (by rw [hd]; exact H.iter.2.2.2.2.1)
  have hdS : dS.eval env = BitVec.ofNat 64 (s.r.fp + dd) :=
    E2.FieldLimbs.add_eval hFp (hint4 (o := 8) hF)
  have hlt : dC.eval env = decide (s.r.fp + dd < maxCells) := by
    rw [dC, E2.FieldLimbs.ult_lit_eval hdS (by omega) (by decide)]
    rfl
  have hlane : ∀ {o w' : Nat}, WordAt st.data.dmem (reg st.data .rax + BitVec.ofNat 64 o) 8 w' →
      env.load 5 o 8 = BitVec.ofNat 64 w' := fun hw ↦ WalkMem.load_of_wordAt (Env.base_eq hb5) hw
  have hv0 : env.load 5 0 8 = v.c0.lane.toBitVec :=
    (hlane (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hd]; exact hwv.1)).trans
      (ofNat_laneNat _)
  have hv1 : env.load 5 8 8 = v.c1.lane.toBitVec :=
    (hlane (o := 8) (by rw [hd]; exact hwv.2.1)).trans (ofNat_laneNat _)
  have hv2 : env.load 5 16 8 = v.c2.lane.toBitVec :=
    (hlane (o := 16) (by rw [hd]; exact hwv.2.2)).trans (ofNat_laneNat _)
  obtain ⟨hmem1, hrsp1, hr151, hrbx1, hr141, hr131, hrbp1⟩ := w1306_leaf
  refine walk_then hpl w1306 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1 hmem1 hrsp1
    have P1 : PutSt c true s L m [] st1.data s st1.data :=
      ⟨H.on, hon1, Step.trans H.on hon P0.step (Step.of_fixed hon (fun p hp ↦ by rw [hd1]; exact hp)
        (W := fun _ ↦ False) (fun p _ ↦ by rw [hd1]) (fun _ hp ↦ hp.elim)),
        P0.keeps.trans fun p _ ↦ by rw [hd1], P0.same, fun _ hx ↦ absurd hx List.not_mem_nil,
        fun _ _ _ ↦ rfl⟩
  · -- `dst` below `MAX_CELLS`: the word's test.
    have hdM : s.r.fp + dd < maxCells := by
      have h' : dC.eval env = true := hc1
      rw [hlt] at h'; exact of_decide_eq_true h'
    have hres : resOf s.mem s.r.fp dd v = s.mem.put (s.r.fp + dd) (invOf v) := if_pos_eq hdM
    rw [hres]
    have h15 : reg st1.data .r15 = v.c0.lane.toBitVec := (hm1.regs .r15 _ hr151).trans hv0
    have hbx : reg st1.data .rbx = v.c1.lane.toBitVec := (hm1.regs .rbx _ hrbx1).trans hv1
    have h14 : reg st1.data .r14 = v.c2.lane.toBitVec := (hm1.regs .r14 _ hr141).trans hv2
    have h13 : reg st1.data .r13 = BitVec.ofNat 64 (s.r.fp + dd) := (hm1.regs .r13 _ hr131).trans hdS
    set envA := c.env st1.data [(addrOf lcpi0Label, 16)] [5] 0 with henvA
    have hb5A : envA.regions[5]? = some (addrOf lcpi0Label, 16) := rfl
    have hwfA : envA.WFRo := E3.Xor.On.val_wf hon1 0
    have hmA : Match envA sInvA st1.data := by
      refine hon1.handler_match (regs := []) (ws := lkWords 5) (al := [])
        (labs := [(lcpi0Label, 5)]) (bd := alignFact 5 16 :: alignSlots [96, 112])
        (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
        (hon1.lk_ws (Env.base_eq hb5A)) (fun _ h ↦ absurd h List.not_mem_nil)
      · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb5A
      · simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact hon1.lk_align (Env.base_eq hb5A)
        · exact E4.Deref.On.slot_align hon1 (o := 96) (by decide) (by decide)
        · exact E4.Deref.On.slot_align hon1 (o := 112) (by decide) (by decide)
    have hz := zeroC_eval (env := envA) h15 hbx h14
    have hkE : kOf envA = laneF v := by
      show (⟨reg st1.data .r15, reg st1.data .rbx, reg st1.data .r14⟩ : F192) = _
      rw [h15, hbx, h14]; rfl
    obtain ⟨hmemZ, hrspZ, hkZ, hmemA, hrspA, hrsiA, h7A, h0A, h6A, hkA⟩ := wA_leaf
    refine walk_then hpl wA hwfA ⟨trivial, trivial, trivial⟩ hpc1 hmA
      ⟨fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ ?_, trivial⟩
    · -- `v = 0`: the word `0`.
      have hv : v = 0 := by
        have h' : BI.zeroC.eval envA = true := hc2
        rw [hz] at h'; exact of_decide_eq_true h'
      have hi0 : invOf v = 0 := by rw [invOf, if_pos_eq hv]
      rw [hi0]
      obtain ⟨hd2, hr2, hdf2, -⟩ := hon1.leaf_quiet hwfA hm2 hmemZ hrspZ
      have P2 : PutSt c true s L m [] st2.data s st2.data := PutSt.leaf P1 hwfA hm2 hrspZ
        (lim := []) (by rw [writesWithin, hmemZ]; rfl) (by decide)
      exact zero_step hpl hG hC hSp P2 hpc2 hdM
        ((E2.keeps_reg hm2 hkZ (by simp [keepI])).trans h13)
    · -- `v ≠ 0`: `m`, then the call.
      have hv : v ≠ 0 := by
        have h' : BI.zeroC.eval envA = false := hc2
        rw [hz] at h'; exact of_decide_eq_false h'
      have hi0 : invOf v = (ProverAsm.FieldE.inv inv64 (laneF v)).toE := by
        rw [invOf, if_neg_eq hv, ProverAsm.FieldE.toE_inv64, toE_laneF]
      rw [hi0]
      have P2 : PutSt c true s L m [] st2.data s st2.data := PutSt.leaf P1 hwfA hm2 hrspA
        (lim := []) (by rw [writesWithin, hmemA]; rfl) (by decide)
      set mF : F192 := opF BI.mT envA with hmFdef
      have hmF : mF = mul (laneF v).frobenius (laneF v).frobenius.frobenius := by
        rw [hmFdef, mI_eval, hkE]
      exact call_step hpl hG hC hSp hInv hIS P2 hpc2 hdM
        ((E2.keeps_reg hm2 hkA (by simp [keepI])).trans h13) hmF
        (vlanes_of (hm2.vregs _ _ h7A) rfl) (hm2.regs .rsi _ hrsiA)
        (vlanes_of (hm2.vregs _ _ h0A) (by simp only [List.map_cons, List.map_nil]; rw [
          show (Sym.reg .r15).eval envA = _ from h15]; rfl))
        ((E2.keeps_reg hm2 hkA (by simp [keepI])).trans hbx)
        ((E2.keeps_reg hm2 hkA (by simp [keepI])).trans h14)
        (vlanes_of (hm2.vregs _ _ h6A) rfl)
  · -- `dst` past `MAX_CELLS`: `ExecError::new`'s `OutOfMemory`, the error exit.
    have hge : ¬ s.r.fp + dd < maxCells := by
      have h' : dC.eval env = false := hc1
      rw [hlt] at h'; exact of_decide_eq_false h'
    have hres : resOf s.mem s.r.fp dd v = .error .outOfMemory := if_neg_eq hge
    rw [hres]
    have hit1 := IterLocals.keep H.iter P1.keeps
    refine (oom_exit hpl hE babyBlocksPos wErr2 err2_leaf wErr2Ret err2Ret_leaf hon1 hpc1 (by
        show (c.env st1.data [] [] _).load 0 80 8 = _
        rw [WalkMem.load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
          rw [slot_eq c 72]; exact hit1.2.2.2.2.2.1)]
        simp)).mono ?_
    rintro st' (⟨hpc', kl', s', eb, hon', hstep', herr, hfresh, hks, hes⟩ | hstop)
    · exact .inl ⟨P1.keeps.trans kl', .inr ⟨hpc', s', eb, .outOfMemory, hon',
        Step.trans H.on hon1 P1.step hstep', herr, hfresh, rfl, hks.trans P1.same.2.1,
        hes.trans P1.same.2.2.1⟩⟩
    · exact .inr (.of_alloc ⟨_, rfl⟩ hstop)

end

/-- **`Inverse`' handler** (`RHint`'s tag `14`), given the callees' contracts: `ExecError::new`,
`Mem`'s grow, conflict and spread, and `F64::inv`'s, its stack within the callees'. -/
public theorem hintOk_inverse [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hE : ExecErrorNewAllocSpec rt S) (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S)
    (hSp : MemSpreadSpec rt S)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ S) : HintOk K rt S 14 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hrt hS
  obtain ⟨vv, dd, rfl⟩ : ∃ vv dd, h = .inverse vv dd := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, rfl⟩
  have hrun : ∀ (res : Except Fault (Mem GPow)), res = (if s.r.fp + vv < maxCells then
      resOf s.mem s.r.fp dd (s.mem.word (s.r.fp + vv)) else .error .outOfMemory) →
      runHint s.mem s.r (.inverse vv dd) sid = res.map (·, s.r) := by
    rintro res rfl
    rw [E1.inverse_step]
    unfold resOf invOf
    by_cases hA : s.r.fp + vv < maxCells <;> by_cases hB : s.r.fp + dd < maxCells <;>
      simp only [hA, hB, ↓reduceIte]
    all_goals first | exact bind_pure_map _ _ | rfl
  refine ((E2.cell_entry hpl wEnt_cell H H.hint.1.1).bind fun st0 h0 ↦ ?_).mono
    fun st (h' : EndAt c k s L m _ st) ↦ h'.post (hrun _ rfl)
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, hpc0⟩ := id h0
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · simp only [hlt, ↓reduceIte]
    refine (E2.get_word hpl get_walks H h0 hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | hG1
    · exact .done _ (.inr hstop)
    exact word_step hpl hE hG hC hSp hInv hIS H hG1
  · simp only [show ¬ s.r.fp + vv < maxCells by omega, ↓reduceIte]
    have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
    refine (oom_exit hpl hE babyBlocksPos wErr err_leaf wErrRet errRet_leaf hon0 hpc0 (by
        show (c.env st0.data [] [] _).load 0 80 8 = _
        rw [WalkMem.load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
          rw [slot_eq c 72]; show WordAt st0.data.dmem _ _ _; rw [hd0]; exact H.iter.2.2.2.2.2.1)]
        simp)).mono ?_
    rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
    · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
        hstep.congr hd0.symm hrsp0.symm, herr, hfresh, rfl, hks, hes⟩⟩
    · exact .inr (.of_alloc ⟨_, rfl⟩ hstop)

#guard_axioms hintOk_inverse

end ProverX64V3Clmul.Execute.WalkMem.E1.Inverse
