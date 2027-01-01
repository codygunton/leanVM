module

public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Bits
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.Words

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): the word and `bits_base`

From `GotWord` at 1689 (RAX the value's word `v`), `w1689` keeps `v`'s lanes `0`, `1` at slots
`112`, `120` and lane `2` in RBX, saturates `at + count` in RBP, and takes `bits_base`'s branch: a
frame run past `MAX_CELLS` (7099, `fault_exit_at`) or within (the loop's start 1921, `AtStart`),
or a heap run (1701, `AtHeap`, `WindowsExp.Heap`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells runHint bitsBase)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)

@[expose] public section

/-! ## The states -/

/-- **At the loop's start** (`.LBB484_315`, 1921), from the entry `m` at `s`: the loop at `s1`
holding `x0` (`bits_base`'s `Mem`), a `Step` from `m`, the locals kept, the run and the rest of
`s`; the word `v`'s lanes `0`, `1` at slots `112`, `120`, lane `2` in RBX, the hint `h` at slot
`96`; RDX the windows' base `bb`, RCX `count`. -/
def AtStart [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow)
    (v : E) (h : BitVec 64) (bb count : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1921) ∧ ∃ s1 : LS, On c s1 L st.data ∧ Step c s s1 [] m st.data ∧
    KeepsLocals c true m st.data ∧ s1.mem = x0 ∧ s1.r = s.r ∧ Same s s1 ∧
    WordAt st.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
    WordAt st.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
    reg st.data .rbx = BitVec.ofNat 64 v.c2.lane.toNat ∧ WordAt st.data.dmem (c.slot 96) 8 h.toNat ∧
    reg st.data .rdx = BitVec.ofNat 64 bb ∧ reg st.data .rcx = BitVec.ofNat 64 count

/-- **Past `bits_base`** of `nb` cells: the loop's start with `bits_base`'s base and `Mem`, the
handler's end with `bits_base` failing, or a stop. -/
def BitsOut [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (dest : Exec.BitsDest)
    (nb : Nat) (v : E) (h : BitVec 64) (count : Nat) (st : MachineState) : Prop :=
  (∃ bb x0, bitsBase s.mem s.r.fp dest nb = .ok (bb, x0) ∧ AtStart c k s L m x0 v h bb count st) ∨
    (∃ f, bitsBase s.mem s.r.fp dest nb = .error f ∧ BitDecompose.EndAt c k s L m (.error f) st) ∨
    AllocAbort st

/-- **A heap run's start** (1701): as `AtStart`, the `Mem` still `s`'s, RDX the run's cell `ptr`,
RBP `nb`, R14 the hint `h`. -/
def AtHeap [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (v : E) (h : BitVec 64)
    (ptr nb : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1701) ∧ ∃ s1 : LS, On c s1 L st.data ∧ Step c s s1 [] m st.data ∧
    KeepsLocals c true m st.data ∧ s1.mem = s.mem ∧ s1.r = s.r ∧ Same s s1 ∧
    WordAt st.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
    WordAt st.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
    reg st.data .rbx = BitVec.ofNat 64 v.c2.lane.toNat ∧ WordAt st.data.dmem (c.slot 96) 8 h.toNat ∧
    reg st.data .rdx = BitVec.ofNat 64 ptr ∧ reg st.data .rbp = BitVec.ofNat 64 nb ∧
    reg st.data .r14 = h

/-! ## The tests -/

/-- A value's low `u32`, as `low .W32`. -/
theorem low32_ofNat (x : Nat) : low .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **`saturating_add`** of two `u32`s, `adc`'s carry selecting `u32::MAX`. -/
theorem sat_apply {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (if CmpOp.apply .addC .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) then
        BitVec.ofNat 64 4294967295
      else BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (min (a + b) (2 ^ 32 - 1)) := by
  by_cases h : a + b < 2 ^ 32
  · have hc : CmpOp.apply .addC .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
      simp only [CmpOp.apply, low32_ofNat a, low32_ofNat b, BitVec.unsigned, BitVec.toNat_add,
        BitVec.toNat_ofNat, bne_eq_false_iff_eq, Width.bits]
      push_cast
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  · have hc : CmpOp.apply .addC .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
      simp only [CmpOp.apply, low32_ofNat a, low32_ofNat b, BitVec.unsigned, BitVec.toNat_add,
        BitVec.toNat_ofNat, bne_iff_ne, ne_eq, Width.bits]
      push_cast
      omega
    simp only [hc, ↓reduceIte]
    congr 1
    omega

section
variable [Kraken.Labels] {env : Env}

theorem stackW_eval {t : Nat} (ht : env.load 6 24 4 = BitVec.ofNat 64 t)
    (htl : t < 2 ^ 32) : stackW.eval env = !decide (t = 1) := by
  show (!CmpOp.apply .eq .W32 (env.load 6 24 4) (BitVec.ofNat 64 1)) = _
  rw [ht]
  congr 1
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h1 : t = 1
  · subst h1; decide
  · rw [beq_eq_false_iff_ne.mpr, decide_eq_false h1]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := t) (by omega)] at this
    exact h1 this

/-- The saturated `at + count` (the hint's `8` and `20`, region `6`). -/
theorem satS_eval {pos count : Nat} (hp : env.load 6 8 4 = BitVec.ofNat 64 pos)
    (hc : env.load 6 20 4 = BitVec.ofNat 64 count) (hpl : pos < 2 ^ 32) (hcl : count < 2 ^ 32) :
    satS.eval env = BitVec.ofNat 64 (min (pos + count) (2 ^ 32 - 1)) := by
  show (if CmpOp.apply .addC .W32 (env.load 6 20 4) (env.load 6 8 4) then BitVec.ofNat 64 4294967295
    else BinOp.apply .add .W32 (env.load 6 20 4) (env.load 6 8 4)) = _
  rw [hp, hc, sat_apply hcl hpl, Nat.add_comm]

end

/-! ## The word and `bits_base`'s branch -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The word and `bits_base`'s branch**: from `GotWord` at 1689 of the value's word `v`,
`BitsOut` of `at.saturating_add(count)` cells, or a heap run's start. -/
theorem word_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value pos start width count : Nat} {dest : Exec.BitsDest}
    (H : HintPre c s L i n hp sp (.windowsExp value dest pos start width count) sid m)
    {st : MachineState} (hG : GotWord c k 1689 m (s.mem.word (s.r.fp + value)) st) :
    Eventually (step1 Host.exe) (fun st' ↦
      BitsOut c k s L m dest (min (pos + count) (2 ^ 32 - 1)) (s.mem.word (s.r.fp + value))
        (hintAt hp i) count st' ∨
      ∃ ptr, dest = .heap ptr ∧ AtHeap c k s L m (s.mem.word (s.r.fp + value)) (hintAt hp i) ptr
        (min (pos + count) (2 ^ 32 - 1)) st') st := by
  set v := s.mem.word (s.r.fp + value) with hv
  set nb := min (pos + count) (2 ^ 32 - 1) with hnb
  obtain ⟨hpc, hd, hrsp0, hdf0, hrbp0, hr140, hwE, hok⟩ := hG
  have hon : On c s L st.data := H.on.congr hd hrsp0 hdf0
  have hF : windowsExpFields m.dmem (hintAt hp i) value dest pos start width count := H.hint.1
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hpLt : pos < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have hcLt : count < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.1; simpa using this
  have htLt : bitsTag dest < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.2.1; simpa using this
  have hoLt : bitsOff dest < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.2.2; simpa using this
  have hnbLt : nb < 2 ^ 32 := by omega
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set a := reg st.data .rax with ha
  set env := c.env st.data [(a, 24), (hintAt hp i, 40)] [5, 6] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (a, 24) := rfl
  have hb6 : env.regions[6]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hd]; exact hok
      · rw [hd]; exact H.hint_ok)
    (fun j hj ↦ by simp at hj; interval_cases j <;> simp)
  have hm : Match env sWord st.data := by
    refine hon.handler_match (regs := [(.rax, .ptr 5 0), (.r14, .ptr 6 0), (.rbp, .ptr 2 0)])
      (ws := []) (al := []) (labs := []) (bd := BitDecompose.alignW) (by simp)
      (BitDecompose.alignW_ok hon) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
    · exact hr140.trans (H.r14.trans ((eval_ptr hb6 0).trans (BitVec.add_zero _)).symm)
    · exact hrbp0.trans (H.rbp.trans ((eval_ptr (c.env_base_fixed st.data _ [5, 6] _ (j := 2) rfl)
        0).trans (BitVec.add_zero _)).symm)
  -- The word's lanes and the hint's fields.
  have hl : ∀ {o w : Nat}, WordAt m.dmem (a + BitVec.ofNat 64 o) 8 w →
      env.load 5 o 8 = BitVec.ofNat 64 w := fun hw ↦
    load_of_wordAt (Env.base_eq hb5) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hw)
  have h0 : env.load 5 0 8 = BitVec.ofNat 64 v.c0.lane.toNat :=
    hl (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hwE.1)
  have h8 : env.load 5 8 8 = BitVec.ofNat 64 v.c1.lane.toNat := hl hwE.2.1
  have h16 : env.load 5 16 8 = BitVec.ofNat 64 v.c2.lane.toNat := hl hwE.2.2
  have hint6 : ∀ {o w x : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) w x →
      env.load 6 o w = BitVec.ofNat 64 x := fun hw ↦
    load_of_wordAt (Env.base_eq hb6) (by show WordAt st.data.dmem _ _ _; rw [hd]; exact hw)
  have hPos : env.load 6 8 4 = BitVec.ofNat 64 pos := hint6 hF.2.1
  have hCnt : env.load 6 20 4 = BitVec.ofNat 64 count := hint6 hF.2.2.2.2.1
  have hTag : env.load 6 24 4 = BitVec.ofNat 64 (bitsTag dest) := hint6 hF.2.2.2.2.2.1
  have hOff : env.load 6 28 4 = BitVec.ofNat 64 (bitsOff dest) :=
    hint6 (o := 28) (by have := hF.2.2.2.2.2.2; rw [BitVec.add_assoc] at this; exact this)
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    E3.slot_load (o := 48) (by rw [hd]; exact H.iter.2.2.2.2.1)
  have hsat := satS_eval hPos hCnt hpLt hcLt
  have hEnd : frameEndS.eval env = BitVec.ofNat 64 (s.r.fp + bitsOff dest + nb) :=
    add_eval (add_eval hFp hOff) (BitDecompose.trunc_eval hsat hnbLt)
  have hg := BitDecompose.gtC_eval hEnd (by omega)
  have stackOf : ∀ {b : Bool}, stackW.eval env = b →
      (b = true → ∃ off, dest = .stack off) ∧ (b = false → ∃ ptr, dest = .heap ptr) := by
    intro b hb
    rw [stackW_eval hTag htLt] at hb
    subst hb
    cases dest with
    | stack off => exact ⟨fun _ ↦ ⟨off, rfl⟩, fun h ↦ by simp [bitsTag] at h⟩
    | heap ptr => exact ⟨fun h ↦ by simp [bitsTag] at h, fun _ ↦ ⟨ptr, rfl⟩⟩
  -- Every leaf: the loop still at `s`, the lanes at slots `112` and `120`, lane `2` in RBX.
  have hst0 : Step c s s [] m st.data := Step.of_fixed H.on (fun p hp ↦ by rw [hd]; exact hp)
    (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
  have kl0 : KeepsLocals c true m st.data := fun p _ ↦ by rw [hd]
  obtain ⟨hS, hff, hdx0, hdx1⟩ := w1689_leaf
  have leaf : ∀ S ∈ [w1689.S0, w1689.S1], ∀ st1 : MachineState, Match env S st1.data →
      On c s L st1.data ∧ KeepsLocals c true m st1.data ∧ Step c s s [] m st1.data ∧
        WordAt st1.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
        WordAt st1.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
        reg st1.data .rbx = BitVec.ofNat 64 v.c2.lane.toNat ∧
        WordAt st1.data.dmem (c.slot 96) 8 (hintAt hp i).toNat ∧
        reg st1.data .rcx = BitVec.ofNat 64 count ∧ reg st1.data .rbp = BitVec.ofNat 64 nb ∧
        reg st1.data .r14 = hintAt hp i := by
    intro S hS' st1 hm1
    obtain ⟨hww, h120, h128, hbx, hcx, hbp, hrsp, hr14⟩ := hS S hS'
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp hww hff
    refine ⟨hon1, kl0.trans kl1, Step.trans H.on hon hst0 hst1, ?_, ?_,
      (hm1.regs .rbx _ hbx).trans h16, ?_, (hm1.regs .rcx _ hcx).trans hCnt,
      (hm1.regs .rbp _ hbp).trans hsat,
      (hm1.regs .r14 _ hr14).trans ((eval_ptr hb6 0).trans (BitVec.add_zero _))⟩
    · have := Match.slotWord hm1 hb0 (o := 112) (by decide) h120
      rwa [show (Sym.load 5 0 8).eval env = _ from h0, E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
        at this
    · have := Match.slotWord hm1 hb0 (o := 120) (by decide) h128
      rwa [show (Sym.load 5 8 8).eval env = _ from h8, E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
        at this
    · exact hon.slot_kept hwf hm1 hww (by decide) (by decide) (by decide) (by simp [w1689Lim])
        (by rw [hd]; exact H.w96)
  refine walk_then hpl w1689 hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hcg, hcs, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcg, hcs, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcs, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- A frame run past `MAX_CELLS`.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    obtain ⟨hon1, kl1, hst1, -⟩ := leaf _ (by simp) st1 hm1
    have h' : (BitDecompose.gtC frameEndS).eval env = true := hcg
    rw [hg] at h'
    have hgt : maxCells < s.r.fp + off + nb := of_decide_eq_true h'
    have hbb : bitsBase s.mem s.r.fp (.stack off) nb = .error .outOfMemory := by
      rw [BitDecompose.bitsBase_stack]
      simp only [show ¬ s.r.fp + off + nb ≤ maxCells by omega, ↓reduceIte]
    exact (BitsBase.fault_exit_at (tv := .lit 6) (ft := 6) hpl hE hbaby wOom
      (by have h := oom_leaf; unfold FaultCall at h; exact h) hon1 hpc1 (fun _ ↦ rfl)
      (by decide) (by decide) (hprog hon1) (.inl rfl) wOomRet
      (by have h := oomRet_leaf; unfold FaultRet at h; exact h)).mono fun st' hf ↦
        .inl (.inr (.inl ⟨_, hbb, BitDecompose.EndAt.of_fault H.on hon1 hst1 kl1 ⟨rfl, rfl⟩ hf
          rfl rfl⟩))
  · -- A frame run within `MAX_CELLS`: the loop's start.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    obtain ⟨hon1, kl1, hst1, w112, w120, hbx, w96, hcx, -, -⟩ := leaf _ (by simp) st1 hm1
    have h' : (BitDecompose.gtC frameEndS).eval env = false := hcg
    rw [hg] at h'
    have hle : s.r.fp + off + nb ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h')
    have hbb : bitsBase s.mem s.r.fp (.stack off) nb = .ok (s.r.fp + off, s.mem) := by
      rw [BitDecompose.bitsBase_stack]
      simp only [hle, ↓reduceIte]
    exact .done _ (.inl (.inl ⟨_, _, hbb, hpc1, s, hon1, hst1, kl1, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
      w112, w120, hbx, w96, (hm1.regs .rdx _ hdx0).trans (add_eval hFp hOff), hcx⟩))
  · -- A heap run.
    obtain ⟨ptr, rfl⟩ := (stackOf hcs).2 rfl
    obtain ⟨hon1, kl1, hst1, w112, w120, hbx, w96, -, hbp, hr14⟩ := leaf _ (by simp) st1 hm1
    exact .done _ (.inr ⟨ptr, rfl, hpc1, s, hon1, hst1, kl1, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
      w112, w120, hbx, w96, (hm1.regs .rdx _ hdx1).trans hOff, hbp, hr14⟩)

#guard_axioms word_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
