module

public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Start
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.HeapSpec
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Heap

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): `bits_base`

From `AtBits` (2628): `w2628` takes `bits_base(dst, ndigits)`'s branch: a frame run past
`MAX_CELLS` (7105) or within (2656, R13 `fp + off`), a heap run's cell past `MAX_CELLS` (7105), or
`heap_base::<Mem>`'s call (`MemHeapBaseSpec`, back at 2642), whose walk `w2642` takes its error
(7846), the run past `MAX_CELLS` (7105), or the base `k` (2656, R13 `k`). `bits_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec u32Arg)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells heapBase bitsBase)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec heapMem)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (errTagC_eval local_off144 gtC gtC_eval
  bitsBase_stack bitsBase_heap_ge bitsBase_heap_lt EndAt sHint)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)
open ProverX64V3Clmul.Execute.GPowLoop (keeps reg_of_keeps)

@[expose] public section

/-- **The digits' loop's start** (`.LBB484_445`, 2656): `HintInv` at `s1` holding `x0`
(`bits_base`'s `Mem`), R14 the hint `h`; RBX the start `sv`, R13 the base `bb`, R15 `nd`; `n`'s
words at slots `112` and `720`. -/
def AtLoop0 [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64)
    (x0 : Mem GPow) (nv sv bb nd : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2656) ∧ ∃ s1 : LS, s1.mem = x0 ∧ HintInv c s L m h s1 st.data ∧
    reg st.data .r14 = h ∧ reg st.data .rbx = BitVec.ofNat 64 sv ∧
    reg st.data .r13 = BitVec.ofNat 64 bb ∧ reg st.data .r15 = BitVec.ofNat 64 nd ∧
    WordAt st.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
    WordAt st.data.dmem (c.slot 720) 8 (nv / 2 ^ 64)

/-- **Past `bits_base`** of `nd` cells: the loop's start, the handler's end with `bits_base`
failing, or a stop. -/
def BitsOutD [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64)
    (dst : Exec.BitsDest) (nv sv nd : Nat) (st : MachineState) : Prop :=
  (∃ bb x0, bitsBase s.mem s.r.fp dst nd = .ok (bb, x0) ∧ AtLoop0 c k s L m h x0 nv sv bb nd st) ∨
    (∃ f, bitsBase s.mem s.r.fp dst nd = .error f ∧ EndAt c k s L m (.error f) st) ∨ AllocAbort st

section
variable [Kraken.Labels] {env : Env}

theorem stackD_eval {t : Nat} (ht : env.load 5 24 4 = BitVec.ofNat 64 t)
    (htl : t < 2 ^ 32) : stackD.eval env = !decide (t = 1) := by
  show (!CmpOp.apply .eq .W32 (env.load 5 24 4) (BitVec.ofNat 64 1)) = _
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

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **`bits_base`**: from `AtBits` at 2628, `BitsOutD` of `ndigits` cells. -/
theorem bits_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hH : MemHeapBaseSpec c.rt c.S) (hbaby : BabyBlocksPos) {value : Nat} {dst : Exec.BitsDest}
    {nbits ndigits digitBits start : Nat} {startCell : Option Nat}
    (H : HintPre c s L i n hp sp (.digitDecomposeExp value dst nbits ndigits digitBits start
      startCell) sid m) {nv sv : Nat} {st : MachineState}
    (hA : AtBits c k s L m (hintAt hp i) nv sv st) :
    Eventually (step1 Host.exe) (BitsOutD c k s L m (hintAt hp i) dst nv sv ndigits) st := by
  obtain ⟨hpc, s1, hs1, hI, hr14, hrbp, hrbx, h112, h720⟩ := hA
  obtain ⟨hon, hstep, kl, hr, hsame, w96⟩ := id hI
  have hF : digitDecomposeExpFields m.dmem (hintAt hp i) value dst nbits ndigits digitBits start
    startCell := H.hint.1
  have hnw := hon.frame_noWrap
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hndLt : ndigits < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.1; simpa using this
  have htLt : bitsTag dst < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.2.1.1; simpa using this
  have hoLt : bitsOff dst < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.2.1.2; simpa using this
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set env := c.env st.data (hintEx hp i) [5] (Host.addrOf (k + 2642)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (H.ex_ok hstep hon)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env sHint st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    exact hr14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
  have hint : ∀ {o w v : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) w v → o + w ≤ 40 →
      env.load 5 o w = BitVec.ofNat 64 v := fun hw ho ↦
    load_of_wordAt (Env.base_eq hb5) (H.word_kept hstep hon hw ho)
  have hNd := hint hF.2.2.1 (by decide)
  have hTag := hint (o := 24) hF.2.2.2.2.2.1.1 (by decide)
  have hOff := hint (o := 28)
    (by have := hF.2.2.2.2.2.1.2; rw [BitVec.add_assoc] at this; exact this) (by decide)
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    E3.slot_load (o := 48) (IterLocals.keep H.iter kl).2.2.2.2.1
  have hfo : fpOffS.eval env = BitVec.ofNat 64 (s.r.fp + bitsOff dst) := add_eval hFp hOff
  have hEnd : frameEndS.eval env = BitVec.ofNat 64 (ndigits + (s.r.fp + bitsOff dst)) :=
    add_eval hNd hfo
  have hg := gtC_eval hEnd (by omega)
  have stackOf : ∀ {b : Bool}, stackD.eval env = b →
      (b = true → ∃ off, dst = .stack off) ∧ (b = false → ∃ ptr, dst = .heap ptr) := by
    intro b hb
    rw [stackD_eval hTag htLt] at hb
    subst hb
    cases dst with
    | stack off => exact ⟨fun _ ↦ ⟨off, rfl⟩, fun h ↦ by simp [bitsTag] at h⟩
    | heap ptr => exact ⟨fun h ↦ by simp [bitsTag] at h, fun _ ↦ ⟨ptr, rfl⟩⟩
  have hcl := ult_lit_eval (l := 268435456) hfo (by omega) (by decide)
  obtain ⟨hS01, hr130, hr150, hS02, hww2, hff2, hrsp2, hrdi2, hrsi2, hrdx2, hr152⟩ := w2628_leaf
  have hFk : FaultRet w7866.S0 [] := faultRet_leaf
  -- A fault past `MAX_CELLS` from a quiet leaf.
  have oomAt : ∀ (st1 : MachineState) {S : SState}, S ∈ [w2628.S0, w2628.S1] →
      Match env S st1.data → st1.pc = Host.addrOf (k + 7105) →
      bitsBase s.mem s.r.fp dst ndigits = .error .outOfMemory →
      Eventually (step1 Host.exe) (BitsOutD c k s L m (hintAt hp i) dst nv sv ndigits) st1 := by
    intro st1 S hS hm1 hpc1 hbb
    obtain ⟨hmem, hrsp⟩ := hS01 S hS
    obtain ⟨hd1, hr1, -, hon1⟩ := hon.leaf_quiet hwf hm1 hmem hrsp
    exact (BitsBase.fault_exit_at (tv := .lit 6) (ft := 6) hpl hE hbaby w7105
      (by have h := oom_leaf; unfold FaultCall at h; exact h) hon1 hpc1 (fun _ ↦ rfl)
      (by decide) (by decide) (hprog hon1) (.inl rfl) w7866
      (by unfold FaultRet at hFk; exact hFk)).mono fun st' hf ↦
        .inr (.inl ⟨_, hbb, EndAt.of_fault H.on hon hstep kl ⟨hsame.1, hsame.2.1⟩ hf hd1.symm
          hr1.symm⟩)
  refine walk_then hpl w2628 hwf ⟨trivial, trivial, trivial, rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hcg, hcs, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcg, hcs, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcc, hcs, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcc, hcs, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- A frame run past `MAX_CELLS`.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    have h' : (gtC frameEndS).eval env = true := hcg
    rw [hg] at h'
    have hgt : maxCells < ndigits + (s.r.fp + off) := by
      have := of_decide_eq_true h'; simpa [bitsOff] using this
    refine oomAt st1 (by simp) hm1 hpc1 ?_
    rw [bitsBase_stack]
    simp only [show ¬ s.r.fp + off + ndigits ≤ maxCells by omega, ↓reduceIte]
  · -- A frame run within: the loop's start.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    have h' : (gtC frameEndS).eval env = false := hcg
    rw [hg] at h'
    have hle : s.r.fp + off + ndigits ≤ maxCells := by
      have := Nat.le_of_not_lt (of_decide_eq_false h'); simp only [bitsOff] at this; omega
    obtain ⟨hmem, hrsp⟩ := hS01 _ (by simp : w2628.S0 ∈ [w2628.S0, w2628.S1])
    obtain ⟨hd1, hr1, hdf1, -⟩ := hon.leaf_quiet hwf hm1 hmem hrsp
    obtain ⟨hr14S, hkS⟩ := hS02 _ (by simp : w2628.S0 ∈ [w2628.S0, w2628.S2])
    refine .done _ (.inl ⟨_, _, by rw [bitsBase_stack]; simp only [hle, ↓reduceIte]; rfl,
      hpc1, s1, hs1, hI.quiet H.on hd1 hr1 hdf1,
      (hm1.regs .r14 _ hr14S).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)),
      (reg_of_keeps hm1 hkS (by simp)).trans hrbx, (hm1.regs .r13 _ hr130).trans hfo,
      (hm1.regs .r15 _ hr150).trans hNd, hd1 ▸ h112, hd1 ▸ h720⟩)
  · -- A heap run's cell past `MAX_CELLS`.
    obtain ⟨ptr, rfl⟩ := (stackOf hcs).2 rfl
    have hge : maxCells ≤ s.r.fp + ptr := by
      have h' : (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env = true := hcc
      rw [show (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env =
        !(SBool.cmp .ult .W64 fpOffS (.lit 268435456)).eval env from rfl, hcl] at h'
      have := of_decide_eq_false ((Bool.not_eq_true' _).mp h')
      unfold maxCells; simp [bitsOff] at this; omega
    exact oomAt st1 (by simp) hm1 hpc1 (bitsBase_heap_ge _ _ hge)
  · -- The call of `heap_base::<Mem>`.
    obtain ⟨ptr, rfl⟩ := (stackOf hcs).2 rfl
    have hlt : s.r.fp + ptr < maxCells := by
      have h' : (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env = false := hcc
      rw [show (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env =
        !(SBool.cmp .ult .W64 fpOffS (.lit 268435456)).eval env from rfl, hcl] at h'
      have := of_decide_eq_true ((Bool.not_eq_false' _).mp h')
      unfold maxCells; simp [bitsOff] at this; omega
    have hcellE : fpOffS.eval env = BitVec.ofNat 64 (s.r.fp + ptr) := hfo
    have hrsp1 : rspOf st1.data = c.R - 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp2]
      have := eval_ptr hb0 0
      simpa using this
    have hrdi1 : reg st1.data .rdi = c.slot 144 := by
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hrdi2, ← slot_eq c 144]
      exact eval_ptr hb0 152
    have hrsi1 : reg st1.data .rsi = c.ma := (hm1.regs .rsi _ hrsi2).trans ptr2_eval
    have hu32 : u32Arg st1.data .rdx = s.r.fp + ptr := by
      unfold u32Arg
      rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx2]
      show ((UnOp.apply .trunc .W32 (fpOffS.eval env)).setWidth 32).toNat = _
      rw [hcellE]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      unfold maxCells at hlt
      omega
    obtain ⟨hk1, hs1', hW1, -⟩ := hon.leafW hwf hm1 hww2 hff2
    have hout := hon.outArgs (o := 144) (n := 48) hrsp1 hk1 hs1' (fun p hp ↦ (hW1 p hp).2.1)
      (by decide) (by decide)
    have hWc : ∀ p, InRange (c.slot 144) 48 p →
        InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s1 p ∧ ¬ slotBytes c p := fun p hp ↦ by
      have b := slot_range hnw (o := 144) (n := 48) (by decide) (by decide) hp
      exact hon.range_free (lo := 152) (hi := 200) (by decide) ⟨by omega, by omega⟩
    have hstop : ∀ st, AllocAbort st →
        Eventually (step1 Host.exe) (BitsOutD c k s L m (hintAt hp i) (.heap ptr) nv sv ndigits) st :=
      fun st h ↦ .done _ (.inr (.inr h))
    obtain ⟨hr14S, hkS⟩ := hS02 _ (by simp : w2628.S2 ∈ [w2628.S0, w2628.S2])
    have hr14' : reg st1.data .r14 = hintAt hp i :=
      (hm1.regs .r14 _ hr14S).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _))
    have hrbx' : reg st1.data .rbx = BitVec.ofNat 64 sv := (reg_of_keeps hm1 hkS (by simp)).trans hrbx
    have hr15' : reg st1.data .r15 = BitVec.ofNat 64 ndigits := (hm1.regs .r15 _ hr152).trans hNd
    -- The slots the call keeps.
    have k1 : ∀ {o w : Nat}, o + 8 ≤ 144 ∨ 192 ≤ o → o + 16 ≤ frameBytes →
        WordAt st.data.dmem (c.slot o) 8 w → WordAt st1.data.dmem (c.slot o) 8 w := fun _ ho hw ↦
      hon.slot_kept hwf hm1 hww2 (by simp) ho (by decide) (by simp) hw
    have hoff : ∀ {o : Nat}, o + 8 ≤ 144 ∨ 192 ≤ o → o + 16 ≤ frameBytes → ∀ p,
        InRange (c.slot o) 8 p → InRange c.R walkFrame p ∧ ¬ InRange (c.slot 144) 48 p :=
      fun ho hle p hp ↦ by
        refine ⟨E3.slot_above hnw hle (by decide) hp, fun h' ↦ ?_⟩
        have a := slot_range hnw (o := _) (n := 8) hle (by decide) hp
        have b := slot_range hnw (o := 144) (n := 48) (by decide) (by decide) h'
        omega
    -- After the call: the walk `w2642` from 2642.
    have after : ∀ {x' : Mem GPow} (R : MemHdrs → MachineData → Prop),
        (∀ (st2 : MachineState), st2.pc = Host.addrOf (k + 2642) →
          ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
          On c { s1 with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
          Step c s1 { s1 with σ := σ', mem := x', hm := hm', tb := tb' } [] st.data st2.data →
          R hm' st2.data → KeepsLocals c true st.data st1.data → SavedRegs st1.data st2.data →
          (∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) 48 p →
            st2.data.dmem.get? p = st1.data.dmem.get? p) →
          Eventually (step1 Host.exe) (BitsOutD c k s L m (hintAt hp i) (.heap ptr) nv sv ndigits)
            st2) →
        (∀ m', (match heapBase s1.mem (s.r.fp + ptr) with
            | .ok (kk, x') => MemCallPost c.rt c.S s1.σ c.ma s1.hm s1.mem s1.tb x'
                (InRange (c.slot 144) 48) []
                (fun _ m' ↦ WordAt m'.dmem (c.slot 144) 4 (2 ^ 32 - 1) ∧
                  WordAt m'.dmem (c.slot 144 + 4#64) 4 kk) st1.data m'
            | .error e => MemCallPost c.rt c.S s1.σ c.ma s1.hm s1.mem s1.tb
                (heapMem s1.mem (s.r.fp + ptr))
                (InRange (c.slot 144) 48) [] (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 144) 4 ft ∧
                  ft ≠ 5 ∧ ft ≠ 2 ^ 32 - 1 ∧ ft = SegWalk.faultTag e) st1.data m') →
          MemCallPost c.rt c.S s1.σ c.ma s1.hm s1.mem s1.tb x' (InRange (c.slot 144) 48) [] R
            st1.data m') →
        Eventually (step1 Host.exe) (BitsOutD c k s L m (hintAt hp i) (.heap ptr) nv sv ndigits)
          st1 := by
      intro x' R cont hQ
      refine hon.memCall_leaf hwf hm1 hrsp2 hww2 hff2 hpc1 ((hH s1.σ s1.hm s1.mem s1.tb).at _)
        (fun hP ↦ ⟨by rw [hrsi1]; exact hP, by rw [hrsi1, hrdi1]; exact hout,
          hon.unwrittenOk hrsp1 hk1 hs1' (fun p hp ↦ (hW1 p hp).2.1) (o := 144) (by decide) hrdi1⟩)
        (ret' := fun x'' eb hm'' m'' ↦ x'' = x' ∧ eb = [] ∧ R hm'' m'')
        (fun m' hq ↦ ⟨x', [], (hQ m' (by
          dsimp only at hq
          rw [hu32, hrsi1, hrdi1] at hq
          exact hq)).ret_mono fun _ _ hR ↦ ⟨rfl, rfl, hR⟩⟩)
        hWc hbaby hstop fun st2 hpc2 x'' eb σ' hm' tb' hon2 hstep2 ⟨hx, heb, hret⟩ hkeep hsv hfr _ ↦ by
          subst hx heb
          exact cont st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr
    -- What every return gives.
    have common : ∀ {x' : Mem GPow} (st2 : MachineState) (σ' : RtState) (hm' : MemHdrs)
        (tb' : Option Hints.GPowHdr),
        On c { s1 with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
        Step c s1 { s1 with σ := σ', mem := x', hm := hm', tb := tb' } [] st.data st2.data →
        KeepsLocals c true st.data st1.data → SavedRegs st1.data st2.data →
        (∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) 48 p →
          st2.data.dmem.get? p = st1.data.dmem.get? p) →
        Step c s { s1 with σ := σ', mem := x', hm := hm', tb := tb' } [] m st2.data ∧
          KeepsLocals c true m st2.data ∧
          WordAt st2.data.dmem (c.slot 96) 8 (hintAt hp i).toNat ∧
          WordAt st2.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
          WordAt st2.data.dmem (c.slot 720) 8 (nv / 2 ^ 64) ∧
          Match (c.env st2.data (hintEx hp i) [5] 0) sHint st2.data ∧
          (c.env st2.data (hintEx hp i) [5] 0).WFRo ∧
          reg st2.data .rbx = BitVec.ofNat 64 sv ∧ reg st2.data .r15 = BitVec.ofNat 64 ndigits := by
      intro x' st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
      have hst2 := Step.trans H.on hon hstep hstep2
      have k2 : ∀ {o w : Nat}, o + 8 ≤ 144 ∨ 192 ≤ o → o + 16 ≤ frameBytes →
          WordAt st.data.dmem (c.slot o) 8 w → WordAt st2.data.dmem (c.slot o) 8 w :=
        fun ho hle hw ↦ wordAt_keep (k1 ho hle hw) fun p hp ↦
          hfr p (hoff ho hle p hp).1 (hoff ho hle p hp).2
      have hb25 : (c.env st2.data (hintEx hp i) [5] 0).regions[5]? = some (hintAt hp i, 40) := rfl
      refine ⟨hst2, kl.trans (hkeep.trans fun p hp ↦ hfr p (E3.local_above hnw hp)
          (local_off144 hnw hp)), k2 (.inl (by decide)) (by decide) w96,
        k2 (.inl (by decide)) (by decide) h112, k2 (.inr (by decide)) (by decide) h720, ?_,
        hon2.env_wf_ro (H.ex_ok hst2 hon2) (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp),
        (hsv.1 .rbx rfl).trans hrbx', (hsv.1 .r15 rfl).trans hr15'⟩
      refine hon2.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
        (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
      intro p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      exact ((hsv.1 .r14 rfl).trans hr14').trans ((eval_ptr hb25 0).trans (BitVec.add_zero _)).symm
    obtain ⟨hS3, hrax0, hr13S, hr15S, hr14S3, hk3⟩ := w2642_leaf
    have hslot148 : c.slot 144 + 4#64 = c.slot 148 := by
      unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
    rcases hhb : heapBase s.mem (s.r.fp + ptr) with e | ⟨kk, y⟩
    · -- `heap_base` failed: its tag, then the error exit.
      have hbb : bitsBase s.mem s.r.fp (.heap ptr) ndigits = .error e := by
        rw [bitsBase_heap_lt _ _ hlt, hhb]
      refine after (x' := heapMem s1.mem (s.r.fp + ptr))
        (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 144) 4 ft ∧ ft ≠ 5 ∧ ft ≠ 2 ^ 32 - 1 ∧
          ft = SegWalk.faultTag e)
        (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr ↦ ?_)
        (fun m' hq ↦ by rw [hs1, hhb] at hq; rw [hs1]; exact hq)
      obtain ⟨hst2, kl2, -, -, -, hm2, hwf2, -, -⟩ := common st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
      obtain ⟨ft, hft, hft5, hftn, htf⟩ := hret
      have hftl : ft < 2 ^ 32 := by have := lt_of_wordAt hft; simpa using this
      have htag : (c.env st2.data (hintEx hp i) [5] 0).load 0 152 4 = BitVec.ofNat 64 ft :=
        E3.slot_load (o := 144) hft
      have hc := errTagC_eval htag hftl
      refine walk_then hpl w2642 hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
        ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨_, hn3, _⟩, _⟩ ↦ ?_,
          fun st3 ⟨_, ⟨_, hn3, _⟩, _⟩ ↦ ?_, trivial⟩
      · obtain ⟨hmem3, hrsp3⟩ := hS3 _ (by simp : w2642.S0 ∈ [w2642.S0, w2642.S1, w2642.S2])
        obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hmem3 hrsp3
        have hrax : (reg st3.data .rax).toNat % 2 ^ 32 = ft := by
          rw [show reg st3.data .rax = _ from hm3.regs .rax _ hrax0]
          show ((c.env st2.data (hintEx hp i) [5] 0).load 0 152 4).toNat % 2 ^ 32 = ft
          rw [htag, E1.toNat_ofNat_lt (by omega)]
          omega
        refine (BitsBase.fault_exit_at (tv := .un .trunc .W32 (.reg .rax)) (ft := ft) hpl hE hbaby
          w7846 heapErr_leaf hon3 hpc3 (fun r ↦ ?_) hftl hft5 (hprog hon3) (.inl rfl) w7866
          (by unfold FaultRet at hFk; exact hFk)).mono fun st hf ↦
            .inr (.inl ⟨e, hbb, EndAt.of_fault H.on hon2 hst2 kl2 ⟨hsame.1, hsame.2.1⟩ hf
              hd3.symm hr3.symm htf⟩)
        show UnOp.apply .trunc .W32 (st3.data.regs.get64 .rax) = _
        apply BitVec.eq_of_toNat_eq
        simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have : ft < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt (a := _ % 2 ^ 32) (by omega), Nat.mod_eq_of_lt this]
        exact hrax
      all_goals
        have h' : ((SBool.cmp .eq .W32 (.load 0 152 4) (.lit 18446744073709551615)).not).eval
          (c.env st2.data (hintEx hp i) [5] 0) = false := hn3
        rw [hc] at h'
        simp at h'
        exact absurd h' hftn
    · -- `Ok k`: `run_at(k, 0, ndigits)`.
      refine after (x' := y)
        (fun _ m' ↦ WordAt m'.dmem (c.slot 144) 4 (2 ^ 32 - 1) ∧
          WordAt m'.dmem (c.slot 144 + 4#64) 4 kk)
        (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr ↦ ?_)
        (fun m' hq ↦ by rw [hs1, hhb] at hq; rw [hs1]; exact hq)
      obtain ⟨hst2, kl2, w96', h112', h720', hm2, hwf2, hrbx2, hr152⟩ :=
        common st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
      obtain ⟨hniche, hk⟩ := hret
      rw [hslot148] at hk
      have hkl : kk < 2 ^ 32 := by have := lt_of_wordAt hk; simpa using this
      set env2 := c.env st2.data (hintEx hp i) [5] 0 with henv2
      have hb25 : env2.regions[5]? = some (hintAt hp i, 40) := rfl
      have htag : env2.load 0 152 4 = BitVec.ofNat 64 (2 ^ 32 - 1) := E3.slot_load (o := 144) hniche
      have hc := errTagC_eval htag (by decide)
      have hkk : env2.load 0 156 4 = BitVec.ofNat 64 kk := E3.slot_load (o := 148) hk
      have hg2 := gtC_eval (add_eval (e1 := .reg .r15) (e2 := .load 0 156 4)
        (show env2.regs .r15 = _ from hr152) hkk) (by omega)
      refine walk_then hpl w2642 hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
        ⟨fun st3 ⟨_, ⟨hn3, _⟩, _⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hg3, _, _⟩, hpc3⟩ ↦ ?_,
          fun st3 ⟨hm3, ⟨hg3, _, _⟩, hpc3⟩ ↦ ?_, trivial⟩
      · have h' : ((SBool.cmp .eq .W32 (.load 0 152 4) (.lit 18446744073709551615)).not).eval
          env2 = true := hn3
        rw [hc] at h'
        simp at h'
      · obtain ⟨hmem3, hrsp3⟩ := hS3 _ (by simp : w2642.S1 ∈ [w2642.S0, w2642.S1, w2642.S2])
        obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hmem3 hrsp3
        have h' : (gtC (.bin .add .W64 (.reg .r15) (.load 0 156 4))).eval env2 = true := hg3
        rw [hg2] at h'
        have hgt : maxCells < ndigits + kk := of_decide_eq_true h'
        have hbb : bitsBase s.mem s.r.fp (.heap ptr) ndigits = .error .outOfMemory := by
          rw [bitsBase_heap_lt _ _ hlt, hhb]
          simp only [show ¬ kk + ndigits ≤ maxCells by omega, ↓reduceIte]
        exact (BitsBase.fault_exit_at (tv := .lit 6) (ft := 6) hpl hE hbaby w7105
          (by have h := oom_leaf; unfold FaultCall at h; exact h) hon3 hpc3 (fun _ ↦ rfl)
          (by decide) (by decide) (hprog hon3) (.inl rfl) w7866
          (by unfold FaultRet at hFk; exact hFk)).mono fun st hf ↦
            .inr (.inl ⟨_, hbb, EndAt.of_fault H.on hon2 hst2 kl2 ⟨hsame.1, hsame.2.1⟩ hf
              hd3.symm hr3.symm⟩)
      · obtain ⟨hmem3, hrsp3⟩ := hS3 _ (by simp : w2642.S2 ∈ [w2642.S0, w2642.S1, w2642.S2])
        obtain ⟨hd3, hr3, hdf3, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hmem3 hrsp3
        have h' : (gtC (.bin .add .W64 (.reg .r15) (.load 0 156 4))).eval env2 = false := hg3
        rw [hg2] at h'
        have hle : kk + ndigits ≤ maxCells := by
          have := Nat.le_of_not_lt (of_decide_eq_false h'); omega
        have hbb : bitsBase s.mem s.r.fp (.heap ptr) ndigits = .ok (kk, y) := by
          rw [bitsBase_heap_lt _ _ hlt, hhb]
          simp only [hle, ↓reduceIte]
        have hI2 : HintInv c s L m (hintAt hp i)
            { s1 with σ := σ', mem := y, hm := hm', tb := tb' } st2.data :=
          ⟨hon2, hst2, kl2, hr, hsame, w96'⟩
        exact .done _ (.inl ⟨kk, y, hbb, hpc3, _, rfl, hI2.quiet H.on hd3 hr3 hdf3,
          (hm3.regs .r14 _ hr14S3).trans ((eval_ptr hb25 0).trans (BitVec.add_zero _)),
          (reg_of_keeps hm3 hk3 (by simp)).trans hrbx2, (hm3.regs .r13 _ hr13S).trans hkk,
          (hm3.regs .r15 _ hr15S).trans
            (load_of_wordAt (Env.base_eq hb25) (H.word_kept hst2 hon2 hF.2.2.1 (by decide))),
          hd3 ▸ h112', hd3 ▸ h720'⟩)

#guard_axioms bits_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
