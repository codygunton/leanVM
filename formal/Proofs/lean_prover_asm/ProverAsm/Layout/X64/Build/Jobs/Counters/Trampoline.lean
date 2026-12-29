module

public import ProverAsm.Layout.X64.Build.Jobs.Counters.Slot
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# The bytecode counters' trampoline is a confined walk (x86-64)

`counters_run`: `parallel::fill`'s closure for `layout::build`'s bytecode counters (`Closure5Closure3Closure0.code`),
placed at
`k`, with `S ≥ 48` bytes of stack (its five pushes and the slot a panic's call pushes its return address to), is a
confined walk
(`ClaimRunIn`) of the job (`countersJob`): on every claim, from a state with `CountersInv32` and its stack apart from
the
job's bytes,
each step reads only what the job's invariant states (`countersReads`), the claim's slots and its stack, and writes only
the slots and
its stack. It writes slot `i` of each of the claim's chunks as `gpow[bytecode_count[i]]` (`wordsEff`) and returns. It
cannot panic: the indices are in bounds (`CountersBound`).

The run: the entry (`wEntry`: the pushes, then the first task's head, `At` and `Ctx`), the tasks
(`tasks`: `task_head`, then `slots`), the `ret` (`ret_post`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.Counters

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Witness.Closure5Closure3Closure0
open ProverX64V3Clmul.Pool.Fixups (load_eval wordAt_lt apart_of_bytes wordAt_of_write memIn)
open ProverX64V3Clmul.Pool.GPowers (ult_ofNat)
open ProverAsm.Runtime (WordAt Claim scratch scratchRet ClaimRunIn EnvIn walk_thenIn roIn)
open ProverAsm.Contract.Layout LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

variable {m : MachineData} {y : CountersEnv} {w n : Nat} {gpow : Array K} {bc : Array Nat} {S : Nat}

/-! ## The frame -/

/-- The frame, from the precondition's stack of `S ≥ 48` bytes: mapped, not wrapping, its bytes
the stack's or the return address's. -/
theorem frame_of (hS : 48 ≤ S) (hst : StackOk m S) :
    Mapped m.dmem (stackBelow m 48) 56 ∧ NoWrap (stackBelow m 48) 56 ∧
      ∀ p, InFrame m p → scratchRet m S p := by
  have h48 : 48 ≤ (rspOf m).toNat := by have := hst.1; omega
  have hb := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) h48
  have hbS := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) (F := S) hst.1
  have hnw : NoWrap (stackBelow m 48) 56 := by
    unfold NoWrap; rw [hb]; have := hst.2.1; omega
  refine ⟨fun i hi ↦ ?_, hnw, fun p hp ↦ ?_⟩
  · have := hst.2.2 (S - 48 + i) (by omega)
    rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl] at this
    have he : stackBelow m 48 + BitVec.ofNat 64 i = stackBelow m S + BitVec.ofNat 64 (S - 48 + i) := by
      have := hst.1
      have := hst.2.1
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hb, hbS]
      omega
    rw [he]
    exact this
  · unfold InFrame at hp
    rw [inRange_iff hnw, hb] at hp
    unfold scratchRet
    have := hst.1
    have := hst.2.1
    rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl,
      inRange_iff (show NoWrap (stackBelow m S) (S + 8) by unfold NoWrap; rw [hbS]; omega), hbS]
    omega

/-- **A leaf writes only the frame within `[lo, hi)`**: memory outside the frame and the frame
outside `[lo, hi)` are as before. -/
theorem frame_keep [Kraken.Labels] {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S' : SState}
    (hwf : (cenv m st rs ro vars ret).WFRo) (hm : Match (cenv m st rs ro vars ret) S' st')
    (hnf : NoWrap (stackBelow m 48) 56) {lo hi : Nat} (hb56 : hi ≤ 56) (hb : memIn S' lo hi = true) :
    (∀ p, ¬ InFrame m p → st'.dmem.get? p = st.dmem.get? p) ∧
      (∀ i, i < 56 → (i < lo ∨ hi ≤ i) → st'.dmem.get? (fr m i) = st.dmem.get? (fr m i)) := by
  have hw : ∀ w ∈ S'.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi := fun w hw ↦ by
    have := List.all_eq_true.mp hb w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hr0 : ∀ (bb : BitVec 64) sz, (cenv m st rs ro vars ret).regions[0]? = some (bb, sz) →
      bb = stackBelow m 48 ∧ sz = 56 := fun bb sz h ↦ by
    simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  unfold NoWrap at hnf
  refine ⟨fun p hp ↦ hm.get?_mem0_ro hwf fun ⟨w, hwm, bb, sz, hbs, h1, h2⟩ ↦ hp ?_,
    fun i hi1 hi2 ↦ hm.get?_mem0_ro hwf fun ⟨w, hwm, bb, sz, hbs, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨hwr, -, hwb⟩ := hw w hwm
    rw [hwr] at hbs
    obtain ⟨rfl, rfl⟩ := hr0 _ _ hbs
    unfold InFrame
    rw [inRange_iff hnf]
    omega
  · obtain ⟨hwr, hwl, hwb⟩ := hw w hwm
    rw [hwr] at hbs
    obtain ⟨rfl, rfl⟩ := hr0 _ _ hbs
    simp only [fr] at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

variable [Host] {k : Nat} {De : DataMem} {Rd Wr : BitVec 64 → Prop}

/-! ## The tasks -/

/-- **The claim's tasks from `t` on**: the `ret` (`RetPost`). -/
theorem tasks (hp : Placed code k) (hC : Ctx m y w n gpow bc S De) {c : Claim} (hI : Within Rd Wr m y w n gpow bc c)
    (hstop : c.stop ≤ (n + w - 1) / w) :
    ∀ N t (st : MachineState), c.stop - t = N + 1 → c.start ≤ t → st.pc = Host.addrOf (k + 21) →
      At m y w n gpow bc De c t (t * w) st.data →
      Eventually (step1Acc Rd Wr Host.exe) (RetPost m y w n gpow bc S c) st
  | N, t, st, hN, hcs, hpc, h => by
    have hw0 : 0 < w := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hw0, -⟩ := hC.inv
      exact hw0
    have htw : t * w < n := mul_lt_of_lt_tasks hw0 (by omega)
    refine Eventually.bindR (task_head hp hC hI (by omega) hpc h) fun st1 ⟨hpc1, hS1⟩ ↦ ?_
    refine Eventually.bindR (slots hp hC hI hcs (by omega) hstop (min w (n - t * w) - 1) 0 st1 (by omega)
      hpc1 hS1) fun st2 h2 ↦ ?_
    unfold SlotEnd at h2
    rcases h2 with h2 | ⟨hpc2, hlt, h2⟩
    · exact .done _ h2
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      exact tasks hp hC hI hstop N' (t + 1) st2 (by omega) (by omega) hpc2 h2

/-! ## A claim -/

/-- **The trampoline on a claim**: from its entry with the job's invariant and `S ≥ 48` bytes of
stack apart from the job's bytes, the `ret` with the claim's slots written (`RetPost`). -/
theorem trampoline_run (hp : Placed code k) (hS : 48 ≤ S) {c : Claim} (hc : c.start < c.stop)
    (hcn : c.stop ≤ (n + w - 1) / w) {m : MachineData} (hrdi : reg m .rdi = y.data)
    (hrsi : (reg m .rsi).toNat = c.start) (hrdx : (reg m .rdx).toNat = c.stop) (hst : StackOk m S)
    (hJ : ∀ p, scratchRet m S p → ¬ CountersJ y n gpow bc p) (hinv : CountersInv32 y w n gpow bc m.dmem)
    (hb : CountersBound n gpow bc)
    (hI : Within Rd Wr m y w n gpow bc c) :
    Eventually (step1Acc Rd Wr Host.exe) (RetPost m y w n gpow bc S c)
      ⟨m, Kraken.label! countersTrampoline⟩ := by
  have hentry : Kraken.label! countersTrampoline = Host.addrOf (k + 0) := hp.label (j := 0) (by rfl)
  obtain ⟨hfm, hnf, hfs⟩ := frame_of hS hst
  have hapart : ∀ p, CountersJ y n gpow bc p → ¬ InFrame m p := fun p hj hf ↦ hJ p (hfs p hf) hj
  obtain ⟨h0, -, -, -, -, -, -, -, -, -, -, hw0, -⟩ := id hinv
  have mdata : (y.data, 8) ∈ countersReads y gpow bc := List.mem_cons_self
  have hdJ : ∀ i < 8, CountersJ y n gpow bc (y.data + BitVec.ofNat 64 i) := fun i hi ↦
    countersJ_of_reads ⟨_, mdata, ProverAsm.Runtime.inRange_add_ofNat (n := 8) _ hi (by decide)⟩
  have hdnw : NoWrap y.data 8 := inv_readNoWrap hinv mdata
  let env := cenv m m [(y.data, 8)] [1]
  have hwf : env.WFRo := cenv_wf hfm hnf
    (by simpa using ⟨h0.1, hdnw, apart_of_bytes hnf (by decide) (by decide) fun i hi hin ↦ hapart _ (hdJ i hi) hin⟩)
    fun r r' h1 _ hne h1' _ _ he he' ↦ by
      have := (List.getElem?_eq_some_iff.mp he).1
      have := (List.getElem?_eq_some_iff.mp he').1
      simp only [List.length_cons, List.length_nil] at *
      omega
  have hm : Match env entryS m :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩
      ⟨by
        show rspOf m = stackBelow m 48 + BitVec.ofInt 64 48
        rw [stackBelow, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, BitVec.sub_add_cancel],
        cenv_ptr (r := 0) rfl (by show reg m .rdi = _; rw [hrdi]; exact (BitVec.add_zero _).symm),
        trivial⟩ trivial trivial trivial
  have hrsi' : reg m .rsi = BitVec.ofNat 64 c.start := ofNat_of_toNat hrsi
  have hrdx' : reg m .rdx = BitVec.ofNat 64 c.stop := ofNat_of_toNat hrdx
  have hcnw : NoWrap y.base (8 * n) := ((inv_out hinv).1 y.base (List.mem_singleton_self _)).2
  have hstop64 : c.stop < 2 ^ 64 := by
    have := tasks_le (n := n) hw0; unfold NoWrap at hcnw; omega
  have hcDone : cDone.eval env = false := by
    simp only [cDone, SBool.eval, Sym.eval]
    change (!CmpOp.apply .ult .W64 (reg m .rsi) (reg m .rdx)) = false
    rw [hrsi', hrdx', ult_ofNat (by omega) hstop64]
    simp [hc]
  rw [hentry]
  refine walk_thenIn hp wEntry_eq hwf (cenv_in hI ⟨roIn (by decide) fun i hi ↦
      hI.reads _ ⟨_, mdata, ProverAsm.Runtime.inRange_add_ofNat (n := 8) _ hi (by decide)⟩, trivial⟩) (by
          simp [AllOf, Stop.RetOk]) rfl hm
    ⟨fun _ ⟨_, hc0, _⟩ ↦ absurd (hc0.1.symm.trans hcDone) (by decide),
      fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hrsp1, hrbx1, hrcx1, hr111, hr141, hk1, hmem1⟩ := wEntry_S1
  have hmemIn : memIn wEntry.S1 8 48 = true := by rw [memIn, hmem1]; decide
  obtain ⟨hout1, hfr1⟩ := frame_keep hwf hm1 hnf (by decide) hmemIn
  have hr0 : env.regions[0]? = some (stackBelow m 48, 56) := rfl
  have hC : Ctx m y w n gpow bc S st1.data.dmem := by
    refine ⟨hnf, hapart, fun j hj ↦ ?_, fun x hx ↦ ?_, hS, hst, hJ, hinv, hb⟩
    · have := hfr1 (48 + j) (by omega) (.inr (by omega))
      simp only [fr] at this
      rwa [ProverX64V3Clmul.Calib.frame_add] at this
    · simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact wordAt_of_write hm1 hr0 (by decide) (fun i hi ↦ by
            rw [hmem1]; interval_cases i <;> rfl)
          (by simp only [Sym.eval]; exact ofNat_of_toNat rfl) (BitVec.isLt _) (by decide)
  have hk1' : ∀ r ∈ [Reg64.rsi, .rbp], reg st1.data r = reg m r := fun r hr ↦ reg_keep hm1 hk1 hr
  have hA : At m y w n gpow bc st1.data.dmem c c.start (c.start * w) st1.data := by
    refine ⟨leaf_rsp hm1 hrsp1, leaf_frame hm1 hwf hfm, fun _ _ _ ↦ rfl, fun q hq ↦ ?_,
      by have := mul_lt_of_lt_tasks hw0 (show c.start < (n + w - 1) / w by omega); omega,
      hm1.kept_ro hwf, hm1.df, ?_, ?_, ?_, (hm1.regs .rcx _ hrcx1).trans hrdx',
      (hk1' .rsi (by simp)).trans hrsi', hk1' .rbp (by simp)⟩
    · rw [hout1 q hq, ite_eq_right fun h ↦ by have := h.2; have := h.2.2; omega]
    · refine (hm1.regs .rbx _ hrbx1).trans ?_
      show BinOp.apply .mul .W64 (reg m .rsi) (BitVec.ofNat 64 8) = _
      rw [hrsi', mul_apply', Nat.mul_comm]
    · refine (hm1.regs .r14 _ hr141).trans ?_
      show UnOp.apply .neg .W64 (reg m .rsi) = _
      rw [hrsi']
      simp only [UnOp.apply, low_W64, ext_W64]
    · refine (hm1.regs .r11 _ hr111).trans ?_
      exact load_ptr (by rw [cenv_base (r := 0) rfl, BitVec.add_zero]; exact h0)
  exact tasks hp hC hI hcn (c.stop - c.start - 1) c.start st1 (by omega) le_rfl hpc1 hA

/-- **The bytecode counters' trampoline is a confined walk**: placed at `k`, with a stack of `S ≥ 48` bytes, its code
reads only
`countersReads`, the claim's slots and its stack, and writes only the slots and its stack; it returns with the claim's
slots written, `gpow[bytecode_count[i]]`. The indices are in bounds (`CountersBound`), so it never stops. -/
theorem counters_run (hp : Placed code k) (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (hS : 48 ≤ S) (y : CountersEnv)
    (vt : BitVec 64)
    (w n : Nat) (gpow : Array K) (bc : Array Nat) (cell : BitVec 64) (hb : CountersBound n gpow bc)
    (stop : MachineState → Prop) :
    ClaimRunIn rt S T (countersJob y.data vt w n) cell (CountersInv32 y w n gpow bc) (CountersJ y n gpow bc)
      (wordsEff [y.base] w n (cval gpow bc)) (wordsW [y.base] w n) (fun _ ↦ InRegions (countersReads y gpow bc)) stop :=
          by
  intro c ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  refine Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) ?_
  refine (trampoline_run hp hS hc hcn hrdi hrsi hrdx hst hJ hinv hb ⟨fun i hi ↦ ?_, fun _ h ↦ .inl h, fun _ h ↦
      ⟨.inr (.inl h), .inl h⟩⟩).monoR
    fun st ⟨h1, h2, h3, h4, h5⟩ ↦ .inl ⟨h1, h2, h3, h4, h5.trans hdf⟩
  have h := ProverAsm.Runtime.frame_scratchRet hst hS (show 56 ≤ 48 + 8 by decide) i hi
  exact ⟨.inr (.inr h), .inr h⟩

end

#guard_axioms counters_run

end ProverAsm.Layout.X64.Build.Jobs.Counters
