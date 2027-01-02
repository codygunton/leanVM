module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.S4.Facts
public import ProverAsm.Layout.X64.Build.S4.Walks

/-!
# The tables' fills (S4) (x86-64): a walk from one of its cuts

`walk_step`: from a cut whose walk passes `chkG`, the run is at an edge or a call with what the check says
of it. `call_pc`: the state at a call.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

variable [Host] {cd : Nat} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **An edge of a walk** to the target `tg`, no ghost below `n` given. -/
structure EdgeAt (n : Nat) (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) (cd : Nat) (lf : Leaf) (tg : Tgt)
    (st1 : MachineState) : Prop where
  hm : Match (A.envAt cd g d) lf.S st1.data
  conds : AllOf (fun p : SBool × Bool ↦ p.1.eval (A.envAt cd g d) = p.2) lf.conds
  pc : st1.pc = Host.addrOf (cd + tg.e.B.i)
  ok : edgeT A limF tg lf.S = true
  regs : tg.e.B.rs.length ≤ pB (σB tg.e lf.S) (exOf tg.e.res tg.e.resM) A tg.e.B
  old : ∀ q ∈ σB tg.e lf.S, n ≤ q.1
  writes : writesWithin lf.S limF = true

/-- **A call of a walk**, back at the target `tg`. -/
structure CallAt (n : Nat) (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) (cd : Nat) (lf : Leaf) (tg : Tgt)
    (l : Label) (st1 : MachineState) : Prop where
  hl : lf.Holds (A.envAt cd g d) cd st1
  stop : lf.stop = .call l tg.e.B.i
  lab : tg.e.call = some l
  ok : callT A limF tg lf.S = true
  regs : tg.e.B.rs.length ≤ pB (σB tg.e lf.S) (exOf tg.e.res tg.e.resM) A tg.e.B
  old : ∀ q ∈ σB tg.e lf.S, n ≤ q.1
  writes : writesWithin lf.S limF = true

omit [Host] in
/-- A target is no stop. -/
theorem tgtF_cut {i : Nat} {tg : Tgt} (h : tgtF i = some tg) : stopSites.contains i = false := by
  unfold tgtF at h
  split at h <;> first | decide | cases h

omit [Host] in
theorem tgtT_cut {k i : Nat} {tg : Tgt} (h : tgtT k i = some tg) : stopSites.contains i = false := by
  unfold tgtT at h
  split at h <;> first | decide | cases h

/-- **A walk of S4 from `A`.** -/
theorem walk_step (hp : PlacedBut 2656 code cd) (hA : AtT cd m0 A P g st) {n : Nat} {tgt : Nat → Option Tgt}
    {rf : List (SBool × Bool) → Bool} {ed cl : Nat → Leaf → Bool}
    (hcut : ∀ {i tg}, tgt i = some tg → stopSites.contains i = false)
    (hw : walkT A cutsS4 limF true tgt (chkG n A tgt rf ed cl) A.i A.S = true) {R : MachineState → Prop}
    (hrf : ∀ cs, rf cs = true → CondsOk (A.envAt cd g st.data) cs → False)
    (he : ∀ lf tg s, tgt tg.e.B.i = some tg → EdgeAt n A g st.data cd lf tg s → ed tg.e.B.i lf = true →
    Eventually (step1 Host.exe) R s)
    (hc : ∀ lf tg l s, tgt tg.e.B.i = some tg → CallAt n A g st.data cd lf tg l s → cl tg.e.B.i lf = true →
    Eventually (step1 Host.exe) R s)
    (hi : A.i ∉ near2656 := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) R st := by
  refine AtT.walkB (hi := hi) hp hA hw hA.pc hA.m fun lf hk hlf s hl ↦ ?_
  unfold chkG at hk
  simp only [Bool.and_eq_true] at hk
  obtain ⟨ho, hk⟩ := hk
  have go : isStop lf = false → writesWithin lf.S limF = true ∧ (match lf.stop with
      | .at i => ed i lf
      | .call _ i => cl i lf
      | _ => false) = true := fun h ↦ by
    rw [h] at hk
    exact Bool.and_eq_true_iff.1 hk
  rcases hlf with ⟨i, hs, hi, -, -⟩ | ⟨tg, hs, ht, hok⟩ | ⟨tg, l, hs, -, ht, hcall, hok⟩
  · rw [show isStop lf = true by unfold isStop; rw [hs]; exact List.contains_iff_mem.mpr hi] at hk
    exact (hrf _ hk hl.2.1).elim
  · obtain ⟨o1, o2⟩ := oldTo_spec ho (.inl hs) ht
    obtain ⟨hwr, hk⟩ := go (by unfold isStop; rw [hs]; exact hcut ht)
    rw [hs] at hk
    obtain ⟨hm, hcs, hpc⟩ := hl
    rw [hs] at hpc
    exact he lf tg s ht ⟨hm, hcs, hpc, hok, o1, o2, hwr⟩ hk
  · obtain ⟨hwr, hk⟩ := go (by unfold isStop; rcases hs with hs | hs <;> rw [hs])
    rcases hs with hs | hs
    · obtain ⟨o1, o2⟩ := oldTo_spec ho (.inr (.inl ⟨_, hs⟩)) ht
      rw [hs] at hk
      exact hc lf tg l s ht ⟨hl, hs, hcall, hok, o1, o2, hwr⟩ hk
    · rw [hs] at hk
      cases hk

/-- The state at a call. -/
theorem CallAt.pc {n : Nat} {lf : Leaf} {tg : Tgt} {l : Label} {d : MachineData} (C : CallAt n A g d cd lf tg l st1) :
    Stop.Ok (A.envAt cd g d) cd st1 (.call l tg.e.B.i) := by
  have := C.hl.2.2
  rw [C.stop] at this
  exact this

theorem CallAt.args {n : Nat} {lf : Leaf} {tg : Tgt} {l : Label} {d : MachineData} (C : CallAt n A g d cd lf tg l st1)
    {v : Sym} (h : argOk lf v = true) :
    lf.S.reg .rsp = some (.ptr 0 0) ∧ reg st1.data .rdi = v.eval (A.envAt cd g d) := by
  unfold argOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, C.hl.1.regs _ _ h.2⟩

end

#guard_axioms walk_step

end ProverAsm.Layout.X64.Build.S4
