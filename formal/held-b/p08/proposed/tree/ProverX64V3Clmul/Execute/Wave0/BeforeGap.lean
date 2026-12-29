import Bridge.ProverAsm.Statement.Prove
import Elf.X64.Sym.Lemmas
import ProverAsm.Heavy

/-!
# A contract says nothing of the addresses that the call passes: a counterexample

Not a supplier: this host is no C library. Its function `callee` goes through the entry of `abort`, and `abort` is here one `ret`. So `callee` meets the
strongest contract of a function that does nothing (`callee_spec`), from each state with a readable return address: the run surely returns, and changes only RSP.
But the call steps from a stop entry. So the frozen `Before` (`Guarded`, word for word) does not hold for the same end (`callee_not_guarded`).

P.08's guard says something of each step, also inside `malloc` or `memcpy`. Contracts of the form `Spec` can not give it.
-/

namespace ProverX64V3Clmul.Wave0.BeforeGap

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)

/-- The frozen `Before` of `Return.lean`. -/
def Guarded [Host] (exits : List Int64) (post : MachineState → Prop) (src : MachineState) : Prop :=
  Eventually (fun st next ↦ st.pc ∉ exits ∧ ¬ AtStop st ∧ ¬ AtAllocFailure st ∧ step1 Host.exe st next) post src

def calleeLabel : Label := "callee"

/-- `callee`, one `nop`; then `abort`, one `ret`. -/
def prog : Program := [.label calleeLabel, .nops 1, .label "abort", .instr (.regular .W64 .W64 .ret)]

instance wf : Kraken.WellFormedLayout prog where
  start := 0x1000
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos
  alignSize _ := 0
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- **The host.** -/
instance host : Host where
  prog := prog
  layout := wf.toLayout
  addr_determines_offset _ _ h := Kraken.Program.sizeBefore_eq_of_addrOf_eq prog h

theorem label_at {l : Label} {k : Nat} (h : prog.findIdx? (·.isLabel l) = some k) : Kraken.label! l = Host.addrOf k :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := prog) h)

theorem callee_at : Kraken.label! calleeLabel = Host.addrOf 1 := (label_at (by decide +kernel : _ = some 0)).trans (by decide +kernel)
theorem abort_at : Kraken.label! "abort" = Host.addrOf 3 := (label_at (by decide +kernel : _ = some 2)).trans (by decide +kernel)

/-- The step from `callee`. -/
theorem step_callee {m : MachineData} {Q : MachineState → Prop} : step1 Host.exe ⟨m, Host.addrOf 1⟩ Q ↔ Q ⟨m, Host.addrOf 3⟩ := by
  unfold step1 Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
    (Host.directivesAtAddress_addrOf (k := 1) (d := .nops 1) rfl (by decide +kernel))]
  have e : Host.addrOf 1 + Int64.ofNat (Host.layout.size 1) = Host.addrOf 3 := by decide +kernel
  rw [← e]
  exact Iff.rfl

/-- The step from `abort`, a `ret`. -/
theorem step_abort {m : MachineData} {v : Int} (hv : Mem.loadInt m.dmem (rspOf m) 8 = some v) {Q : MachineState → Prop}
    (h : Q ⟨{ m with regs := m.regs.set64 .rsp (rspOf m + 8#64) }, retOf m⟩) : step1 Host.exe ⟨m, Host.addrOf 3⟩ Q := by
  unfold step1 Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
    (Host.directivesAtAddress_addrOf (k := 3) (d := .instr (.regular .W64 .W64 .ret)) rfl (by decide +kernel))]
  show (MachineData.load m (rspOf m) .W64 fun ra s ↦ .done ⟨{ s with regs := s.regs.set64 .rsp (rspOf m + 8#64) }, .ofBitVec ra⟩).All Q
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access]
  have hv' : Mem.loadInt m.dmem (rspOf m) Width.W64.bytes = some v := hv
  rw [hv']
  have e : retOf m = Int64.ofBitVec (BitVec.ofInt 64 v) := by unfold retOf; rw [hv]; rfl
  rw [e] at h
  exact h

/-- **The contract holds**: the call returns, and only RSP is not as before. -/
theorem callee_spec : Spec (Kraken.label! calleeLabel) (fun m ↦ ∃ v, Mem.loadInt m.dmem (rspOf m) 8 = some v)
    (fun m m' ↦ m' = { m with regs := m.regs.set64 .rsp (rspOf m + 8#64) }) := fun m ⟨v, hv⟩ ↦ by
  rw [callee_at]
  refine .step _ (fun st ↦ st = ⟨m, Host.addrOf 3⟩) (step_callee.2 rfl) fun st hst ↦ ?_
  subst hst
  refine .step _ _ (step_abort hv ?_) fun _ ↦ .done _
  exact ⟨rfl, by simp only [rspOf, NativeRustcX64.Sym.get64_set64_self], rfl⟩

/-- **The guard does not**: with no exit named, and for each end that is not one of the two states before the return. -/
theorem callee_not_guarded {m : MachineData} {post : MachineState → Prop} (h1 : ¬ post ⟨m, Host.addrOf 1⟩) (h3 : ¬ post ⟨m, Host.addrOf 3⟩) :
    ¬ Guarded [] post ⟨m, Kraken.label! calleeLabel⟩ := fun h ↦ by
  rw [callee_at] at h
  unfold Guarded at h
  cases h with
  | done _ hp => exact h1 hp
  | step _ mid hs hm =>
    cases hm _ (step_callee.1 hs.2.2.2) with
    | done _ hp => exact h3 hp
    | step _ _ hs' _ => exact hs'.2.1 ⟨"abort", by decide +kernel, abort_at.symm⟩

/-- The memory with the return address 0 on the stack. -/
def m0 : MachineData := { dmem := (List.range 8).foldl (fun d i ↦ d.insert (BitVec.ofNat 64 (0x2000 + i)) 0) ∅, regs := ({} : MachineData).regs.set64 .rsp 0x2000#64 }

/-- **The gap is not empty**: from `m0` the contract's end is reached for certain, and `Before` fails for the same end. -/
theorem gap : let returned := fun st : MachineState ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64
    Eventually (step1 Host.exe) returned ⟨m0, Kraken.label! calleeLabel⟩ ∧ ¬ Guarded [] returned ⟨m0, Kraken.label! calleeLabel⟩ := by
  have hv : Mem.loadInt m0.dmem (rspOf m0) 8 = some 0 := by decide +kernel
  have hr : retOf m0 = 0 := by unfold retOf; rw [hv]; rfl
  refine ⟨(callee_spec m0 ⟨0, hv⟩).mono fun _ h ↦ ⟨h.1, h.2.1⟩, callee_not_guarded (fun h ↦ ?_) fun h ↦ ?_⟩
  · exact absurd (h.1.trans hr) (by decide +kernel)
  · exact absurd (h.1.trans hr) (by decide +kernel)

end ProverX64V3Clmul.Wave0.BeforeGap

#guard_axioms ProverX64V3Clmul.Wave0.BeforeGap.callee_spec
#guard_axioms ProverX64V3Clmul.Wave0.BeforeGap.callee_not_guarded
#guard_axioms ProverX64V3Clmul.Wave0.BeforeGap.gap
