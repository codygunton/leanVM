module

public import ProverAsm.Bus.X64.Balance.Leaves.Site
public import ProverAsm.Bus.X64.Balance.Kept
import ProverAsm.Heavy

/-!
# What the calls of `leaf::prove_balance` only read

- `roRs`: the constants, the `tls_index`es and the jobs' vtables; `AtEntry.ro`: no code of the call writes them, and the pool and its threads do not use them (`RoAt`).
- `AtEntry.taskOff`: where the thread's `IN_TASK` is.
- `AtEntry.inputRo`: the inputs are only read.
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (proverStateBytes)

@[expose] public section

/-- The constants and the two `tls_index`es that the function and its callees read. -/
def constRs [Kraken.Labels] : List (BitVec 64 × Nat) := tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata

/-- **What the call only reads**, besides its inputs: the constants, the `tls_index`es, the jobs' vtables. -/
def roRs [Kraken.Labels] : List (BitVec 64 × Nat) := constRs ++ vtableRegions (dispatchVtables (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables))

end

public section

section
variable [Kraken.Labels] {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData} {ts ts' rw : List (BitVec 64 × Nat)}

theorem roAt_append (h : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (h' : RoAt S σ T pool wp tb cell sc blocks ps m0 ts') : RoAt S σ T pool wp tb cell sc blocks ps m0 (ts ++ ts') :=
  ⟨fun r hr ↦ (List.mem_append.mp hr).elim (h.map r) (h'.map r), fun r hr ↦ (List.mem_append.mp hr).elim (h.off r) (h'.off r), fun q hq ↦ (inRegions_app.mp hq).elim (h.free q) (h'.free q)⟩

/-- **Read-only regions from a contract's clauses on them.** -/
theorem roAt_of (hr : RegionsRo σ m0 S rw ts) (hs : RodataSafe σ pool wp T m0.dmem ts) (hc : ScratchPre T sc ts) (hb : ∀ r ∈ (ps, proverStateBytes) :: blocks, r ∈ rw)
    (ho : ∀ q, InRegions ts q → ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q) ∧ q ≠ tb + addrOf inTaskDtpoffLabel) : RoAt S σ T pool wp tb cell sc blocks ps m0 ts := by
  refine ⟨fun r h ↦ (hs r h).1, fun r h ↦ ⟨(hr.2.1 r h).1, (hr.2.1 r h).2.2⟩, fun q hq ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_, ho q hq⟩⟩
  · obtain ⟨r, h, hin⟩ := hq
    have := ((hs r h).2 _ hin).1
    rw [BarFix.at_off] at this
    exact this hx
  · rcases inRegions_app.mp hx with hx | ⟨b, hb', hin'⟩
    · exact hc q hx hq
    · obtain ⟨r, h, hin⟩ := hq
      exact not_both_of_apart (hr.2.2 r h b (hb b hb')) (hr.2.1 r h).1.1 (hr.1.1 b (hb b hb')).1.1 hin hin'

end

variable [Kraken.Labels] {c : Call} {q : BitVec 64}

omit [Kraken.Labels] in
theorem regs_sub : ∀ r ∈ (balancePs c.m0, proverStateBytes) :: c.a.ps.heap.blocks, r ∈ (reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0) := fun _ hr ↦ List.mem_cons_of_mem _ hr

/-- **What the call only reads is off all writes, and off the pool and its threads.** -/
theorem roAt_entry (h : AtEntry c) : RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 roRs := by
  obtain ⟨-, -, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, hrs, hsc, -, ⟨-, -, -, hsh, -, -⟩, -, -, -, -, -, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsc hsh
  refine roAt_append (RoAt.sub (ts := tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), ProverAsm.Contract.Bus.jumpTableRegion ProverAsm.Contract.Bus.pushTermsJT ProverAsm.Contract.Bus.pushTermsArms, ProverAsm.Contract.Bus.jumpTableRegion ProverAsm.Contract.Bus.accumulateFormJT ProverAsm.Contract.Bus.accumulateFormArms])
    (roAt_of hro hrs (fun q h1 h2 ↦ hsc q h1 (inRegions_app.mpr (.inr h2))) (fun r hr ↦ List.mem_append_left _ (List.mem_cons_of_mem _ (regs_sub r hr))) fun q hq ↦ ⟨fun hx ↦ ?_, ?_⟩)
    fun r hr ↦ List.mem_append_left _ hr) (roAt_of h.call.vtables.1 h.call.vtables.2.1 h.call.vtables.2.2 (fun r hr ↦ List.mem_cons_of_mem _ (regs_sub r hr)) fun q hq ↦ h.call.vtablesOff q hq)
  · exact (hsh q hx).2.2.2 (inRegions_app.mpr (.inr (inRegions_app.mpr (.inr hq))))
  · rintro rfl
    obtain ⟨r, hr, hin⟩ := hq
    have htask : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
    exact not_both_of_apart (hro.2.2 r hr _ htask) (hro.2.1 r hr).1.1 (hro.1.1 _ htask).1.1 hin (inRange_self (show 0 < 1 by decide))

/-- **Where `IN_TASK` is.** -/
theorem taskOff_entry (h : AtEntry c) : TaskOff c.T c.pool c.wp c.tb c.cell c.m0 := by
  obtain ⟨-, -, hrt, hready, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -, -, -, ⟨-, -, -, hsh, hth, -⟩, -, -, -, -, -, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsh hth
  have htask : (c.tb + addrOf inTaskDtpoffLabel, 1) ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hin : InRange (c.tb + addrOf inTaskDtpoffLabel) 1 (c.tb + addrOf inTaskDtpoffLabel) := inRange_self (by decide)
  refine ⟨fun hx ↦ (hsh _ (.inl hx)).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_left _ htask, hin⟩)), (hro.1.1 _ htask).2.2, fun hT hx ↦ ?_, ?_⟩
  · have hr := (hth hT _ hx).2.2.2.2 _ (List.mem_append_left _ htask) hin
    exact not_both_of_apart (hro.2.2 _ hr _ htask) (hro.1.1 _ htask).1.1 (hro.1.1 _ htask).1.1 hin hin
  · exact h.call.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1

/-- **The inputs are only read.** -/
theorem input_ro (h : AtEntry c) (hq : c.a.inputs q) : RoByte c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 q := by
  obtain ⟨h1, h2, h3, h4⟩ := h.call.inputs.apart q hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hin⟩ := h.call.pre
  obtain ⟨hp, ht⟩ := h.call.inputsOff q hq
  exact ⟨h4, h3, h.call.inputsGot q hq, h2, fun hx ↦ (inRegions_app.mp hx).elim (hin q hq).2.2.1 fun ⟨r, hr, hx⟩ ↦ h1 ⟨r, List.mem_cons_of_mem _ (regs_sub r hr), hx⟩, hp, ht⟩

end

#guard_axioms roAt_entry
#guard_axioms taskOff_entry

end ProverAsm.Bus.X64.Balance.Leaves
