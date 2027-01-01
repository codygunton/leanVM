import ProverX64V3Clmul.Pool.FinishCall.CountPass
import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Heavy

/-!
# C6.04: the count pass of `segments::finish`

The landed `count_pass` has the totals as the scan function of the pass and words modulo `2 ^ 32`. The statement here has them as sums of the counts at the start, with no wrap.

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.FinishCall (FinG)

/-- **C6.04: the PC counts.** From the head of the count pass (3847) the run reaches its end (4567), on the pooled path or inline, or an allocation failed (`AllocAbort`). Then, for each PC, the word of part `i` holds the count before this part: the total
at the start and the counts of the parts before `i`. The total holds the sum of all. Repeated PCs, zero counts and a short last task are included.

The sums are below `2 ^ 32` by premise: the code adds 32-bit words. -/
def FinishPcCounts [Host] (F : FinG) (rt : Runtime) (k kc : Nat)
    (rs : BitVec 64) (st : MachineState) : Prop :=
  Placed SegmentsRun.code k → Placed FinishClosure2Closure0.code kc →
  RustAllocSpec rt F.Sa → ClaimDrains rt F.Sd F.cell F.off →
  56 ≤ F.Sd → rt.budget ≤ F.Sd → F.PassCtx rt → F.CntIn rs →
  st.pc = Host.addrOf (k + 3847) → reg st.data .rsp = F.R → st.data.df = false → st.data.dmem = F.d →
  let initial := fun pc ↦ wordOf F.d (F.tot + BitVec.ofNat 64 (4 * pc)) 4
  let before := fun pc n ↦ initial pc +
    ((List.range n).map fun i ↦ wordOf F.d (F.seg i + BitVec.ofNat 64 (4 * pc)) 4).sum
  (∀ pc < F.P, before pc F.L < 2 ^ 32) →
  Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨
    (out.pc = Host.addrOf (k + 4567) ∧ reg out.data .rsp = F.R ∧ reg out.data .rax = F.it ∧
      out.data.df = false ∧ (∃ σ l b, F.CntOut rt F.σ F.lines F.d σ l out.data.dmem b) ∧
      ∀ pc < F.P, WordAt out.data.dmem (F.tot + BitVec.ofNat 64 (4 * pc)) 4 (before pc F.L) ∧
        ∀ i < F.L, WordAt out.data.dmem (F.seg i + BitVec.ofNat 64 (4 * pc)) 4 (before pc i))) st

theorem FinishPcCounts_holds [Host] {F rt k kc rs st} : FinishPcCounts F rt k kc rs st := by
  intro hp hc ha hd h56 hb hx hi hpc hr hdf hm
  have h := ProverX64V3Clmul.Pool.FinishCall.FinG.count_pass (Stp := AllocAbort) hp hc ha hd h56 hb hx hi hpc hr hdf hm
  intro initial before hlt
  refine h.mono fun out h ↦ h.imp_right fun ⟨h1, h2, h3, h4, σ, l, b, h5, _⟩ ↦ ⟨h1, h2, h3, h4, ⟨σ, l, b, h5⟩, ?_⟩
  have hbe : ∀ pc n, before pc n = ProverX64V3Clmul.Pool.FinishCounts.pre F.tot F.seg pc F.d n := fun pc n ↦ by
    simp [before, initial, ProverX64V3Clmul.Pool.FinishCounts.pre, ProverX64V3Clmul.Pool.FinishCounts.csum_eq, countAddr]
  have hmono : ∀ pc i, i ≤ F.L → before pc i ≤ before pc F.L := fun pc i hi ↦ by
    rw [hbe, hbe, ← Nat.add_sub_cancel' hi, ProverX64V3Clmul.Pool.FinishCounts.pre_add]
    exact Nat.le_add_right _ _
  intro pc hpc'
  refine ⟨?_, fun i hi' ↦ ?_⟩
  · have := h5.counts pc hpc' 0 (Nat.succ_pos _)
    rwa [ProverX64V3Clmul.Pool.FinishCounts.slotNew_zero, ← hbe, Nat.mod_eq_of_lt (hlt pc hpc')] at this
  · have := h5.counts pc hpc' (i + 1) (Nat.succ_lt_succ hi')
    rwa [ProverX64V3Clmul.Pool.FinishCounts.slotNew_succ _ _ _ _ hi', ← hbe, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hmono pc i hi'.le) (hlt pc hpc'))] at this

#guard_axioms FinishPcCounts_holds

end Deployment.C6.Target
