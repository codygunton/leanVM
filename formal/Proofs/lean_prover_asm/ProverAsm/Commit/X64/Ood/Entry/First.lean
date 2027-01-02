module

public import ProverAsm.Commit.X64.Ood.Entry.Producer
public import ProverX64V3Clmul.Runtime.WalkShut
import ProverAsm.Heavy

/-!
# `ood_sample`'s start is reached for the first time (x86-64)

**`ood_entry_first`**: `ood_entry`, and no state before the end is at 3677. The place is inside `prove_execution`, so the theorem can not be taken at the host with data at 3677: there the function is not placed. But its own walk stops at 3677 (`walks_shut`), and `add_root` is another function.
The one premise that is new: `add_root`'s contract at that host. So no walk is made again.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (VecHdr AddRootSpec addRootStack)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.DispKit (FirstAt firstAt_iff walks_shut badIn_one ShutAt)

public section

section
variable [H : Host] {rt : Runtime} {S Sx : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64} {m0 m1 : MachineData} {k : Nat}

omit H in
private theorem cut_instr : ∃ i, ProverX64V3Clmul.Prove.CpuProveExecution.code[3677]? = some (.instr i) := by
  have h : (match ProverX64V3Clmul.Prove.CpuProveExecution.code[3677]? with | some (Kraken.Directive.instr _) => true | _ => false) = true := by decide +kernel
  split at h
  · next i e => exact ⟨i, e⟩
  · cases h

/-- **From 3673 to the first arrival at 3677**, with `OodPre` there, or to a stop. -/
theorem ood_entry_first (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hAR : @AddRootSpec (H.mask (AtBad (· = Host.addrOf (k + 3677)))) rt Sx)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1)
    (hdf : m1.df = false) (hbase : m1.fsBase = Host.tp) :
    FirstAt (· = Host.addrOf (k + 3677)) (fun s ↦ (s.pc = Host.addrOf (k + 3677) ∧ AtOod rt S T pool wp cell sc msg sponge proof m0 s.data) ∨ AtStop s) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  obtain ⟨i, hi⟩ := cut_instr
  have hd : Host.prog[k + 3677]? = some (.instr i) := by
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hi
    exact (List.isInfixAt_iff_getElem?.1 hp.1 3677 hl).trans (congrArg some e)
  have hz : 0 < Host.layout.size (k + 3677) := by
    simp only [Kraken.Layout.size, hd]
    exact Host.layout.instrSize_pos _
  have hW : Walks (ProverX64V3Clmul.DispKit.stepOn fun a ↦ ¬ a = Host.addrOf (k + 3677)) ProverX64V3Clmul.Prove.CpuProveExecution.code k [] [3677] cA :=
    walks_shut (Bad := (· = Host.addrOf (k + 3677))) hp (fun c hc ↦ by
      obtain rfl := badIn_one hz hc
      exact .of_mem (fun l hl ↦ by rw [hi] at hl; cases hl) List.mem_cons_self)
      ⟨fun hc ↦ absurd (badIn_one hz hc) (by decide), fun _ _ hc ↦ absurd (badIn_one hz hc) (by decide)⟩
  -- to `add_root`'s entry, in the thread's base; then its contract
  have hE := FirstAt.keepsBase (ood_entry_genW (R := fun s ↦ ∃ (σ1 : RtState) (m2 : MachineData), s = ⟨m2, Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.addRootSym⟩ ∧
    ProverAsm.Statement.TranscriptTier.AddRootPre rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 ∧
    ∀ s : MachineState, (s.pc = retOf m2 ∧ rspOf s.data = rspOf m2 + 8#64 ∧ ProverAsm.Statement.TranscriptTier.AddRootPost rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 s.data) →
      OodAt k rt S T pool wp cell sc msg sponge proof m0 s ∧ frameWord s.data 120 = proveCommitLoc.logN m0)
    hW hSx h e hq hdf fun σ1 m2 pre hQ ↦ .done _ ⟨σ1, m2, rfl, pre, hQ⟩)
  refine hE.bind ?_
  rintro _ ⟨⟨σ1, m2, rfl, pre, hQ⟩, hb2⟩
  have hr := hAR σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 (by rw [mask_inst]; exact pre)
  rw [mask_inst] at hr
  exact ((firstAt_iff (fun _ e ↦ e ▸ instr_off hd) (hb2.trans hbase)).2 hr).mono fun s hs ↦ hs.imp_left fun h ↦ (hQ s h).1

end

end

end ProverAsm.Commit.X64.Ood.Entry

#guard_axioms ProverAsm.Commit.X64.Ood.Entry.ood_entry_first
