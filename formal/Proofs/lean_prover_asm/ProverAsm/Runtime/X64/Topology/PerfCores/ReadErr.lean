module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.Segments
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `perf_cores`: no quota (x86-64)

`e511_run`: the cgroup file could not be read. The error is dropped and the file closed. `e524_run`: no quota, R13
is `-1`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

sym_walk w511 := run code jumpTargets [524] 511 (slotS "close")
sym_walk wNone := run code jumpTargets [526] 524 frameS

public section

variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {st : MachineState}

theorem e524_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (h : BufOnly rt S k σ0 tb R m0 524 st) :
    Eventually (step1 Host.exe) (BufOnly rt S k σ0 tb R m0 526) st := by
  obtain ⟨cap, p, hpc, σ, hC⟩ := h
  exact Cr.step0 (j := 0) (ex' := [(112, cap), (120, p)]) hp wNone he hS hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
    (by show missOk ([112, 120] ++ pu.map (·.2) ++ [fsz]) _ = true; decide +kernel)
    ⟨fun st1 h ↦ .done _ ⟨cap, p, h.pc, σ, h.cr 8 rfl⟩, trivial⟩

theorem e511_run (hp : NativeRustcX64.Placed code k) (hcl : CloseSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : BufOnly rt S k σ0 tb R m0 511 st) (hd : IoErrOk (reg st.data .rdx)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "close" ∈ topoLibcSyms := by simp [topoLibcSyms]
  obtain ⟨cap, p, hpc, σ, hC⟩ := h
  have hks : keptOk [(112, cap), (120, p)] = true := by
    show ([112, 120] ++ pu.map Prod.snd ++ [fsz]).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true
    decide +kernel
  -- The call, from either of the walk's two calls.
  have call : ∀ st1 : MachineState, Cr rt S σ0 tb R m0 0 σ (bufBlk p cap.toNat) [(112, cap), (120, p)] st1.data →
      st1.pc = Kraken.label! "close" ∧ retOf st1.data = Host.addrOf (k + 524) →
      Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st1 := fun st1 hC1 hpc1 ↦ by
    refine CallSpec.go (hcl σ) hpc1.1 (hC1.callPre he hS) (fun _ ↦ .inr) fun st2 ⟨g1, g2, g3⟩ ↦ ?_
    obtain ⟨σ', ef⟩ := g3.eff
    exact Eventually.mono (e524_run hp he hS1 ⟨cap, p, g1.trans hpc1.2, σ', hC1.call he hS ef g2 (.refl _) (fun _ h ↦ h.elim)
      (fun _ h ↦ h) hks fun _ _ _ _ h ↦ h⟩) fun _ h ↦ .inl h
  refine Cr.step (j := 524) (ex' := [(112, cap), (120, p)]) hp w511 he hS1 hC [] [(gotAddr "close", 8)] hpc
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact he.img_win hC.body.kept (slot_img hl) (Nat.succ_pos 7)) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h)
    (by show missOk ([112, 120] ++ pu.map (·.2) ++ [fsz]) _ = true; decide +kernel) (fun _ h ↦ nomatch h)
    ⟨fun st1 h ↦ call st1 (h.cr 0 rfl) h.pc, fun st1 h ↦ call st1 (h.cr 0 rfl) h.pc,
      fun st1 h ↦ absurd (boxed h.hc.2.1 h.hc.1) hd, trivial⟩
  rw [List.mem_singleton] at hw
  subst hw
  exact he.libc_known hC.body hl

end

end ProverAsm.Runtime.Topo.PerfCores
