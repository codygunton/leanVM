module

public import ProverAsm.Runtime.X64.Topology.Mount.Analyze
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: the loop over the lines

`at139`: each round reads a line and takes at least a byte of what is left, so the loop ends: at the file's end, at an
error, or with the mount found.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

public section

variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {T : List UInt8} {i : Nat} {st : MachineState}

/-- **From `139`**: the next line. -/
theorem at139 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hi : MountInfoOk (w.C ++ w.bs))
    (hT : i + T.length ≤ w.cap)
    (h : An M S σ0 R m0 8 σ w [] [(.rbx, BitVec.ofNat 64 (w.P + w.C.length))] i T st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 w.P) (hpc : st.pc = Host.addrOf (k + 139)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  induction hn : w.C.length + w.bs.length using Nat.strongRecOn generalizing σ w i T st with
  | _ n ih =>
  refine Fm.step0 (ex' := [] ++ core m0 w) (j := 0) c.hp w139 c.he c.hS' h.fm hpc rfl [(0, 520, 528)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  have h1 := ((((h.leaf hw hT l (d := 8) rfl rfl rfl fun _ h ↦ h).add
    (l.word 520 (.lit 0) (x := BitVec.ofNat 64 0) (by decide) rfl rfl)).addReg (r := .r14)
    (l.hm.regs .r14 _ rfl)).addReg (r := .r12) (l.hm.regs .r12 _ rfl)).retext (i' := 0) (T' := [])
    fun _ h ↦ absurd h (Nat.not_lt_zero _)
  refine at143 c (fail_end c) (N := w.C.length + w.bs.length) (fun st2 σ2 w2 T2 p2 h2 hs ↦ ?_)
    ⟨hw, h1, (l.hm.regs .rcx _ rfl).trans hcx, Nat.zero_le _, List.not_mem_nil, hi⟩ (Nat.zero_add _) l.pc
  refine line_end c h2 p2 fun i' T' hne hle st3 p3 r3 h3 ↦ ih _ ?_ h2.ok h2.info hle h3 r3 p3 rfl
  have := List.length_pos_iff.mpr hne
  omega

end

end ProverAsm.Runtime.Topo.Mount
