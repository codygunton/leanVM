module

public import ProverAsm.Runtime.X64.Topology.Mount.Analyze
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: the loop over the lines

`at139`: each round reads a line and takes at least a byte of what is left of the chunk, so the loop comes to an end or to the next `read`: at the file's end, at an
error, or with the mount found. `after_read`: the same from the call of `read`. So the function reads for ever, or comes to its end (`reads_end`).
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

public section

variable [Host] {rt : Runtime} {Q : MachineState → Prop} {S S0 k : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {T : List UInt8} {i : Nat} {st : MachineState}

/-- **From `139`**: the next line. -/
theorem at139 (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok)
    (hT : i + T.length ≤ w.cap)
    (h : An rt S σ0 R m0 8 σ w [] [(.rbx, BitVec.ofNat 64 (w.P + w.C.length))] i T st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 w.P) (hpc : st.pc = Host.addrOf (k + 139)) :
    Eventually (step1 Host.exe) Q st := by
  induction hn : w.C.length using Nat.strongRecOn generalizing σ w i T st with
  | _ n ih =>
  refine Fm.step0 (ex' := [] ++ core m0 w) (j := 0) c.hp w139 c.he c.hS' h.fm hpc rfl [(0, 520, 528)]
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  have h1 := ((((h.leaf hw hT l (d := 8) rfl rfl rfl fun _ h ↦ h).add
    (l.word 520 (.lit 0) (x := BitVec.ofNat 64 0) (by decide) rfl rfl)).addReg (r := .r14)
    (l.hm.regs .r14 _ rfl)).addReg (r := .r12) (l.hm.regs .r12 _ rfl)).retext (i' := 0) (T' := [])
    fun _ h ↦ absurd h (Nat.not_lt_zero _)
  refine at143 c (T := []) (N := w.C.length) (fun st2 σ2 w2 T2 p2 h2 hs ↦ ?_)
    ⟨hw, h1, (l.hm.regs .rcx _ rfl).trans hcx, Nat.zero_le _⟩ (Nat.zero_add _) l.pc
  refine line_end c h2 p2 fun i' T' hne hle st3 p3 r3 h3 ↦ ih _ ?_ h2.ok hle h3 r3 p3 rfl
  have := List.length_pos_iff.mpr hne
  omega

/-- **From the call of `read`**: its return, and from there the function's end or the next call. -/
theorem after_read (c : Cx rt Q S S0 k σ0 tb e R m0) (h : AtRead rt S k σ0 R m0 st) :
    Eventually (step1 Host.exe) (fun r ↦ Goal rt S σ0 m0 r ∨ (rspOf r.data ≠ rspOf st.data ∧ Eventually (step1 Host.exe) Q r)) st := by
  obtain ⟨p1, p2, σ, w, T, hw, hT, a2, a3, h1⟩ := h
  have hcb : CallerBytes σ S0 st.data w.B 8192 := by
    have := h1.fm.blkCb c.he c.hS An.memB (o := 0) (k := 8192) (Nat.le_refl _)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ((c.hD.read σ).out (rt := rt) p1 ⟨h1.fm.callPre c.he c.hS, by rw [a3]; decide, by rw [a2, a3]; exact hcb⟩).mono fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, ⟨⟨σ', q1, q2, q3, q4, -⟩, q5⟩, q6⟩ | h2
  swap
  · exact .inl (.inr h2)
  rw [a2, a3] at q1
  rw [a3] at q6
  have line : ∀ st' σ' w' T', st'.pc = Host.addrOf (k + 310) → Done rt S σ0 R m0 σ' w' T' st'.data → Eventually (step1 Host.exe) Q st' := fun _ _ _ _ p h ↦
    line_end c h p fun _ _ _ hle _ p3 r3 h3 ↦ at139 c h.ok hle h3 r3 p3
  exact .inr ⟨fun h ↦ by rw [g2] at h; bv_omega, at155 c hw hT (fail_end c)
    (fun _ _ ↦ ⟨fun _ _ _ _ p h _ _ ↦ at143 c (fun _ _ _ _ p h _ ↦ line _ _ _ _ p h) h rfl p, fun _ _ _ _ p h _ ↦ line _ _ _ _ p h⟩) h1
    (h1.fm.ret0 c.he c.hS p2 g1 g2 (eff_read q1 q2 q3 q4 q5) (List.Perm.refl _) rfl) q6⟩

end

end ProverAsm.Runtime.Topo.Mount
