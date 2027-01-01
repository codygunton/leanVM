module

public import ProverX64V3Clmul.Runtime.Register
import all ProverX64V3Clmul.Runtime.Register
import ProverAsm.Heavy

/-!
# `register` up to its call into the C library

`register_specR` proves `register` with `__cxa_thread_atexit_impl`'s run inside it. A claim of a dispatch cannot use it:
its segment ends at the C library's entry (`RtCallIn`). `register_call` is the same two blocks, and stops there. The
accesses are within any `Rd` and `Wr` that hold the frame's 56 bytes and the return address, and `Rd` the GOT slot.
-/

namespace ProverX64V3Clmul.Runtime.Register

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime.Register
open ProverX64V3Clmul.Calib ProverAsm.Runtime.X64

set_option Elab.async false

@[expose] public section

/-- **At `__cxa_thread_atexit_impl`'s entry**, reached by `register`'s tail call from its entry `m`: the runtime's
precondition for `S` bytes of stack, the entry's RSP, return address and callee-saved registers, the image's word for the
handle in RDX, and memory changed only in the 56 bytes below RSP. -/
structure CxaCall [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Kraken.label! "__cxa_thread_atexit_impl"
  pre : RtPre rt S σ st.data
  rsp : rspOf st.data = rspOf m
  ret : retOf st.data = retOf m
  saved : Saved m st.data
  same : SameOutside m.dmem st.data.dmem (InRange (rspOf m - 56#64) 56)
  df : st.data.df = false
  dso : reg st.data .rdx = addrOf dsoHandleWordLabel

end

public section

variable [Host] {k : Nat}

/-- **`register` to its tail call**, each access within `Rd` and `Wr`. -/
theorem register_call (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S : Nat} {Rd Wr : BitVec 64 → Prop}
    {σ : RtState} {m : MachineData} (hpre0 : RegisterPre rt S σ m) (hin : ∀ q, scratchRet m (S + 56) q → Rd q ∧ Wr q)
    (hgr : ∀ i < 8, Rd (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (CxaCall rt S σ m) ⟨m, Kraken.label! entryLabel⟩ := by
  obtain ⟨hrt, hdf, hgot, hnz⟩ := hpre0
  rw [hp.label entry_at, entry_eq]
  have hst := hrt.1
  have hS := hst.1
  have hr := (rspOf m).isLt
  have hst56 : StackOk m 56 := Runtime.StackOk.mono hst (by omega)
  have hgl : ("__cxa_thread_atexit_impl" : Label) ∈ ["__cxa_thread_atexit_impl"] :=
    List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, -⟩ := hgot.1 _ hgl
  have hfnw := frame_noWrap hst56
  have hfb := stackBelow_toNat (m0 := m) (F := 56) hst56.1
  have hrS : (rspOf m - BitVec.ofNat 64 (S + 56)).toNat = (rspOf m).toNat - (S + 56) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold NoWrap at hgnw hfnw
  unfold Apart at hgs
  rw [hrS] at hgs
  let env : Env := { frameEnv m m 56 [(gotAddr "__cxa_thread_atexit_impl", 8)] with roRegions := [1] }
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hst56.2.2, hfnw⟩, ⟨hgot.mapped hgl, hgnw⟩, trivial⟩ ?_
    refine .cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    rw [List.mem_singleton] at he
    subst he
    show Apart (stackBelow m 56) (56 + 8) (gotAddr "__cxa_thread_atexit_impl") 8
    unfold Apart
    rw [hfb]
    omega
  have hm : Match env entryS m := by
    have hb := match_ofMachine_ro (m := m) (ro := [1])
      (regions := [(stackBelow m 56, 56 + 8), (gotAddr "__cxa_thread_atexit_impl", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [64, 8])
      (known := [(.rsp, .ptr 0 56)]) (labels := [(gotLabel "__cxa_thread_atexit_impl", 1)]) (bounds := [])
      (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m) 56 0).trans (BitVec.add_zero _)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    apply hb.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "__cxa_thread_atexit_impl")
    intro i hi
    change m.dmem.get? (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.label! "__cxa_thread_atexit_impl").toBitVec i)
    simpa only [Nat.zero_add] using hgot.byte hgl hi
  -- The walk's bytes are the call's.
  have hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → Wr (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    rcases r with _ | _ | r
    · obtain ⟨rfl, rfl⟩ : stackBelow m 56 = b ∧ 56 + 8 = n := by simpa [env, frameEnv, Env.ofMachine] using hb
      refine (hin _ ?_).imp_right fun h _ ↦ h
      have ht : (stackBelow m 56 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 56 + i := by
        rw [BitVec.toNat_add, hfb, BitVec.toNat_ofNat]; omega
      unfold scratchRet InRange
      rw [BitVec.toNat_sub, hrS, ht]
      omega
    · obtain ⟨rfl, rfl⟩ : gotAddr "__cxa_thread_atexit_impl" = b ∧ 8 = n := by
        simpa [env, frameEnv, Env.ofMachine] using hb
      exact ⟨hgr i hi, fun h ↦ absurd (List.mem_singleton_self 1) h⟩
    · simp [env, frameEnv, Env.ofMachine] at hb
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine eventually_trans _ _ _ _ (exec_soundAcc hk0 head.run hwf.toWFRo
    (fun _ h ↦ by rw [head_exit] at h; cases h) hm (fun r b n hb i hi ↦ (hRd r b n hb i hi).1)
    fun r b n hb hr i hi ↦ (hRd r b n hb i hi).2 hr) fun st ⟨hm1, hpc⟩ ↦ ?_
  rw [head_exit] at hpc
  -- The slot is not null: the branch to the fallback is not taken.
  replace hpc : st.pc = Host.addrOf (k + b1Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc
    have hb : ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec == 0#64) = false := by simpa using hnz
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpc
    rw [hpc, Nat.add_assoc, b0_next]
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨d1, pc1⟩ := st
  subst hpc
  refine eventually_trans _ _ _ _ (exec_soundAcc hk1 tail.run hwf.toWFRo
    (fun _ h ↦ by rw [tail_exit] at h; cases h) hm1 (fun r b n hb i hi ↦ (hRd r b n hb i hi).1)
    fun r b n hb hr i hi ↦ (hRd r b n hb i hi).2 hr) fun st2 ⟨hm2, hpc2⟩ ↦ ?_
  rw [tail_exit] at hpc2
  obtain ⟨hrsp, -, -, hrdx⟩ := tail_regs
  -- What the pushes wrote: the 56 bytes below RSP.
  have hso : SameOutside m.dmem st2.data.dmem (InRange (rspOf m - 56#64) 56) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [tail_mem, head_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;>
      simp only at h1 h2 <;> bv_omega
  have hsv : Saved m st2.data := hm.saved hm2 hwf rfl tail_keeps
  have hrsp2 : rspOf st2.data = rspOf m := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    exact ((frame_rsp (m := m) 56 0).trans (BitVec.add_zero _))
  have hpre : RtPre rt S σ st2.data :=
    RtPre.of_frame (j := 56) hrt hrsp2 hsv.2 hso
  have hret : retOf st2.data = retOf m := retOf_congr hrsp2 fun j hj ↦ hso _ fun h ↦ by
    unfold InRange at h
    bv_omega
  exact .done _ ⟨hpc2, hpre, hrsp2, hret, hsv, hso, hm2.df.trans hdf.df, hm2.regs .rdx _ hrdx⟩

end

#guard_axioms register_call

end ProverX64V3Clmul.Runtime.Register
