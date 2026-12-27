module

public import ProverAsm.Commit.X64.Keep.CallTranspose
public import ProverAsm.Commit.X64.Keep.CallDispatch
public import ProverX64V3Clmul.Ntt.Transform.TpStep
import ProverAsm.Heavy

/-!
# `transform`'s first call on the transpose's path: to its first dispatch

`first_call_transpose_dispatch`: from `commit_keeping`'s start, the machine reaches a stop, or in `transform`'s first
invocation one of three places:

- directive 424 (`c424`, `Call.InlT`): the inline call of the transpose's task closure, before it runs, with fewer than
  two tasks or one thread;
- directive 305 (`c305`, `Call.PoolT`): the pool's path, before `POOL` is read, with two tasks and two threads or more;
- directive 438 (`Call.AtTls`): the gathered passes' call of `__tls_get_addr@PLT`, before it runs, unchanged from
  `first_call_transpose`.

At the first two the transpose's call of `__tls_get_addr` has run, `IN_TASK` is set, the closure is in the frame, and
memory, the runtime and the registers are as `Call.TpAt` and the cut say. Neither the closure nor the pool's code is
run. The theorem does not say which path a run takes.

**The premises** are `first_call_dispatch`'s: `OodEntry` at the start, the runtime's `Contracts` at the callee's budget
`Sc`, `Sc + 624 ≤ Sr`. `first_offShared` (`Keep.CallEdges`) gives the premise of `Call.InlT.rt` and `Call.PoolT.pool`
at the ends.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- `Call.to_transpose` for an invocation whose entry's data, runtime state and stack are named by equations. -/
theorem to_transpose_of {c : ProverX64V3Clmul.Ntt.Transform.Call} {σ : RtState} {m : MachineData} {Sc : Nat}
    (hp : ProverX64V3Clmul.Ntt.Transform.Pre c)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt) (hσ : c.σ = σ)
    (hm : c.m0 = m) (hS : c.S = Sr) {it tb : BitVec 64} (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf m) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet m Sr q) (hSc : Sc + 624 ≤ Sr)
    (he : it = tb + addrOf inTaskDtpoffLabel) {s0 s : MachineState} (hA : c.AfterTlsT kt Sc tb s0 s)
    (hb : WordAt s.data.dmem it 1 0) :
    Eventually (step1 Host.exe)
      (fun s' => c.Lands kt ProverX64V3Clmul.Ntt.Transform.c424 (c.InlT Sc it) s' ∨
        c.Lands kt ProverX64V3Clmul.Ntt.Transform.c305 (c.PoolT Sc it) s') s := by
  subst hσ hm hS
  exact ProverX64V3Clmul.Ntt.Transform.Call.to_transpose hp hk hit harg hSc he hA hb

/-- **From `commit_keeping`'s start to the transpose's dispatch in `transform`'s first invocation**: under
`first_call_dispatch`'s premises, a stop, the inline call at 424 or the pool's path at 305, with the dispatcher's
`IN_TASK` byte at `sc.tbs 0`'s offset, or the gathered passes' call at 438, before it runs. -/
theorem first_call_transpose_dispatch (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hcx : KeepCtx cx T lanes m0 msg)
    {Sn Sd Sa Sc : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hSc : Sc + 624 ≤ Sr)
    {tb : BitVec 64} {o : Nat} (hC : Contracts rt Sc tb cell o)
    {j : JPins → SinkJob} {Jb : JPins → BitVec 64 → Prop} {H : JPins → DataMem → List (BitVec 64 × Nat)}
    (hJR : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg (j pin) (Jb pin) (H pin)
        (firstJ cx σ0 T sc lanes m0 msg pin)) :
    Eventually (step1 Host.exe) (fun s => (∃ pin e σ lines,
        FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e ∧
        DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data ∧
        (∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (j pin).Fresh p) ∧
        let c := firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin (j pin) (Jb pin)
          (H pin) e.data
        ProverX64V3Clmul.Ntt.Transform.Pre c ∧
          (c.Lands kt ProverX64V3Clmul.Ntt.Transform.c424
              (c.InlT Sc (sc.tbs 0 + addrOf inTaskDtpoffLabel)) s ∨
            c.Lands kt ProverX64V3Clmul.Ntt.Transform.c305
              (c.PoolT Sc (sc.tbs 0 + addrOf inTaskDtpoffLabel)) s ∨
            ∃ g, c.AtTls kt g s)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hfr : 624 ≤ Sr := by omega
  obtain ⟨-, hcell, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := hC
  have hcell0 : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := h.2.2.2.2.1.1.2.2.2.2.1
  have htb : tb = sc.tbs 0 := by
    have e : tb + addrOf workerIdDtpoffLabel = sc.tbs 0 + addrOf workerIdDtpoffLabel := hcell.symm.trans hcell0
    have := congrArg (fun x : BitVec 64 => x - addrOf workerIdDtpoffLabel) e
    simpa only [BitVec.add_sub_cancel] using this
  refine (first_call_transpose hp hpt h hcx hSn hnew hSd hstd hSa hmal hSr hfr hJR).bind fun s hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, ⟨g, hA⟩ | h438⟩ | hstop
  · have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
    have harg : ∀ q, InRange (off (rspOf e.data) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet e.data Sr q :=
      fun _ hq => first_stackArg h hSr hrsp hrt hq
    have hti : ∀ d : MachineData,
        SameOutside e.data.dmem d.dmem (fun p => InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p) →
          ProverAsm.Statement.TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel) :=
      fun d hf => (first_inTask (d := d) h ho hSr hfr hs hf).1
    refine (ProverX64V3Clmul.Ntt.Transform.Call.tlsT_call (rt := rt) (σ := σ) (Sr := Sr) (Sc := Sc) (m := e.data)
      (tb := tb) hc hpt hA rfl rfl rfl rfl hSc htls hplt harg hti).bind fun s2 h2 => ?_
    have hf2 : SameOutside e.data.dmem s2.data.dmem fun p => InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p ∨
        σ.own p ∨ InRange (rspOf e.data - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc p ∨ Unm e.data p :=
      h2.frame (σ := σ) (m := e.data) rfl rfl
    have hkeep : ∀ r ∈ Ood.Entry.heldR sc m0 msg, ∀ q, InRange r.1 r.2 q →
        s2.data.dmem.get? q = m0.dmem.get? q := fun _ hr _ hq => held_after h ho hSr hSc hs hrt hf2 hr hq
    have hb : WordAt s2.data.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 :=
      (Ood.Entry.inTask_keep hkeep ho.inTask).2
    refine (to_transpose_of (σ := σ) (m := e.data) (Sr := Sr) (Sc := Sc)
      (it := sc.tbs 0 + addrOf inTaskDtpoffLabel) (tb := tb) hc hpt rfl rfl rfl
      (first_itOk h ho hSr hfr hs hrt rfl rfl) harg hSc (by rw [htb]) h2 hb).mono fun s3 h3 => ?_
    exact .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, h3.imp_right .inl⟩
  · exact .done _ (.inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inr (.inr h438)⟩)
  · exact .done _ (.inr hstop)

end

end

#guard_axioms to_transpose_of
#guard_axioms first_call_transpose_dispatch

end ProverAsm.Commit.X64.Keep
