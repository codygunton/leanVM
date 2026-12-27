module

public import ProverAsm.Commit.X64.Keep.CallTlsReady
public import ProverX64V3Clmul.Ntt.Transform.Tls1
import ProverAsm.Heavy

/-!
# `transform`'s first call: its call of `__tls_get_addr`, run

`first_call_tls_run`: from `commit_keeping`'s start, the machine reaches a stop, or in `transform`'s first invocation
directive 196 (`c196`, unchanged) or directive 439, after the call of `__tls_get_addr@PLT` (`Call.AfterTls`), with the
dispatcher's `IN_TASK` byte mapped and `0`.

**The premises** are `first_call_tls_ready`'s, `OodEntry` among them, and the runtime's `Contracts` at the callee's
budget `Sc`, `Sc + 624 ≤ Sr`. Of `Contracts` the proof uses `TlsGetAddrSpec`, `PltJmp` and the place of `WORKER_ID`,
which with `PoolReady` gives that the thread's block `tb` is the dispatcher's, `sc.tbs 0`.

**The `IN_TASK` byte** is kept across the call: the contract lets the callee change the runtime's memory, its own stack
and what was not data memory. A held byte (`Ood.Entry.heldR`) is none of these at `transform`'s entry (`held_after`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

omit [Host] in
/-- **The callee's stack is on the start's**: `Sc` bytes below `transform`'s frame, for `Sc + 624 ≤ Sr`. -/
theorem tls_scratch (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S) {Sc : Nat} (hSc : Sc + 624 ≤ Sr) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {q : BitVec 64}
    (hq : InRange (rspOf d - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc q) : scratchRet m0 S q := by
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat hS0
  have h1 : (rspOf d - BitVec.ofNat 64 624).toNat = (rspOf m0).toNat - 8 - 624 := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  have h2 : (rspOf d - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - 624 - Sc := by
    rw [Fragment.sub_toNat (by rw [h1]; omega), h1]
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [h2]; omega), h2] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- **The stack argument's word at `transform`'s first entry** is none of the runtime's and off `transform`'s stack: it
is the first word of `prove_execution`'s frame. -/
theorem first_stackArg (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = Fragment.fragBase m0) {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (hq : InRange (off (rspOf d) 8) 8 q) : ¬ σ.own q ∧ ¬ scratchRet d Sr q := by
  have hS : 8 ≤ S := by omega
  have hF := h.2.2.1
  have hS0 := h.2.2.2.1.1.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have e : off (rspOf d) 8 = rspOf m0 := by
    rw [hd]
    exact BitVec.sub_add_cancel _ _
  rw [e] at hq
  have hq0 : InRange (off (rspOf m0) 0) 8 q := by
    rw [show off (rspOf m0) 0 = rspOf m0 from BitVec.add_zero _]
    exact hq
  refine ⟨(prot_frame h hS (hF.inFrag_slot (o := 0) (n := 8) (by decide) hq0)).not_own hrt, fun hs => ?_⟩
  have hsub : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet at hs
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub] at hs
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
  omega

/-- **The held bytes after the call** are as at the start: they are off `transform`'s frame and the callee's stack, none
of the runtime's at `transform`'s entry, and data memory there. -/
theorem held_after (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S) {Sc : Nat}
    (hSc : Sc + 624 ≤ Sr) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    {d : MachineData}
    (hf : SameOutside e.data.dmem d.dmem fun p => InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p ∨ σ.own p ∨
      InRange (rspOf e.data - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc p ∨ Unm e.data p)
    {r : BitVec 64 × Nat} (hr : r ∈ Ood.Entry.heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    d.dmem.get? q = m0.dmem.get? q := by
  have hS : 8 ≤ S := by omega
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hr hq
  have hP : Prot σ0 T sc m0 q := ⟨hoff.2.1, hsome, hoff.2.2.1⟩
  have hns := (Ood.Entry.reg_off hstk hS ho hr hq).1
  have he := first_held h hS ho hs hr hq
  refine (hf q fun hw => ?_).trans he
  rcases hw with hw | hw | hw | hw
  · exact hns (frame_scratch hstk hSr (by omega) hrsp hw)
  · exact hP.not_own hrt hw
  · exact hns (tls_scratch hstk hSr hSc hrsp hw)
  · unfold Unm at hw
    rw [he] at hw
    rw [Option.isNone_iff_eq_none.mp hw] at hsome
    cases hsome

/-- **From `commit_keeping`'s start to `c196` or directive 439 of `transform`'s first invocation**, after the call of
`__tls_get_addr@PLT`: under `first_call_tls_ready`'s premises and the runtime's `Contracts` for `Sc` bytes of stack, a
stop, the machine at directive 196, or at 439 (`Call.AfterTls`, `s0` the state before the call) with the dispatcher's
`IN_TASK` byte mapped and `0`. -/
theorem first_call_tls_run (hp : NativeRustcX64.Placed code k)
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
          ((∃ g, At2 kt e.data ProverX64V3Clmul.Ntt.Transform.fsz c.Out (fun _ _ => False)
              ProverX64V3Clmul.Ntt.Transform.c196 c.P196 g s) ∨
            ∃ g s0, c.AtTls kt g s0 ∧ c.AfterTls kt Sc tb s0 s ∧
              WordAt s.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hfr : 624 ≤ Sr := by omega
  obtain ⟨-, hcell, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := hC
  have hcell0 : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := h.2.2.2.2.1.1.2.2.2.2.1
  have htb : tb = sc.tbs 0 := by
    have e : tb + addrOf workerIdDtpoffLabel = sc.tbs 0 + addrOf workerIdDtpoffLabel := hcell.symm.trans hcell0
    have := congrArg (fun x : BitVec 64 => x - addrOf workerIdDtpoffLabel) e
    simpa only [BitVec.add_sub_cancel] using this
  refine (first_call_tls hp hpt h hcx hSn hnew hSd hstd hSa hmal hSr hfr hJR).bind fun s hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, h196 | ⟨g, hA⟩⟩ | hstop
  · exact .done _ (.inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inl h196⟩)
  · have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
    have harg : ∀ q, InRange (off (rspOf e.data) 8) 8 q → ¬ σ.own q ∧ ¬ scratchRet e.data Sr q :=
      fun _ hq => first_stackArg h hSr hrsp hrt hq
    have hti : ∀ d : MachineData,
        SameOutside e.data.dmem d.dmem (fun p => InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p) →
          ProverAsm.Statement.TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel) :=
      fun d hf => (first_inTask (d := d) h ho hSr hfr hs hf).1
    refine (ProverX64V3Clmul.Ntt.Transform.Call.tls_call (rt := rt) (σ := σ) (Sr := Sr) (Sc := Sc) (m := e.data)
      (tb := tb) hc hpt hA rfl rfl rfl rfl hSc htls hplt harg hti).mono fun s2 h2 => ?_
    have hf2 : SameOutside e.data.dmem s2.data.dmem fun p => InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p ∨
        σ.own p ∨ InRange (rspOf e.data - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc p ∨ Unm e.data p :=
      h2.frame (σ := σ) (m := e.data) rfl rfl
    have hk : ∀ r ∈ Ood.Entry.heldR sc m0 msg, ∀ q, InRange r.1 r.2 q →
        s2.data.dmem.get? q = m0.dmem.get? q := fun _ hr _ hq => held_after h ho hSr hSc hs hrt hf2 hr hq
    have hit : WordAt s2.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 := by
      rw [htb]
      exact (Ood.Entry.inTask_keep hk ho.inTask).2
    exact .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inr ⟨g, s, hA, h2, hit⟩⟩
  · exact .done _ (.inr hstop)

end

end

#guard_axioms tls_scratch
#guard_axioms first_stackArg
#guard_axioms held_after
#guard_axioms first_call_tls_run

end ProverAsm.Commit.X64.Keep
