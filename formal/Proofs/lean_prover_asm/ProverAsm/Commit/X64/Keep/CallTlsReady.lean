module

public import ProverAsm.Commit.X64.Keep.CallTls
public import ProverAsm.Commit.X64.Ood.Entry.Geo
public import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `transform`'s first call: the precondition of its call of `__tls_get_addr`

`first_call_tls_ready`: where `first_call_tls` reaches the call of `__tls_get_addr@PLT` (directive 438), `IN_TASK`'s
`tls_index` is as `TlsGetAddrSpec` asks: mapped, not wrapping around, its offset word `0`. So the contract's
precondition holds at the callee's entry. The call is not run.

**The premise.** `OodEntry` at `commit_keeping`'s start (3267) stays a hypothesis. Three of its clauses speak of the
`tls_index`: `safe` (mapped, none of the runtime's), `regs` (not wrapping around, off the stack) and `inTask` (the
offset word). `frame` and `scratch` put its bytes off what the pool's threads and the workers' scratches write.

**The bytes are kept.** From the start to `transform`'s entry the fragment writes none of them (`held_offStart`,
`offStart_same`). From there to the callee's entry memory changes only in `transform`'s frame, which is on the start's
stack (`frame_scratch`).

**The callee's stack.** Let `R` be RSP at `transform`'s entry. The frame is the `624` bytes from `R - 624` to `R`. At
directive 438 RSP is `R - 616`. The call puts the return address at `R - 624`, the frame's last word, so the callee
starts with RSP `R - 624`. With `Sr` bytes below `R` it has `Sc` bytes when `Sc + 624 ≤ Sr`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The callee's entry -/

/-- **The data `d` at a callee's entry**, right after a `call` from the data `m`: RSP is `8` lower, the other registers
and the direction flag are the same, and memory changes only in the return address's `8` bytes, which stay mapped. -/
structure CallEntry (m d : MachineData) : Prop where
  rsp : rspOf d = rspOf m - 8#64
  regs : ∀ r : Reg64, r ≠ .rsp → reg d r = reg m r
  df : d.df = m.df
  kept : Kept m.dmem d.dmem
  mem : SameOutside m.dmem d.dmem (InRange (rspOf m - 8#64) 8)

/-- The data that a `call` leaves (`LibcWitness.call_step`), with the return address `a`, is a callee's entry. -/
theorem CallEntry.of_push (m : MachineData) (a : BitVec 64) :
    CallEntry m { m with
      regs := m.regs.set64 .rsp (rspOf m - 8#64)
      dmem := ProverAsm.Runtime.LibcWitness.put m.dmem (rspOf m - 8#64) a } where
  rsp := by
    show (m.regs.set64 .rsp (rspOf m - 8#64)).get64 .rsp = _
    exact get64_set64_self _ _ _
  regs := fun _ hr => get64_set64_ne _ _ (Ne.symm hr)
  df := rfl
  kept := ProverAsm.Runtime.LibcWitness.put_kept _ _ _
  mem := fun _ hq => ProverAsm.Runtime.LibcWitness.put_out hq

section
variable [Host] {kt : Nat} {c : ProverX64V3Clmul.Ntt.Transform.Call} {g : Nat → BitVec 64} {s : MachineState}
  {d : MachineData}

/-- **Memory at the callee's entry** is `transform`'s entry's but in the frame's `624` bytes: the return address is the
frame's last word. -/
theorem callEntry_frame (hA : c.AtTls kt g s) (hd : CallEntry s.data d) :
    SameOutside c.m0.dmem d.dmem (fun p => InRange (rspOf c.m0 - BitVec.ofNat 64 624) 624 p) := by
  have h8 : ∀ x : BitVec 64, x - BitVec.ofNat 64 616 - 8#64 = x - BitVec.ofNat 64 624 := fun x => by bv_omega
  have hr : rspOf s.data - 8#64 = rspOf c.m0 - BitVec.ofNat 64 624 :=
    (congrArg (fun x : BitVec 64 => x - 8#64) hA.2.2).trans (h8 _)
  have hF : c.Fr0 s.data := hA.1.p.1.1.1.1.1.2.1
  intro q hq
  refine (hd.mem q fun hin => hq ?_).trans (hF q hq)
  rw [hr] at hin
  exact inRange_mono hin (by decide)

/-- **The runtime's precondition at the callee's entry** for `Sc` bytes of stack, `Sc + 624 ≤ c.S`: RSP is `624` below
`transform`'s entry's. -/
theorem callEntry_rtPre (hc : ProverX64V3Clmul.Ntt.Transform.Pre c) (hA : c.AtTls kt g s) (hd : CallEntry s.data d)
    {Sc : Nat} (hSc : Sc + 624 ≤ c.S) : RtPre c.rt Sc c.σ d := by
  have h8 : ∀ x : BitVec 64, x - BitVec.ofNat 64 616 - 8#64 = x - BitVec.ofNat 64 624 := fun x => by bv_omega
  have hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 624 :=
    (hd.rsp.trans (congrArg (fun x : BitVec 64 => x - 8#64) hA.2.2)).trans (h8 _)
  have hk : Kept c.m0.dmem d.dmem := fun q hq => hd.kept q (hA.1.kept q hq)
  exact ProverX64V3Clmul.Runtime.RtPre.of_push (S := Sc) (j := 624)
    (ProverAsm.Runtime.RtPre.down hSc hc.pre.2.2.1) hr hk (callEntry_frame hA hd)

/-- **The call site of any invocation `c`** entered from the data `m`: if `IN_TASK`'s `tls_index` is in place wherever
memory is the entry's but in the frame, it is in place at directive 438, and each callee's entry meets
`TlsGetAddrSpec`'s precondition. The invocation's fields are named by equations, so that a use does not unfold it. -/
theorem atTls_ready {rt : Runtime} {σ : RtState} {Sr Sc : Nat} {m : MachineData}
    (hc : ProverX64V3Clmul.Ntt.Transform.Pre c) (hA : c.AtTls kt g s) (hrt : c.rt = rt) (hσ : c.σ = σ) (hS : c.S = Sr)
    (hm : c.m0 = m) (hSc : Sc + 624 ≤ Sr)
    (hti : ∀ d : MachineData,
      SameOutside m.dmem d.dmem (fun p => InRange (rspOf m - BitVec.ofNat 64 624) 624 p) →
        ProverAsm.Statement.TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel)) :
    ProverAsm.Statement.TlsIndexAt s.data.dmem (addrOf inTaskTlsIndexLabel) ∧
      ∀ d, CallEntry s.data d →
        (RtPre rt Sc σ d ∧ Mapped d.dmem (reg d .rdi) 16 ∧ NoWrap (reg d .rdi) 16 ∧ d.df = false) ∧
          WordAt d.dmem (reg d .rdi + 8#64) 8 0 := by
  subst hrt hσ hS hm
  have hdf : s.data.df = false := hA.1.p.1.1.1.1.1.1
  have hF : c.Fr0 s.data := hA.1.p.1.1.1.1.1.2.1
  refine ⟨hti s.data hF, fun d hd => ?_⟩
  have hrdi : reg d .rdi = addrOf inTaskTlsIndexLabel := (hd.regs .rdi (by decide)).trans hA.2.1
  obtain ⟨hmap, hnw, hw⟩ := hti d (callEntry_frame hA hd)
  rw [hrdi]
  exact ⟨⟨callEntry_rtPre hc hA hd hSc, hmap, hnw, hd.df.trans hdf⟩, hw⟩

end

/-! ## The held bytes from the start to the call -/

section
variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **A held byte is data memory off what the fragment writes** (`OffStart`). -/
theorem held_offStart (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ Ood.Entry.heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (m0.dmem.get? q).isSome ∧ OffStart S σ0 T pool wp sc m0 q := by
  have hH := Ood.Entry.held_reg h ho hr hq
  obtain ⟨hs, hp, hf⟩ := Ood.Entry.reg_off h.2.2.2.1.1 hS ho hr hq
  exact ⟨hH.some, fun hx => hs (inRange_mono hx (Nat.le_add_right _ _)), fun hx => hH.1 (.inl (.inl hx)), hH.2, hp, hf⟩

/-- **A held byte at `transform`'s first entry** is as at the start. -/
theorem first_held (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {r : BitVec 64 × Nat}
    (hr : r ∈ Ood.Entry.heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    e.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨-, -, -, -, g, st, hA, -, hm⟩ := hs
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨-, -, hwr⟩ := wL_ok
  obtain ⟨hsome, hoff⟩ := held_offStart h hS ho hr hq
  exact offStart_same h (fragSame_leaf h hA hrs (by decide) hm (by decide) hwr) hsome hoff

omit [Host] in
/-- **`transform`'s frame is on the start's stack**, for `624 ≤ Sr` bytes below its entry's RSP. -/
theorem frame_scratch (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S) (hfr : 624 ≤ Sr) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {q : BitVec 64} (hq : InRange (rspOf d - BitVec.ofNat 64 624) 624 q) :
    scratchRet m0 S q := by
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 624).toNat = (rspOf m0).toNat - 8 - 624 := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub']; omega), hsub'] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- **`IN_TASK`'s `tls_index` and byte in `transform`'s first invocation**, where memory is its entry's but in the
frame: the `tls_index` is mapped and does not wrap around, its offset word is `0`, and the dispatcher's `IN_TASK` byte
is mapped and `0`. -/
theorem first_inTask (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hSr : Sr + 8 ≤ S) (hfr : 624 ≤ Sr)
    {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {d : MachineData}
    (hf : SameOutside e.data.dmem d.dmem (fun p => InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p)) :
    ProverAsm.Statement.TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel) ∧
      WordAt d.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
  have hS : 8 ≤ S := by omega
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hk : ∀ r ∈ Ood.Entry.heldR sc m0 msg, ∀ q, InRange r.1 r.2 q → d.dmem.get? q = m0.dmem.get? q :=
    fun r hr q hq => (hf q fun hin => (Ood.Entry.reg_off hstk hS ho hr hq).1
      (frame_scratch hstk hSr hfr hs.2.2.1 hin)).trans (first_held h hS ho hs hr hq)
  have hmem : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.heldR sc m0 msg :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)))
  obtain ⟨hw, hb⟩ := Ood.Entry.inTask_keep hk ho.inTask
  refine ⟨⟨fun i hi => ?_, (ho.regs.entry (Ood.Entry.held_mem hmem)).1.1, hw⟩, hb⟩
  have hq : InRange (addrOf inTaskTlsIndexLabel) 16 (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) :=
    ProverAsm.Runtime.inRange_add hi
  exact (congrArg Option.isSome (hk _ hmem _ hq)).trans (Ood.Entry.held_mapped h ho hmem i hi)

/-! ## The call site -/

/-- **From `commit_keeping`'s start to `c196` or a ready call of `__tls_get_addr@PLT` in `transform`'s first
invocation**: under `first_call_tls`'s premises, `OodEntry` at the start and `Sc + 624 ≤ Sr`, a stop, the machine at
directive 196, or at directive 438 before the call with `IN_TASK`'s `tls_index` mapped, not wrapping around and its
offset word `0`. There each callee's entry `d` meets `TlsGetAddrSpec`'s precondition with `Sc` bytes of stack, for the
runtime state `σ` of `transform`'s entry, and the offset word that the contract's result reads is `0`. -/
theorem first_call_tls_ready (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hcx : KeepCtx cx T lanes m0 msg)
    {Sn Sd Sa Sc : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hSc : Sc + 624 ≤ Sr)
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
            ∃ g, c.AtTls kt g s ∧
              ProverAsm.Statement.TlsIndexAt s.data.dmem (addrOf inTaskTlsIndexLabel) ∧
              ∀ d, CallEntry s.data d →
                (RtPre rt Sc σ d ∧ Mapped d.dmem (reg d .rdi) 16 ∧ NoWrap (reg d .rdi) 16 ∧ d.df = false) ∧
                  WordAt d.dmem (reg d .rdi + 8#64) 8 0)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hfr : 624 ≤ Sr := by omega
  refine (first_call_tls hp hpt h hcx hSn hnew hSd hstd hSa hmal hSr hfr hJR).mono fun s hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, h196 | ⟨g, hA⟩⟩ | hstop
  · exact .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inl h196⟩
  · have hti : ∀ d : MachineData,
        SameOutside e.data.dmem d.dmem (fun p => InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p) →
          ProverAsm.Statement.TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel) :=
      fun d hf => (first_inTask (d := d) h ho hSr hfr hs hf).1
    have hready := atTls_ready (rt := rt) (σ := σ) (Sr := Sr) (Sc := Sc) (m := e.data) hc hA rfl rfl rfl rfl hSc hti
    exact .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inr ⟨g, hA, hready⟩⟩
  · exact .inr hstop

end

end

#guard_axioms CallEntry.of_push
#guard_axioms callEntry_frame
#guard_axioms callEntry_rtPre
#guard_axioms atTls_ready
#guard_axioms held_offStart
#guard_axioms first_held
#guard_axioms frame_scratch
#guard_axioms first_inTask
#guard_axioms first_call_tls_ready

end ProverAsm.Commit.X64.Keep
