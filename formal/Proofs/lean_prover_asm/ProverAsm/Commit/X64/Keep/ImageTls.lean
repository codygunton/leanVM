module

public import ProverAsm.Commit.X64.Keep.ImageSource
public import ProverAsm.Commit.X64.Keep.CallEdges
public import ProverX64V3Clmul.Ntt.Transform.TpStep
public import ProverX64V3Clmul.Ntt.Transpose.Contract
import ProverAsm.Heavy

/-!
# The thread-local accesses of `transform`'s first call, from the image

- `scratch_tlsAt`: `SCRATCH`'s `tls_index` and offset, in the form of the transpose's contract (`Transpose.TlsAt`).
- `inTask_index`: `IN_TASK`'s `tls_index` at `commit_keeping`'s start. `OodEntry` gives it, so `ImageSource` does not
  ask it.
- `image_first`: a region of the image at `transform`'s first entry: its bytes are the start's, and it is off
  `transform`'s stack, the runtime's state and the window's buffer.
- `index_after`: `SCRATCH`'s `tls_index` keeps its bytes from there to the transpose's dispatch. In between `transform`
  calls `__tls_get_addr` and writes its frame, the source's tag and the `IN_TASK` byte. So the byte must be off the
  index (`ImageKept.inTaskIndex`).
- `tp_tlsAt`: so `Transpose.TlsAt` holds at the inline call (424) and on the pool's path (305).
- `index_off`: the place that `Transpose.TlmPre` asks of the index, for each runtime state after the call.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **`SCRATCH`'s `tls_index` and offset** in the form of the transpose's contract. -/
theorem scratch_tlsAt [Kraken.Labels] {d : DataMem} {off : Nat}
    (h : ProverAsm.Statement.TlsIndexAt d (addrOf scratchTlsIndexLabel)) (ho : ScratchDtpoff off) :
    ProverX64V3Clmul.Ntt.Transpose.TlsAt d off := by
  have e1 : ProverX64V3Clmul.Ntt.Transpose.scratchSym ++ "@TLSLD" = scratchTlsIndexLabel := by decide +kernel
  have e2 : ProverX64V3Clmul.Ntt.Transpose.scratchSym ++ "@DTPOFF" = scratchDtpoffLabel := by decide +kernel
  have h1 : ProverX64V3Clmul.Ntt.Transpose.tlsIndex = addrOf scratchTlsIndexLabel :=
    congrArg (fun l => (Kraken.label! l).toBitVec) e1
  have h2 : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel := ho
  refine ⟨?_, ?_, ?_, h2.trans (congrArg (fun l => (Kraken.label! l).toBitVec) e2.symm)⟩
  · rw [h1]
    exact h.1
  · rw [h1]
    exact h.2.1
  · rw [h1]
    exact h.2.2

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}
  {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64}

/-- **`IN_TASK`'s `tls_index` at the start**: mapped, not wrapping around, its offset word `0`. -/
theorem inTask_index (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) :
    ProverAsm.Statement.TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel) := by
  have hmem : (addrOf inTaskTlsIndexLabel, 16) ∈ Ood.Entry.heldR sc m0 msg :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)))
  exact ⟨Ood.Entry.held_mapped h ho hmem, (ho.regs.entry (Ood.Entry.held_mem hmem)).1.1, ho.inTask.1⟩

/-- **A region of the image at `transform`'s first entry** `e`, the runtime at `σ` and the scratches' lines `lines`:
each byte is the start's and is data memory, off `transform`'s stack and its return address, off the runtime's state,
and off the window's buffer. -/
theorem image_first (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {r : BitVec 64 × Nat} (hK : RunOff S σ0 T sc m0 r) (hL : LinkOff r) (hm : Mapped m0.dmem r.1 r.2)
    {e : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    e.data.dmem.get? q = m0.dmem.get? q ∧ (e.data.dmem.get? q).isSome ∧ ¬ scratchRet e.data Sr q ∧
      OffRt σ T sc.tbs sc.off lines q ∧ ¬ InRange pin.buf (8 * winWords m0 pin.b) q := by
  have hsome := mapped_at hm hq
  have hoff := hK.start h hq fun _ => hL.thread hq
  have hP : Prot σ0 T sc m0 q := ⟨hoff.2.1, hsome, hoff.2.2.1⟩
  have hst := hK.scratchRet h hq
  have hg : GotApart q 1 := GotApart.sub hL.got fun _ hx => by
    rw [eq_of_inRange_one hx]
    exact hq
  obtain ⟨⟨σp, dp, hps⟩, -, hrsp, -, g, st, hA, -, hw⟩ := hs
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨-, -, hwr⟩ := wL_ok
  have he := offStart_same h (fragSame_leaf h hA hrs (by decide) hw (by decide) hwr) hsome hoff
  have hbuf : FreshK σ0 σp m0 (pin.buf, 8 * winWords m0 pin.b) dp := hps.2.2.2.2.2.2.1
  exact ⟨he, by rw [he]; exact hsome, fun hx => hst (entry_scratch h.2.2.2.1.1 hSr hrsp hx),
    offRt_of (hP.not_own hrt) hg (hP.not_scratch hrt), fun hx => hP.not_fresh hbuf hx⟩

/-- **`SCRATCH`'s `tls_index` keeps its bytes** from the start to a state `d` that differs from `transform`'s first
entry only in what `transform` writes up to the transpose's dispatch (`Call.FrGa`): its frame, the source's tag, the
`IN_TASK` byte, the runtime's memory, the callee's stack and memory that was not data memory. -/
theorem index_after (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hI : ImageSource S σ0 T cell sc m0) (hSr : Sr + 8 ≤ S) {Sc : Nat} (hSc : Sc + 624 ≤ Sr) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    {d : MachineData}
    (hf : SameOutside e.data.dmem d.dmem fun p => (InRange (rspOf e.data - BitVec.ofNat 64 624) 624 p ∨
      InRange (reg e.data .r8) 8 p ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p) ∨ σ.own p ∨
      InRange (rspOf e.data - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc p ∨ Unm e.data p)
    {q : BitVec 64} (hq : InRange (addrOf scratchTlsIndexLabel) 16 q) : d.dmem.get? q = m0.dmem.get? q := by
  have hK := hI.run.index
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hst := hK.scratchRet h hq
  have hr8 := (first_args hs).2.2.1
  have hrsp : rspOf e.data = Fragment.fragBase m0 := hs.2.2.1
  obtain ⟨he, hsome, -, ho, -⟩ := image_first h hSr hK hI.link.indexOff hI.link.index.1 hs hrt hq
  refine (hf q ?_).trans he
  rintro ((hw | hw | hw) | hw | hw | hw)
  · exact hst (frame_scratch hstk hSr (by omega) hrsp hw)
  · rw [hr8] at hw
    exact (hK.stack q hq).2 (h.2.2.1.inFrag_slot (o := 240) (n := 8) (by decide) hw)
  · rw [eq_of_inRange_one hw] at hq
    exact hI.run.inTaskIndex hq
  · exact ho.1 hw
  · exact hst (tls_scratch hstk hSr hSc hrsp hw)
  · exact ProverAsm.Runtime.not_none_of_some hsome hw

/-- **The transpose's thread-local access is in place at its dispatch**, on the inline path (424, `Call.InlT`) and on
the pool's (305, `Call.PoolT`): both have `Call.TpAt`. The invocation's fields are named by equations. -/
theorem tp_tlsAt (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hI : ImageSource S σ0 T cell sc m0) (hSr : Sr + 8 ≤ S) {Sc : Nat} (hSc : Sc + 624 ≤ Sr) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    {c : ProverX64V3Clmul.Ntt.Transform.Call} (hσ : c.σ = σ) (hm : c.m0 = e.data) (ho : c.sc.off = sc.off)
    {g : Nat → BitVec 64} {d : MachineData} (hT : c.TpAt Sc (sc.tbs 0 + addrOf inTaskDtpoffLabel) g d) :
    ProverX64V3Clmul.Ntt.Transpose.TlsAt d.dmem c.sc.off := by
  have hf := hT.mem.mem
  unfold ProverX64V3Clmul.Ntt.Transform.Call.FrGa ProverX64V3Clmul.Ntt.Transform.Call.WD at hf
  rw [hm, hσ] at hf
  have hk : ∀ q, InRange (addrOf scratchTlsIndexLabel) 16 q → d.dmem.get? q = m0.dmem.get? q :=
    fun _ hq => index_after h hI hSr hSc hs hrt hf hq
  have hi := hI.link.index
  rw [ho]
  refine scratch_tlsAt ⟨fun i hi1 => ?_, hi.2.1, hi.2.2.of_agree fun _ hi1 => ?_⟩ hI.run.dtpoff
  · rw [hk _ (Runtime.inRange_add hi1)]
    exact hi.1 i hi1
  · rw [ProverAsm.Runtime.add_ofNat_add]
    exact hk _ (Runtime.inRange_add (by omega))

/-- **The place of `SCRATCH`'s `tls_index` at the transpose's dispatch**, for each runtime state `σ'` that owns only
what the runtime owned at `transform`'s entry or what was not data memory there: off `transform`'s stack, none of the
runtime's, off its GOT slots, in no worker's scratch, and off the window's buffer, which the transpose writes. -/
theorem index_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hI : ImageSource S σ0 T cell sc m0) (hSr : Sr + 8 ≤ S) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ σ' : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    (ho : ∀ q, σ'.own q → σ.own q ∨ Unm e.data q) {q : BitVec 64}
    (hq : InRange (addrOf scratchTlsIndexLabel) 16 q) :
    ¬ scratchRet e.data Sr q ∧ ¬ σ'.own q ∧ GotApart q 1 ∧
      (∀ i < T, ¬ InScratch (scratchCell (sc.tbs i) sc.off) (lines i) q) ∧
      ¬ InRange pin.buf (8 * winWords m0 pin.b) q := by
  obtain ⟨-, hsome, h1, h2, h3⟩ :=
    image_first h hSr hI.run.index hI.link.indexOff hI.link.index.1 hs hrt hq
  exact ⟨h1, fun hx => (ho q hx).elim h2.1 (ProverAsm.Runtime.not_none_of_some hsome), h2.2.1, h2.2.2, h3⟩

end

end

#guard_axioms scratch_tlsAt
#guard_axioms inTask_index
#guard_axioms image_first
#guard_axioms index_after
#guard_axioms tp_tlsAt
#guard_axioms index_off

end ProverAsm.Commit.X64.Keep
