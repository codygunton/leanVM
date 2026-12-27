module

public import ProverAsm.Commit.X64.Keep.ImageTls
public import ProverAsm.Commit.X64.Keep.CallDrain
public import ProverX64V3Clmul.Ntt.Transform.PoGather
import ProverAsm.Heavy

/-!
# The gathered job's thread-local access, from the image

`first_scratchTls`: `Call.ScratchTls` (`Ntt/Transform/PoGather.lean`) of `transform`'s first invocation, from
`CommitPre`, `ImageSource` and the state at `transform`'s entry (`FirstCall`, `DispatchRt`).

- `runVt_prot`: the `call` slot of the job's vtable is protected at the start. `CommitPre` gives it. The window's buffer
  is a block handed out since the start, so the two are apart (`windowVt`). No image premise is used for this.
- `image_poolOff`: a region of the image is off the bytes of the pool (`PoolBytes`) at `transform`'s entry. The pool's
  memory there is the start's or a thread's record. A started worker's record is the one that the runtime state names
  (`PoolLive`), and that state names the same threads as the start's.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins}

/-- **The `call` slot of the gathered job's vtable is protected at the start**, for each number of threads. -/
theorem runVt_prot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : InRange (addrOf gatheredRunVtableLabel) (vtableCall + 8) q) : Prot σ0 T sc m0 q := by
  have hr := runVt_roK
  have hrs := roK_rs (m0 := m0) (msg := msg) hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -, -, -, hSP, -, hRS, -⟩ := h
  obtain ⟨hos, -, -⟩ := hreg _ hrs
  obtain ⟨hmap, hsafe⟩ := hRS _ (roK_ro hr)
  obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hos.1 hq
  refine ⟨?_, BarFix.mapped hmap hq, fun hx => hSP q hx ⟨_, List.mem_append_left _ hrs, hq⟩⟩
  rw [e]
  exact (hsafe i hi).1

/-- **A region of the image is off the pool's bytes** at a state `d` that dispatches have reached from the start. -/
theorem image_poolOff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat}
    (hK : RunOff S σ0 T sc m0 r) (hL : LinkOff r) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ PoolBytes σ T pool wp cell sc.tbs d.dmem q := by
  have hno : ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) :=
    (hK.start h hq fun _ => hL.thread hq).2.2.2.1
  have hsame : SameThreads σ0 σ := hrt.2.2.2.2.2.2.2
  have hthr : ∀ i, 0 < i → i < T → ¬ InRange (σ0.thr i) threadBytes q := fun i h0 hi hx =>
    hno (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩)
  rintro ((hx | hx | hx | hx | hx) | (⟨i, hi, ⟨hT, h0, hw, hx⟩ | hx⟩ | ⟨hT, hx⟩))
  · rcases hrt.2.2.2.1 q hx with hx | ⟨i, h0, hi, hx⟩
    · exact hno (.inl hx)
    · exact hthr i h0 hi hx
  · exact hL.dispatch hq ⟨(addrOf topologyLabel, topoBytes), List.mem_cons_self, hx⟩
  · exact hL.dispatch hq ⟨(addrOf poolLabel, poolStaticBytes), List.mem_cons_of_mem _ List.mem_cons_self, hx⟩
  · exact hK.cellOff h hq hx
  · exact hL.dispatch hq ⟨(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩
  · -- a started worker's record
    have hlive : PoolLive σ pool wp T d.dmem := hrt.2.2.1.1.2.2.2.2.2.2.1 hT
    have ht : threadOf d.dmem wp i = σ.thr i := (hlive.2.2.2 i h0 hi).2.2 hw
    have he : σ.thr i = σ0.thr i := congrFun hsame.2 i
    rw [ht, he] at hx
    exact hthr i h0 hi hx
  · exact hK.tls q hq i hi (.inr (.inl hx))
  · exact hno (.inr ⟨hT, lateMem_same hsame (.inl hx)⟩)

/-- **What the gathered job needs beyond `TransformPre`**, in `transform`'s first invocation: every field of
`Call.ScratchTls`, from `CommitPre` and the image. -/
theorem first_scratchTls (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hI : ImageSource S σ0 T cell sc m0) (hSr : Sr + 8 ≤ S) {e : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data)
    (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) :
    (firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin j Jb H e.data).ScratchTls
      (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
  have hK := hI.run.index
  have hL := hI.link.indexOff
  have hi := hI.link.index
  have hF : ∀ {q : BitVec 64}, InRange (addrOf scratchTlsIndexLabel) 16 q →
      e.data.dmem.get? q = m0.dmem.get? q ∧ (e.data.dmem.get? q).isSome ∧ ¬ scratchRet e.data Sr q ∧
        OffRt σ T sc.tbs sc.off lines q ∧ ¬ InRange pin.buf (8 * winWords m0 pin.b) q :=
    fun hq => image_first h hSr hK hL hi.1 hs hrt hq
  have hP : ∀ {q : BitVec 64}, InRange (addrOf scratchTlsIndexLabel) 16 q → Prot σ0 T sc m0 q := fun {q} hq => by
    have hoff := hK.start h hq fun _ => hL.thread hq
    exact ⟨hoff.2.1, BarFix.mapped hi.1 hq, hoff.2.2.1⟩
  have hbuf : ∃ σp dp, FreshK σ0 σp m0 (pin.buf, 8 * winWords m0 pin.b) dp := by
    obtain ⟨σp, dp, hps⟩ := hs.1
    exact ⟨σp, dp, hps.2.2.2.2.2.2.1⟩
  obtain ⟨σp, dp, hbuf⟩ := hbuf
  exact {
    index := ⟨fun _ h16 => (hF (ProverAsm.Runtime.inRange_add h16)).2.1, hi.2.1, hi.2.2.of_agree fun _ h8 => by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact (hF (ProverAsm.Runtime.inRange_add (by omega))).1⟩
    own := fun _ hq => (hF hq).2.2.2.1.1
    stack := fun _ hq => (hF hq).2.2.1
    got := fun _ hq => (hF hq).2.2.2.1.2.1
    scr := fun _ hq => (hP hq).not_scratch hrt
    src := fun q hq hx => by
      have hx : InRange (reg e.data .r8) 32 q := hx
      rw [(first_args hs).2.2.1] at hx
      exact (hK.stack q hq).2 (h.2.2.1.inFrag_slot (o := 240) (n := 32) (by decide) hx)
    inTask := fun _ hq he => hI.run.inTaskIndex (by rw [← he]; exact hq)
    pool := fun _ hq => image_poolOff h hK hL hrt hq
    window := fun _ hq => (hF hq).2.2.2.2
    windowVt := fun _ hq hv => (runVt_prot h (BarFix.sub hv (by decide) (by decide))).not_fresh hbuf hq
    dtp := hI.run.dtpoff
    cxa := hI.link.cxa }

end

end

#guard_axioms runVt_prot
#guard_axioms image_poolOff
#guard_axioms first_scratchTls

end ProverAsm.Commit.X64.Keep
