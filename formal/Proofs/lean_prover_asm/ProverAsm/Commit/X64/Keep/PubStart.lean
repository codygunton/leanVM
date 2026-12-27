module

public import ProverAsm.Commit.X64.Keep.CallMem
public import ProverAsm.Commit.X64.Keep.ImagePlaced
public import ProverAsm.Commit.X64.Keep.PubReady
public import ProverAsm.Commit.X64.Keep.ReadPlace
public import ProverAsm.Commit.X64.Keep.SinkEntry
public import ProverAsm.Commit.X64.Keep.RunWin
import ProverAsm.Heavy

/-!
# `commit_keeping`'s contract with the published job

`keep_start` runs `commit_keeping` from one start. `keep_spec` runs it from each start that has `CommitPre`, `OodEntry`,
the loaded image (`ImageSource`) and a message that is not at the null address. `transform`'s contract is
`TransformSpecOnce InHole`, and the sink's job is `readJobP`: its bytes are `readJ` with the read-only memory, its heap
is `readHeap`, and its claims' steps are `runLab`, with the flags' allocation as a step of its own and the claim that
allocates them in the model's state. The model's flags are at `2^62`, in the hole.

`KeepOpen` is what this module leaves open at a start: the loaded image, the message's address, and the sink's code
(`KeepSink`). `Keep/KeepPlaced.lean` proves `KeepSink` from the placed code and the contracts of its callees. The job's
facts are proved here: `SinkJob.Steps` (`pubJob_steps`), `SinkJob.Composes` (`readHeap_composes`), `Linearizable` and
`ReadySteps` (`runWinAdmissible`), the clauses at `transform`'s calls (`pubReady`), the footprint and the step of
`J`.

**There is no `CommitSpec` here.** `CommitSpec` asks the run from each start with `CommitPre`. `CommitPre` allows a
start where a table of `absorb` is not data memory. The sink's code faults there, so its obligation is false at such a
start, and a theorem with that obligation at each start says nothing.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverAsm.Contract.Commit (TransformSpecOnce)
open ProverAsm.Commit.X64.Finish (FinishSpecF)
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host]

/-- `SinkStep` reads of the job only its effect and its `Same`. -/
theorem sinkStep_congr {rt : Runtime} {Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {m0 : MachineData} {msg : List K} {j j' : SinkJob} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (he : j'.eff = j.eff) (hs : j'.Same = j.Same) (h : SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H J) :
    SinkStep rt Sr σ0 T pool wp cell sc m0 msg j' H J := by
  unfold SinkStep at h ⊢
  rw [he, hs]
  exact h

section
variable {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {eff : Nat → List K → DataMem → DataMem}
  {Pre : Nat → List K → DataMem → Prop}

omit [Host] in
theorem merkleJob_eff : (merkleJob p base units uptr N cut lh tabs Arena Free eff Pre).eff = eff := rfl

omit [Host] in
theorem merkleJob_same :
    (merkleJob p base units uptr N cut lh tabs Arena Free eff Pre).Same = MerkleSame p Arena Free := rfl

end

/-- The published job has the effect of `keepJob`. -/
theorem readJobP_eff (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) :
    (readJobP cx σ0 T sc lanes m0 msg pin a).eff = (keepJob cx σ0 T sc lanes m0 msg pin a).eff :=
  merkleJob_eff.trans merkleJob_eff.symm

/-- The published job has the `Same` of `keepJob`. -/
theorem readJobP_same (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) :
    (readJobP cx σ0 T sc lanes m0 msg pin a).Same = (keepJob cx σ0 T sc lanes m0 msg pin a).Same :=
  merkleJob_same.trans merkleJob_same.symm

/-- **What `commit_keeping`'s proof leaves open of the sink's code** at a start `m0` (the runtime at `σ0`, `T` workers,
the scratches `sc`, the message `msg`), `lanes` the builder's batch width, `Ss` the stack of `transform`'s sink. For
each pin's entry `d`, the Merkle sink's context `cx` and each gap `a` of `G0` unmapped bytes in `d` for the model's
flags (`FlagsGap`), all in the hole (`InHole`), for the published job `readJobP` with its flags at `a`: the sink's
contract for a call alone (`SinkSpec`), and on each window the sink's code realizing the claims' steps for the calls
whose stacks are off the hole, the initializer's call split (`WinRealizedOnce`). `keepSink_placed` proves it.

**Only gaps in the hole.** `keep_start` uses the obligations at one gap, `2^62`. Such a gap exists (decision 11): the
hole is unmapped at the start (`CommitPre`) and at each pin's entry (`PinStart`'s `HoleKept`), so `2^62` is one
(`flagsGap_of_hole`), and its `G0 ≤ 2^62` bytes are in the hole (`gap_in_hole`). So the smaller obligation is enough.
For a gap outside the hole the sink's `excl` can be false: a call's stack can hold the model's flags
(`sinkCodeSteps_stack_conflict`). The obligations hold for each gap in the hole, uniformly in `a`. -/
def KeepSink (rt : Runtime) (Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
    ∀ a, FlagsGap cx.G0 d.dmem a → (∀ q, InRange a cx.G0 q → InHole q) →
      SinkSpec rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
        (readHeap lanes m0 pin) ∧
      ∀ w, 0 < w → w ≤ 2 ^ pin.b → WinRealizedOnce InHole rt Ss σ0 T sc lanes m0 msg cx pin a w

/-- **What `commit_keeping`'s proof leaves open** at a start `m0`, with `S` bytes of stack: the loaded image
(`ImageSource`) and that the message is not at the null address, which `CommitPre` does not give, and the sink's code
(`KeepSink`). -/
def KeepOpen (rt : Runtime) (S Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  ImageSource S σ0 T cell sc m0 ∧ proveCommitLoc.msg m0 ≠ 0 ∧ KeepSink rt Ss lanes σ0 T pool wp cell sc msg m0

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`commit_keeping` from one start**, from 3267 to 3673 of `code` placed at `k`, `CommitPost` and `E` of the
direction flag at 3673, `finish`'s (`FinishSpecF`), or a stop: under the callees' contracts, each with `8` bytes of
stack less than the fragment's `S`, the batch width `lanes` in `1..512`, and what the proof leaves open at this start
(`KeepOpen`). The sink's job is the published one, `readJobP`. `J` is `JInst` with the model's part `keepModel` at the
Merkle sink's context (`exists_keepCtx`): at the pins' entry (`keepModel_start`), reading only the builder
(`keepModel_frame`), giving `finish`'s tree after the windows (`keepX_finish`). The job has `Steps` (`pubJob_steps`)
and its calls compose (`readHeap_composes`); `transform`'s run with it is `TransformRun.of_once`, its clauses
`pubReady`, its footprint `sinkFoot` and its step `sinkStep` (`sinkStep_congr`, `keepX_step`). -/
theorem keep_start (hp : NativeRustcX64.Placed code k) {cell tb : BitVec 64} {off : Nat} {E : Bool → Prop}
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpecF rt Sx lanes E)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpecOnce InHole rt Sr Ss cell tb off) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {sponge : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8} {pv : ProverAsm.Statement.TranscriptTier.VecHdr}
    {p : BitVec 64} (ho : Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hopen : KeepOpen rt S Ss lanes σ0 T pool wp cell sc msg m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data ∧ E s.data.df) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  obtain ⟨hI0, hmsg, hopen⟩ := hopen
  have hP := hI0.placed h
  obtain ⟨cx, hcx⟩ := exists_keepCtx h hl0 hl
  refine keep_runF hp h hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr (Ss := 2 ^ 64)
    (J := fun pin => JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin)
    (jStart fun _ _ _ hps => keepModel_start h hS hcx hps) (fun _ ⟨_, _, hps⟩ => jFrame (keepModel_frame hps))
    (fun _ ⟨_, _, hps⟩ => jFree (keepModel_frame hps) fun _ ha =>
      prot_frame h hS (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) ha))
    (fun _ ⟨_, _, hps⟩ => jFinish fun b st _ done _ hb hw hM =>
      keepX_finish h hl0 hl (b_of_pin h hps).2 (keepLog_cut h) b st done hb hw hM.2)
    fun pin ⟨σ, d, hps⟩ => ?_
  -- The flags' gap at `2^62`: the hole unmapped at the start (`CommitPre`), left alone to the pin's entry.
  have hhu : HoleUnmapped m0.dmem := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhu⟩ := h
    exact hhu
  obtain ⟨a, hg, hah⟩ : ∃ a, FlagsGap cx.G0 d.dmem a ∧ ∀ q, InRange a cx.G0 q → InHole q :=
    ⟨BitVec.ofNat 64 (2 ^ 62), flagsGap_of_hole (hhu.of_kept hps.2.2.2.2.2.2.2.2.2) (MerkleInst.G0_le cx),
      gap_in_hole (MerkleInst.G0_le cx)⟩
  obtain ⟨hsink, hSR⟩ := hopen pin σ d hps cx hcx a hg hah
  have hL := layout_of_pin h hS hps
  have hI := inv_of_pin h hS hps
  have hfa := flags_of_pin hps hg
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hcx.hh]
  have hrw := (log_rw_pos h).2
  have hbb := (b_of_pin h hps).2
  have hF : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      ¬ keepFree T sc q := fun q hq => (hI.1 q (.inr (.inr (.inr (.inl hq))))).2.1
  have hh1 : 1 ≤ codeLogOf m0 := (log_rw_pos h).1
  -- `transform`'s run, from its contract off the hole.
  refine ⟨readJobP cx σ0 T sc lanes m0 msg pin a, readJ m0 lanes pin, readHeap lanes m0 pin,
    .of_once htr htb hoff hsink (pubJob_steps h hS hps hcx hfa) (readHeap_composes h hS hps hfa)
      (fun d hd q hq => ⟨transform_stack_off h hSr d hd q hq, fun hf =>
        transform_stack_rt h hSr d hd q hq (show keepArena σ0 T sc lanes m0 pin q from hf).1⟩)
      (fun _ _ _ _ _ hrt hJ => ⟨fun _ hq => job_late h hS hP.start hps hrt hJ hq, fun _ hq =>
        heap_off h hps hrt hJ hq, fun q hq => arena_off h hrt (show keepArena σ0 T sc lanes m0 pin q from hq)⟩)
      (fun d d' hs _ hj hf hc => same_agree
        (show MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d d' from hs) hj hf hc)
      (fun _ _ _ hd hrt h8 => dispatch_off h hSr hd hrt h8)
      (fun _ _ _ _ _ _ _ _ _ hb1 hd hdi h8 hrt hJ => by
        obtain ⟨rfl, rfl⟩ := keep_pins hh1 hrw (b_of_pin h hps).1 hb1 hJ
        exact job_place h hS hSr hP.start hps hd hdi h8 hrt hJ fun _ hq => hq)
      (fun _ _ _ _ _ _ _ _ _ hf hJ => sink_off h ho hS hP hps hf hJ fun _ hq => hq)
      (fun _ _ _ _ _ _ _ _ _ hd hdi hsi h8 hrt hf hN hbuf hJ =>
        call_mem h ho hI0 hmsg hSr hd hdi hsi h8 hrt hf hJ.2.2.1.2.1 hN hbuf)
      fun _ w _ _ _ _ _ _ hb1 hw0 hwb hJ => by
        obtain ⟨rfl, rfl⟩ := keep_pins hh1 hrw (b_of_pin h hps).1 hb1 hJ
        exact runWinAdmissible h hS hps hcx hfa (hSR w hw0 hwb),
    pubReady h hSr hP.start hP.got hP.statics hps hcx hfa,
    sinkFoot hL (fun _ hq => hq) hfa.2 keepArena_rt (keepModel_regions hps),
    sinkStep_congr (readJobP_eff cx σ0 T sc lanes m0 msg pin a) (readJobP_same cx σ0 T sc lanes m0 msg pin a) <|
      sinkStep h hSr hL hF hfa keepArena_rt (read_off_F hI) (fun _ ho => readHeap_sub _ _ (mem_merkleHeap ho))
      hcx.hl hcx.hlh hcx.hh.symm hN
      (hcx.hh ▸ (log_rw_pos h).1) hrw (fun _ _ _ => hcx.hb.symm) (by rw [hcx.hb, hcx.hh]; exact hbb)
      (b_of_pin h hps).1 (ups_of_pin hps).1 (ups_of_pin hps).2 (keepX_step hcx hbb)⟩

/-- **`commit_keeping`'s contract from the starts that hold the loaded image**: from 3267 to 3673 of `code` placed at
`k`, `CommitSpec`'s run from each start with `CommitPre`, with `ImageSource` and a message not at the null address. The
sink's code is asked at these starts only (`KeepSink`).

The premises are the placed `code`, the contracts of the callees with their stacks, and `KeepSink` (`hopen`).
`keep_spec_placed` (`Keep/KeepPlaced.lean`) has no `hopen`, and lists what is left. -/
theorem keep_spec (hp : NativeRustcX64.Placed code k) {cell tb : BitVec 64} {off : Nat}
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx lanes)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpecOnce InHole rt Sr Ss cell tb off) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (hopen : ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
      ImageSource S σ0 T cell sc m0 → KeepSink rt Ss lanes σ0 T pool wp cell sc msg m0) :
    ∀ σ0 T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673))
        (fun m0 => CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 ∧
          (∃ sponge proof pv p, Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) ∧
          ImageSource S σ0 T cell sc m0 ∧ proveCommitLoc.msg m0 ≠ 0)
        (CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg) :=
  fun σ0 T pool wp sc msg htb hoff m0 ⟨h, ⟨_, _, _, _, ho⟩, hI, hmsg⟩ =>
    (keep_start hp hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx (.of_spec hfn) hSr htr hl0 hl htb hoff h ho
      ⟨hI, hmsg, hopen σ0 T pool wp sc msg m0 h hI⟩).mono fun _ => Or.imp_left fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩

#guard_axioms keep_start
#guard_axioms keep_spec

end

end

end ProverAsm.Commit.X64.Keep
