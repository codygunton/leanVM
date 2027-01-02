module

public import ProverAsm.Commit.X64.Keep.CallMem
public import ProverAsm.Commit.X64.Keep.ImagePlaced
public import ProverAsm.Commit.X64.Keep.JobInputs
public import ProverAsm.Commit.X64.Keep.KeepGoal
public import ProverAsm.Commit.X64.Keep.PubReady
public import ProverAsm.Commit.X64.Keep.ReadPlace
public import ProverAsm.Commit.X64.Keep.SinkEntry
public import ProverAsm.Commit.X64.Keep.RunWin
import ProverAsm.Heavy

/-!
# `commit_keeping`'s contract with the published job

`keep_job` has the facts of the sink's job at the builder's blocks. `transform_premises_at_commit` is the run to the
first
call of `transform`, where all its premises hold. `keep_start` runs `commit_keeping` from one start. `keep_spec_image`
runs it
from each start that has `CommitPre`, `KeepTls` and the loaded image (`ImageSource`). `transform`'s contract is
`TransformSpecOnce InHole`, and the sink's job is `readJobP`: its bytes are `readJ` with the read-only memory, its heap
is `readHeap`, and its claims' steps are `runLab`, with the flags' allocation as a step of its own and the claim that
allocates them in the model's state. The model's flags are at `2^62`, in the hole.

`KeepOpen` is what this module leaves open at a start: the loaded image, and the sink's code (`KeepSink`,
`Keep/SinkGoal.lean`). `Keep/SinkCallees.lean` proves `KeepSink` from the placed code and the contracts of its
callees. The job's facts are proved here: `SinkJob.Steps` (`pubJob_steps`), `SinkJob.Composes` (`readHeap_composes`),
`Linearizable` and `ReadySteps` (`runWinAdmissible`), the clauses at `transform`'s calls (`pubReady`), the footprint
and the step of `J`.

**There is no `CommitSpec` here.** `CommitSpec` asks the run from each start with `CommitPre`. `CommitPre` allows a
start where a table of `absorb` is not data memory. The sink's code faults there, so its obligation is false at such a
start, and a theorem with that obligation at each start says nothing.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverAsm.Contract.Commit (TransformSpecOnce TransformPreOnceTo ExactPlanAt)
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Contract.Commit.Room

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

/-- **What `commit_keeping`'s proof leaves open** at a start `m0`, with `S` bytes of stack: the loaded image
(`ImageSource`), which `CommitPre` does not give, and the sink's code (`KeepSink`). -/
def KeepOpenTo (StpS : MachineState → Prop) (rt : Runtime) (S Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  ImageSource S σ0 T cell sc m0 ∧ KeepSinkTo StpS rt Ss lanes σ0 T pool wp cell sc msg m0

/-- `KeepOpenTo` with each stop entry as a stop. -/
abbrev KeepOpen := KeepOpenTo AtStop

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

-- Lean otherwise decides `builder0`'s cut, often.
seal builder0 in
/-- **The Merkle sink's job at the pins `pin`**, the published one (`readJobP`), with its bytes `readJ` and its heap
`readHeap`, at some address `a` of the model's flags: all that `commit_keeping` uses of it.

- `SinkSpec`, at the real stack `Ss`: the contract of the sink's placed code for a call alone (`KeepSink`);
- `SinkJob.Steps` (`pubJob_steps`) and `SinkJob.Composes` (`readHeap_composes`);
- each state at a call of `transform` has `TransformPreOnce` at `Ss` (`CallAt.preOnce`);
- the clauses at the calls (`pubReady`), the footprint (`sinkFoot`) and the step of `J` (`sinkStep_congr`,
  `keepX_step`), at each runtime with a weaker invariant than the start's `rt0`. -/
theorem keep_job {StpS : MachineState → Prop} {rt0 : Runtime} (hw : Weaker rt0 rt) {lanes Sr Ss : Nat} (hSr : Sr + 8 ≤ S)
    {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt0 S σ0 T pool wp cell sc proveCommitLoc msg m0) (ho : KeepTls S σ0 T pool wp cell sc msg m0)
    (hopen : KeepOpenTo StpS rt S Ss lanes σ0 T pool wp cell sc msg m0) {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg)
    {pin : JPins} (hpin : ∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    ∃ a, Sink.SinkSpecTo StpS rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
        (readHeap lanes m0 pin) ∧
      ((∃ d, (readJobP cx σ0 T sc lanes m0 msg pin a).Inv d) → (readJobP cx σ0 T sc lanes m0 msg pin a).Steps) ∧
      (readJobP cx σ0 T sc lanes m0 msg pin a).Composes (readJ m0 lanes pin) (readHeap lanes m0 pin) ∧
      (∀ b w buf ev tb σ lines d, CallAt rt S Sr (2 ^ 64) σ0 T pool wp cell sc m0 msg
          (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
          (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) b w buf ev tb σ lines d →
        TransformPreOnceTo StpS InHole Host.exe rt Sr Ss σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf)
          (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin) d) ∧
      SinkReadyAt S rt Sr (2 ^ 64) σ0 T pool wp cell sc m0 msg (readJobP cx σ0 T sc lanes m0 msg pin a)
        (readJ m0 lanes pin) (readHeap lanes m0 pin)
        (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) ∧
      SinkFoot σ0 T sc m0 msg (readJobP cx σ0 T sc lanes m0 msg pin a)
        (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) ∧
      ∀ r, Weaker rt0 r → SinkStep r Sr σ0 T pool wp cell sc m0 msg (readJobP cx σ0 T sc lanes m0 msg pin a)
        (readHeap lanes m0 pin) (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin) := by
  have hS : 8 ≤ S := by omega
  have hs := fun r (hr : Weaker rt0 r) => h.weak hr
  replace h := h.weak hw
  obtain ⟨hI0, hopen⟩ := hopen
  have hP := hI0.placed h
  obtain ⟨σ, d, hps⟩ := hpin
  -- The flags' gap at `2^62`: the hole unmapped at the start (`CommitPre`), left alone to the pin's entry.
  have hhu : HoleUnmapped m0.dmem := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhu, -⟩ := h
    exact hhu
  obtain ⟨a, hg, hah⟩ : ∃ a, FlagsGap cx.G0 d.dmem a ∧ ∀ q, InRange a cx.G0 q → InHole q :=
    ⟨BitVec.ofNat 64 (2 ^ 62), flagsGap_of_hole (hhu.of_kept hps.2.2.2.2.2.2.2.2.2) (MerkleInst.G0_le cx),
      gap_in_hole (MerkleInst.G0_le cx)⟩
  obtain ⟨hsink, hSR⟩ := hopen pin σ d hps cx hcx a hg hah
  have hL := layout_of_pin h hS hps
  have hPl := keepPlace_ok (msg := msg) h hS hps
  have hCx := hcx.place (pin := pin) h
  have hI := inv_of_pin h hS hps
  have hfa := flags_of_pin hps hg
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hcx.hh]
  have hrw := (log_rw_pos h).2
  have hbb := (b_of_pin h hps).2
  have hF : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      ¬ keepFree T sc q := fun q hq => (hI.1 q (.inr (.inr (.inr (.inl hq))))).2.1
  have hh1 : 1 ≤ codeLogOf m0 := (log_rw_pos h).1
  exact ⟨a, hsink, pubJob_steps hPl hCx hfa, readHeap_composes hPl hfa, fun _ _ _ _ _ _ _ _ hc => hc.preOnce
      (fun d hd q hq => ⟨transform_stack_off h hSr d hd q hq, fun hf =>
        transform_stack_rt h hSr d hd q hq (show keepArena σ0 T sc lanes m0 pin q from hf).1⟩)
      (fun _ _ _ _ _ hrt hJ => ⟨fun _ hq => job_late h hS hP.start hps hrt hJ hq, fun _ hq =>
        heap_off h hps hrt hJ hq, fun q hq => arena_off h hrt (show keepArena σ0 T sc lanes m0 pin q from hq)⟩)
      (fun d d' hs _ hj hf hc => same_agree
        (show MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d d' from hs) hj hf hc)
      (fun _ _ _ hd hrt h8 => dispatch_off h hSr hd hrt h8)
      (fun _ _ _ _ _ _ _ _ _ hb1 hd hdi hsi h8 hrt hN hJ => by
        obtain ⟨rfl, rfl⟩ := keep_pins hh1 hrw (b_of_pin h hps).1 hb1 hJ
        exact job_place h hS hSr hP.start hps hd hdi h8 hrt hJ (fun _ hq => hq)
          (job_inputs h hS hI0 hps hsi hN hJ fun _ hq => hq))
      (fun _ _ _ _ _ _ _ _ _ hf hJ => sink_off h ho hS hP hps hf hJ fun _ hq => hq)
      (fun _ _ _ _ _ _ _ _ _ hd hdi hsi h8 hrt hf hN hbuf hJ =>
        call_mem h ho hI0 hSr hd hdi hsi h8 hrt hf hJ.2.2.1.2.1 hN hbuf)
      fun _ w _ _ _ _ _ _ hb1 hw0 hwb hJ => by
        obtain ⟨rfl, rfl⟩ := keep_pins hh1 hrw (b_of_pin h hps).1 hb1 hJ
        exact runWinAdmissible hPl hCx hfa (keepPlace_args w) (hSR w hw0 hwb),
    pubReady h hSr hP.start hP.got hP.statics hps hcx hfa,
    sinkFoot hL (fun _ hq => hq) hfa.2 keepArena_rt (keepModel_regions hps),
    fun r hr => sinkStep_congr (readJobP_eff cx σ0 T sc lanes m0 msg pin a)
      (readJobP_same cx σ0 T sc lanes m0 msg pin a) <|
      sinkStep (hs r hr) hSr hL hF hfa keepArena_rt (read_off_F hI) (fun _ ho => List.mem_append_left _ (mem_merkleHeap ho))
      hcx.hl hcx.hlh hcx.hh.symm hN
      (hcx.hh ▸ (log_rw_pos h).1) hrw (fun _ _ _ => hcx.hb.symm) (by rw [hcx.hb, hcx.hh]; exact hbb)
      (b_of_pin h hps).1 (ups_of_pin hps).1 (ups_of_pin hps).2 (keepX_step hcx hbb)⟩

/-- **`commit_keeping` from one start**, from 3267 to 3673 of `code` placed at `k`, `CommitEnd` and `E` of the
direction flag at 3673, `finish`'s (`FinishSpecH`), or a stop: under the callees' contracts, each with `8` bytes of
stack less than the fragment's `S`, the batch width `lanes` in `1..512`, and what the proof leaves open at this start
(`KeepOpen`). The sink's job is the published one, `readJobP`. `J` is `JInst` with the model's part `keepModel` at the
Merkle sink's context (`exists_keepCtx`): at the pins' entry (`keepModel_start`), reading only the builder
(`keepModel_frame`), giving `finish`'s tree after the windows (`keepX_finish`). `keep_job` has the job's facts, and
`transform`'s run with it is `TransformRun.of_once`. -/
theorem keep_start (hp : NativeRustcX64.Placed code k) {cell tb : BitVec 64} {off : Nat} {E : Bool → Prop}
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : ∀ nl, NewSpecAt rt rt True Sn lanes nl) (hSd : Sd + 8 ≤ S)
    (hstd : ∀ dim, StandardSpecAt rt rt True Sd dim)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec rt Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpecH rt Sx lanes E)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpecOnce InHole rt Sr Ss cell tb off) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (ho : KeepTls S σ0 T pool wp cell sc msg m0)
    (hopen : KeepOpen rt S Ss lanes σ0 T pool wp cell sc msg m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitEnd rt S σ0 T pool wp cell sc msg m0 s.data ∧ E s.data.df) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  obtain ⟨cx, hcx⟩ := exists_keepCtx h hl0 hl
  refine keep_runF hp h hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr (Ss := 2 ^ 64)
    (J := fun pin => JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin)
    (jStart fun _ _ _ hps => keepModel_start h hS hcx hps) (fun _ ⟨_, _, hps⟩ => jFrame (keepModel_frame hps))
    (fun _ ⟨_, _, hps⟩ => jFree (keepModel_frame hps) fun _ ha =>
      prot_frame h hS (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) ha))
    (fun _ ⟨_, _, hps⟩ => jFinish fun b st _ done _ hb hw hM =>
      ⟨keepModel_set h hS hps (keepX_pin h (b_of_pin h hps).2 hw hM.2 ▸ hM), keepX_finish h hl0 hl
        (b_of_pin h hps).2 (keepLog_cut h) b st done hb hw hM.2⟩)
    fun _ hps => ?_
  obtain ⟨_, hsink, hst, hcomp, hpre, hready, hfoot, hstep⟩ := keep_job .rfl hSr h ho hopen hcx hps
  exact ⟨_, _, _, .of_once htr htb hoff hsink hst hcomp hpre, hready, hfoot, hstep _ .rfl⟩

/-- **All premises of `transform` at `commit_keeping`'s call, with the Merkle sink**, for the state `d` there: a window
`w` of `2^b` at `buf`; the runtime `σ` and the scratches' lines after the code since the start; and for the sink's job
at the builder's blocks `pin` (`readJobP`, `readJ`, `readHeap`):

- `SinkSpec` at the real stack `Ss`, `SinkJob.Steps`, `SinkJob.Composes`, and the window's words off the job's `Fresh`;
- `TransformPreOnce`, which has `transform`'s own stack of `Sr` bytes, its frame and arguments, the pool's workers with
  their scratches, and `SinkAdmissibleOnce` for the claims between the threads. -/
def TransformCallAtTo (StpS : MachineState → Prop) (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) (b w : Nat) (buf : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (cx : Ctx) (pin : JPins) (a : BitVec 64) (d : MachineData) : Prop :=
  b ≤ 1 ∧ 0 < w ∧ w ≤ 2 ^ b ∧ DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
    (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
    let j := readJobP cx σ0 T sc lanes m0 msg pin a
    Sink.SinkSpecTo StpS rt Ss (keepSink m0) j (readJ m0 lanes pin) (readHeap lanes m0 pin) ∧ j.Steps ∧
      j.Composes (readJ m0 lanes pin) (readHeap lanes m0 pin) ∧
      (∀ q, InRange buf (8 * winWords m0 b) q → ¬ j.Fresh q) ∧
      TransformPreOnceTo StpS InHole Host.exe rt Sr Ss σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf) j
        (readJ m0 lanes pin) (readHeap lanes m0 pin) d

/-- `TransformCallAtTo` with each stop entry as a stop. -/
abbrev TransformCallAt := TransformCallAtTo AtStop

/-- `TransformCallAtTo` for some window, runtime and blocks. -/
def TransformCallTo (StpS : MachineState → Prop) (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 d : MachineData) : Prop :=
  ∃ b w buf σ lines cx pin a, TransformCallAtTo StpS rt Sr Ss lanes σ0 T pool wp cell sc msg m0 b w buf σ lines cx pin a d

/-- `TransformCallTo` with each stop entry as a stop. -/
abbrev TransformCall := TransformCallTo AtStop

/-- **`transform`'s run from the calls of the commitment**, from the runtime `rtC` to `rt'`: from each state at a call
with all premises at `rt` (`TransformCallAt`) where the invariant of `rtC` holds, `transform` returns with
`TransformPost` at `rt'`, the hole left alone and the exact plan, or stops (`Stp`). The invariants of `rtC` and `rt'` can say how much
room the heap has. -/
def TransformOnceTo (StpS Stp : MachineState → Prop) (rtC rt rt' : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  ∀ b w buf σ lines cx pin a d,
    TransformCallAtTo StpS rt Sr Ss lanes σ0 T pool wp cell sc msg m0 b w buf σ lines cx pin a d → rtC.Inv σ d.dmem →
    Eventually (step1 Host.exe) (fun s => (s.pc = retOf d ∧ rspOf s.data = rspOf d + 8#64 ∧
      TransformPost rt' Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf)
        (readJobP cx σ0 T sc lanes m0 msg pin a) (readHeap lanes m0 pin) d s.data ∧ HoleKept d s.data ∧
        ExactPlanAt T (keepArgs m0 msg b w buf) (reg d .rdi) s.data.dmem) ∨ Stp s)
      ⟨d, Kraken.label! transformLabel⟩

/-- `TransformOnceTo` for a sink with each stop entry as a stop. -/
abbrev TransformTo (Stp : MachineState → Prop) := TransformOnceTo AtStop Stp

/-- **The run from the commitment's start to its first call of `transform`** (3567, its return address 3568): the state
at the entry of `transform` has all premises of the contract `TransformSpecOnce`, with the Merkle sink
(`TransformCall`), or the run stops (`KeepStop`). The callees on the path are `new`, `standard` and `malloc`, from the
runtime `rt1` at the start to `rt2` at the call (`KeepCallees`), whose invariant holds there too. Neither `transform`'s
contract nor `drain`'s is a premise. -/
theorem transform_premises_at_commit {StpS : MachineState → Prop} (hp : NativeRustcX64.Placed code k) {cell : BitVec 64} {lanes Sr Ss : Nat}
    {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    {rt1 rt2 : Runtime} {F : Prop} (hw : Weaker rt2 rt) (hc : KeepCallees rt1 rt2 F S lanes m0) (hSr : Sr + 8 ≤ S)
      (hl0 : 0 < lanes)
    (hl : lanes ≤ 512) (h : CommitPre rt1 S σ0 T pool wp cell sc proveCommitLoc msg m0)
      (ho : KeepTls S σ0 T pool wp cell sc msg m0)
    (hopen : KeepOpenTo StpS rt S Ss lanes σ0 T pool wp cell sc msg m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Kraken.label! transformLabel ∧
      retOf s.data = Host.addrOf (k + 3568) ∧ TransformCallTo StpS rt Sr Ss lanes σ0 T pool wp cell sc msg m0 s.data ∧
        ∃ σ, rt2.Inv σ s.data.dmem) ∨ KeepStop F m0 s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  have h1 := h
  replace h := (h.weak hc.weaker).weak hw
  obtain ⟨cx, hcx⟩ := exists_keepCtx h hl0 hl
  refine keep_to_call hp hw h1 hc hSr (Ss := 2 ^ 64)
    (J := fun pin => JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin)
    (jStart fun _ _ _ hps => keepModel_start h hS hcx hps) (fun _ ⟨_, _, hps⟩ => jFrame (keepModel_frame hps))
    fun pin hps => ?_
  obtain ⟨a, hsink, hst, hcomp, hpre, hready, -, -⟩ := keep_job .rfl hSr h ho hopen hcx hps
  refine ⟨_, _, _, hready, fun b w buf ev tb σ lines d hc => ?_⟩
  have ⟨hb1, hw0, hwb, _, _, _, hrt, _, _, _, _, hAw, hc'⟩ := id hc
  exact ⟨b, w, buf, σ, lines, cx, pin, a, hb1, hw0, hwb, hrt, hps, hsink, hst ⟨_, hc'.2.2.2.2.1.1⟩, hcomp, hAw,
    hpre b w buf ev tb σ lines d hc⟩

/-- **`commit_keeping`'s contract from the starts that hold the loaded image**: from 3267 to 3673 of `code` placed at
`k`, `CommitSpec`'s run from each start with `CommitPre`, `KeepTls` and `ImageSource`. The sink's code is asked at these
starts only (`KeepSink`).

The premises are the placed `code`, the contracts of the callees with their stacks, and `KeepSink` (`hopen`).
`keep_spec_placed` (`Keep/KeepPlaced.lean`) has no `hopen`, and lists what is left. -/
theorem keep_spec_image (hp : NativeRustcX64.Placed code k) {cell tb : BitVec 64} {off : Nat} {E : Bool → Prop}
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : ∀ nl, NewSpecAt rt rt True Sn lanes nl) (hSd : Sd + 8 ≤ S)
    (hstd : ∀ dim, StandardSpecAt rt rt True Sd dim)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec rt Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpecH rt Sx lanes E)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpecOnce InHole rt Sr Ss cell tb off) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (hopen : ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
      ImageSource S σ0 T cell sc m0 → KeepSink rt Ss lanes σ0 T pool wp cell sc msg m0) :
    ∀ σ0 T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673))
        (fun m0 => CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 ∧
          KeepTls S σ0 T pool wp cell sc msg m0 ∧ ImageSource S σ0 T cell sc m0)
        (CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg) :=
  fun σ0 T pool wp sc msg htb hoff m0 ⟨h, ho, hI⟩ =>
    (keep_start hp hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr htr hl0 hl htb hoff h ho
      ⟨hI, hopen σ0 T pool wp sc msg m0 h hI⟩).mono fun _ => Or.imp_left fun ⟨h1, h2, _⟩ => ⟨h1, h2.post⟩

#guard_axioms keep_start
#guard_axioms transform_premises_at_commit
#guard_axioms keep_spec_image

end

end

end ProverAsm.Commit.X64.Keep
