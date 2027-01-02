import ProverAsm.Contract.Bus.Rows.Kit
import ProverAsm.Commit.X64.CallMatrixTarget
import ProverAsm.Model.KeccakGkr.Stage.LayerAt
import ProverX64V3Clmul.KeccakGkr.Rows.Stack
import ProverX64V3Clmul.KeccakGkr.WitLayer.WordsTarget
import ProverX64V3Clmul.KeccakGkr.Prove.TCallShared
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
import ProverAsm.Heavy

/-!
# C9.13 and C9.14: `prover::prove_layer`, a layer of the Keccak GKR

Both rows start at the ENTRY of `prove_layer` with its landed precondition (`ProveLayerPre`, `LayerImage`) and the facts that the code needs besides (`LayerEntry`). A start inside the function would have
to name each register and each word of the frame that the code reads later. The full state at a cut is a lemma of the proof side, which the next row's proof uses.

**What a row promises at its cut** is what the next stage and the end theorem need: the specification's own state there (`layerAt`, `Model/KeccakGkr/Stage/LayerAt.lean`), the transcript and the proof's
bytes, the next claim's point so far, the claim's value, the heap blocks that the frame holds, the pool and the runtime, and the words by which the function returns.

**First arrival.** The cuts after a round are in loops, so the run comes to the directive once a round. A row says that the run comes there with round `r`'s data. That it comes there for the first time with
this data is the end theorem's.

**The ends are refused allocations**, computed from the code. No panic is an end: the length of the claim's point, its 1600 weights and the count of the witness's blocks are premises, and by them each
bounds check holds.
-/

namespace ProverX64V3Clmul.KeccakGkr.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap psSize)
open ProverAsm.Contract.Prove.EntryImage (LinkOk proveImageAll)
open ProverAsm.Contract.Prove.Cut ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Contract.Bus.Rows (BusCalls BodyKept rbpSlots)
open ProverX64V3Clmul.KeccakGkr.Prove (ProveLayerPre ProveLayerPost LayerImage proveLayerSym scratchBlocks claimBlocks drive drive_bind)
open ProverX64V3Clmul.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

abbrev layerCode : List Directive := ProverProveLayer.code

/-! ## The entry -/

/-- **A call of `prove_layer`**: the steps of the `KECCAK` table with the committed column `col`, and of the precondition the runtime's state, the dispatches' memory, the bytes of the witness, the claim with its
two blocks, the scratch's two blocks, the transcript. -/
structure LayerArgs where
  steps : Nat
  col : Array K
  fresh : ProverAsm.Model.KeccakGkr.Witness.Buf
  σ : RtState
  X : ProverX64V3Clmul.Mle.FillTab.Disp
  lines : Nat → BitVec 64 × Nat
  Rd : BitVec 64 → Prop
  claim : KeccakClaim
  pb : BitVec 64 × Nat
  wb : BitVec 64 × Nat
  table : BitVec 64 × Nat
  pads : BitVec 64 × Nat
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  heap : PsHeap

namespace LayerArgs

variable (a : LayerArgs)

/-- The witness that `from_committed` makes of the column. -/
def witness : ProverAsm.Model.KeccakGkr.Witness.WitnessM := stageWitness a.steps a.col a.fresh

/-- The committed column as the specification reads it. -/
def word (n : Nat) : K := a.col.getD n 0

/-- The workers' scratches. -/
def sc : Scratches := ⟨a.X.tbs, a.X.off, a.lines⟩

/-- What the call may write besides the memory of code that dispatches: the result, the transcript, the scratch's blocks. -/
def writes (m0 : MachineData) : List (BitVec 64 × Nat) := (reg m0 .rdi, 456) :: (reg m0 .rsi, psSize) :: scratchBlocks a.table a.pads ++ a.heap.proof.block 1

/-- **The specification's prover of this layer after `r` rounds** over the packs and segments. -/
def at_ (d r : Nat) : Script LayerState := layerAt a.word (packLog a.steps) d a.claim r

end LayerArgs

/-- The frame: six pushes, up to 24 bytes to a multiple of 32, and 74464 bytes. -/
abbrev layerFrame : Nat := 74536

/-- **The call's entry**, for layer `d`: the landed precondition on the witness of the committed column, the linked file's read-only objects, and what the code needs besides.

Each premise and who gives it:

- `link`: the file's objects are where its link puts them, by which the constants are aligned. The call's `CallImage`;
- `column`: the column is the one that the witness's build writes for the steps' inputs (`Witness::write_committed`, the KECCAK column of the build). With it the code's layer is the specification's
  (`LayerEntry.model`), and the witness has each block that a job asks for (`LayerEntry.blocks`);
- `reads`: the witness's bytes are data memory, and the 88 bytes of the witness itself are among them. Prove's frame, which has the result of `from_committed`;
- `point`, `weights`: the claim's shape, by which the bounds checks hold. The first claim at the start of the depth loop (C9.12), and then each layer for the next one (`next_shape`);
- `scratch`: the lengths of the scratch's two buffers, by which its splits hold: the table's 2^(P - 3) rows and half as many again, and two rows of padding; and the table's buffer is aligned. The one `Scratch::new` before the depth loop;
- `proof`: the proof so far is short, by which no buffer of it has too large a size. The bound on the whole proof;
- `ground`: no challenge of a grind waits, as the layer sends first. Each stage before it ends so, and a layer does;
- `ready`, `inTask`, `thread`: the pool is set up, with one thread too, and `IN_TASK` is the thread's. Prove's entry;
- `dtpoff`, `atexit`: the place of `SCRATCH` in a thread's block, and the destructor function is linked. Prove's entry. -/
structure LayerEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) (a : LayerArgs) (d : Nat) (m : MachineData) : Prop where
  pre : ProveLayerPre rt S a.σ a.X a.lines a.Rd a.witness a.claim a.pb a.wb a.table a.pads a.sponge a.proof a.openings a.heap m
  image : LayerImage a.σ a.X a.lines S a.pb a.wb a.table a.pads a.heap m
  link : LinkOk proveImageAll
  step : reg m .r8 = BitVec.ofNat 64 d ∧ d < keccakDepth
  column : ∃ inputs : Array LeanVM.Semantics.KeccakState, inputs.size = a.steps ∧ ProverAsm.Model.KeccakGkr.Witness.WrittenBy (packLog a.steps) inputs a.col
  point : a.claim.point.length = packLog a.steps + 1
  weights : a.claim.weights.length = 1600
  reads : (∀ p, a.Rd p → (m.dmem.get? p).isSome) ∧ NoWrap (reg m .rdx) 88 ∧ ∀ i < 88, a.Rd (reg m .rdx + BitVec.ofNat 64 i)
  proof : a.proof.length < 2 ^ 32
  ground : a.sponge.ground = none
  scratch : a.table.2 = 7200 * 2 ^ (packLog a.steps - 3) ∧ a.pads.2 = 9600 ∧ a.table.1.toNat % 8 = 0
  ready : PoolReady a.σ a.X.T a.X.p a.X.wp a.X.cell a.sc m.dmem
  inTask : a.X.it = tb + addrOf inTaskDtpoffLabel
  thread : a.X.tbs 0 = tb ∧ a.X.cell = cell ∧ a.X.off = off
  dtpoff : ScratchDtpoff off
  atexit : CxaThreadAtexitLinked

/-- **The entry has `SharedApart`**: what a dispatch reads and its workers write is off the call's stack, its arguments' regions, the transcript and its blocks. The precondition says it through `Disp.Shared`. -/
theorem LayerEntry.sharedApart [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} {a : LayerArgs} {d : Nat} {m : MachineData} (H : LayerEntry rt S tb cell off a d m) :
    SharedApart a.σ S a.X.p a.X.wp a.X.T a.X.cell a.sc ((reg m .rsi, psSize) :: ((reg m .rdi, 456) :: (reg m .rcx, 48) :: (reg m .r9, 456) :: scratchBlocks a.table a.pads ++ claimBlocks a.pb a.wb) ++ a.heap.blocks) m [] :=
  H.pre.1.sharedApart

/-! ## The ends -/

/-- **The jobs that `prove_layer` publishes**: a part of the product polynomial, the skip sums, the first table, a fold of the table. Each claim makes its worker's buffers. -/
def layerJobCodes : List (List Directive) := [ProverPartClosure1.code, SkipClmulSkipBlockClosure1.code, ProverSumsClosure1.code, ProverSumsClosure12.code]

/-- **The allocations of these jobs**, each code at its place. The jobs of its callees (`eq_table`'s) allocate nothing. -/
def layerJobAllocs [Host] (calls : List LibSite) : Prop := ∃ ks : List Nat, List.Forall₂ (fun F k ↦ Placed F k) layerJobCodes ks ∧
  calls = (List.zip layerJobCodes ks).flatMap fun (F, k) ↦ allocsOf F k 0 F.length

/-- **`prove_layer` and its jobs call each allocation by its name**: no end is hidden behind a register. -/
theorem layer_no_hidden_alloc : ∀ F ∈ layerCode :: layerJobCodes, NamesAllocs F := by decide +kernel

/-- **The one failure of a run from `s0`**: a refused allocation of the function, of a function that it calls, or of a claim of a dispatch in this run. No panic is among them. -/
def LayerRefused [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  ∃ calls, layerJobAllocs calls ∧ StageStop { stageOf layerCode k 0 layerCode.length with disps := [⟨Kraken.label! proveLayerSym, calls⟩] } s0 st

/-! ## The state at a cut -/

/-- Word `o` of the body's frame, for the call entered at `m0`: the body puts RSP at a multiple of 32, then 74464 bytes. -/
def lf (m0 : MachineData) (o : Nat) : BitVec 64 := ((rspOf m0 - 48#64) &&& BitVec.ofInt 64 (-32)) - 74464#64 + BitVec.ofNat 64 o

/-- **What a cut in `prove_layer` keeps of the call `a` entered at `m0`** (`BodyKept`). The claim, the witness and the constants are in no written range, so they are as at the entry. The call may take the proof's old
block. -/
abbrev LayerKept [Kraken.Labels] (rt : Runtime) (S : Nat) (tb : BitVec 64) (a : LayerArgs) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  BodyKept rt S a.σ a.X.T a.X.p a.X.wp tb a.X.cell a.sc (a.heap.proof.block 1) (a.writes m0) (lf m0 0) (rbpSlots m0) m0 σ' lines own m

/-- **The transcript at a cut**: the sponge `sp` and the proof's bytes `pf` in the caller's `ProverState`, the openings as they were, the proof's block held. -/
def LayerTranscript (own : List (BitVec 64 × Nat)) (σ' : RtState) (a : LayerArgs) (m0 : MachineData) (sp : Sponge) (pf : List UInt8) (m : MachineData) : Prop :=
  ∃ pv, ProverStateAt σ' m.dmem (reg m0 .rsi) sp pf a.openings { a.heap with proof := pv } ∧ ∀ b ∈ pv.block 1, b ∈ own

/-- **After a round over the packs and segments**: the next claim's point so far, as the `Vec` at 1432, its buffer held; the claim's value at 1888. -/
def RoundHeld (own : List (BitVec 64 × Nat)) (a : LayerArgs) (m0 : MachineData) (x : LayerState) (m : MachineData) : Prop :=
  VecHeld own m.dmem (lf m0 1432) x.rs ∧ EsAt m.dmem (lf m0 1888) [x.value a.claim]

/-! ## The cuts -/

/-- `ProverState::add_scalar`. -/
def addScalarSym : Label := "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState10add_scalar"
/-- `prover::bind`: it sends a round, draws its challenge, and updates the claim's value and the point. -/
def bindSym : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4bind"

/-- The return of the 47th `add_scalar`, which sends the product polynomial's last coefficient. -/
def productSent : Nat := Deployment.C2.Target.callIndex layerCode addScalarSym 46 + 1
/-- The return of `bind` in the loop over the table. The first call of `bind` is the skip rounds'. -/
def tableBound : Nat := Deployment.C2.Target.callIndex layerCode bindSym 1 + 1

theorem productSent_isCall : productSent = 1239 ∧ 1238 ∈ Deployment.C2.Target.directCalls layerCode addScalarSym ∧
    (Deployment.C2.Target.directCalls layerCode addScalarSym).length = 47 + 6 := by decide +kernel
theorem tableBound_isCall : tableBound = 6709 ∧ 6708 ∈ Deployment.C2.Target.directCalls layerCode bindSym ∧
    (Deployment.C2.Target.directCalls layerCode bindSym).length = 2 := by decide +kernel

/-! ## The rows -/

/-- **A row of `prove_layer`**: from its entry, for each call, the run comes to `Cut`, or an allocation was refused. -/
def FromLayer [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat)
    (Cut : (k S : Nat) → (a : LayerArgs) → (d : Nat) → (m0 : MachineData) → MachineState → Prop) : Prop :=
  BusCalls rt S0 Sw tb cell off → ∀ k, Placed layerCode k → ∀ S a d m0, layerStack S0 ≤ S → rt.budget = S0 → LayerEntry rt S tb cell off a d m0 →
    Eventually (step1 Host.exe) (fun st ↦ Cut k S a d m0 st ∨ LayerRefused k ⟨m0, Kraken.label! proveLayerSym⟩ st) ⟨m0, Kraken.label! proveLayerSym⟩

/-- **C9.13, the product polynomial and the skip rounds** (`prover.rs`): from the entry of `prove_layer` to two cuts.

*The product is sent* (the return of the 47th `add_scalar`): the transcript has the specification's 47 coefficients for the layer's masks, and no challenge is drawn after them (`layerSent`). So the point `s`,
which the code draws next, depends on all of them.

*The skip rounds are done* (block 375): `s` is drawn and four rounds over the packs of a group are done, from sums of bit products. There the machine holds the specification's state (`layerAt 4`): the
transcript with the four messages, the four challenges in the order of the draws, and the claim's value, which is the last message's polynomial at the last challenge (`value_round`).

The sums by which the code makes these messages are on the written blocks and, once, the padding block. Whether the thread itself or the pool's workers add them up is not visible in the state. The one
other end is a refused allocation. -/
def JoinedLayerSkip [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (FromLayer rt S0 Sw tb cell off fun k S a d m0 st ↦ st.pc = Host.addrOf (k + productSent) ∧ ∃ σ' lines own sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (layerSent a.word (packLog a.steps) d a.claim) a.sponge a.proof = some ((), sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data) ∧
  FromLayer rt S0 Sw tb cell off fun _ S a d m0 st ↦ st.pc = Kraken.label! ".LProverProveLayer_375" ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ RoundHeld own a m0 x st.data

/-- **C9.14, the rounds over the table, and the whole layer**: from the entry of `prove_layer` to three cuts.

*After each round over the table*: for each round `r` from the fifth to the last, at the return of its `bind`, the machine holds the specification's state after `r + 1` rounds (`layerAt (r + 1)`), as in C9.13.
The code makes the message of a round from a pass over the table, or from the pass before it, which gave two rounds; and where the claim's coordinate is zero it adds up the value at one by itself. The text says
the same of each.

*The table's last row*: all rounds are done, and the one row that is left is in the standard basis, 1600 scalars, in a held block whose address is at 464. It is the specification's row at the whole point.

*The return*: the landed postcondition (`ProveLayerPost`) for the specification's layer. The next claim is at the result, in blocks of its own, and the transcript has the layer. So these three give
`prove_layer`'s contract with a refused allocation as its one other end (`layerReturn_contract`).

The table's rows in the power basis, the padding rows and the sums of a pass are facts of the proof's invariant and not of this row. -/
def LayerTablesAndPass [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ r, 4 ≤ r → FromLayer rt S0 Sw tb cell off fun k S a d m0 st ↦ r < a.claim.point.length → st.pc = Host.addrOf (k + tableBound) ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.at_ d (r + 1)) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ RoundHeld own a m0 x st.data) ∧
  (FromLayer rt S0 Sw tb cell off fun _ S a d m0 st ↦ st.pc = Kraken.label! ".LProverProveLayer_783" ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.at_ d a.claim.point.length) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ VecHeld own st.data.dmem (lf m0 1432) x.rs ∧
    ∃ row : BitVec 64, WordAt st.data.dmem (lf m0 464) 8 row.toNat ∧ Held own row 38400 ∧ EsAt st.data.dmem row x.row) ∧
  FromLayer rt S0 Sw tb cell off fun _ S a _ m0 st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    ProveLayerPost rt S a.σ a.X a.lines (fun _ ↦ layerProve a.word (packLog a.steps)) a.witness a.claim a.table a.pads a.sponge a.proof a.openings a.heap m0 st.data

/-! ## The checks -/

section checks

variable {m0 m : MachineData} {own own' : List (BitVec 64 × Nat)} {a : LayerArgs}

/-- **The code's model runs the specification's layer** at an entry, so the third part of C9.14 is the landed postcondition for the deployed layer (`stageLayer`). -/
theorem LayerEntry.model [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off d : Nat} (h : LayerEntry rt S tb cell off a d m) :
    stageLayer a.witness d a.claim = layerProve a.word (packLog a.steps) d a.claim :=
  have ⟨_, hs, hw⟩ := h.column
  stageLayer_spec a.fresh hs hw h.step.2 h.point

/-- **The witness's blocks at an entry**: the steps fit the shape, so the written blocks are among the shape's; and the witness in memory has each block of a round up to 24, written or the padding block, with the
model's words. So no bounds check of `Witness::layer` fails in a job. -/
theorem LayerEntry.blocks [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off d : Nat} (h : LayerEntry rt S tb cell off a d m) :
    a.witness.written ≤ a.witness.shape.nBlocks ∧ ∃ V, WitLayer.WitAt (reg m .rdx) V m.dmem ∧ (∀ p, WitLayer.WitFp (reg m .rdx) V p → a.Rd p) ∧
      ∀ r ≤ 24, ∀ g < a.witness.shape.nBlocks, WitLayer.HasBlock V r g ∧ ∀ i, WitLayer.blocksOf V r g i = (a.witness.layer r g i).toBitVec := by
  obtain ⟨hP, hn⟩ := packLog_spec a.steps
  have hs : ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape a.steps) = ⟨packLog a.steps + 4, 12⟩ := stageWitness_shape a.steps a.col a.fresh
  refine ⟨?_, WitLayer.rebuilt_block (show (ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape a.steps)).Valid by rw [hs]; exact ⟨by show 9 ≤ packLog a.steps + 4; omega, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩) h.pre.2.1 h.reads.2.1 (fun i hi ↦ ⟨h.reads.2.2 i hi, h.reads.1 _ (h.reads.2.2 i hi)⟩) h.reads.1⟩
  have hle := steps_le a.steps
  rw [hn] at hle
  have h9 : 2 ^ (packLog a.steps + 4) = 2 ^ (packLog a.steps - 5) * 512 := by
    rw [show packLog a.steps + 4 = packLog a.steps - 5 + 9 by omega, pow_add]
    rfl
  rw [show a.witness.written = (a.steps + 511) / 512 from rfl, LayerArgs.witness, stageWitness_shape]
  show _ ≤ 2 ^ (packLog a.steps + 4) / 512
  omega

/-- **C9.14 gives `prove_layer`'s contract**, the postcondition that the depth loop takes, and a refused allocation as the one other end. -/
theorem layerReturn_contract [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat} (h : LayerTablesAndPass rt S0 Sw tb cell off) (hB : BusCalls rt S0 Sw tb cell off) {k S d : Nat} {m0 : MachineData}
    (hp : Placed layerCode k) (hS : layerStack S0 ≤ S) (hb : rt.budget = S0) (hE : LayerEntry rt S tb cell off a d m0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ProveLayerPost rt S a.σ a.X a.lines stageLayer a.witness a.claim a.table a.pads a.sponge a.proof a.openings a.heap m0 st.data) ∨ LayerRefused k ⟨m0, Kraken.label! proveLayerSym⟩ st) ⟨m0, Kraken.label! proveLayerSym⟩ := by
  refine (h.2.2 hB k hp S a d m0 hS hb hE).mono fun st ↦ Or.imp_left fun ⟨h1, h2, cl, sp, pf, σ', pb, wb, h3, h4⟩ ↦ ⟨h1, h2, cl, sp, pf, σ', pb, wb, ?_, h4⟩
  have hd : (reg m0 .r8).toNat = d := by
    rw [hE.step.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hE.step.2 (by decide))]
  rw [hd] at h3 ⊢
  rw [hE.model]
  exact h3

/-- **The next layer's claim has the shape that `LayerEntry` asks for**, so the depth loop goes on with no premise of its own on the claim. -/
theorem next_shape {d : Nat} {sp sp' : Sponge} {pf pf' : List UInt8} {c : KeccakClaim} (hp : a.claim.point.length = packLog a.steps + 1)
    (h : drive (layerProve a.word (packLog a.steps) d a.claim) sp pf = some (c, sp', pf')) : c.point.length = packLog a.steps + 1 ∧ c.weights.length = 1600 :=
  ⟨(layerProve_shape h).1.trans hp, (layerProve_shape h).2.1⟩

theorem one_unique {d : DataMem} {p : BitVec 64} {e e' : E} (h : EsAt d p [e]) (h' : EsAt d p [e']) : e = e' := List.singleton_injective (esAt_unique h h' rfl)

/-- **Wrong challenges or a wrong value do not fit**: memory at a cut holds one point and one value. -/
theorem roundHeld_unique {x y : LayerState} (h : RoundHeld own a m0 x m) (h' : RoundHeld own' a m0 y m) : x.rs = y.rs ∧ x.value a.claim = y.value a.claim :=
  ⟨vecHeld_unique h.1 h'.1, one_unique h.2 h'.2⟩

/-- **Wrong messages do not fit**: memory at a cut holds one proof. So a product polynomial of other masks or weights, which has another coefficient, is refuted at the first cut. -/
theorem transcript_unique {σ σ' : RtState} {sp sp' : Sponge} {pf pf' : List UInt8} (h : LayerTranscript own σ a m0 sp pf m) (h' : LayerTranscript own' σ' a m0 sp' pf' m) : pf = pf' := by
  obtain ⟨_, ⟨-, ⟨⟨-, hp, hl, -⟩, -, hb⟩, -⟩, -⟩ := h
  obtain ⟨_, ⟨-, ⟨⟨-, hp', hl', -⟩, -, hb'⟩, -⟩, -⟩ := h'
  rw [BitVec.eq_of_toNat_eq (hp.2.symm.trans hp'.2)] at hb
  exact ProverAsm.Contract.Layout.bytes_unique hb hb' (hl.2.symm.trans hl'.2)

/-- **A prover that leaves out a skip round, or makes a round more, is refuted**: the point in memory at the cut of the skip rounds has four challenges. -/
theorem skip_four {d : Nat} {x y : LayerState} {sp : Sponge} {pf : List UInt8} (hl : 4 ≤ a.claim.point.length) (h : drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf))
    (hm : RoundHeld own a m0 x m) (hm' : RoundHeld own' a m0 y m) : y.rs.length = 4 := by
  rw [← (roundHeld_unique hm hm').1]
  exact layerAt_length hl h

/-- **A wrong last row is refuted**: an address holds one row. -/
theorem row_unique {x y : LayerState} {p : BitVec 64} (h : EsAt m.dmem p x.row) (h' : EsAt m.dmem p y.row) : x.row = y.row :=
  esAt_unique h h' (by simp [LayerState.row])

/-- The least table has five variables and a segment's: the first round over the table is round `4`, and there are at least two. -/
theorem rounds_range (steps : Nat) : 6 ≤ packLog steps + 1 := Nat.succ_le_succ (packLog_spec steps).1

end checks

#guard_axioms LayerEntry.sharedApart
#guard_axioms layer_no_hidden_alloc
#guard_axioms productSent_isCall
#guard_axioms tableBound_isCall
#guard_axioms layerReturn_contract
#guard_axioms LayerEntry.blocks
#guard_axioms next_shape
#guard_axioms roundHeld_unique
#guard_axioms transcript_unique
#guard_axioms skip_four
#guard_axioms row_unique
#guard_axioms rounds_range

end ProverX64V3Clmul.KeccakGkr.Rows
