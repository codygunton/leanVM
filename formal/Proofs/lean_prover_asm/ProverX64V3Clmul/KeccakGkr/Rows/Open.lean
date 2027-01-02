import ProverX64V3Clmul.KeccakGkr.Rows.Layer
import ProverAsm.Model.KeccakGkr.Stage.OpenAt
import ProverAsm.Runtime.X64.HoleOff
import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow2
import ProverAsm.Model.KeccakGkr.Open.Lemmas
import ProverAsm.Model.Orch.Stages
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure03
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# C9.16 and C9.17: `open::open`, the opening of the Keccak GKR

Both rows start at the ENTRY of `open` with its landed precondition (`OpenKPre`, `OpenImage`) and the facts that the code needs besides (`OpenEntry`), and use the form of C9.13 and C9.14 (`Layer.lean`). The
state at a cut is the specification's own state inside its opening (`openSteps`, `openSlots`, `Model/KeccakGkr/Stage/OpenAt.lean`).

**First arrival.** The cuts at the head of a round are in loops, so the run comes to the label once a round. A row says that the run comes there with round `r`'s data. That it comes there for the first time
with this data is the end theorem's.

**The ends are refused allocations**, computed from the code. No panic is an end: the lengths of the claim, of the instance's tables and of the column are premises.
-/

namespace ProverX64V3Clmul.KeccakGkr.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap psSize)
open ProverAsm.Contract.Prove.EntryImage (LinkOk FixedByte proveImageAll)
open ProverAsm.Contract.Prove.Cut ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Contract.Bus.Rows (BusCalls BodyKept rbpSlots)
open ProverX64V3Clmul.KeccakGkr.Prove (OpenKPre OpenKPost OpenImage OpenMoved openSym drive drive_bind)
open ProverX64V3Clmul.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

abbrev openCode : List Directive := OpenOpen.code

/-! ## The entry -/

/-- **A call of `open`**: the steps of the `KECCAK` table with the committed column `col`, the claim that the last layer leaves, the instance point, the weights of the two claims there, and of the precondition
the runtime's state, the dispatches' memory, the column's bytes, the arguments' places and blocks, the transcript. -/
structure OpenCall where
  steps : Nat
  col : Array K
  σ : RtState
  X : ProverX64V3Clmul.Mle.FillTab.Disp
  lines : Nat → BitVec 64 × Nat
  Rd : BitVec 64 → Prop
  claim : KeccakClaim
  inst : List E
  committedW : Nat → Nat → E
  blockW : Nat → Nat → E
  pb : BitVec 64 × Nat
  wb : BitVec 64 × Nat
  moved : OpenMoved
  ca : BitVec 64
  ea : BitVec 64
  ia : BitVec 64
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  heap : PsHeap

namespace OpenCall

variable (a : OpenCall)

/-- The shape of the reduction: `2^(P + 4)` steps, two segments. -/
def shape : ProverAsm.Model.KeccakGkr.Shape := ⟨packLog a.steps + 4, 12⟩

/-- **The specification's data of this opening.** -/
def input : OpenInput := ⟨fun n ↦ a.col.getD n 0, packLog a.steps, a.claim, eqTable a.inst, a.committedW, a.blockW⟩

/-- The rounds over the step. -/
abbrev rounds : Nat := packLog a.steps + 4

def sc : Scratches := ⟨a.X.tbs, a.X.off, a.lines⟩

/-- The blocks that the call takes: the proof's old one and those of the moved arguments. -/
def takes : List (BitVec 64 × Nat) := a.heap.proof.block 1 ++ a.moved.taken

/-- What the call may write besides the memory of code that dispatches: the result, the transcript, the blocks that it takes. -/
def writes (m0 : MachineData) : List (BitVec 64 × Nat) := (reg m0 .rdi, 48) :: (reg m0 .rsi, psSize) :: a.takes

end OpenCall

/-- **The call's entry**: the landed precondition on the committed column, the linked file's read-only objects, and what the code needs besides. Each premise and who gives it:

- `link`: the file's objects are where its link puts them, by which the constants are aligned. The call's `CallImage`;
- `index`, `threads`: each `tls_index` of the file has the offset `0`, and no word of a thread is one that the program only reads, so the jobs' claims read the file as it is linked. The call's `CallImage`;
- `column`: the column has the 64 slots, so no slice of it is out of range. `q_keccak`'s region in the stack, which `Witness::prove` passes on;
- `point`, `weights`, `mu`: the claim's shape. The last layer (`next_shape`; `layerProve_shape` has the 16 instance weights);
- `inst`, `eq`: the instance point has a coordinate for each variable of the steps, and the table is its equality table. The table claims (C9.12);
- `instance`: the sums and weights of the two claims at the instance point are the specification's. `AtInstance::new` in C9.12 (`instanceAt_new`);
- `proof`: the proof so far is short, by which no buffer of it has too large a size. The bound on the whole proof;
- `ready`, `inTask`, `thread`: the pool is set up, with one thread too, and `IN_TASK` is the thread's. Prove's entry;
- `argsTop`, `args`: the three words of the arguments on the stack, below the end of the address space, which the code reads again after its dispatches, are in no memory that the runtime hands out or that the call or a dispatch may write, and none of the linked file's or of its GOT. The caller's frame. -/
structure OpenEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) (a : OpenCall) (m : MachineData) : Prop where
  pre : OpenKPre rt S a.σ a.X a.lines a.Rd a.shape a.col a.claim a.pb a.wb a.moved a.ca a.ea a.ia a.sponge a.proof a.openings a.heap m
  image : OpenImage a.σ a.X a.lines S a.pb a.wb a.moved a.ca a.ea a.ia a.heap m
  link : LinkOk proveImageAll
  index : ∀ l ∈ proveImageAll.tls, ProverAsm.Runtime.WordAt m.dmem (addrOf l + 8#64) 8 0
  threads : ∀ i < a.X.T, ∀ q, TlsByte ⟨a.X.tbs, off, a.lines⟩ i q → ¬FixedByte q
  column : a.col.size = 64 * 2 ^ a.rounds
  point : a.claim.point.length = packLog a.steps + 1
  weights : a.claim.weights.length = 1600
  mu : a.claim.mu.length = 16
  inst : a.inst.length = a.rounds
  eq : a.moved.eq = eqTable a.inst
  instance_ : InstanceAt a.input a.moved.ai
  proof : a.proof.length < 2 ^ 32
  ready : PoolReady a.σ a.X.T a.X.p a.X.wp a.X.cell a.sc m.dmem
  inTask : a.X.it = tb + addrOf inTaskDtpoffLabel
  thread : a.X.tbs 0 = tb ∧ a.X.cell = cell ∧ a.X.off = off
  argsTop : (rspOf m).toNat + 32 ≤ 2 ^ 64
  args : ∀ p, InRange (rspOf m + 8#64) 24 p → ¬ a.σ.own p ∧ ¬ InRegions ((reg m .rdi, 48) :: (a.ca, 456) :: (a.ea, 24) :: (a.ia, 72) :: ProverX64V3Clmul.KeccakGkr.Prove.claimBlocks a.pb a.wb ++ a.moved.taken) p ∧
    ¬ InRange (reg m .rsi) psSize p ∧ ¬ InRegions a.heap.blocks p ∧ ¬ a.X.Shared a.lines m.dmem p ∧ GotApart p 1 ∧ ¬ InRegions proveImageAll.fixed p

/-- **The entry has `SharedApart`**: what a dispatch reads and its workers write is off the call's stack, its arguments' regions, the transcript and its blocks. The precondition says it through `Disp.Shared`. -/
theorem OpenEntry.sharedApart [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} {a : OpenCall} {m : MachineData} (H : OpenEntry rt S tb cell off a m) :
    SharedApart a.σ S a.X.p a.X.wp a.X.T a.X.cell a.sc ((reg m .rsi, psSize) :: ((reg m .rdi, 48) :: (a.ca, 456) :: (a.ea, 24) :: (a.ia, 72) :: ProverX64V3Clmul.KeccakGkr.Prove.claimBlocks a.pb a.wb ++ a.moved.taken) ++ a.heap.blocks) m [] :=
  H.pre.1.sharedApart

/-! ## The ends -/

/-- **The functions that allocate in a job of `open`**: the folds' tables, with `BitFold::new` and the vector's growth that they call, and the slots' slices. -/
def openJobCodes : List (List Directive) := [OpenStepSumsClosure0.code, ProverX64V3Clmul.Field.BitFoldNew.code, ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code, SlotSlicesClosure0Closure1.code]

/-- Its other three jobs, the step sums, the first rows and a fold of the rows, call no allocation, by a name or through a register. -/
theorem openJobs_others : ∀ F ∈ [OpenStepSumsClosure03.code, OpenRowsAndSumsClosure1.code, OpenRowsAndSumsClosure12.code], NamesAllocs F ∧ ∀ c ∈ callsIn F 0 F.length, (allocOf.lookup (c.2.getD "")).isNone := by decide +kernel

/-- **The allocations of these jobs**, each code at its place. The jobs of its callees (`eq_table`'s) allocate nothing. -/
def openJobAllocs [Host] (calls : List LibSite) : Prop := ∃ ks : List Nat, List.Forall₂ (fun F k ↦ Placed F k) openJobCodes ks ∧
  calls = (List.zip openJobCodes ks).flatMap fun (F, k) ↦ allocsOf F k 0 F.length

/-- **`open` and its jobs call each allocation by its name**: no end is hidden behind a register. -/
theorem open_no_hidden_alloc : ∀ F ∈ openCode :: openJobCodes, NamesAllocs F := by decide +kernel

/-- **The one failure of a run from `s0`**: a refused allocation of the function, of a function that it calls, or of a claim of a dispatch in this run. No panic is among them. -/
def OpenRefused [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  ∃ calls, openJobAllocs calls ∧ StageStop { stageOf openCode k 0 openCode.length with disps := [⟨Kraken.label! openSym, calls⟩] } s0 st

/-! ## The state at a cut -/

/-- Word `o` of the body's frame, for the call entered at `m0`: six pushes and 824 bytes. -/
def opf (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - 872#64 + BitVec.ofNat 64 o

/-- **What a cut in `open` keeps of the call `a` entered at `m0`** (`BodyKept`). The claim, the column and the constants are in no written range, so they are as at the entry. -/
abbrev OpenKept [Kraken.Labels] (rt : Runtime) (S : Nat) (tb : BitVec 64) (a : OpenCall) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  BodyKept rt S a.σ a.X.T a.X.p a.X.wp tb a.X.cell a.sc a.takes (a.writes m0) (opf m0 0) (rbpSlots m0) m0 σ' lines own m

/-- **The transcript at a cut**, in the caller's `ProverState`. -/
def OpenTranscript (own : List (BitVec 64 × Nat)) (σ' : RtState) (a : OpenCall) (m0 : MachineData) (sp : Sponge) (pf : List UInt8) (m : MachineData) : Prop :=
  ∃ pv, ProverStateAt σ' m.dmem (reg m0 .rsi) sp pf a.openings { a.heap with proof := pv } ∧ ∀ b ∈ pv.block 1, b ∈ own

/-- A held buffer at `p` that is `xs`. -/
def BufHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (xs : List E) : Prop := Held own p (24 * xs.length) ∧ EsAt d p xs

/-- **At the head of a round over the step**: `γ` at 736; the point so far as the `Vec` at 328; the rows that are left, `n` of them, in a held buffer whose address is at 16. -/
def RowsHeld (own : List (BitVec 64 × Nat)) (m0 : MachineData) (n : Nat) (x : StepState) (m : MachineData) : Prop :=
  EsAt m.dmem (opf m0 736) [x.gamma] ∧ VecHeld own m.dmem (opf m0 328) x.rs ∧ reg m .r13 = BitVec.ofNat 64 n ∧ ∃ p : BitVec 64, WordAt m.dmem (opf m0 16) 8 p.toNat ∧ BufHeld own m.dmem p (x.rows n)

/-- A scalar whose first two words are at `p` and whose third is at `q`. -/
def SplitAt (d : DataMem) (p q : BitVec 64) (e : E) : Prop :=
  WordAt d p 8 e.c0.lane.toNat ∧ WordAt d (p + 8#64) 8 e.c1.lane.toNat ∧ WordAt d q 8 e.c2.lane.toNat

/-- **The steps' point where the slots begin**: its buffer, held, by the address at 80 and the length at 120. -/
def StepPoint (own : List (BitVec 64 × Nat)) (m0 : MachineData) (rs : List E) (m : MachineData) : Prop :=
  ∃ p : BitVec 64, WordAt m.dmem (opf m0 80) 8 p.toNat ∧ WordAt m.dmem (opf m0 120) 8 rs.length ∧ BufHeld own m.dmem p rs

/-- **At the head of a round over the slot**: the slices' table with `n` slots at R14 and the weights' at RAX, 64 entries a slot, both held, their lengths in R13 and R12; the slots' point so far as the `Vec`
at 88; the steps' point. -/
def SlotsHeld (own : List (BitVec 64 × Nat)) (m0 : MachineData) (n : Nat) (x : SlotState) (m : MachineData) : Prop :=
  reg m .r13 = BitVec.ofNat 64 (64 * n) ∧ BufHeld own m.dmem (reg m .r14) (x.slotSlices n) ∧ reg m .r12 = BitVec.ofNat 64 (64 * n) ∧ BufHeld own m.dmem (reg m .rax) (x.slotWeights n) ∧
    VecHeld own m.dmem (opf m0 88) x.rs ∧ StepPoint own m0 x.steps.rs m

/-! ## The rows -/

/-- **A row of `open`**: from its entry, for each call, the run comes to `Cut`, or an allocation was refused. No state of the library has data in the hole (`HoleOff`), as at the rows of `prove_layer`. -/
def FromOpening [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) (Cut : (S : Nat) → (a : OpenCall) → (m0 : MachineData) → MachineState → Prop) : Prop :=
  BusCalls rt S0 Sw tb cell off → HoleOff rt → ∀ k, Placed openCode k → ∀ S a m0, openStack S0 ≤ S → rt.budget = S0 → OpenEntry rt S tb cell off a m0 →
    Eventually (step1 Host.exe) (fun st ↦ Cut S a m0 st ∨ OpenRefused k ⟨m0, Kraken.label! openSym⟩ st) ⟨m0, Kraken.label! openSym⟩

/-- **C9.16, the rounds over the step** (`step_sumcheck`): from the entry of `open` to two cuts.

*The head of each round* (block 208), for each `r` below the number of the steps' variables: `γ` is drawn, and `r` rounds are done. There the machine holds the specification's state (`openSteps r`): the
transcript with the `r` messages, the challenges in the order of the draws, and the table that is left, a row for each step: the two weights and then the two sums. For `r = 0` this is the batching of the three
claims: the last layer's against its step weight, and the instance's two against the equality table, by `γ` and `γ²`. So the sums that the code makes after `γ` are the specification's. Each next message is a
function of these rows.

*The rounds are done* (block 303): the point has a challenge for each of the steps' variables, its buffer is the one that the slots' part reads, and of the one row that is left the code keeps the two weights, each with its third
word at another place than the first two.

Whether the thread itself or the pool's workers add the sums up is not visible in the state. The one other end is a refused allocation. -/
def OpenStepRounds [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ r, FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ r < a.rounds → st.pc = Kraken.label! ".LOpenOpen_208" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSteps r) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ RowsHeld own m0 (2 ^ (a.rounds - r)) x st.data) ∧
  FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = Kraken.label! ".LOpenOpen_303" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSteps a.rounds) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ EsAt st.data.dmem (opf m0 736) [x.gamma] ∧ StepPoint own m0 x.rs st.data ∧
    SplitAt st.data.dmem (opf m0 64) (opf m0 168) ((x.rows 1).getD 0 0) ∧ SplitAt st.data.dmem (opf m0 240) (opf m0 568) ((x.rows 1).getD 1 0)

/-- **C9.17, the slots, the slices and the whole opening** (`slot_slices`, `slot_sumcheck`): from the entry of `open` to three cuts.

*The head of each of the six rounds over the slot* (block 426): the machine holds the specification's state (`openSlots r`). For `r = 0` the slices' table has the 64 slices of each of the 64 slots at the steps'
point, also of the slots that no claim weighs, and the weights' table the three claims' weights, batched.

*The rounds are done* (block 446): one slot is left. Its 64 slices are at R14, and the point has six challenges more, at R12. No slice is sent yet.

*The return*: the landed postcondition (`OpenKPost`): the transcript has the whole opening, so the 64 slices are sent once and in their order, and the result has the point, the steps' challenges before the slots', and
the slices. `OpenEntry.model` says that this is the specification's opening. So the three give `open`'s contract with a refused allocation as its one other end. -/
def SlotSumcheck [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ r < qkeccakSlotBits, FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = Kraken.label! ".LOpenOpen_426" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSlots r) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ SlotsHeld own m0 (2 ^ (qkeccakSlotBits - r)) x st.data) ∧
  (FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = Kraken.label! ".LOpenOpen_446" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSlots qkeccakSlotBits) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧
    reg st.data .r13 = 64 ∧ BufHeld own st.data.dmem (reg st.data .r14) x.slices ∧ reg st.data .rbp = BitVec.ofNat 64 x.rs.length ∧ BufHeld own st.data.dmem (reg st.data .r12) x.rs ∧ StepPoint own m0 x.steps.rs st.data) ∧
  FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    OpenKPost rt S a.σ a.X a.lines a.shape a.col a.claim a.moved a.sponge a.proof a.openings a.heap m0 st.data

/-! ## The checks -/

section checks

variable {m0 m : MachineData} {own own' : List (BitVec 64 × Nat)} {a : OpenCall}

/-- **The code's model of the opening is the specification's** at an entry (`openSent`, whose moves are `openProve`'s: `openSent_moves`), so the third part of C9.17 speaks of the specification. -/
theorem OpenEntry.model [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} (h : OpenEntry rt S tb cell off a m) :
    ProverAsm.Model.KeccakGkr.open a.shape a.col a.claim a.moved.eq a.moved.ai = a.input.openSent := by
  rw [h.eq]
  exact open_eq_openSent (i := a.input) (packLog_spec a.steps).1 rfl (by rw [show a.input.eq = eqTable a.inst from rfl, ProverAsm.Model.KeccakGkr.size_eqTable, h.inst]; rfl) h.instance_

/-- **C9.17 gives `open`'s contract** (`OpenKPost`) with a refused allocation as the one other end, and the opening's point has the steps' variables and six more, with 64 slices. -/
theorem openReturn_shape [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} {m' : MachineData} (hE : OpenEntry rt S tb cell off a m0)
    (h : OpenKPost rt S a.σ a.X a.lines a.shape a.col a.claim a.moved a.sponge a.proof a.openings a.heap m0 m') :
    ∃ x sp pf sp' pf', drive (a.input.openSlots qkeccakSlotBits) a.sponge a.proof = some (x, sp, pf) ∧ drive (Script.sendList x.slices) sp pf = some ((), sp', pf') ∧
      (∃ ob sb, KeccakOpeningAt (fun p ↦ InRange (reg m0 .rdi) 48 p ∨ InRegions (Prove.claimBlocks ob sb) p) m'.dmem (reg m0 .rdi) (x.steps.rs ++ x.rs) x.slices) ∧ (x.steps.rs ++ x.rs).length = a.rounds + 6 := by
  obtain ⟨o, sp', pf', σ', ob, sb, hd, ho, -⟩ := h
  rw [hE.model, OpenInput.openSent, drive_bind] at hd
  obtain ⟨⟨x, sp, pf⟩, hx, hd⟩ := Option.bind_eq_some_iff.1 hd
  rw [drive_bind] at hd
  obtain ⟨⟨⟨⟩, sp1, pf1⟩, hs, hd⟩ := Option.bind_eq_some_iff.1 hd
  cases hd
  obtain ⟨hl, hl'⟩ := openSlots_length hx
  exact ⟨x, sp, pf, _, _, hx, hs, ⟨ob, sb, ho⟩, by rw [List.length_append, hl, hl', show qkeccakSlotBits = 6 by decide]; rfl⟩

/-- **A wrong challenge, a wrong `γ` or a wrong row does not fit** at the head of a round over the step. -/
theorem rowsHeld_unique {n : Nat} {x y : StepState} (h : RowsHeld own m0 n x m) (h' : RowsHeld own' m0 n y m) : x.gamma = y.gamma ∧ x.rs = y.rs ∧ x.rows n = y.rows n := by
  obtain ⟨h1, h2, -, p, hp, -, h3⟩ := h
  obtain ⟨h1', h2', -, p', hp', -, h3'⟩ := h'
  rw [BitVec.eq_of_toNat_eq (hp.2.symm.trans hp'.2)] at h3
  exact ⟨one_unique h1 h1', vecHeld_unique h2 h2', esAt_unique h3 h3' (by simp [StepState.rows, List.length_flatMap])⟩

/-- **A prover that leaves out a round, or makes one more, is refuted** at each head: the point in memory has `r` challenges. -/
theorem steps_count {n r : Nat} {x y : StepState} {sp : Sponge} {pf : List UInt8} (h : drive (a.input.openSteps r) a.sponge a.proof = some (x, sp, pf)) (hm : RowsHeld own m0 n x m)
    (hm' : RowsHeld own' m0 n y m) : y.rs.length = r := by
  rw [← (rowsHeld_unique hm hm').2.1]
  exact openSteps_length h

/-- **Other slices do not fit** where the slot rounds are done, if they are as many. So a prover that swaps two slices is refuted. -/
theorem slices_unique {p : BitVec 64} {xs ys : List E} (h : BufHeld own m.dmem p xs) (h' : BufHeld own' m.dmem p ys) (hl : xs.length = ys.length) : xs = ys := esAt_unique h.2 h'.2 hl

/-- **The result's point in the other order is refuted**: where the first six challenges of the steps are not the six of the slots, memory at the result with the steps before the slots does not have the slots before the steps. -/
theorem order_refused {R : BitVec 64 → Prop} {p : BitVec 64} {steps slots xs ys : List E} (hl : slots.length = 6) (hs : 6 ≤ steps.length) (hne : steps.take 6 ≠ slots)
    (h : KeccakOpeningAt R m.dmem p (steps ++ slots) xs) : ¬ KeccakOpeningAt R m.dmem p (slots ++ steps) ys := fun h' ↦ hne <| by
  have e := ProverAsm.Statement.VecEAt.unique h.1 h'.1
  have e := congrArg (List.take 6) e
  rwa [List.take_append_of_le_length hs, List.take_left' hl] at e

/-- **Other messages do not fit**: memory at a cut holds one proof. -/
theorem openTranscript_unique {σ σ' : RtState} {sp sp' : Sponge} {pf pf' : List UInt8} (h : OpenTranscript own σ a m0 sp pf m) (h' : OpenTranscript own' σ' a m0 sp' pf' m) : pf = pf' := by
  obtain ⟨_, ⟨-, ⟨⟨-, hp, hl, -⟩, -, hb⟩, -⟩, -⟩ := h
  obtain ⟨_, ⟨-, ⟨⟨-, hp', hl', -⟩, -, hb'⟩, -⟩, -⟩ := h'
  rw [BitVec.eq_of_toNat_eq (hp.2.symm.trans hp'.2)] at hb
  exact ProverAsm.Contract.Layout.bytes_unique hb hb' (hl.2.symm.trans hl'.2)

end checks

#guard_axioms OpenEntry.sharedApart
#guard_axioms open_no_hidden_alloc
#guard_axioms OpenEntry.model
#guard_axioms openReturn_shape
#guard_axioms rowsHeld_unique
#guard_axioms steps_count
#guard_axioms slices_unique
#guard_axioms order_refused
#guard_axioms openJobs_others
#guard_axioms openTranscript_unique

end ProverX64V3Clmul.KeccakGkr.Rows
