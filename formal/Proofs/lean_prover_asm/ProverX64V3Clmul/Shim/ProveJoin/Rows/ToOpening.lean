import ProverX64V3Clmul.Shim.ProveJoin.Rows.LateKit
import ProverAsm.Heavy

/-!
# C9.11:toKeccak and C9.17:pcsEntry: `prove_execution` from the tables to the Keccak reduction, and to the opening

Both rows start at the entry of `prove_execution`, as C8.01 and C8.08 do, and end at a call: `Witness::from_committed` (6326) and `pcs::open` (6456). Both end in `LateHeld`. The state at 5290, the return of the table
sumcheck, is a `LateHeld` too (`lateHeld_of_tables`), so C8.10 at the caller needs no other text.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove
open ProverAsm.Statement.Whir (DataBufs StackClaimsAt StackPoint pointOf)
open ProverAsm.Contract.Whir (PcsEntry PcsOpenArgs)
open ProverAsm.Contract.KeccakGkr (FromCommittedPre)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.KeccakGkr.Stage (toGkrShape)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

/-! ## The calls -/

abbrev fromCommittedLabel : Label := ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.entryLabel
abbrev pcsLabel : Label := ProverX64V3Clmul.Whir.PcsOpen.entryLabel

/-- The call of `Witness::from_committed` (6326). -/
def fromCommittedCall : Nat := callIndex execCode fromCommittedLabel
/-- The call of `pcs::open` (6456). -/
def pcsOpenCall : Nat := callIndex execCode pcsLabel

theorem late_calls : callsAt fromCommittedCall fromCommittedLabel = true ∧ callsAt pcsOpenCall pcsLabel = true ∧ fromCommittedCall < pcsOpenCall := by decide +kernel

/-! ## The rows -/

/-- **The state at the call of `Witness::from_committed`**, in the run of `prove_execution` entered at `mx`. `ToKeccak` says what it is. -/
def RebuildAt [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (offS : Nat) (sc : Scratches)
    (ebl kbl : List HeapBlock) (mx : MachineData)
    (v : LateVals) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (σ' : RtState) (T' : Nat) (pool' : BitVec 64) (wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64) (sp : Sponge) (bytes : List UInt8) (b : BitVec 64) (ptrs : List (BitVec 64)) (st : MachineState) : Prop :=
  st.pc = Kraken.label! fromCommittedLabel ∧ retOf st.data = Host.addrOf (cd + (fromCommittedCall + 1)) ∧
    DrawsRun x v r o sp bytes ∧
    LateHeld x rt S σ cold T pool wp tb cell offS sc ebl kbl mx v σ' T' pool' wp' sc' own q stack bufs zb sp bytes 8 st.data ∧
    SlotsHeld own st.data.dmem (xf mx 296) b ptrs v.W.layout.stackLog (openingClaims x v r) ∧ OutputHeld own st.data.dmem (xf mx 1712) o ∧
    FromCommittedPre rt (S - 2944) σ' T' pool' wp' cell sc' (toGkrShape (ProverAsm.Model.Orch.shape (keccakSteps v.W))) (keccakSteps v.W) (keccakColumn v.W) st.data ∧
    reg st.data .rdi = xf mx 480 ∧ reg st.data .r8 = off q (8 * (v.W.layout.placement qkeccak).index) ∧
    (reg st.data .rbx).toNat = (v.W.layout.placement qkeccak).index ∧ reg st.data .r12 = reg st.data .r8 ∧ reg st.data .r14 = reg st.data .r9 ∧
    ∃ h bl ls L, ProverAsm.Statement.TranscriptTier.ProverStateAt σ' st.data.dmem (xf mx 960) sp (v.ps.proof ++ bytes) [] h ∧
      LateOwn own (takenLater own h bufs q zb mx st.data) [] [] mx (reg st.data .rbp) bl ls L st.data

/-- **C9.11:toKeccak, from the tables to the Keccak reduction**: from the entry of `prove_execution` to its call of `Witness::from_committed`. New here, after C8.10 at the caller: the drops of the bus's and the tables'
inputs, the draws, the output claim, `finish_claims`, and the window of `q_keccak`.

At the call:

- the transcript is the specification's after the eight draws (`DrawsRun`): `r_pi` first, then seven, with nothing sent;
- the `Vec` at 296 has **the claims that the opening takes** (`openingClaims`), in the specification's order;
- the output claim at 1712 is the one of these draws and of the Keccak table's values;
- the callee's precondition holds for the steps of the Keccak table and for the committed column. The column is read in place: R8 points into the stack;
- `prove_execution` holds the commitment and the stack for the opening (`LateHeld`);
- it holds what it drops from here to its return, each block named once and none of them one that the opening takes (`LateOwn`); RBX, R12 and R14 have the column's place and size for the code after the call.

The ends are those of C8.10 at the caller, with the allocations of the new stretch. No panic is an end: the asserts on the layout's columns hold for the layout of a witness. The call is made once, so the run comes to the
cut once. -/
def ToKeccak [Host] : Prop :=
  FromExecution execJobAllocsAfter fromCommittedCall fun cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx st ↦ ∃ v r o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs,
    RebuildAt cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx v r o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs st

/-- **The state at the call of `pcs::open`**, in the run of `prove_execution` entered at `mx`. `ToPcsOpen` says what it is. -/
def OpeningAt [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (offS : Nat) (sc : Scratches)
    (ebl kbl : List HeapBlock) (mx : MachineData)
    (v : LateVals) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (op : ProverAsm.Model.KeccakGkr.Opening) (σ' : RtState) (T' : Nat) (pool' : BitVec 64) (wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64) (sp : Sponge) (bytes : List UInt8) (a : PcsOpenArgs) (st : MachineState) : Prop :=
  st.pc = Kraken.label! pcsLabel ∧ retOf st.data = Host.addrOf (cd + (pcsOpenCall + 1)) ∧
    KeccakRun x v r o op sp bytes ∧
    LateHeld x rt S σ cold T pool wp tb cell offS sc ebl kbl mx v σ' T' pool' wp' sc' own q stack bufs zb sp bytes 8 st.data ∧
    PcsEntry rt (S - 2944) σ' T' pool' wp' tb cell sc' a st.data ∧
    (a.ps = xf mx 960 ∧ a.sponge = sp ∧ a.proof = v.ps.proof ++ bytes ∧ a.openings = []) ∧
    (a.μ = v.W.layout.stackLog ∧ a.ρ = x.rho ∧ (a.z, a.v) = v.z ∧ a.stack = stack ∧ a.stackBuf = q ∧ a.dataBufs = bufs ∧ a.zBuf = zb ∧ a.committed = xf mx 1344 ∧ a.stackVec = xf mx 720) ∧
    (a.rest = openingClaims x v r ∧ a.rest.length < maxStackedClaims) ∧
    (a.ring = xf mx 848 ∧ a.layout = v.W.layout ∧ a.point = op.point ∧ a.slices = op.slices) ∧
    (∀ b ∈ a.owned ++ [a.oodBlock st.data.dmem] ++ a.psBufs.blocks, b ∈ own) ∧
    reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63) ∧
    ∃ bl ls L, LateOwn own (a.owned ++ [a.oodBlock st.data.dmem] ++ a.psBufs.blocks) (ringFree st.data.dmem (xf mx 848)) [(848, 48)] mx (reg st.data .rbp) bl ls L st.data

/-- **C9.17:pcsEntry, the call of the opening**: from the entry of `prove_execution` to its call of `pcs::open`, over the whole Keccak reduction.

At the call:

- the transcript is the specification's after the Keccak reduction (`KeccakRun`);
- `pcs::open`'s whole entry condition holds (`PcsEntry`), on the stack that is left. Its arguments are: the `ProverState`; the commitment with its out-of-domain claim, and the stack, as they were after the commitment
  (moved to 1344 and 720); **the claims of the specification** (`openingClaims`), fewer than `maxStackedClaims`; and the ring claim on `q_keccak` at the reduction's point with its 64 slices;
- the blocks that the callee takes are held, and so is what the code drops after the call, the ring claim first (`LateOwn`).

The ends are those of `ToKeccak` with the allocations of the Keccak reduction and of its jobs. The call is made once, so the run comes to the cut once. -/
def ToPcsOpen [Host] : Prop :=
  FromExecution execJobAllocsKeccak pcsOpenCall fun cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx st ↦ ∃ v r o op σ' T' pool' wp' sc' own q stack bufs zb sp bytes a,
    OpeningAt cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx v r o op σ' T' pool' wp' sc' own q stack bufs zb sp bytes a st

/-! ## The checks -/

section checks

/-- **The state at the table sumcheck's return is a `LateHeld`**: C8.10 at the caller gives the record that the two rows end in, with the run up to there. -/
theorem lateHeld_of_tables [Host] (h : TableClaimsInExecution) :
    FromExecution execJobAllocsAfter (tableCall + 1) fun cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx st ↦
      st.pc = Host.addrOf (cd + (tableCall + 1)) ∧ ∃ v σ' T' pool' wp' sc' own q stack bufs zb sp bytes, TablesRun x v sp bytes ∧
        LateHeld x rt S σ cold T pool wp tb cell offS sc ebl kbl mx v σ' T' pool' wp' sc' own q stack bufs zb sp bytes 0 st.data ∧
        TableClaimsHeld own st.data.dmem (xf mx 1712) v.chi v.ts ∧ ClaimsHeld own st.data.dmem (xf mx 480) v.busClaims := by
  intro Block C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h1 h1' h1'' h2 h3 h4 hw h5 σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h6 r i hr hi
  refine (h C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h1 h1' h1'' h2 h3 h4 hw h5 σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h6 r i hr hi).imp fun j h ↦ h.imp_right fun h ↦ h.imp_left ?_
  rintro ⟨hpc, W, z, ps, sp0, σ', T', pool', wp', sc', own, a, s, xi, chi, ts, sp, bytes, psv, q, stack, bufs, zb, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨hpc, ⟨W, z, ps, sp0, a, s, xi, chi, ts⟩, σ', T', pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, ⟨h1, h2, h8.data, h3, h4⟩, ⟨h5, ⟨psv, h6⟩, h8.commitment⟩, h7, h8.claims⟩

/-- **The output claim is the model's** (`outputClaimOf`), for callees with the landed block weights. -/
theorem outputAt_eq {T : ProverAsm.Model.Orch.Types} (C : ProverAsm.Model.Orch.Callees T) (hC : C.inputWeights = ProverAsm.Model.KeccakGkr.Stage.inputWeights) (zs : List E) (ev : List (List E × List E)) :
    outputAt zs ev = ProverAsm.Model.Orch.outputClaimOf C zs (ProverAsm.Model.Orch.claimsOf ev) := by
  have h : (ProverAsm.Model.Orch.claimsOf ev).getD opKeccak default = ⟨(ev.getD opKeccak default).1, (ev.getD opKeccak default).2⟩ := by
    simp only [ProverAsm.Model.Orch.claimsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ev[opKeccak]? <;> rfl
  unfold outputAt ProverAsm.Model.Orch.outputClaimOf
  rw [h, hC]

/-- **The draws are eight challenges and no more**, and send nothing: the run exists from each sponge. -/
theorem draws_exist (ev : List (List E × List E)) (sp : Sponge) : ∃ r zs sp', zs.length = keccakWordBits ∧ transcriptRun (lateDraws ev) sp = some ((r, outputAt zs ev), sp', []) := by
  have key : ∀ (n : Nat) (sp : Sponge), ∃ xs sp', transcriptRun (Script.sampleN n) sp = some (xs, sp', []) ∧ xs.length = n := by
    intro n
    induction n with
    | zero => exact fun sp ↦ ⟨[], sp, rfl, rfl⟩
    | succ n ih =>
      intro sp
      obtain ⟨xs, sp', h, hl⟩ := ih (ProverAsm.Statement.Transcript.sampled sp).2
      refine ⟨(ProverAsm.Statement.Transcript.sampled sp).1 :: xs, sp', ?_, by simp [hl]⟩
      show transcriptRun (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) sp = _
      rw [ProverAsm.Contract.Bus.transcriptRun_bind]
      show ((transcriptRun ((Script.sampleN n).bind fun xs ↦ .ret ((ProverAsm.Statement.Transcript.sampled sp).1 :: xs)) (ProverAsm.Statement.Transcript.sampled sp).2).map _) = _
      rw [ProverAsm.Contract.Bus.transcriptRun_bind, h]
      rfl
  obtain ⟨zs, sp', h, hl⟩ := key keccakWordBits (ProverAsm.Statement.Transcript.sampled sp).2
  refine ⟨(ProverAsm.Statement.Transcript.sampled sp).1, zs, sp', hl, ?_⟩
  show transcriptRun (Script.sampleE.bind fun r ↦ (Script.sampleN keccakWordBits).bind fun zs ↦ .ret (r, outputAt zs ev)) sp = _
  rw [ProverAsm.Contract.Bus.transcriptRun_bind, show transcriptRun Script.sampleE sp = some ((ProverAsm.Statement.Transcript.sampled sp).1, (ProverAsm.Statement.Transcript.sampled sp).2, []) from rfl, Option.bind_some,
    ProverAsm.Contract.Bus.transcriptRun_bind, h]
  rfl

/-- **Other claims do not fit**: the memory at the `Vec` holds one list of points, offsets and values. -/
theorem slots_unique {own own' : List (BitVec 64 × Nat)} {d : DataMem} {p b b' : BitVec 64} {ptrs ptrs' : List (BitVec 64)} {μ : Nat} {cs cs' : List ClaimDesc} (h : SlotsHeld own d p b ptrs μ cs)
    (h' : SlotsHeld own' d p b' ptrs' μ cs') : cs.map (pointOf μ) = cs'.map (pointOf μ) := by
  obtain ⟨hv, -, ⟨-, hl, hc⟩, -⟩ := h
  obtain ⟨hv', -, ⟨-, hl', hc'⟩, -⟩ := h'
  obtain ⟨rfl, hn⟩ := ProverAsm.Contract.Layout.vec_unique hv hv'
  refine List.ext_getElem (by simpa using hn) fun i h1 h2 ↦ ?_
  have e1 := hc i h1 (hl ▸ h1)
  have e2 := hc' i h2 (hl' ▸ h2)
  revert e1 e2
  generalize (cs.map (pointOf μ))[i] = u; generalize (cs'.map (pointOf μ))[i] = w
  rintro ⟨⟨u1, u2⟩, u3, u4⟩ ⟨⟨w1, w2⟩, w3, w4⟩
  obtain ⟨hp, hk⟩ := ProverAsm.Contract.Layout.vec_unique u1 w1
  rw [← hp] at w2
  have f1 := esAt_unique u2 w2 hk
  have f2 := ProverAsm.Contract.Layout.usize_unique u3 w3
  have f3 := ProverAsm.Contract.Layout.eBytes_unique u4 w4
  cases u; cases w
  simp_all

end checks

#guard_axioms late_calls
#guard_axioms lateHeld_of_tables
#guard_axioms outputAt_eq
#guard_axioms draws_exist
#guard_axioms slots_unique

end ProverX64V3Clmul.Shim.ProveJoin.Rows
