import Bridge.ProverAsm.Statement.TranscriptTier.Grind
import Bridge.ProverAsm.StatementX64.Functions
import Bridge.ProverAsm.StatementX64.FunctionsMore
import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateShim
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2
import ProverAsm.Commit.X64.Complete.Spec
import ProverAsm.Commit.X64.LeafHash.Placed
import ProverAsm.Commit.X64.Merkle.Spec
import ProverAsm.Runtime.X64.Drain.Steps
import ProverAsm.Witness.X64.Linear.Spec
import ProverAsm.Keccak.X64.Scalar
import ProverAsm.Keccak.X64.HashMany.Spec
import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
import ProverAsm.Heavy

/-!
# C2.08: the calls of the five Keccak functions

`C208CallMatrix` is the row's text. It has seven parts: the 23 direct calls of `keccak_f`, `hash_many_from_state_uninit`, `LeafHasher::hash`, `first_nonce` and `positions::linear` in the pinned functions, by the callers' code
(`C208PlacedMatrix`); that there is no other (`C208NoOtherCall`); that `drain` calls grind's closure and not its `call_once` shim (`C208GrindFnCall`); and the callee's entry state at the stable calls: in `MerkleBuilder::new`,
in `LeafHasher::hash` and in `complete`, with the confined contracts of the callees.

**The callers owe the rest.** That a run of the prover reaches the caller with its precondition is not here. No example of a state at a call is proved here.
-/

namespace Deployment.C2.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Keccak
open ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul

/-- The directives of the direct calls of `callee` in `code`, in order: the call `callq callee`. Repeated call sites are told apart by their ordinal
in the *placed function*. -/
def directCalls (code : List Directive) (callee : Label) : List Nat :=
  code.zipIdx.filterMap fun
    | (.instr (.regular _ _ (.call (.rel (.sub (.label name) .after_current_instruction)))), i) =>
        if name = callee then some i else none
    | _ => none

/-- **The directive of the `n`-th direct call of `callee`** in `code`: computed from the pinned code, never written by hand. It is `code.length`, a
directive that does not exist, if there is no such call (`isCallTo` is then false). A text that names a call site of a function takes this number. -/
def callIndex (code : List Directive) (callee : Label) (n : Nat := 0) : Nat :=
  ((directCalls code callee)[n]?).getD code.length

/-- `d` is the direct call of `l`. -/
private def directCall (d : Directive) (l : Kraken.Label) : Bool :=
  d == .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) ||
  d == .instr (.regular .W64 .W64 (.call (.rel (.label l))))

/-- A direct call: its caller, its callee and the callee's label, which of the caller's calls of this label it is, and its line in the pinned assembly. -/
private structure CallRow where
  caller : List Directive
  callee : List Directive
  label : Kraken.Label
  occurrence : Nat
  asmLine : Nat

/-- **The 23 direct calls.** The first 14 are the stable components', the next seven those of C7 and C10, then the one of C9.11, and last the shim that no run calls (`C208GrindFnCall`). -/
private def callRows : List CallRow :=
  [⟨Commit.MerkleBuilderNew.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0, 288857⟩,
   ⟨Keccak.LanesHashManyFromStateUninit.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0, 40978⟩,
   ⟨Keccak.LanesHashManyFromStateUninit.code, Keccak.Keccak256KeccakF.code, keccakFSym, 1, 41041⟩,
   ⟨Commit.LeafHasherHash.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0, 295852⟩,
   ⟨Commit.LeafHasherHash.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 1, 296079⟩,
   ⟨Commit.MerkleBuilderAbsorb.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0, 305214⟩,
   ⟨Commit.MerkleBuilderComplete.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0, 305426⟩,
   ⟨Commit.MerkleBuilderComplete.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 1, 305521⟩,
   ⟨Commit.MerkleBuilderAbsorb.code, Commit.LeafHasherHash.code, leafHashSym, 0, 305104⟩,
   ⟨Commit.MerkleBuilderAbsorb.code, Commit.LeafHasherHash.code, leafHashSym, 1, 305192⟩,
   ⟨Transcript.ProverStateGrind.code, Keccak.LanesFirstNonce.code, firstNonceSym, 0, 28051⟩,
   ⟨Transcript.ProverStateGrind.code, Keccak.LanesFirstNonce.code, firstNonceSym, 1, 28189⟩,
   ⟨Transcript.FiatShamirProverFiatShamirStateClosure0.code, Keccak.LanesFirstNonce.code, firstNonceSym, 0, 28707⟩,
   ⟨KeccakGkr.RunClosure1Closure0.code, Keccak.WitnessXor.code, linearSym, 0, 46346⟩,
   ⟨Witness.Closure0Closure2.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0, 165035⟩,
   ⟨KeccakGkr.WitnessBlockLanesInto.code, Keccak.WitnessXor.code, linearSym, 0, 43921⟩,
   ⟨Whir.LigeroWitnessOpen.code, Commit.LeafHasherHash.code, leafHashSym, 0, 290667⟩,
   ⟨Whir.LigeroWitnessOpen.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0, 290695⟩,
   ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, Keccak.Keccak256KeccakF.code, keccakFSym, 0, 269126⟩,
   ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, Commit.LeafHasherHash.code, leafHashSym, 0, 269191⟩,
   ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, Keccak.LanesHashManyFromStateUninit.code, hashManySym, 0, 269216⟩,
   ⟨KeccakGkr.WitnessWitnessClosure0.code, Keccak.WitnessXor.code, linearSym, 0, 42980⟩,
   ⟨Transcript.FiatShamirProverFiatShamirStateShim.code, Keccak.LanesFirstNonce.code, firstNonceSym, 0, 28621⟩]

/-- **The 23 calls in the host's program.** Each row's call is at one directive of its caller; where the caller and the callee are placed, the host has this call there, and the label's address is the callee's. -/
def C208PlacedMatrix [Host] : Prop :=
  ∀ row ∈ callRows, ∃ i,
    ((row.caller.zipIdx.filter fun p => directCall p.1 row.label)[row.occurrence]?).map Prod.snd = some i ∧
    ∀ kc kt, Placed row.caller kc → Placed row.callee kt →
      (∃ d, Host.prog[kc + i]? = some d ∧ directCall d row.label = true) ∧
      Kraken.label! row.label = Host.addrOf kt

/-- `d` is a direct call of `l`: `directCall`, as a `match`, which the kernel evaluates faster. -/
private def callsLabel (l : Kraken.Label) (d : Directive) : Bool :=
  match d with
  | .instr (.regular _ _ (.call (.rel (.sub (.label n) .after_current_instruction)))) => n == l
  | .instr (.regular _ _ (.call (.rel (.label n)))) => n == l
  | _ => false

/-- **No other direct call**: over all pinned functions there are as many direct calls of each of the five functions as `callRows` has. -/
def C208NoOtherCall : Prop :=
  ∀ l ∈ [keccakFSym, hashManySym, leafHashSym, firstNonceSym, linearSym],
    ((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMore).map fun f ↦
      f.2.countP (callsLabel l)).sum = callRows.countP (·.label = l)

open ProverAsm.Runtime.DrainWalk
open ProverAsm.Statement.TranscriptTier (grindJob grindClaimSym)

/-- **`drain` calls grind's closure, not its `call_once` shim.** With grind's job published, `drain`'s first call of the job loads the closure from byte 40 of the vtable, and its later calls have it in R13. The shim, placed elsewhere,
is not reached. -/
def C208GrindFnCall [Host] : Prop :=
  ∀ k kc ks (x : MachineData) (base : BitVec 64) (T v : Nat) (u : MachineState),
    Placed Pool.ParallelDrain.code k →
    Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc →
    Placed Transcript.FiatShamirProverFiatShamirStateShim.code ks →
    Host.addrOf kc ≠ Host.addrOf ks →
    let job := grindJob base
    Geo x → Frm x u.data.dmem → At x job T v u.data → Quot job T v u.data →
    ((u.pc = Host.addrOf (k + 35) ∨ u.pc = Host.addrOf (k + 40)) →
      reg u.data .r13 = job.vtable →
      VtableSlotAt u.data.dmem job.vtable 40 (Kraken.label! grindClaimSym) →
      Apart (rspOf x - 80#64) 88 (job.vtable + 40#64) 8 →
      Apart (reg x .rdi) poolBytes (job.vtable + 40#64) 8 →
      Eventually (step1 Host.exe) (fun st => ∃ w, Calls k x job T v w 57 st ∧
        st.pc = Host.addrOf kc ∧ st.pc ≠ Host.addrOf ks) u) ∧
    ((u.pc = Host.addrOf (k + 71) ∨ u.pc = Host.addrOf (k + 77)) →
      reg u.data .r13 = (Kraken.label! grindClaimSym).toBitVec → reg u.data .rbp = 1 →
      Eventually (step1 Host.exe) (fun st => ∃ w, Calls k x job T v w 93 st ∧
        st.pc = Host.addrOf kc ∧ st.pc ≠ Host.addrOf ks) u)

/-- **`MerkleBuilder::new`'s call of `keccak_f`.** With a zero block before the data, the run from the constructor's entry reaches the call with the zeroed state in its frame and the callee's precondition, or a failed allocation (`FailStop`).
Only for arguments that `new`'s assertions do not allow (`¬ NewArgs`) it can be any stop entry. `commit_named`, the commitment from 3267 to 3673, has allowed ones at its call. -/
def C208ConstructorFrame [Host] : Prop :=
  ∀ k rt S Sr σ nl rw dw lw (m : MachineData),
    Placed Commit.MerkleBuilderNew.code k → NewPre rt S σ nl rw dw lw m →
    608 + ProverAsm.Commit.X64.Merkle.Sc Sr ≤ S → MallocSpec rt Sr → CallocSpec rt Sr →
    0 < dw → dw ≤ rw → rw ≤ lw → 136 ≤ 8 * (lw - dw) →
    Eventually (step1 Host.exe) (fun s =>
      (s.pc = Kraken.label! keccakFSym ∧ retOf s.data = Host.addrOf (k + 83) ∧
        reg s.data .rdi = rspOf s.data + 136#64 ∧ ProverAsm.Statement.Keccak.KeccakFPre s.data ∧
        BytesAt s.data.dmem (reg s.data .rdi) (List.replicate 200 0)) ∨ FailStop s ∨
        (AtStop s ∧ ¬ ProverAsm.Contract.Commit.Room.NewArgs nl rw dw lw))
      ⟨m, Host.addrOf k⟩

/-- **`LeafHasher::hash`'s calls of `hash_many_from_state_uninit`.** With digests to write, the run from the entry reaches the first call, by the hasher's tag: on the rows in place, or on the first tile in its frame. The callee's
precondition holds, and it reads the hasher's state and writes the caller's digests. -/
def C208LeafHasherFrames [Host] : Prop :=
  ∀ k (rt : Runtime) S staged rowBytes image (m : MachineData),
    Placed Commit.LeafHasherHash.code k → LeafHashPre rt S m →
    LeafHasherAt m.dmem (reg m .rdi) staged rowBytes image → 0 < (reg m .r8).toNat →
    MemsetSpec rt S → MemcpySpec rt S →
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Kraken.label! hashManySym ∧ HashManyPre rt S s.data ∧
      reg s.data .rcx = leafStateAddr (reg m .rdi) staged ∧ reg s.data .r8 = reg m .rcx ∧
      (if staged then
        retOf s.data = Host.addrOf (k + callIndex Commit.LeafHasherHash.code hashManySym 1 + 1) ∧ reg s.data .rdi = rspOf s.data + 208#64 ∧
        0 < (reg s.data .r9).toNat ∧ (reg s.data .r9).toNat ≤ 32 * (reg m .r8).toNat
      else retOf s.data = Host.addrOf (k + callIndex Commit.LeafHasherHash.code hashManySym 0 + 1) ∧
        reg s.data .rdi = reg m .rsi ∧ reg s.data .rsi = reg m .rdx ∧
        reg s.data .rdx = BitVec.ofNat 64 rowBytes ∧
        reg s.data .r9 = BitVec.ofNat 64 (32 * (reg m .r8).toNat))) ⟨m, Host.addrOf k⟩

/-- **The callees' confined contracts**, where the four functions are placed on one host. The concurrent callers use them. -/
def C208ConfinedFrames [Host] : Prop :=
  ∀ ks kh kl kp S,
    Placed Keccak.Keccak256KeccakF.code ks →
    Placed Keccak.LanesHashManyFromStateUninit.code kh →
    Placed Commit.LeafHasherHash.code kl → Placed Keccak.WitnessXor.code kp →
    KeccakFSpec ∧ ProverAsm.Keccak.X64.HashManySpecIn S ∧
    ProverAsm.Commit.X64.LeafHash.LeafHashSpecIn S ∧
    ProverAsm.Witness.X64.Linear.LinearSpecIn

open ProverAsm.Commit.X64.Complete (Call PreC c10 c5 c10r c5r fsz)

/-- **`complete`'s two calls of `hash_many_from_state_uninit`.** From the head of each climb the run reaches the call with the callee's precondition; its output is in the nodes' buffer. -/
def C208CompleteFrames [Host] : Prop :=
  ∀ k (c : Call) g (s : MachineState), Placed Commit.MerkleBuilderComplete.code k → PreC c →
    (At2 k c.m0 fsz c.Out c.Hx c10 c.P10 g s →
      Eventually (step1 Host.exe) (fun a =>
        a.pc = Kraken.label! hashManySym ∧ retOf a.data = Host.addrOf (k + c10r.i) ∧
        HashManyPre c.rt c.S0 a.data ∧
        ∀ q, InRange (reg a.data .r8) (reg a.data .r9).toNat q → c.buf q) s) ∧
    (At2 k c.m0 fsz c.Out c.Hx c5 c.P5 g s →
      Eventually (step1 Host.exe) (fun a =>
        a.pc = Kraken.label! hashManySym ∧ retOf a.data = Host.addrOf (k + c5r.i) ∧
        HashManyPre c.rt c.S0 a.data ∧
        ∀ q, InRange (reg a.data .r8) (reg a.data .r9).toNat q → c.buf q) s)

/-- **C2.08, the row**: the 23 calls and their code, no other direct call, the unused `FnOnce` entry, and the stack, the
tables and the arguments at the stable calls. -/
def C208CallMatrix : Prop :=
  C208NoOtherCall ∧ ∀ [Host], C208PlacedMatrix ∧ C208GrindFnCall ∧ C208ConstructorFrame ∧ C208LeafHasherFrames ∧
    C208ConfinedFrames ∧ C208CompleteFrames

/-! ## The proofs -/

private theorem row_ok [Host] {row : CallRow} (h : ((row.caller.zipIdx.filter fun p => directCall p.1 row.label)[row.occurrence]?).isSome = true)
    (h0 : row.callee[0]? = some (.label row.label)) :
    ∃ i, ((row.caller.zipIdx.filter fun p => directCall p.1 row.label)[row.occurrence]?).map Prod.snd = some i ∧
    ∀ kc kt, Placed row.caller kc → Placed row.callee kt →
      (∃ d, Host.prog[kc + i]? = some d ∧ directCall d row.label = true) ∧ Kraken.label! row.label = Host.addrOf kt := by
  obtain ⟨⟨d, i⟩, hd⟩ := Option.isSome_iff_exists.1 h
  refine ⟨i, by rw [hd]; rfl, fun kc kt hc ht ↦ ⟨⟨d, ?_, ?_⟩, ht.label (j := 0) h0⟩⟩
  · have hm := List.mem_filter.1 (List.mem_of_getElem? hd)
    have hz := List.mem_zipIdx_iff_getElem?.1 hm.1
    obtain ⟨t, ht'⟩ := hc.1
    have hi := (List.getElem?_eq_some_iff.1 hz).1
    show Host.prog[kc + i]? = some d
    rw [← List.getElem?_drop, ← ht', List.getElem?_append_left hi]
    exact hz
  · exact (List.mem_filter.1 (List.mem_of_getElem? hd)).2

private theorem rows_ok : ∀ row ∈ callRows, (((row.caller.zipIdx.filter fun p => directCall p.1 row.label)[row.occurrence]?).isSome &&
    decide (row.callee[0]? = some (.label row.label))) = true := by
  decide +kernel

theorem C208PlacedMatrix_holds [Host] : C208PlacedMatrix := fun row hr ↦ by
  have h := rows_ok row hr
  rw [Bool.and_eq_true] at h
  exact row_ok h.1 (of_decide_eq_true h.2)

section
-- One declaration at a time: the kernel check of each count takes about 8 GB.
set_option Elab.async false
set_option maxRecDepth 100000

/-- The count for one label. -/
private def CountOk (l : Kraken.Label) : Prop :=
  ((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMore).map fun f ↦
    f.2.countP (callsLabel l)).sum = callRows.countP (·.label = l)

private theorem count_keccakF : CountOk keccakFSym := by unfold CountOk; heavy_decide
private theorem count_hashMany : CountOk hashManySym := by unfold CountOk; heavy_decide
private theorem count_leafHash : CountOk leafHashSym := by unfold CountOk; heavy_decide
private theorem count_firstNonce : CountOk firstNonceSym := by unfold CountOk; heavy_decide
private theorem count_linear : CountOk linearSym := by unfold CountOk; heavy_decide
end

theorem C208NoOtherCall_holds : C208NoOtherCall := by
  intro l hl
  change CountOk l
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact count_keccakF
  · exact count_hashMany
  · exact count_leafHash
  · exact count_firstNonce
  · exact count_linear

theorem C208GrindFnCall_holds [Host] : C208GrindFnCall := by
  intro k kc ks x base T v u hk hkc _ hne job g hf ha hq
  have hl : Kraken.label! grindClaimSym = Host.addrOf kc := hkc.label (j := 0) rfl
  refine ⟨fun hpc h13 hv h1 h2 ↦ (first_run hk g hf ha hq hpc h13 hv h1 h2).mono fun _ ⟨w, h, _⟩ ↦ ?_,
    fun hpc h13 hbp ↦ (next_run hk g hf ha hq hpc h13 hbp).mono fun _ ⟨w, h, _⟩ ↦ ?_⟩
  all_goals exact ⟨w, h, h.pc.trans hl, fun e ↦ hne ((h.pc.trans hl).symm.trans e)⟩

theorem C208ConstructorFrame_holds [Host] : C208ConstructorFrame := by
  intro k rt S Sr σ nl rw dw lw m hp hpre hS hmal hcal h0 h1 h2 h3
  refine (ProverAsm.Commit.X64.Merkle.new_keccak hp hpre hS hmal hcal ?_).mono fun _ h ↦ h
  unfold ProverAsm.Commit.X64.Merkle.zbOf
  omega

private theorem call_indices : callIndex Commit.LeafHasherHash.code hashManySym 0 + 1 = 44 ∧
    callIndex Commit.LeafHasherHash.code hashManySym 1 + 1 = ProverAsm.Commit.X64.LeafHash.cutH.i := by
  decide +kernel

open ProverAsm.Commit.X64.LeafHash in
theorem C208LeafHasherFrames_holds [Host] : C208LeafHasherFrames := by
  intro k rt S staged rowBytes image m hp hpre hh h0 hms hmc
  obtain ⟨htag, hrb, -⟩ := hasher_read (c := ⟨S, m⟩) hh
  refine (leaf_hash_call (c := ⟨S, m⟩) (rt := rt) hp (Pre.of hpre) (.ofLib hms hmc hpre.1) h0).mono fun s h ↦ ?_
  rcases h with ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain rfl : staged = false := by
      cases staged
      · rfl
      · exact absurd htag ht
    refine ⟨h1, h3, h7.trans leafStateAddr_false.symm, h8, ?_⟩
    rw [ite_eq_right Bool.false_ne_true, Nat.add_assoc, call_indices.1]
    exact ⟨h2, h4, h5, h6.trans (by rw [hrb]), BitVec.eq_of_toNat_eq (by
      rw [h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (reg s.data .r9).isLt; rw [h9] at this; exact this)])⟩
  · obtain rfl : staged = true := by
      cases staged
      · rw [ht] at htag; cases htag
      · rfl
    refine ⟨h1, h3, h5.trans (by simp [leafStateAddr]), ?_, ?_⟩
    · rw [h6, Nat.zero_mul, Nat.mul_zero]
      exact BitVec.add_zero _
    · rw [ite_eq_left rfl, Nat.add_assoc, call_indices.2]
      exact ⟨h2, h4, by omega, by rw [h7]; exact Nat.mul_le_mul_left _ h9⟩

theorem C208ConfinedFrames_holds [Host] : C208ConfinedFrames := fun _ _ _ _ _ h1 h2 h3 h4 ↦
  ⟨ProverAsm.Keccak.X64.Scalar.keccakF_correct h1, ProverAsm.Keccak.X64.HashMany.hash_many_specIn h2 h1,
    ProverAsm.Commit.X64.LeafHash.leaf_hash_specIn_placed h3 h2 h1, ProverAsm.Witness.X64.Linear.linear_in h4⟩

open ProverAsm.Commit.X64.Complete in
theorem C208CompleteFrames_holds [Host] : C208CompleteFrames := fun _ c _ _ hk hp ↦
  ⟨fun hA ↦ (c10_step_callN (Nd := c.buf) lift_step1 hk hp hA (hp.p10_buf hA.p)).mono fun _ h ↦ h.1,
    fun hA ↦ (c5_step_callN (Nd := c.buf) lift_step1 hk hp hA (hp.p5_buf hA.p)).mono fun _ h ↦ h.1⟩

theorem C208CallMatrix_holds : C208CallMatrix :=
  ⟨C208NoOtherCall_holds, C208PlacedMatrix_holds, C208GrindFnCall_holds, C208ConstructorFrame_holds, C208LeafHasherFrames_holds,
    C208ConfinedFrames_holds, C208CompleteFrames_holds⟩

#guard_axioms C208CallMatrix_holds

end Deployment.C2.Target
