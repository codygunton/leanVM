import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Call
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakValues
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCallsTwo
import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopTarget
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddModel
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHead
import ProverX64V3Clmul.KeccakGkr.Prove.Claim
import ProverX64V3Clmul.KeccakGkr.Prove.Copies
import ProverAsm.Witness.Layout
import ProverAsm.Runtime.Mono
import ProverAsm.Model.KeccakGkr.Open.SlotWeights
import ProverAsm.Model.KeccakGkr.Open.Prove
import ProverAsm.Heavy

/-!
# C9.15: the head of the layers' loop with two threads

`loop_two`: the state at the head of the depth loop of `Witness::prove` (the cut `c1992`, step 0), from the call `callK` of `KeccakTwo/Call.lean`. Between the two, the library has handed out twelve blocks, the
transcript has drawn the segment's challenge and sent the committed value, and the frame has the words of the loop. Every value is the model's term for that call: the claim is the first claim with its value, and
`open`'s arguments are the table of `eq` and the sums at the instance.

`loop_rows_two`: on one host this state meets all premises of the row C9.15 (`DeployedLayerLoop`) but one. That one is `LayerAt`, `prove_layer`'s contract at its calls in this run: it is what the row C9.14 gives, which is a proof about code and no
fact about the state. `layer_entry_two` shows that its precondition is met.

The host is the model host with one library as code; the second thread is in the runtime's state, and the pool is ready. Nothing uses where the library's code is. The state is built: no run is shown to reach it.
-/

namespace ProverAsm.Witness.LoopTwo

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakTwo
open ProverAsm.Witness.KeccakValues (Words limbs lput_word Covers covers_all f192_put slice_put HdrAt vecE_put pairs_put)
open ProverX64V3Clmul.Runtime.Witness.Joint (Put blocksAt nexts)
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap VecHdr psSize InRegions)
open ProverAsm.Statement.Transcript (StateBytes)
open ProverAsm.Model.KeccakGkr.Stage (stageLayer)

/-! ## The places -/

/-- The sizes of the blocks: the claim's point and weights, the scratch's table and padding rows, the table of `eq`, the sums, the committed weights, the block's weights, the first claim's point, the clone of the
weights, the segment, and the proof. -/
def sizes : List Nat := [144, 38400, 230400, 76800, 12288, 24576, 98304, 98304, 144, 38400, 96, 64]

abbrev a0 : BitVec 64 := 0x10000520
abbrev a1 : BitVec 64 := 0x100005C0
abbrev a2 : BitVec 64 := 0x10009BD0
abbrev a3 : BitVec 64 := 0x10041FE0
abbrev a4 : BitVec 64 := 0x10054BF0
abbrev a5 : BitVec 64 := 0x10057C00
abbrev a6 : BitVec 64 := 0x1005DC10
abbrev a7 : BitVec 64 := 0x10075C20
abbrev a8 : BitVec 64 := 0x1008DC30
abbrev a9 : BitVec 64 := 0x1008DCD0
abbrev a10 : BitVec 64 := 0x100972E0
abbrev a11 : BitVec 64 := 0x10097350

/-- The run's blocks. -/
def runBl : List (BitVec 64 × Nat) := [(a0, 144), (a1, 38400), (a2, 230400), (a3, 76800), (a4, 12288), (a5, 24576), (a6, 98304), (a7, 98304), (a8, 144), (a9, 38400), (a10, 96)]

theorem blocks_at : blocksAt 0x10000510 sizes = runBl ++ [(a11, 64)] := by decide

/-- The frame's region, and the transcript. -/
abbrev fB : BitVec 64 := 0x21FFF830
abbrev pS : BitVec 64 := 0x20090000

/-- The loop's ghosts. -/
def gs : List (Nat × BitVec 64) :=
  [(30, 12), (31, 9), (35, 4), (36, a10), (38, a8), (39, 6), (43, a9), (51, 512), (52, a4), (53, 512), (70, 6), (71, a0), (72, 1600), (73, a1), (76, 0), (77, 28800), (78, a2), (79, 9600), (80, a3),
    (81, 512), (82, a5), (83, 512), (84, 4096), (85, a6), (86, 4096), (87, 4096), (88, a7), (89, 4096)]

theorem gs_low : ∀ j < 30, gs.lookup j = none := by decide

/-- The frame's words from its byte 16 to its byte 1096. -/
def frameL : List Nat :=
  [a10.toNat, a8.toNat] ++ List.replicate 6 0 ++ [6] ++ List.replicate 7 0 ++ [a2.toNat] ++ List.replicate 2 0 ++ [a9.toNat, 12] ++ List.replicate 6 0 ++ [9, 0, 0x20090000, 28800, a2.toNat, 28800, 9600, a3.toNat, 9600] ++
    List.replicate 3 0 ++ [0x8000] ++ List.replicate 3 0 ++ [512, a5.toNat, 512, 4096, a6.toNat, 4096, 4096, a7.toNat, 4096, a3.toNat] ++ List.replicate 5 0 ++ [0x20040000, 4] ++ List.replicate 2 0 ++
    [512, a4.toNat, 512] ++ List.replicate 2 0 ++ [0x20001000, 0x20002000] ++ List.replicate 60 0 ++ [6, a0.toNat, 6, 1600, a1.toNat, 1600]

theorem frame_length : frameL.length = 135 := by decide +kernel

/-- The bytes of a list at `a`. -/
def bput (a : BitVec 64) (n : Nat) (l : List UInt8) : Put := (a, n, fun i ↦ l.getD i 0)

/-- The words and bytes of the state, for the claim `cl`, `open`'s arguments `q` and `ai`, the sponge's bytes `st` and the proof's bytes `pf`. -/
def puts (cl : KeccakClaim) (q : Array E) (ai : ProverAsm.Model.KeccakGkr.AtInstance) (st pf : List UInt8) : List Put :=
  [wput (fB + 16#64) 135 (fun k ↦ frameL.getD k 0), wput (fB + 1096#64) (3 * 1) (limbs [cl.value]), wput (fB + 1120#64) (3 * 16) (limbs cl.mu), lput (fB + 1960#64) (List.replicate 6 0), bput pS 240 st, lput (pS + 240#64) [64, a11.toNat, 24, 0, 0, 0],
    bput a11 24 pf, wput a0 (3 * 6) (limbs cl.point), wput a1 (3 * 1600) (limbs cl.weights), wput a4 (3 * 512) (limbs q.toList), wput a5 (3 * (2 * 512)) (limbs ai.sums.toList), wput a6 (3 * 4096) (limbs ai.committedWeights.toList),
    wput a7 (3 * 4096) (limbs ai.blockWeights.toList)]

/-- Their places. -/
def places : List (BitVec 64 × Nat) :=
  [(fB + 16#64, 1080), (fB + 1096#64, 24), (fB + 1120#64, 384), (fB + 1960#64, 48), (pS, 240), (pS + 240#64, 48), (a11, 24), (a0, 144), (a1, 38400), (a4, 12288), (a5, 24576), (a6, 98304), (a7, 98304)]

theorem puts_places (cl : KeccakClaim) (q : Array E) (ai : ProverAsm.Model.KeccakGkr.AtInstance) (st pf : List UInt8) : (puts cl q ai st pf).map (fun e ↦ (e.1, e.2.1)) = places := rfl

/-- The registers at the loop's head. -/
def mL [Kraken.Labels] (d : DataMem) : MachineData where
  regs := { rsp := 0x21FFF840, rbp := 0x21FFFA80, r14 := 0x21FFF930, rbx := 0x21FFFC48, r12 := .ofBitVec (addrOf "free"), r15 := 0, r13 := 28800 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The heap of the transcript: the proof's block. -/
def heapL : PsHeap := ⟨⟨64, a11⟩, ⟨0, 0⟩, []⟩

theorem heap_blocks : heapL.blocks = [(a11, 64)] := by decide

/-- **The transcript in memory**: a sponge with the bytes `st`, a proof of 24 bytes in a live block. -/
theorem state_put {σ : RtState} {d : DataMem} {es : List Put} (hw : Words d es) {sp : Sponge} {st pf : List UInt8} (hst : StateBytes st sp) (hsl : st.length = 240) (hpf : pf.length = 24) (h0 : bput pS 240 st ∈ es)
    (h1 : lput (pS + 240#64) [64, a11.toNat, 24, 0, 0, 0] ∈ es) (h2 : bput a11 24 pf ∈ es) (hl : (a11, 64) ∈ σ.live) (hm : Mapped d a11 64) : ProverStateAt σ d pS sp pf [] heapL := by
  have W : ∀ k < 6, ∀ {v : Nat}, ([64, a11.toNat, 24, 0, 0, 0] : List Nat)[k]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (pS + 240#64 + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
    lput_word hw h1 k hk hv h64
  have B : ∀ {a : BitVec 64} {n : Nat} {l : List UInt8}, bput a n l ∈ es → l.length = n → ∀ i (hi : i < l.length), d.get? (a + BitVec.ofNat 64 i) = some l[i] := fun {a n l} he hn i hi ↦ by
    refine (hw _ he i (hn ▸ hi)).trans ?_
    show some (l.getD i 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  refine ⟨⟨st, hst, B h0 hsl⟩, ⟨⟨W 0 (by decide) rfl (by decide), W 1 (by decide) rfl (by decide), ?_, by rw [hpf]; decide⟩, fun b hb ↦ ?_, B h2 hpf⟩,
    ⟨W 3 (by decide) rfl (by decide), W 4 (by decide) rfl (by decide), W 5 (by decide) rfl (by decide), by decide⟩, fun b hb ↦ absurd hb List.not_mem_nil, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩
  · rw [hpf]
    exact W 2 (by decide) rfl (by decide)
  · obtain rfl : b = (a11, 64) := by simpa [VecHdr.block, heapL] using hb
    exact ⟨hl, hm, by unfold NoWrap; decide⟩
  · show ProverAsm.Statement.TranscriptTier.Disjoint [(pS, 288), (a11, 64)]
    unfold ProverAsm.Statement.TranscriptTier.Disjoint NoWrap Apart
    decide

/-! ## The sponge -/

theorem squeeze_pending (s : Sponge) : (ProverAsm.Statement.Transcript.sampled s).2.pending.length ≤ max s.pending.length 0 := by
  unfold ProverAsm.Statement.Transcript.sampled LeanVM.Protocol.Compile.squeeze
  cases s.ground with
  | some c => exact Nat.le_max_left _ _
  | none => exact Nat.zero_le _

/-- The sponge after one challenge and one scalar has one scalar waiting. -/
theorem pending_one (x : E) : (ProverAsm.Statement.Transcript.observed (ProverAsm.Statement.Transcript.sampled spongeZ).2 x).pending.length ≤ LeanVM.Protocol.Compile.rateScalars := by
  have h : (ProverAsm.Statement.Transcript.sampled spongeZ).2.pending = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (squeeze_pending spongeZ))
  have e : (ProverAsm.Statement.Transcript.observed (ProverAsm.Statement.Transcript.sampled spongeZ).2 x).pending = (ProverAsm.Statement.Transcript.sampled spongeZ).2.pending ++ [(x, LeanVM.Protocol.Compile.dsObserve)] := by
    unfold ProverAsm.Statement.Transcript.observed LeanVM.Protocol.Compile.absorb
    rw [h]
    rfl
  rw [e, h]
  show 1 ≤ LeanVM.Protocol.Compile.rateScalars
  decide

/-! ## The state -/

theorem rooms : ∀ r ∈ places, Room (blocksAt 0x10000510 sizes) r := by
  rw [blocks_at]
  unfold Room
  decide

theorem places_apart : places.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  unfold Apart
  decide

theorem run_apart : (runBl ++ [(a11, 64)]).Pairwise fun (a b : BitVec 64 × Nat) ↦ Apart a.1 a.2 b.1 b.2 := by
  unfold Apart
  decide

/-- Where the written words are: in the frame, in the transcript, or in the blocks. -/
theorem put_where : ∀ r ∈ places, (0x21FFF840 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x22000008) ∨ (0x20090000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x20090120) ∨ ∃ b ∈ runBl ++ [(a11, 64)], b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2 := by
  decide

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat}

/-- The ghosts at the loop's head. -/
def gL (c : Call) (j : Nat) : BitVec 64 := (gs.lookup j).getD (gE c j)

/-- `open`'s arguments. -/
def argsL (c : Call) : OpenMoved := ⟨eqM c, atM c, (a4, 512), (a5, 512), (a6, 4096), (a7, 4096)⟩

omit [End] in
theorem gL_val (c : Call) {j : Nat} {x : BitVec 64} (h : gs.lookup j = some x) : gL c j = x := by
  unfold gL
  rw [h]
  rfl

omit [End] in
theorem run_bl (c : Call) : claimBlocks (lastPb (gL c)) (lastWb (gL c)) ++ loopRest (gL c) (argsL c) = runBl := by
  simp only [lastPb, lastWb, loopRest, tbOf, pdOf, bl2058, bl2063, bl2066, argsL, OpenMoved.taken, gL_val c (j := 70) (x := 6) (by decide), gL_val c (j := 71) (x := a0) (by decide), gL_val c (j := 72) (x := 1600) (by decide),
    gL_val c (j := 73) (x := a1) (by decide), gL_val c (j := 77) (x := 28800) (by decide), gL_val c (j := 78) (x := a2) (by decide), gL_val c (j := 79) (x := 9600) (by decide), gL_val c (j := 80) (x := a3) (by decide),
    gL_val c (j := 39) (x := 6) (by decide), gL_val c (j := 38) (x := a8) (by decide), gL_val c (j := 43) (x := a9) (by decide), gL_val c (j := 35) (x := 4) (by decide), gL_val c (j := 36) (x := a10) (by decide)]
  decide +kernel

omit [End] in
/-- The words of the loop, in the frame's list. -/
theorem loop_words (c : Call) (h1 : reg c.m0 .rdi = 0x20001000) (h2 : reg c.m0 .rsi = 0x20002000) (h3 : reg c.m0 .rdx = 0x20090000) (h4 : reg c.m0 .rcx = 0x20040000) (h5 : reg c.m0 .r8 = 0x8000) {k : Nat} {m : MachineData} :
    ∀ w ∈ loopWords, w.r = 0 ∧ w.n = 8 ∧ 16 ≤ w.off ∧ (w.off - 16) % 8 = 0 ∧ (w.off - 16) / 8 < 135 ∧ frameL[(w.off - 16) / 8]? = some (w.v.eval (c1992.toCut.envAt k (gL c) m)).toNat := by
  have e1 : (c1992.toCut.envAt k (gL c) m).base 1 = 0x20001000 := h1
  have e2 : (c1992.toCut.envAt k (gL c) m).base 2 = 0x20002000 := h2
  have e3 : (c1992.toCut.envAt k (gL c) m).base 3 = 0x20090000 := h3
  have v2 : (c1992.toCut.envAt k (gL c) m).vars 2 = 0x20040000 := h4
  have v8 : (c1992.toCut.envAt k (gL c) m).vars 8 = 0x8000 := h5
  have v : ∀ j x, gs.lookup j = some x → (c1992.toCut.envAt k (gL c) m).vars j = x := fun j x h ↦ by
    show (gs.lookup j).getD _ = x
    rw [h]
    rfl
  simp only [loopWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Sym.eval, e1, e2, e3, v2, v8, v 31 9 (by decide), v 30 12 (by decide), v 38 a8 (by decide), v 39 6 (by decide), v 43 a9 (by decide),
    v 35 4 (by decide), v 36 a10 (by decide), v 51 512 (by decide), v 52 a4 (by decide), v 53 512 (by decide), v 81 512 (by decide), v 82 a5 (by decide), v 83 512 (by decide), v 84 4096 (by decide), v 85 a6 (by decide),
    v 86 4096 (by decide), v 87 4096 (by decide), v 88 a7 (by decide), v 89 4096 (by decide), v 77 28800 (by decide), v 78 a2 (by decide), v 79 9600 (by decide), v 80 a3 (by decide), v 70 6 (by decide), v 71 a0 (by decide),
    v 72 1600 (by decide), v 73 a1 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨trivial, trivial, by decide, by decide, by decide, by decide +kernel⟩

omit [Host] [End] in
theorem ps_range {q : BitVec 64} : InRange pS 288 q ↔ 0x20090000 ≤ q.toNat ∧ q.toNat < 0x20090120 := by
  show InRange pS 288 q ↔ pS.toNat ≤ q.toNat ∧ q.toNat < pS.toNat + 288
  exact NativeRustcX64.Sym.inRange_iff (by decide)

omit [End] in
theorem regs_eq (c : Call) : c1992.toCut.regions (gL c) = [(c.base, 2016), (reg c.m0 .rdi, 48), (reg c.m0 .rsi, 88), (reg c.m0 .rdx, 288), (reg c.m0 .r9, 96), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (gotAddr "free", 8)] :=
  entry_regions c

theorem base_val : (callK B S G C).base = fB := by
  show (0x22000008 : BitVec 64) - BitVec.ofNat 64 2008 = fB
  decide

theorem env_base {m : MachineData} {ret : BitVec 64} : (c1992.toCut.env (gL (callK B S G C)) m ret).base 0 = fB := by
  show ((c1992.toCut.regions (gL (callK B S G C)))[0]?.map (·.1)).getD 0 = fB
  rw [regs_eq, base_val]
  rfl

/-- **The head of the layers' loop with two threads**, at step 0. -/
theorem loop_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : 4096 ≤ S) (hS' : S + proveFrame ≤ 0x100000) (k : Nat) :
    Entry (callK B S G C) ∧ EntryImage (callK B S G C) ∧ ∃ st, At2 k (callK B S G C).m0 2008 (OutT (callK B S G C)) NoH c1992 (LoopH (callK B S G C) stageLayer) (gL (callK B S G C)) st (rtRel (RelC (callK B S G C))) := by
  have he : Entry (callK B S G C) := entry_two hF hT hS hS'
  have g0 : Good C sT (dT G C entK) 0x10000510 := good_data hF hT data_keccak
  have hsi : StackIn (mK G C) (S + proveFrame) 0x22000008 := ⟨rfl, by omega, by decide⟩
  have himg : EntryImage (callK B S G C) := (keccak_call_two hF hT hS hS').image
  refine ⟨he, himg, ?_⟩
  -- The values' lengths.
  have sh : (callK B S G C).w.shape = ⟨9, 12⟩ := wV_shape
  have hseg : segN (callK B S G C) = 1 := by
    unfold segN
    rw [sh]
    decide
  have hpt : (claim0M (callK B S G C)).point.length = 6 := by
    refine (pointM_length he).trans ?_
    rw [ptLen, length_sampledN, hseg, sh]
    rfl
  have hwt : (claim0M (callK B S G C)).weights.length = 1600 := length_weights
  have hmu : (claim0M (callK B S G C)).mu.length = 16 := muM_length he
  have heq : (eqM (callK B S G C)).toList.length = 512 := by
    rw [Array.length_toList, eqM_size he, nM, sh]
    rfl
  have hcw : (atM (callK B S G C)).committedWeights.toList.length = 4096 := by
    rw [Array.length_toList]
    refine (ProverAsm.Model.KeccakGkr.size_slotWeights _ _ _ _).trans ?_
    rw [shM, sh]
    decide +kernel
  have hsm : (atM (callK B S G C)).sums.toList.length = 1024 := by
    rw [Array.length_toList]
    refine (ProverAsm.Model.KeccakGkr.size_stepSums _ _ _).trans ?_
    rw [shM, sh]
    show (ProverAsm.Model.KeccakGkr.Shape.mk 9 12).n * 2 = 1024
    decide
  have hbw : (atM (callK B S G C)).blockWeights.toList.length = 4096 := length_blockW
  have hsp : sp1 (callK B S G C) = (ProverAsm.Statement.Transcript.sampled spongeZ).2 := by
    rw [sp1, hseg]
    rfl
  obtain ⟨st, hst⟩ := ProverAsm.Witness.stateBytes_exists (ProverAsm.Statement.Transcript.observed (sp1 (callK B S G C)) (cvM (callK B S G C))) (by rw [hsp]; exact pending_one _)
  have hpf : ((callK B S G C).pf ++ (cvM (callK B S G C)).toBytes).length = 24 := by
    rw [show (callK B S G C).pf = [] from rfl, List.nil_append, NativeProver.Transcript.length_toBytes]
  -- The step from the entry.
  obtain ⟨σ, d, s⟩ := g0.step hF hT sizes (puts (claim0M (callK B S G C)) (eqM (callK B S G C)) (atM (callK B S G C)) st ((callK B S G C).pf ++ (cvM (callK B S G C)).toBytes)) (by decide) (by decide) (fun e he ↦ rooms _ (by
      rw [← puts_places (claim0M (callK B S G C)) (eqM (callK B S G C)) (atM (callK B S G C)) st ((callK B S G C).pf ++ (cvM (callK B S G C)).toBytes)]
      exact List.mem_map_of_mem (f := fun e : Put ↦ (e.1, e.2.1)) he))
    (by
      have h := places_apart
      rw [← puts_places (claim0M (callK B S G C)) (eqM (callK B S G C)) (atM (callK B S G C)) st ((callK B S G C).pf ++ (cvM (callK B S G C)).toBytes), List.pairwise_map] at h
      exact h)
  generalize hclg : claim0M (callK B S G C) = cl at *
  generalize hprf : (callK B S G C).pf ++ (cvM (callK B S G C)).toBytes = pf at *
  have W : Words d _ := s.words
  have g := s.good
  have hU : NoneOf InHole d := fun q hq ↦ g.none' q (by have : 2 ^ 62 ≤ q.toNat := hq.1; omega)
  have up : ∀ {q}, sT.own q → (callK B S G C).σ.own q := fun h ↦ Or.inl h
  have up' : ∀ {q}, (σ.addOwn InHole).own q → (callK B S G C).σ.own q := fun h ↦ Or.elim h (fun h ↦ Or.inl (s.own _ h)) fun h ↦ Or.inr h
  have bl : ∀ b ∈ runBl ++ [(a11, 64)], b ∈ σ.live ∧ (∀ q, InRange b.1 b.2 q → sT.own q) ∧ Calm' C σ d b := fun b hb ↦ by
    have hb : b ∈ blocksAt 0x10000510 sizes := blocks_at ▸ hb
    exact ⟨(s.live b).2 (.inl hb), fun q hq ↦ by obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq; exact s.from' b hb i hi, s.calm b hb⟩
  have bl' : ∀ b ∈ runBl, b ∈ runBl ++ [(a11, 64)] := fun b hb ↦ List.mem_append_left _ hb
  have kept : Kept (dT G C entK) d := fun q hq ↦ g.some' q (by
    refine Nat.lt_of_not_le fun h ↦ ?_
    rw [g0.none' q h] at hq
    cases hq)
  have hput : ∀ e ∈ puts cl (eqM (callK B S G C)) (atM (callK B S G C)) st pf, ∀ q, InRange e.1 e.2.1 q → (0x21FFF840 ≤ q.toNat ∧ q.toNat < 0x22000008) ∨ (0x20090000 ≤ q.toNat ∧ q.toNat < 0x20090120) ∨ sT.own q := fun e he q hq ↦ by
    have hm : (e.1, e.2.1) ∈ places := by
      rw [← puts_places cl (eqM (callK B S G C)) (atM (callK B S G C)) st pf]
      exact List.mem_map_of_mem (f := fun e : Put ↦ (e.1, e.2.1)) he
    rcases put_where _ hm with h | h | ⟨b, hb, h⟩
    · dsimp only at h
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inl (by omega)
    · dsimp only at h
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inr (.inl (by omega))
    · dsimp only at h
      have hc := (bl b hb).2.2.1
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inr (.inr ((bl b hb).2.1 q ((NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega))))
  have same : ∀ q, ¬ sT.own q → ¬ (0x21FFF840 ≤ q.toNat ∧ q.toNat < 0x22000008) → ¬ (0x20090000 ≤ q.toNat ∧ q.toNat < 0x20090120) → d.get? q = (dT G C entK).get? q := fun q h1 h2 h3 ↦
    s.same q h1 fun e he hq ↦ (hput e he q hq).elim h2 fun h ↦ h.elim h3 h1
  have area : ∀ {q : BitVec 64}, Area q → ¬ (XG C).Shared (scW C).lines d q := fun ha h ↦ where_area hF hT (g.shared _ h) ha
  have sameX : ∀ q, (XG C).Shared (scW C).lines (dT G C entK) q → d.get? q = (dT G C entK).get? q := fun q hq ↦ s.same' q (g0.disp.own q hq).1 (where_area hF hT (g0.shared q hq))
  have ownN : ∀ {q : BitVec 64}, sT.own q → 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := fun h ↦ (own_at h).1
  have hE := entry_at (k := k) he
  have hst0 : StackAt (mK G C) (S + proveFrame) 0x21F00000 0x22000008 := stack_keccak rfl hS'
  have mapd : ∀ q : BitVec 64, ((dT G C entK).get? q).isSome → (d.get? q).isSome := fun q hq ↦ kept q hq
  -- The words of the frame.
  have F : ∀ k < 135, ∀ {v : Nat}, frameL[k]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (fB + BitVec.ofNat 64 (16 + 8 * k)) 8 v := fun k hk v hv h64 ↦ by
    have e : frameL.getD k 0 = v := by rw [List.getD_eq_getElem?_getD, hv]; rfl
    have h := put_word (a := fB + 16#64) (n := 135) (f := fun k ↦ frameL.getD k 0) W List.mem_cons_self hk (by rw [e]; exact h64) rfl
    rw [e] at h
    rwa [BitVec.add_assoc, show (16#64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add] at h
  have hdr : ∀ k, k + 2 < 135 → ∀ {x y z : Nat}, frameL[k]? = some x → frameL[k + 1]? = some y → frameL[k + 2]? = some z → x < 2 ^ 64 → y < 2 ^ 64 → z < 2 ^ 64 → HdrAt d (fB + BitVec.ofNat 64 (16 + 8 * k)) x y z :=
    fun k hk x y z h1 h2 h3 h1' h2' h3' ↦ by
      refine ⟨F k (by omega) h1 h1', ?_, ?_⟩
      · have := F (k + 1) (by omega) h2 h2'
        rwa [show 16 + 8 * (k + 1) = 16 + 8 * k + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      · have := F (k + 2) (by omega) h3 h3'
        rwa [show 16 + 8 * (k + 2) = 16 + 8 * k + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine ⟨⟨mL d, Host.addrOf (k + 1992)⟩, rfl, hE.fixed.of_low fun j hj ↦ ?_, ⟨fun r b n h ↦ hE.wf.noWrap r b n h, fun r b n h i hi ↦ mapd _ (hE.wf.mapped r b n h i hi), fun r r' b b' n n' hro hne h h' ↦ hE.wf.disjointOf r r' b b' n n' hro hne h h'⟩,
    ?_, Kept.toRel kept, fun p hp ↦ ?_, fun r b n hr _ i hi ho ↦ ?_, fun r hr ↦ absurd hr List.not_mem_nil, ?_⟩
  · show (gs.lookup j).getD _ = _
    rw [gs_low j (by omega)]
    rfl
  · -- The registers and the words of the cut.
    refine Cut2.match_of (c := c1992) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ absurd hp List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil) (fun p hp ↦ ?_)
    · have hp : p ∈ (Reg64.rsp, Sym.ptr 0 16) :: loopRegs := hp
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
      have pt : ∀ (r : Reg64) (v : BitVec 64) (o : Int), (mL d).regs.get64 r = v → v = fB + BitVec.ofInt 64 o → (mL d).regs.get64 r = (c1992.toCut.env (gL (callK B S G C)) (mL d) (Host.addrOf (k + c1992.ret)).toBitVec).base 0 + BitVec.ofInt 64 o :=
        fun r v o h1 h2 ↦ by rw [env_base, h1, h2]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact pt .rsp 0x21FFF840 16 rfl (by decide)
      · exact pt .rbp 0x21FFFA80 592 rfl (by decide)
      · exact pt .r14 0x21FFF930 256 rfl (by decide)
      · exact pt .rbx 0x21FFFC48 1048 rfl (by decide)
      · rfl
      · exact (gL_val (callK B S G C) (j := 76) (x := 0) (by decide)).symm
      · exact (gL_val (callK B S G C) (j := 77) (x := 28800) (by decide)).symm
    · have hw : w ∈ savedWords ++ gotWords0 ++ loopWords := hw
      rcases List.mem_append.mp hw with hw | hw
      · have old : ∀ w ∈ (⟨0, 2008, 8, .var 16⟩ : Write) :: gotWords0, ∀ i < w.n, (∀ q, q = ((c1992.toCut.env (gL (callK B S G C)) (mL d) (Host.addrOf (k + c1992.ret)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) → d.get? q = (dT G C entK).get? q) →
            d.get? ((c1992.toCut.env (gL (callK B S G C)) (mL d) (Host.addrOf (k + c1992.ret)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
              some (Sym.byteOf (w.v.eval (c1992.toCut.env (gL (callK B S G C)) (mL d) (Host.addrOf (k + c1992.ret)).toBitVec)) i) := fun w hw i hi hs ↦ by
          refine (hs _ rfl).trans ?_
          have h := hE.m.known w hw i hi
          simp only [gotWords0, gotWords, gotS, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> exact h
        rcases List.mem_append.mp hw with hw | hw
        · simp only [savedWords, List.mem_cons, List.not_mem_nil, or_false] at hw
          have sv : ∀ j < 6, ProverAsm.Runtime.WordAt d (fB + BitVec.ofNat 64 (1960 + 8 * j)) 8 0 := fun j hj ↦ by
            have h := lput_word W (a := fB + 1960#64) (l := List.replicate 6 0) (by simp [puts]) j hj (v := 0) (by rw [List.getElem?_replicate, ite_eq_left hj]) (by decide)
            rwa [BitVec.add_assoc, show (1960#64) = BitVec.ofNat 64 1960 from rfl, ← BitVec.ofNat_add] at h
          have sb : ∀ j < 6, ∀ i < 8, d.get? (fB + BitVec.ofNat 64 (1960 + 8 * j + i)) = some (Sym.byteOf 0#64 i) := fun j hj i hi ↦ by
            have h := ProverX64V3Clmul.BitFold.bytes_of_wordAt (x := 0#64) (sv j hj) i hi
            rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · refine old _ List.mem_cons_self i hi fun q hq ↦ ?_
            have hi : i < 8 := hi
            have hq : q = fB + BitVec.ofNat 64 (2008 + i) := hq.trans (congrArg (· + BitVec.ofNat 64 (2008 + i)) env_base)
            have hn : q.toNat = 0x22000008 + i := by
              rw [hq, BitVec.toNat_add, BitVec.toNat_ofNat, show fB.toNat = 0x21FFF830 from rfl]
              omega
            exact same q (fun ho ↦ by have := ownN ho; omega) (by omega) (by omega)
          · exact (congrArg (fun b ↦ d.get? (b + BitVec.ofNat 64 (1960 + i))) env_base).trans (sb 0 (by decide) i hi)
          · exact (congrArg (fun b ↦ d.get? (b + BitVec.ofNat 64 (1968 + i))) env_base).trans (sb 1 (by decide) i hi)
          · exact (congrArg (fun b ↦ d.get? (b + BitVec.ofNat 64 (1976 + i))) env_base).trans (sb 2 (by decide) i hi)
          · exact (congrArg (fun b ↦ d.get? (b + BitVec.ofNat 64 (1984 + i))) env_base).trans (sb 3 (by decide) i hi)
          · exact (congrArg (fun b ↦ d.get? (b + BitVec.ofNat 64 (1992 + i))) env_base).trans (sb 4 (by decide) i hi)
          · exact (congrArg (fun b ↦ d.get? (b + BitVec.ofNat 64 (2000 + i))) env_base).trans (sb 5 (by decide) i hi)
        · refine old w (List.mem_cons_of_mem _ hw) i hi fun q hq ↦ ?_
          have hlow : q.toNat < 4744 := by
            simp only [gotWords0, gotWords, gotS, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
            have key : ∀ l ∈ runtimeSyms, ∀ i < 8, (gotAddr l + BitVec.ofNat 64 (0 + i)).toNat < 4744 := fun l hl i hi ↦ by
              obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
              rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)]
              omega
            rcases hw with rfl | rfl | rfl <;> rw [hq] <;> exact key _ (gotS_sub (by decide)) i hi
          exact same q (fun ho ↦ by have := ownN ho; omega) (by omega) (by omega)
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := loop_words (callK B S G C) rfl rfl rfl rfl rfl (k := k) (m := mL d) w hw
        rw [h1, env_base]
        rw [h2] at hi
        have h := ProverX64V3Clmul.BitFold.bytes_of_wordAt (F _ h5 h6 (BitVec.isLt _)) i hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + 8 * ((w.off - 16) / 8) = w.off by omega] at h
        exact h
    · have hp : p ∈ [(gotLabel "malloc", 5), (gotLabel "memcpy", 6), (gotLabel "free", 7)] := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
    · obtain rfl := List.mem_singleton.mp (show p ∈ [alignFact 0 16] from hp)
      show (BinOp.apply .and .W64 ((c1992.toCut.env (gL (callK B S G C)) (mL d) (Host.addrOf (k + c1992.ret)).toBitVec).base 0 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (16 - 1))).toNat < 1
      rw [env_base]
      decide
  · -- The bytes that differ from the entry's.
    have hr0 : (c1992.toCut.regions (gL (callK B S G C)))[0]? = some (fB, 2016) := by
      rw [regs_eq, base_val]
      rfl
    have hr3 : (c1992.toCut.regions (gL (callK B S G C)))[3]? = some (pS, 288) := by
      rw [regs_eq]
      rfl
    refine same p (fun ho ↦ hp (.inr (.inr (.inl (.inl (.inl (up ho))))))) (fun h ↦ hp (.inl ⟨(0, 0, 2008), List.mem_cons_self, fB, 2016, hr0, ?_, ?_⟩)) fun h ↦ hp (.inl ⟨(3, 0, 288), List.mem_cons_of_mem _ List.mem_cons_self, pS, 288, hr3, ?_, ?_⟩)
    · show 0x21FFF830 + 0 ≤ _
      omega
    · show _ < 0x21FFF830 + 2008
      omega
    · show 0x20090000 + 0 ≤ _
      omega
    · show _ < 0x20090000 + 288
      omega
  · rcases ho with ho | ⟨b, hb, -⟩
    · exact hE.outer r b n hr List.not_mem_nil i hi ho
    · exact absurd hb List.not_mem_nil
  · -- The loop's facts.
    have cov : ∀ b ∈ runBl, ∀ q, InRange b.1 b.2 q → InRegions [b] q := fun b _ q h ↦ ⟨b, List.mem_cons_self, h⟩
    have top : ∀ b ∈ runBl, b.1.toNat + b.2 ≤ 2 ^ 63 := by decide
    have hfa : ∀ o, fa (callK B S G C) o = fB + BitVec.ofNat 64 o := fun o ↦ congrArg (· + BitVec.ofNat 64 o) base_val
    have hcl : ClaimAt (ClaimR (fa (callK B S G C) 1048) (a0, 6) (a1, 1600)) d (fa (callK B S G C) 1048) (a0, 6) (a1, 1600) cl := by
      rw [hfa]
      have v0 : HdrAt d (fB + BitVec.ofNat 64 1048) 6 a0.toNat cl.point.length := by rw [hpt]; exact hdr 129 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have v1 : HdrAt d (fB + BitVec.ofNat 64 1072) 1600 a1.toNat cl.weights.length := by rw [hwt]; exact hdr 132 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have c0 : Covers (ClaimR (fB + BitVec.ofNat 64 1048) (a0, 6) (a1, 1600)) a0 (24 * 6) := ⟨by decide, fun q h ↦ .inr ⟨(a0, 144), by decide, h⟩⟩
      have c1 : Covers (ClaimR (fB + BitVec.ofNat 64 1048) (a0, 6) (a1, 1600)) a1 (24 * 1600) := ⟨by decide, fun q h ↦ .inr ⟨(a1, 38400), by decide, h⟩⟩
      have cs : ∀ o n, o + n ≤ 456 → Covers (ClaimR (fB + BitVec.ofNat 64 1048) (a0, 6) (a1, 1600)) (fB + BitVec.ofNat 64 (1048 + o)) n := fun o n h ↦ by
        have e : (fB + BitVec.ofNat 64 (1048 + o)).toNat = 0x21FFF830 + 1048 + o := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, show fB.toNat = 0x21FFF830 from rfl]; omega
        have e' : (fB + BitVec.ofNat 64 1048).toNat = 0x21FFF830 + 1048 := by decide
        refine ⟨by omega, fun q hq ↦ .inl ?_⟩
        have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
        exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
      have p0 := vecE_put (a := a0) W v0 (by simp [puts]) (by omega) c0 (by decide) (by decide) (cs 0 24 (by decide))
      have p1 := vecE_put (a := a1) W v1 (by simp [puts]) (by omega) c1 (by decide) (by decide) (cs 24 24 (by decide))
      have p2 := f192_put (xs := [cl.value]) (a := fB + 1096#64) (n := 1) (i := 0) W (by simp [puts]) (cs 48 24 (by decide)) (by decide)
      have p3 := slice_put (a := fB + 1120#64) (n := 16) W (by simp [puts]) (Nat.le_of_eq hmu) (cs 72 384 (by decide)) (by decide) (by decide)
      exact ⟨p0, v0.cap, v0.ptr, p1, v1.cap, v1.ptr, p2, hmu, p3⟩
    have hsc : ScratchAt d (fa (callK B S G C) 256) (a2, 28800) (a3, 9600) := by
      rw [hfa]
      have v0 : HdrAt d (fB + BitVec.ofNat 64 256) 28800 a2.toNat 28800 := hdr 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have v1 : HdrAt d (fB + BitVec.ofNat 64 280) 9600 a3.toNat 9600 := hdr 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨v0.cap, v0.ptr, v0.len, v1.cap, v1.ptr, v1.len, by decide, by decide⟩
    have hmv : MovedAt (callK B S G C) (argsL (callK B S G C)) 512 360 d := by
      set_option simprocs false in simp only [MovedAt, fa, base_val]
      have cf : ∀ (R : BitVec 64 → Prop) (b o n m : Nat), b ≤ o → o + n ≤ b + m → o + n ≤ 2016 → Covers (fun p ↦ InRange (fB + BitVec.ofNat 64 b) m p ∨ R p) (fB + BitVec.ofNat 64 o) n := fun R b o n m h1 h2 h3 ↦ by
        have e : (fB + BitVec.ofNat 64 o).toNat = 0x21FFF830 + o := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, show fB.toNat = 0x21FFF830 from rfl]; omega
        have e' : (fB + BitVec.ofNat 64 b).toNat = 0x21FFF830 + b := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, show fB.toNat = 0x21FFF830 from rfl]; omega
        refine ⟨by omega, fun q hq ↦ .inl ?_⟩
        have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
        by_cases hm : fB.toNat + b + m ≤ 2 ^ 64
        · exact (NativeRustcX64.Sym.inRange_iff (by rw [e']; exact hm)).mpr (by omega)
        · rw [show q = fB + BitVec.ofNat 64 b + BitVec.ofNat 64 (q.toNat - (0x21FFF830 + b)) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, e', BitVec.toNat_ofNat]; omega)]
          exact ProverAsm.Runtime.inRange_add (by omega)
      have cb : ∀ (P : BitVec 64 → Prop) (b : BitVec 64 × Nat), b ∈ runBl → Covers (fun p ↦ P p ∨ InRegions [b] p) b.1 b.2 := fun P b hb ↦ ⟨top b hb, fun q h ↦ .inr (cov b hb q h)⟩
      have v0 : HdrAt d (fB + BitVec.ofNat 64 512) 512 a4.toNat (eqM (callK B S G C)).toList.length := by rw [heq]; exact hdr 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have v1 : HdrAt d (fB + BitVec.ofNat 64 360) 512 a5.toNat ((atM (callK B S G C)).sums.toList.length / 2) := by rw [hsm]; exact hdr 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have v2 : HdrAt d (fB + BitVec.ofNat 64 384) 4096 a6.toNat (atM (callK B S G C)).committedWeights.toList.length := by rw [hcw]; exact hdr 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have v3 : HdrAt d (fB + BitVec.ofNat 64 408) 4096 a7.toNat (atM (callK B S G C)).blockWeights.toList.length := by rw [hbw]; exact hdr 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨vecE_put (a := a4) (xs := (eqM (callK B S G C)).toList) W v0 (by simp [puts]) (Nat.le_of_eq heq) (cb _ (a4, 12288) (by simp [runBl])) (by decide) (by decide) (cf _ 512 512 24 24 (by decide) (by decide) (by decide)), v0.cap, v0.ptr,
        pairs_put (a := a5) (xs := (atM (callK B S G C)).sums.toList) W v1 (by simp [puts]) (by rw [hsm]) (Nat.le_of_eq hsm) (cb _ (a5, 24576) (by simp [runBl])) (by decide) (by decide) (cf _ 360 360 24 72 (by decide) (by decide) (by decide)), v1.cap, v1.ptr,
        vecE_put (a := a6) (xs := (atM (callK B S G C)).committedWeights.toList) W v2 (by simp [puts]) (Nat.le_of_eq hcw) (cb _ (a6, 98304) (by simp [runBl])) (by decide) (by decide) (cf _ 360 384 24 72 (by decide) (by decide) (by decide)), v2.cap, v2.ptr,
        vecE_put (a := a7) (xs := (atM (callK B S G C)).blockWeights.toList) W v3 (by simp [puts]) (Nat.le_of_eq hbw) (cb _ (a7, 98304) (by simp [runBl])) (by decide) (by decide) (cf _ 360 408 24 72 (by decide) (by decide) (by decide)), v3.cap, v3.ptr⟩
    have hpv : (a11, 64) ∈ runBl ++ [(a11, 64)] := by simp
    have hps := state_put W hst (ProverAsm.Transcript.X64Tier.stateBytes_length hst) hpf (by simp [puts]) (by simp [puts]) (by simp [puts]) (bl _ hpv).1 (σ := σ.addOwn InHole) fun i hi ↦ g.some' _ (by
      have := ((bl _ hpv).2.2.2 _ (ProverAsm.Runtime.inRange_add hi)).2.2.2
      exact Nat.lt_trans this (by decide))
    have hbl : ∀ p, InRegions heapL.blocks p → InRange a11 64 p := fun p ⟨b, hb, h⟩ ↦ by
      rw [heap_blocks] at hb
      obtain rfl := List.mem_singleton.mp hb
      exact h
    have hrun : RunT (callK B S G C) (scW C).lines runBl (ProverAsm.Statement.Transcript.observed (sp1 (callK B S G C)) (cvM (callK B S G C))) pf ⟨64, a11⟩ (σ.addOwn InHole) (mL d) := {
      frame := ⟨fun q _ h ↦ mapd q h, ⟨σ, rfl, ⟨_, g.inv⟩, hU⟩, g.apart.addOwn hU, fun p hp ↦ same p (fun h ↦ hp (.inl (up h))) (fun h ↦ hp (.inr (.inl (.inl (.inl (he.stack_of_frame ?_)))))) fun h ↦ hp (.inr (.inl (.inl (.inr (.inl ?_))))),
        fun p h ↦ .inl (up' h), g.got.addOwn hU, ⟨s.threads.1, s.threads.2⟩⟩
      keep := fun b hb _ _ _ ↦ (s.live b).2 (.inr hb)
      newLive := fun b hb hn p hp ↦ .inl (up ((bl b (((s.live b).1 hb).resolve_right hn)).2.1 p hp))
      blocks := fun b hb ↦ ⟨(bl b (bl' b hb)).1, fun p hp ↦ .inl (up ((bl b (bl' b hb)).2.1 p hp))⟩
      blOff := fun b hb p hp ↦ by
        have hc := (bl b (bl' b hb)).2.2.2 p hp
        have ho := ownN ((bl b (bl' b hb)).2.1 p hp)
        refine ⟨hc.2.1, fun h ↦ ?_, fun h ↦ ?_⟩
        · have := ps_range.mp h
          omega
        · have h1 := (List.pairwise_append.mp run_apart).2.2 b hb _ List.mem_cons_self
          exact TwoState.apart_not h1 (bl b (bl' b hb)).2.2.1 (by decide) hp (hbl p h)
      disp := g.disp.of_agree (fun _ _ ↦ rfl) (fun q hq ho ↦ ho.elim (g.disp.own q hq).1 (hU.absurd (g.disp.mapped q hq))) (fun i hi ↦ (g.disp.tls i hi).2.1) ⟨rfl, rfl⟩
        (fun i hi q hq ↦ have hx := (g.disp.tls i hi).2.2.2.2.2.1 q hq; ⟨hx.1, fun ho ↦ ho.elim hx.2.1 (hU.absurd hx.1)⟩) fun _ hb ↦ .inl hb
      linesFrom := fun i _ p h ↦ absurd h (no_line (i := i))
      stackX := fun q h ↦ by
        rcases h with h | h | h
        · exact area (hst0.area h)
        · have := ps_range.mp h
          exact area (by unfold Area; omega)
        · exact ((bl _ hpv).2.2.2 q (hbl q h)).2.1
      ps := hps
      pvFrom := fun p h ↦ .inl (up ((bl _ hpv).2.1 p (by
        obtain ⟨b, hb, h⟩ := h
        obtain rfl : b = (a11, 64) := by simpa [VecHdr.block] using hb
        exact h)))
      since := fun h2 ↦ .of_agree (fun q _ h ↦ mapd q h) (fun q h ↦ .inl (.inl (up' h))) (fun w _ q h ↦ absurd h (no_line (i := w))) ⟨s.threads.1, s.threads.2⟩ (ProverX64V3Clmul.Runtime.PoolAt.array (g0.disp.pool h2).pool).2
        (fun q hq ↦ sameX q (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_workers h2 hq)) fun q hq ↦ sameX q (g0.disp.shared_of_id hq) }
    · have hseg : segN (callK B S G C) = 1 := by unfold segN; rw [sh]; rfl
      have hpt : ptLen (callK B S G C) = 6 := by unfold ptLen ProverX64V3Clmul.KeccakGkr.Prove.segment; rw [length_sampledN, sh, hseg]; rfl
      have hsz : ScratchSized (callK B S G C) (tbOf (gL (callK B S G C))) (pdOf (gL (callK B S G C))) := by
        unfold ScratchSized
        rw [hpt, hseg]
        refine ⟨?_, ?_, ?_⟩ <;> simp only [tbOf, pdOf]
        · rw [gL_val _ (j := 77) (x := 28800) (by decide)]; decide
        · rw [gL_val _ (j := 79) (x := 9600) (by decide)]; decide
        · rw [gL_val _ (j := 78) (x := a2) (by decide)]; decide
      refine ⟨⟨rfl, by rw [sh]; rfl, by rw [sh]; rfl, Nat.zero_le _, hsz, cl, argsL (callK B S G C), (scW C).lines, ⟨64, a11⟩, σ.addOwn InHole, ProverAsm.Statement.Transcript.observed (sp1 (callK B S G C)) (cvM (callK B S G C)), pf, ?_, ?_, ?_, hcl, hsc, hmv, ?_⟩, by rw [sh, gL_val _ (j := 76) (x := 0) (by decide)]; decide⟩
      · rw [run_bl]
        exact hrun
      · rw [run_bl]
        decide
      · rw [run_bl]
        exact (List.pairwise_append.mp run_apart).1
      · rw [← hclg, ← hprf]
        exact whole_1658 (callK B S G C) stageLayer rfl rfl
    · have e : (callK B S G C).base.toNat = 0x21FFF830 := by rw [base_val]; rfl
      exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
    · exact ps_range.mpr (by omega)

end

/-! ## On the host -/

open ProverAsm.Witness.BusCallsTwo

/-- **The premises of C9.15 hold together, with two threads**: on one host the placed code of all the prover's functions, the library's contracts (`BusCalls`), and a call of `Witness::prove` with its entry, its image and a state at the
head of the loop. `c.rt` is the model library, whose states also own the unmapped hole; the row names its two contracts `FreeSpec` and `MemcpySpec`. Left out is the contract of `prove_layer`, `LayerAt`, which the row C9.14 is to prove. -/
theorem loop_rows_two : ∃ (_ : Host) (k : Nat) (c : Call) (g : Nat → BitVec 64) (st : MachineState), c.X.T = 2 ∧ Placed ProverX64V3Clmul.KeccakGkr.WitnessProve.code k ∧ Entry c ∧ EntryImage c ∧ FreeSpec c.rt c.S ∧ MemcpySpec c.rt c.S ∧
    At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c stageLayer) g st (rtRel (RelC c)) := by
  obtain ⟨H, hF, hT, hB, hP, hL⟩ := host_two
  let _ := H
  obtain ⟨_⟩ := end_exists
  obtain ⟨k, hk⟩ := hP.prove
  obtain ⟨he, hI, st, h⟩ := loop_two (S := 4096) (B := 2400) hF hT (Nat.le_refl _) (by decide) k
  obtain ⟨-, -, hmc, -, -, -, -, -, -, -, hfr, -⟩ := hB.contracts.1
  exact ⟨H, k, callK 2400 4096 _ _, _, st, rfl, hk, he, hI, (hfr.up (show 2400 ≤ 4096 by decide)).unmapped hL, (hmc.up (show 2400 ≤ 4096 by decide)).of_inv (by rintro _ d ⟨r, rfl, h, -⟩; exact ⟨r, d, h, fun _ hq ↦ ⟨.inl hq, rfl⟩⟩), h⟩

#guard_axioms loop_two
#guard_axioms loop_rows_two

end ProverAsm.Witness.LoopTwo
