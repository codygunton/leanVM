import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecHost
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecCut.Groups
import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Start
import ProverAsm.Whir.Rec.Commit.Sink
import ProverAsm.Commit.X64.Complete.Post
import ProverAsm.Contract.Commit.MleEvalJump
import ProverAsm.Heavy

/-!
# The premises of the encode's sink, on the host with two threads

`rec_sink_premises`: the premises of `RecSink`, the job of the recursive prover's encode, hold together at a state with two threads, in level `0` of a call with three levels: the folded polynomial has `2^10` scalars and the next rate is `2^-5`, so the tree has
`2^11` leaves and no cut. `mB` is the state at the entry of `transform` or `with_message`: the frame holds the kept words, the new builder at 1168 and its address at 136, and the heap holds the builder's blocks and the message. The state is built, not reached by a run.
-/

namespace ProverAsm.Witness.RecCut

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Witness.States ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Witness.Commit (Ent w usizeAt_of noWrap_of LayOk)
open ProverAsm.Whir.Rec.Commit (builderBlocks SinkAt)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverAsm.Witness.RecTwo (In RowPremises cuts_two MidData aPs aStackVec aData aConfig mR rspB fr_at MidData.es_lay)

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

abbrev hNp : BitVec 64 := 0x1019f740
abbrev hUp : BitVec 64 := 0x101bf730
abbrev hMsg : BitVec 64 := 0x101bf980

/-- The counters' blocks, one for each level of the tree. -/
def upsB : List (BitVec 64) := [0x101bf800, 0x101bf820, 0x101bf840, 0x101bf860, 0x101bf880, 0x101bf8a0, 0x101bf8c0, 0x101bf8e0, 0x101bf900, 0x101bf920, 0x101bf940, 0x101bf960]

/-- The units of a level. -/
def unitsB : List Nat := [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The builder's blocks. -/
def blocksB : List (BitVec 64 × Nat) := [(hNp, 131040), (hUp, 192)] ++ List.zipWith (fun u n ↦ (u, 8 * n)) upsB unitsB

/-- The words of the frame besides the kept ones: the builder's record at 1168 without the hasher's state and the `Once` word, its address, and the registers to restore. -/
def builderW : List (Nat × Nat) :=
  [(136, (off rspB 1168).toNat), (1168, 0), (1176, 384), (1392, 4095), (1400, hNp.toNat), (1408, 4095), (1416, hNp.toNat), (1424, 2048), (1432, 0), (1440, hUp.toNat), (1448, 12), (1480, 2048), (1488, 0),
    (7768, 0), (7776, 0), (7784, 0), (7792, 0), (7800, 0), (7808, 0)]

/-- The data of the state. -/
def sinkK : MidData where
  sizes := [131040, 192, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 24576]
  blocks := blocksB ++ [(hMsg, 24576)]
  frame := fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)) ++ builderW
  words := (List.range 12).flatMap (fun j ↦ [(off hUp (16 * j), (upsB.getD j 0).toNat), (off hUp (16 * j + 8), unitsB.getD j 0)]) ++ [(off 0x101bf800 0, 0), (off 0x101bf800 8, 0)] ++ upsB.tail.map (fun u ↦ (off u 0, 0))
  big := [(off rspB 1184, 200), (off rspB 1472, 4), (hMsg, 24576)]
  held := blocksB ++ [(hMsg, 24576), (hEv, 624), (hTb, 73728), (hNodes, 16352), (hCode, 262144), (hProof, 64)]

/-- The hasher's state, the `Once` word and the message's bytes. -/
def sinkB (msg : List E) : List (List UInt8) := [stateBytes (zeroPrefix keccakF1600 0), [3, 0, 0, 0], msg.flatMap E.toBytes]

/-- **The state at the entry of the encode**, in the memory `d`. -/
def mB (d : DataMem) : MachineData where
  regs := { rsp := 0x212FE178 }
  dmem := d

theorem sinkK_ok : Ok sinkK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem sinkB_len {msg : List E} (h : msg.length = 1024) : (sinkB msg).map List.length = sinkK.big.map (·.2) := by
  have e : (msg.flatMap E.toBytes).length = 24576 := by rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_E, h]
  simp only [sinkB, List.map_cons, List.map_nil, ProverAsm.Commit.X64.Complete.length_stateBytes, e]
  rfl

/-- The builder that `new` gives. -/
def newB : Builder := ⟨2048, 0, ⟨384, 384, 0⟩, 8, fun _ _ ↦ none, fun _ _ ↦ 0⟩

theorem newB_eq : Builder.new (2 ^ (6 + 5)) 48 48 48 8 = newB := by
  unfold Builder.new newB
  congr 1

theorem counters_ok : (∀ j ∈ List.range 12, (off hUp (16 * j), (upsB.getD j 0).toNat) ∈ sinkK.words) ∧ (∀ j ∈ List.range 12, (off hUp (16 * j + 8), unitsB.getD j 0) ∈ sinkK.words) ∧
    (∀ j ∈ List.range 12, Contract.Commit.Merkle.unitCount newB j = unitsB.getD j 0) ∧ ∀ j ∈ List.range 12, ∀ u ∈ List.range (unitsB.getD j 0), (off (upsB.getD j 0) (8 * u), 0) ∈ sinkK.words := by decide +kernel

theorem regions_ok : (builderRegions (off rspB 1168) hNp hUp upsB none newB).Pairwise fun b b' ↦ b.1.toNat + b.2 ≤ b'.1.toNat ∨ b'.1.toNat + b'.2 ≤ b.1.toNat := by decide +kernel

theorem blocks_ok : ∀ b ∈ builderBlocks (off rspB 1168) hNp hUp upsB newB, b ∈ sinkK.held := by decide +kernel

theorem ups_ok : ∀ u ∈ upsB, u.toNat % 8 = 0 := fun u hu ↦ of_decide_eq_true (List.all_eq_true.mp (show (upsB.all fun u ↦ decide (u.toNat % 8 = 0)) = true by decide +kernel) u hu)

theorem msg_ok : (hMsg, 24576) ∈ sinkK.held ∧ (hMsg, 24576) ∉ builderBlocks (off rspB 1168) hNp hUp upsB newB := by decide +kernel

section
variable [Host] [End] {G C : Kraken.Label → Nat} {σ σ' : RtState} {d d' : DataMem} {S : Nat} {x : In} {msg : List E}

/-- **The new builder.** -/
theorem builder_at (hd' : ∀ e ∈ sinkK.es (sinkB msg), HoldsAt d' e.1 e.2.2) (hm : Mapped d' hNp 131040) : BuilderAt d' (off rspB 1168) 8 newB hNp hUp upsB none := by
  have hK := sinkK_ok
  have uF : ∀ {o n : Nat}, (o, n) ∈ builderW → UsizeAt d' (off rspB o) n := fun h ↦ mid_fr hK hd' (List.mem_append_right _ h)
  have uL : ∀ {q : BitVec 64} {n : Nat}, (q, n) ∈ sinkK.words → UsizeAt d' q n := fun h ↦ mid_usize hK hd' (List.mem_append_right _ h)
  have hst := hd' (off rspB 1184, 200, stateBytes (zeroPrefix keccakF1600 0)) (List.mem_append_right _ List.mem_cons_self)
  have h3 := hd' (off rspB 1472, 4, [3, 0, 0, 0]) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have l2 : Nat.log2 2048 = 11 := by decide +kernel
  refine ⟨rfl, ⟨11, by decide, by decide⟩, Nat.zero_le _, ⟨uF (o := 1176) (n := 384) (by decide +kernel), ?_⟩, ⟨4095, uF (o := 1392) (n := 4095) (by decide +kernel), uF (o := 1400) (n := hNp.toNat) (by decide +kernel), uF (o := 1408) (n := 4095) (by decide +kernel), by decide, by decide, by decide, by decide⟩,
    uF (o := 1416) (n := hNp.toNat) (by decide +kernel), uF (o := 1424) (n := 2048) (by decide +kernel), uF (o := 1432) (n := 0) (by decide +kernel), uF (o := 1480) (n := 2048) (by decide +kernel), uF (o := 1488) (n := 0) (by decide +kernel),
    noWrap_of (by decide), hm, fun j i v _ _ _ h ↦ ?_, uF (o := 1440) (n := hUp.toNat) (by decide +kernel), uF (o := 1448) (n := 12) (by decide +kernel), ?_, fun j hj ↦ ?_, ?_⟩
  · show if (384 : Nat) = 384 then _ else _
    rw [ite_eq_left rfl]
    exact ⟨uF (o := 1168) (n := 0) (by decide +kernel), hst⟩
  · exact absurd h (by simp [newB])
  · show 12 = Nat.log2 2048 + 1
    rw [l2]
  · obtain ⟨c1, c2, c3, c4⟩ := counters_ok
    have hr : j ∈ List.range 12 := List.mem_range.mpr hj
    have e : upsB[j] = upsB.getD j 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [e, c3 j hr]
    exact ⟨uL (c1 j hr), uL (c2 j hr), fun u hu ↦ uL (c4 j hr u (List.mem_range.mpr hu))⟩
  · exact ProverX64V3Clmul.Runtime.Witness.BuildRun.wordAt_u4 (n := 3) h3 (by decide)

/-- **The call is in the encode's callee**: the return address is below the frame. -/
theorem call_kept {rt : Runtime} (hl : msg.length = 1024) (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d RecCut.blocks) (H' : Grown G C σ' d' (sinkK.blocks ++ RecCut.blocks)) (L : Later σ σ' d d' sinkK.blocks (sinkK.es (sinkB msg)))
    (hd' : ∀ e ∈ sinkK.es (sinkB msg), HoldsAt d' e.1 e.2.2) (hi : rt.Inv σ' d') (hS : S ≤ 0xF0000) (hS' : recFrame ≤ S) :
    CallKept rt S σ 2 pE wE (tbE 0) cellW (scW C) (recFrame + 8) ((ra x).owned ++ (ra x).psBufs.blocks) (ra x).ps (mR d) σ' (scW C).lines sinkK.held (mB d') := by
  have hk := mid_kept (x := x) (m := { regs := { rsp := 0x212FE180 }, dmem := d' }) sinkK_ok (sinkB_len hl) hF hT H H' L hd' hi hS hS' rfl rfl rfl
  have hsp : rspOf (mB d') = rspOf (mR d) - BitVec.ofNat 64 (recFrame + 8) := by
    show (0x212FE178 : BitVec 64) = 0x21300008 - BitVec.ofNat 64 7824
    decide
  exact { rsp := hsp, df := rfl, saved := hk.saved, ret := hk.ret, run := hk.run, inTask := hk.inTask, mem := hk.mem, old := hk.old, offLines := hk.offLines, own := hk.own }

/-- What the encode reads or writes beside the sink, at the state `mB`: the call's record at 3136 of the frame, the message, the callee's tables. -/
def rsB (m0 : MachineData) : List (BitVec 64 × Nat) := [(fr m0 3136, 96), (hMsg, 24576)] ++ tableRegions transformTables

/-- `RecSink` applied, for the sizes of this state. -/
theorem sink_apply {StpS : MachineState → Prop} {rt : Runtime} {S Sr Ss lanes : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {bs own : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m : MachineData}
    {lines : Nat → BitVec 64 × Nat} {p : Array E} {np up : BitVec 64} {ups : List (BitVec 64)} (hs : ProverAsm.Whir.Rec.Commit.RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc bs ps m0)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) bs ps m0 σ' lines own m) (hp : p.size = 2 ^ 10) (hB : BuilderAt m.dmem (fr m0 1168) lanes (Builder.new (2 ^ (6 + 5)) 48 48 48 lanes) np up ups none)
    (hR : (builderRegions (fr m0 1168) np up ups none (Builder.new (2 ^ (6 + 5)) 48 48 48 lanes)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hu : ∀ u ∈ ups, u.toNat % 8 = 0)
    (hb : ∀ b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (6 + 5)) 48 48 48 lanes), b ∈ own) (h136 : FrWord m0 136 (fr m0 1168).toNat m)
    (hm : (hMsg, 24576) ∈ own ∧ (hMsg, 24576) ∉ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (6 + 5)) 48 48 48 lanes)) {a : TransformArgs} (a1 : a.N = 11) (a2 : a.start = 5) (a3 : a.numNtts = 48) (a4 : a.nLanes = 48)
    (a5 : a.firstRow = 0) (a6 : a.windowRows = 2 ^ 11) (a7 : a.msg = rowsAsLanes (ProverAsm.Whir.Rec.Commit.polyWords p) 48 (2 ^ 6)) (a8 : a.sink = ProverAsm.Whir.Rec.Commit.recSink m0) :
    ∃ j J H, SinkAt StpS Host.exe rt Sr Ss σ' T pool wp cell { sc with lines := lines } a (rsB m0) j J H m := by
  obtain ⟨j, J, H, h, -⟩ := hs m σ' lines own 6 5 p a np up ups (rsB m0) hk (by decide) (by decide) (by decide) (by decide) hp hB hR hu hb h136 a1 a2 a3 a4 a5 a6 a7 a8 fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl ⟨3136, rfl, show 3136 + 96 + 48 ≤ recFrame by decide, .inr (by decide), .inr (by decide)⟩
      · exact .inr (.inl ⟨(hMsg, 24576), hm.1, hm.2, rfl, Nat.le_refl _⟩)
    · exact .inr (.inr (List.mem_append_left _ (List.mem_append_left _ hr)))
  exact ⟨j, J, H, h⟩

end

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **`RecSink` applies at a state with two threads**, where the premises of the row hold: each of its premises on the state is true there, for all values of `In` and each folded polynomial `p` of `2^10` scalars. -/
theorem rec_sink_premises (x : In) (p : Array E) (hp : p.size = 2 ^ 10) : ∃ (S : Nat) (σ σ' : RtState) (pool wp : BitVec 64) (sc : Scratches) (m0 m : MachineData) (lines : Nat → BitVec 64 × Nat),
    RowPremises holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) sc S σ 2 pool wp (ra x) x.weight m0 ∧ RecImage S σ 2 pool wp tbP (tbP + addrOf workerIdDtpoffLabel) sc (ra x) m0 ∧
    ∀ (StpS : MachineState → Prop) (Sr Ss : Nat), ProverAsm.Whir.Rec.Commit.RecSink StpS holeLib S Sr Ss 8 σ 2 pool wp tbP (tbP + addrOf workerIdDtpoffLabel) sc ((ra x).owned ++ (ra x).psBufs.blocks) (ra x).ps m0 →
      ∀ a : TransformArgs, a.N = 11 → a.start = 5 → a.numNtts = 48 → a.nLanes = 48 → a.firstRow = 0 → a.windowRows = 2 ^ 11 → a.msg = rowsAsLanes (ProverAsm.Whir.Rec.Commit.polyWords p) 48 (2 ^ 6) → a.sink = ProverAsm.Whir.Rec.Commit.recSink m0 →
        ∃ j J H, SinkAt StpS Host.exe holeLib Sr Ss σ' 2 pool wp (tbP + addrOf workerIdDtpoffLabel) { sc with lines := lines } a (rsB m0) j J H m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := hostFacts2
  have hT := ColdFill.threads2
  have hl : p.toList.length = 1024 := by rw [Array.length_toList, hp]; rfl
  obtain ⟨σ, d, H, hi, hd⟩ := HeapState.grown hF sizes_ok.1 sizes_ok.2 (es := esR x) es_len (by rw [lay_eq]; exact lay_ok) fun e he ↦
    lay_place (e.1, e.2.1) (lay_eq (x := x) ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨σ', d', H', hi', L, hd'⟩ := mid_state sinkK_ok (sinkB_len hl) hF H hi
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hU q hq)⟩
  have hinv' : holeLib.Inv (σ'.addOwn InHole) d' := ⟨σ', rfl, ⟨_, hi'⟩, fun q hq ↦ H'.none (hU q hq)⟩
  have hE := rec_entry_cut (S := 0xF0000) (H.addOwn hU) hd hF hT hinv (Nat.le_refl _)
  have hI := rec_image_cut (S := 0xF0000) (x := x) (H.addOwn hU) hF hT (Nat.le_refl _)
  have hk := call_kept (S := 0xF0000) (x := x) hl hF hT (H.addOwn hU) (H'.addOwn hU) (L.addOwn InHole) hd' hinv' (Nat.le_refl _) (by decide)
  have hmap : Mapped d' hNp 131040 := (hk.la.2.2 _ (hk.own.live (hNp, 131040) (by decide +kernel))).1
  have hB := builder_at hd' hmap
  have h136 : FrWord (mR d) 136 (off rspB 1168).toNat (mB d') := mid_word sinkK_ok hd' rfl (List.mem_append_right _ List.mem_cons_self)
  have hB2 : BuilderAt (mB d').dmem (fr (mR d) 1168) 8 (Builder.new (2 ^ (6 + 5)) 48 48 48 8) hNp hUp upsB none := by
    rw [newB_eq, fr_at]
    exact hB
  have hR2 : (builderRegions (fr (mR d) 1168) hNp hUp upsB none (Builder.new (2 ^ (6 + 5)) 48 48 48 8)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    rw [newB_eq, fr_at]
    exact regions_ok.imp fun h ↦ h
  have hb2 : ∀ b ∈ builderBlocks (fr (mR d) 1168) hNp hUp upsB (Builder.new (2 ^ (6 + 5)) 48 48 48 8), b ∈ sinkK.held := by
    rw [newB_eq, fr_at]
    exact blocks_ok
  have hm2 : (hMsg, 24576) ∈ sinkK.held ∧ (hMsg, 24576) ∉ builderBlocks (fr (mR d) 1168) hNp hUp upsB (Builder.new (2 ^ (6 + 5)) 48 48 48 8) := by
    rw [newB_eq, fr_at]
    exact msg_ok
  have h136b : FrWord (mR d) 136 (fr (mR d) 1168).toNat (mB d') := by
    rw [fr_at _ 1168]
    exact h136
  have ht : ProverAsm.Runtime.LibcWitness.Two.tbE 0 = tbP := tb_eq.symm
  rw [show cellW = _ from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at hE hI hk
  refine ⟨0xF0000, σ.addOwn InHole, σ'.addOwn InHole, pE, wE, scW (startOf cellsAt), mR d, mB d', (scW (startOf cellsAt)).lines, ⟨cuts_two, by decide +kernel, rfl, ht, ?_, backing_cut hd, shape_of⟩, ?_, fun StpS Sr Ss hs a a1 a2 a3 a4 a5 a6 a7 a8 ↦ ?_⟩
  · rw [tb_eq]
    exact hE
  · rw [tb_eq]
    exact hI
  · rw [tb_eq] at hs ⊢
    exact sink_apply hs hk hp hB2 hR2 ups_ok hb2 h136b hm2 a1 a2 a3 a4 a5 a6 a7 a8

#guard_axioms rec_sink_premises

end ProverAsm.Witness.RecCut
