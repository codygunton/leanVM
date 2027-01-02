import ProverX64V3Clmul.Runtime.Witness.Joint.States.CommitBytes
import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenMem
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Start
import ProverAsm.Heavy

/-!
# What the bytes at the end of the commitment hold

In each memory with the bytes `esC` of `CommitBytes.lean`: the transcript (`ps_at`), the stack and its commitment (`kept_at`), the `Layout` with its blocks and the three sides (`layout_at`, `sides_at`), the virtual columns
(`vecs_at`, `virt_at`) and the bytecode (`code_at`).
-/

namespace ProverAsm.Witness.CommitTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (ProverDataAt StackClaimAt)
open ProverAsm.Contract.Whir (CommittedAt)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput
open ProverAsm.Witness.BusEntry (hdr length_hdr vecAt_of holdsAt_append)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.LayoutHeap (Blk toB layoutH layoutW layoutN layout_perm LayoutSmall Holds)
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree vecVecReads VecOk ptrOf arrayFree)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-- **The program's bytes and those that no code changes up to the opening are in the memory `d`.** -/
def InMem (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (q : List K) : Prop := ∀ e ∈ progE W ++ fixE W z ps q, HoldsAt d e.1 e.2.2

/-- **The transcript's words are in the memory `d`.** -/
def InTr (d : DataMem) (sp : Sponge) (cap : Nat) (p : BitVec 64) (n : Nat) : Prop := ∀ e ∈ trE sp cap p n, HoldsAt d e.1 e.2.2

variable {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

theorem fw_lt : ∀ p ∈ fw, p.2 < 2 ^ 64 := by decide +kernel

theorem fo (a b : Nat) : off (fA a) b = fA (a + b) := by unfold fA off; rw [← BitVec.ofNat_add, Nat.add_assoc]

section
variable (H : InMem d W z ps q)
include H

/-- A word of the frame. -/
theorem word {o v : Nat} (h : (o, v) ∈ fw) : UsizeAt d (fA o) v :=
  usizeAt_of (H (fA o, 8, w v) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)))) (fw_lt _ h)

theorem wordAt {o v : Nat} (h : (o, v) ∈ fw) : WordAt d (fA o) 8 v := ProverAsm.Bus.X64.wordAt_of_usizeAt (word H h)

/-- A `Vec` of the frame. -/
theorem vec {o n : Nat} {p : BitVec 64} (h : (o, n) ∈ fw ∧ (o + 8, p.toNat) ∈ fw ∧ (o + 16, n) ∈ fw) (hp : n < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0) : VecAt d (fA o) p n :=
  ⟨n, word H h.1, by rw [fo]; exact word H h.2.1, by rw [fo]; exact word H h.2.2, Nat.le_refl _, hp.1, hp.2.1, hp.2.2⟩

theorem heap {e : Ent} (h : e ∈ heapE W z ps q) : HoldsAt d e.1 e.2.2 := H e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

theorem big {e : Ent} (i : Nat) (h : [
    (aQ, 409600, q.flatMap K.toBytes), (aEv, 528, (nttEvals 11).flatMap K.toBytes), (aTb, 67584, (nttTables 11).flatMap K.toBytes), (aNodes, 131040, (cutNodes 11 0 (wordQ q)).flatMap KeccakHash.digestBytes),
    (aCw, 917504, (cwQ q).flatMap K.toBytes), (aZ, 384, z.1.flatMap E.toBytes), (aProof, 248, ps.proof), (aV0, 864, vecsB W 36 116 0), (aV1, 648, vecsB W 27 152 36)][i]? = some e) : HoldsAt d e.1 e.2.2 :=
  heap H (by unfold heapE; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? h)))

theorem other {e : Ent} (i : Nat) (h : [(fA 1896, 208, (layoutW hp0 L1).flatMap w), (fA 2392, 24, z.2.toBytes)][i]? = some e) : HoldsAt d e.1 e.2.2 := H e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? h))))

/-! ## The commitment -/

theorem stack_at (V : Vals W z ps sp q) : VecKAt d (fA 1824) aQ q :=
  ⟨by rw [V.len]; exact vec H (by decide +kernel) (by decide), noWrap_of (by rw [V.len]; decide), big H (e := (aQ, 409600, q.flatMap K.toBytes)) 0 rfl⟩

omit H in
theorem word_eq : committedWord 16 1 q = wordQ q := by unfold wordQ; rfl

omit H in
theorem cw_eq : (List.ofFn (n := 2 ^ 11 * 56) fun i ↦ codewordAt 11 1 (laneMsg q 50 56 1024) (i.val / 56) (i.val % 56)) = cwQ q := by unfold cwQ; rfl

theorem data_at (V : Vals W z ps sp q) : ProverDataAt d (fA 2192) ⟨aEv, aTb, aNodes⟩ 16 1 q := by
  have cw : VecKAt d (fA 2240) aCw (List.ofFn (n := 2 ^ 11 * 56) fun i ↦ codewordAt 11 1 (laneMsg q 50 56 1024) (i.val / 56) (i.val % 56)) := by
    rw [cw_eq]
    exact ⟨by rw [cw_len]; exact vec H (by decide +kernel) (by decide), noWrap_of (by rw [cw_len]; decide), big H (e := (aCw, 917504, (cwQ q).flatMap K.toBytes)) 4 rfl⟩
  have ev : VecKAt d (fA 2264) aEv (nttEvals 11) :=
    ⟨by rw [evals_len]; exact vec H (by decide +kernel) (by decide), noWrap_of (by rw [evals_len]; decide), big H (e := (aEv, 528, (nttEvals 11).flatMap K.toBytes)) 1 rfl⟩
  have tb : KsAt d aTb (nttTables 11) := ⟨noWrap_of (by rw [ProverAsm.Contract.Commit.length_nttTables]; decide), big H (e := (aTb, 67584, (nttTables 11).flatMap K.toBytes)) 2 rfl⟩
  have nd : VecAt d (fA 2312) aNodes (cutNodes 11 0 (wordQ q)).length ∧ DigestsAt d aNodes (cutNodes 11 0 (wordQ q)) :=
    ⟨by rw [nodes_len]; exact vec H (by decide +kernel) (by decide), noWrap_of (by rw [nodes_len]; decide), big H (e := (aNodes, 131040, (cutNodes 11 0 (wordQ q)).flatMap KeccakHash.digestBytes)) 3 rfl⟩
  have c0 : cutOf 11 = 0 := by decide
  unfold ProverDataAt
  rw [V.len, word_eq]
  simp only [show 16 - 6 + 1 = 11 from rfl, show rowWordsOf 50 = 56 by decide, show 2 ^ (16 - 6) = 1024 by decide]
  unfold CodewordAt NttAt CutTreeAt
  simp only [fo, c0, Nat.reduceAdd]
  exact ⟨⟨word H (by decide +kernel), word H (by decide +kernel), word H (by decide +kernel), 1, 11, word H (by decide +kernel), word H (by decide +kernel), Nat.le_refl _, by decide,
      .inl ⟨word H (by decide +kernel), aCw, cw⟩⟩, ⟨ev, vec H (by decide +kernel) (by decide), tb⟩, ⟨nd.1, nd.2, word H (by decide +kernel), word H (v := 2 ^ 11) (by decide +kernel)⟩, word H (by decide +kernel)⟩

/-- **The commitment has its plan**, for two threads. -/
theorem backing_at (V : Vals W z ps sp q) : Deployment.C4.Target.DataBacking d (fA 2192) 2 16 1 q := by
  have h1 : planDeepStart 2 11 56 1 = 1 := by decide
  have h2 : planFit (2 ^ 17) 56 = 11 := by decide
  unfold Deployment.C4.Target.DataBacking Deployment.C4.Target.L0RowsBacking
  rw [V.len, show 16 - 6 + 1 = 11 from rfl, show rowWordsOf (51200 / 2 ^ (16 - 6)) = 56 by decide, h1, h2, fo, fo]
  exact ⟨word H (by decide +kernel), word H (by decide +kernel), .inl (word H (by decide +kernel))⟩

theorem committed_at (V : Vals W z ps sp q) (hm : Mapped d (fA 2192) 240) : CommittedAt d (fA 2192) ⟨aEv, aTb, aNodes⟩ 16 1 q aZ z.1 z.2 := by
  unfold CommittedAt StackClaimAt ProverAsm.Statement.Whir.VecEAt ProverAsm.Statement.Whir.EsAt
  simp only [fo, Nat.reduceAdd, V.point]
  exact ⟨hm, data_at H V, ⟨⟨vec H (by decide +kernel) (by decide), noWrap_of (by decide), big H (e := (aZ, 384, z.1.flatMap E.toBytes)) 5 rfl⟩, word H (by decide +kernel), other H (e := (fA 2392, 24, z.2.toBytes)) 1 rfl⟩,
    word H (by decide +kernel), word H (by decide +kernel)⟩

/-- The blocks of the commitment. -/
theorem data_blocks : ProverAsm.Commit.X64.Keep.dataBlocks ⟨aEv, aTb, aNodes⟩ d (fA 2192) = [(aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 917504)] := by
  have e : ∀ {o v : Nat}, (o, v) ∈ fw → wordOf d (fA o) 8 = v := fun h ↦ (wordAt H h).2
  unfold ProverAsm.Commit.X64.Keep.dataBlocks ProverAsm.Commit.X64.Keep.codewordBlock
  simp only [fo, Nat.reduceAdd]
  rw [e (o := 2264) (v := 66) (by decide +kernel), e (o := 2288) (v := 11) (by decide +kernel), e (o := 2312) (v := 4095) (by decide +kernel), e (o := 2192) (v := 0) (by decide +kernel), e (o := 2248) (v := aCw.toNat) (by decide +kernel),
    e (o := 2240) (v := 114688) (by decide +kernel)]
  rfl

/-! ## The transcript -/

/-- **The transcript**, with the proof `pf` in the block at `p`. -/
theorem ps_in {σ : RtState} [Kraken.Labels] {s' : Sponge} {pf : List UInt8} {cap p : BitVec 64} (T : InTr d s' cap.toNat p pf.length) (hp : HoldsAt d p pf) (hb : s'.pending.length ≤ rateScalars) (hg : s'.ground = none)
    (hc : pf.length ≤ cap.toNat ∧ cap ≠ 0 ∧ 0x400000 ≤ p.toNat ∧ p.toNat + cap.toNat ≤ 2 ^ 63) (hl : (p, cap.toNat) ∈ σ.live) (hm : Mapped d p cap.toNat) (hr : ProverAsm.Statement.TranscriptTier.RcAt d) :
    ProverAsm.Statement.Bus.X64.PsPre σ (fA 960) ⟨s', pf, [], ⟨⟨cap, p⟩, ⟨0, 8⟩, []⟩⟩ d := by
  have e : ∀ k, fA 960 + BitVec.ofNat 64 k = fA (960 + k) := fo 960
  have e1 : fA 1200 + 8#64 = fA 1208 := fo 1200 8
  have e2 : fA 1200 + 16#64 = fA 1216 := fo 1200 16
  have e3 : fA 1224 + 8#64 = fA 1232 := fo 1224 8
  have e4 : fA 1224 + 16#64 = fA 1240 := fo 1224 16
  have at' : ∀ {i : Nat} {o v : Nat}, (trE s' cap.toNat p pf.length)[i]? = some (fA o, 8, w v) → v < 2 ^ 64 → WordAt d (fA o) 8 v := fun hi hv ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt (usizeAt_of (T _ (List.mem_of_getElem? hi)) hv)
  have blk : ∀ b ∈ (⟨cap, p⟩ : ProverAsm.Statement.TranscriptTier.VecHdr).block 1, b = (p, cap.toNat) := fun b hb ↦ by
    simpa [ProverAsm.Statement.TranscriptTier.VecHdr.block, show ¬ cap = 0#64 from hc.2.1] using hb
  have f9 : (fA 960).toNat = 0x3FE850 := by decide
  refine ⟨⟨⟨_, spB_state hb hg, T (fA 960, 240, spB s') List.mem_cons_self⟩, ⟨?_, ?_, hp⟩, ?_, fun b hb ↦ absurd hb List.not_mem_nil, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩, hg, hr⟩
  · rw [e]
    unfold ProverAsm.Statement.TranscriptTier.VecHdrAt
    rw [show 960 + ProverAsm.Statement.TranscriptTier.proofOff = 1200 from rfl, e1, e2]
    exact ⟨at' (i := 1) rfl (by omega), at' (i := 2) rfl (by omega), at' (i := 3) (v := pf.length) rfl (by omega), hc.1⟩
  · intro b hb
    obtain rfl := blk b hb
    exact ⟨hl, hm, noWrap_of (show p.toNat + cap.toNat ≤ 2 ^ 64 by omega)⟩
  · rw [e]
    unfold ProverAsm.Statement.TranscriptTier.VecHdrAt
    rw [show 960 + ProverAsm.Statement.TranscriptTier.openingsOff = 1224 from rfl, e3, e4]
    exact ⟨wordAt H (v := 0) (by decide +kernel), wordAt H (v := 8) (by decide +kernel), wordAt H (v := 0) (by decide +kernel), Nat.le_refl _⟩
  · have hB : (⟨⟨cap, p⟩, ⟨0, 8⟩, []⟩ : ProverAsm.Statement.TranscriptTier.PsHeap).blocks = [(p, cap.toNat)] := by
      simp [ProverAsm.Statement.TranscriptTier.PsHeap.blocks, ProverAsm.Statement.TranscriptTier.VecHdr.block, show ¬ cap = 0#64 from hc.2.1]
    rw [hB]
    show ProverAsm.Statement.TranscriptTier.Disjoint [(fA 960, 288), (p, cap.toNat)]
    refine ⟨fun r hr ↦ ?_, List.pairwise_pair.2 (.inl (by dsimp only; omega))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact noWrap_of (by decide +kernel)
    · exact noWrap_of (show p.toNat + cap.toNat ≤ 2 ^ 64 by omega)

theorem ps_at {σ : RtState} [Kraken.Labels] (V : Vals W z ps sp q) (T : InTr d sp 248 aProof 248) (hl : (aProof, 248) ∈ σ.live) (hm : Mapped d aProof 248) (hr : ProverAsm.Statement.TranscriptTier.RcAt d) :
    ProverAsm.Statement.Bus.X64.PsPre σ (fA 960) ⟨sp, ps.proof, [], ⟨⟨248, aProof⟩, ⟨0, 8⟩, []⟩⟩ d :=
  ps_in H (by rw [V.proof]; exact T) (big H (e := (aProof, 248, ps.proof)) 6 rfl) V.holds.bound V.ground ⟨Nat.le_of_eq V.proof, by decide, by decide, by decide⟩ hl hm hr

/-! ## The `Layout` -/

omit H in
theorem small1 : LayoutSmall L1 = true ∧ layoutN hp0 L1 < 2 ^ 63 := by decide +kernel

omit H in
/-- The `Layout` from its own words and its blocks' bytes. -/
theorem lay_of (h1 : HoldsAt d (fA 1896) ((layoutW hp0 L1).flatMap w)) (h2 : Holds d layB) : LayoutAt d (fA 1896) L1 ∧ (layoutBlocks L1 d (fA 1896)).Perm (layB.map toB) :=
  layout_perm (a := 0x3FE490 + 1896) h1 h2 small1.1 (by decide) small1.2

theorem lay_holds : HoldsAt d (fA 1896) ((layoutW hp0 L1).flatMap w) ∧ Holds d layB :=
  ⟨other H (e := (fA 1896, 208, (layoutW hp0 L1).flatMap w)) 0 rfl, fun b hb ↦ heap H (e := (BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w)) (by
    unfold heapE
    exact List.mem_append_left _ (List.mem_map.2 ⟨b, hb, rfl⟩))⟩

theorem lay_perm : (layoutBlocks L1 d (fA 1896)).Perm (layB.map toB) := (lay_of (lay_holds H).1 (lay_holds H).2).2

/-- **The `Layout` reads only its words and its blocks.** -/
theorem layout_at : LayoutIn d (fA 1896) (layoutBlocks L1 d (fA 1896)) L1 := by
  intro d' hd
  obtain ⟨h1, h2⟩ := lay_holds H
  obtain ⟨hL, hp⟩ := lay_of h1 h2
  have m : ProverAsm.Contract.Prove.Moved d d' (fA 1896) (fA 1896) 208 := fun i hi ↦ hd _ (.inl (inRange_add hi))
  exact ⟨layoutAt_move hL m fun q hq ↦ hd q (.inr hq), (layoutBlocks_move hL m fun q hq ↦ hd q (.inr hq)).symm⟩

theorem sides_at (V : Honest W) (hw : ∀ b ∈ layB.map toB, NoWrap b.1 b.2) {d' : DataMem} (hd : ∀ p, InRange (fA 1896) 208 p ∨ InRegions (layoutBlocks L1 d (fA 1896)) p → d'.get? p = d.get? p) :
    (∃ p, VecAt d' (fA 1896) p (ProverAsm.Contract.Bus.Balance.sidesOf W.layout).1.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d' p (ProverAsm.Contract.Bus.Balance.sidesOf W.layout).1) ∧
    (∃ p, VecAt d' (fA 1920) p (ProverAsm.Contract.Bus.Balance.sidesOf W.layout).2.1.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d' p (ProverAsm.Contract.Bus.Balance.sidesOf W.layout).2.1) ∧
    ∃ p, VecAt d' (fA 1944) p (ProverAsm.Contract.Bus.Balance.sidesOf W.layout).2.2.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d' p (ProverAsm.Contract.Bus.Balance.sidesOf W.layout).2.2 := by
  obtain ⟨h1, h2⟩ := layout_at H d' hd
  have := sides_of V h1 fun b hb ↦ hw b ((lay_perm H).subset (h2 ▸ hb))
  simpa only [fo, Nat.reduceAdd] using this

/-! ## The virtual columns -/

omit H in
/-- The `Vec` of one virtual column, in the array at `a`. -/
theorem vecs_at {a : BitVec 64} {n c k : Nat} (hW : Honest W) (h : HoldsAt d a (vecsB W n c k)) {i : Nat} (hi : i < n) (hk : k + n ≤ 63) :
    VecAt d (off a (24 * i)) (colP (k + i)) (colL W (c + i)).length ∧ UsizeAt d (off a (24 * i)) 0x8000 := by
  have hc := colL_le hW (c + i)
  have e : (colP (k + i)).toNat = 0x102835d0 + 0x40010 * (k + i) := by unfold colP; rw [BitVec.toNat_ofNat]; omega
  exact vecAt_of (chunks_at (s := 24) n (fun _ _ ↦ length_hdr _ _ _) h i hi) ⟨hc, by decide, fun h0 ↦ by rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at e; omega, by omega⟩

theorem col_at (hW : Honest W) {i : Nat} (hi : i < 63) : KsAt d (colP i) (colL W (116 + i)) := by
  have hc := colL_le hW (116 + i)
  have e : (colP i).toNat = 0x102835d0 + 0x40010 * i := by unfold colP; rw [BitVec.toNat_ofNat]; omega
  refine ⟨by unfold NoWrap; omega, pad_at (n := 0x40000) (heap H (e := (colP i, 0x40000, pad 0x40000 ((colL W (116 + i)).flatMap K.toBytes))) ?_)⟩
  unfold heapE
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

/-- The blocks that the drop of a `Vec` of virtual columns frees. -/
theorem free_at {o n c k : Nat} {a : BitVec 64} (hW : Honest W) (hv : (o, n) ∈ fw ∧ (o + 8, a.toNat) ∈ fw ∧ (o + 16, n) ∈ fw) (h0 : 0 < n) (h : HoldsAt d a (vecsB W n c k)) (hk : k + n ≤ 63) :
    vecVecFree d (fA o) = (List.range n).map (fun i ↦ colP (k + i)) ++ [a] ∧ vecVecReads d (fA o) = [(a, 24 * n)] ∧ VecOk d (fA o) := by
  have f0 : fieldOf d (fA o) 0 = n := fieldOf_of_usizeAt (by rw [fo]; exact word H hv.1)
  have f1 : fieldOf d (fA o) 1 = a.toNat := fieldOf_of_usizeAt (by rw [fo]; exact word H hv.2.1)
  have f2 : fieldOf d (fA o) 2 = n := fieldOf_of_usizeAt (by rw [fo]; exact word H hv.2.2)
  have hp : ptrOf d (fA o) 1 = a := by unfold ptrOf; rw [f1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have inner : ∀ i < n, vecFree d (a + BitVec.ofNat 64 (24 * i)) = [colP (k + i)] := fun i hi ↦ by
    obtain ⟨⟨-, -, g1, -⟩, g0⟩ := vecs_at hW h hi hk
    have k0 : fieldOf d (off a (24 * i)) 0 = 0x8000 := fieldOf_of_usizeAt (by rw [show off (off a (24 * i)) (8 * 0) = off a (24 * i) from BitVec.add_zero _]; exact g0)
    have k1 : fieldOf d (off a (24 * i)) 1 = (colP (k + i)).toNat := fieldOf_of_usizeAt g1
    unfold vecFree ptrOf
    rw [k0, k1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  refine ⟨?_, ?_, by unfold VecOk; rw [f0, f2]⟩
  · unfold vecVecFree arrayFree
    rw [hp, f2]
    congr 1
    · exact (List.flatMap_congr fun i hi ↦ inner i (List.mem_range.1 hi)).trans List.map_eq_flatMap.symm
    · unfold vecFree
      rw [f0, hp, ite_eq_right (by omega)]
  · unfold vecVecReads
    rw [f2, hp, ite_eq_right (by omega)]

theorem columns_at (hW : Honest W) : colsB.map (·.1) = vecVecFree d (fA 1848) ++ vecVecFree d (fA 1872) ∧ VecOk d (fA 1848) ∧ VecOk d (fA 1872) ∧
    ∀ r ∈ vecVecReads d (fA 1848) ++ vecVecReads d (fA 1872), ∃ c ∈ colsB, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 c.1 c.2 := by
  obtain ⟨a1, a2, a3⟩ := free_at H (o := 1848) (n := 36) (c := 116) (k := 0) (a := aV0) hW (by decide +kernel) (by decide) (big H (e := (aV0, 864, vecsB W 36 116 0)) 7 rfl) (by decide)
  obtain ⟨b1, b2, b3⟩ := free_at H (o := 1872) (n := 27) (c := 152) (k := 36) (a := aV1) hW (by decide +kernel) (by decide) (big H (e := (aV1, 648, vecsB W 27 152 36)) 8 rfl) (by decide)
  refine ⟨?_, a3, b3, fun r hr ↦ ?_⟩
  · rw [a1, b1]
    unfold colsB
    simp only [List.map_append, List.map_cons, List.map_map, List.map_nil, Function.comp_def, Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append]
  · rw [a2, b2] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(aV0, 864), by unfold colsB; simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(aV1, 648), by unfold colsB; simp, Nat.le_refl _, Nat.le_refl _⟩

/-- Each virtual column, as the code finds it. -/
theorem virt_at (hW : Honest W) : ∀ s ∈ ProverX64V3Clmul.Shim.ProveJoin.BusInputs.virtSides, ∃ p : BitVec 64, VecAt d (fA s.1) p s.2.2 ∧ ∀ i < s.2.2, ∃ b : BitVec 64,
    UsizeAt d (off p (24 * i + 8)) b.toNat ∧ UsizeAt d (off p (24 * i + 16)) (colL W (s.2.1 + i)).length ∧ b ≠ 0 ∧ b.toNat % 8 = 0 ∧ KsAt d b (colL W (s.2.1 + i)) ∧
      ∃ n, (b, n) ∈ colsB ∧ 8 * (colL W (s.2.1 + i)).length ≤ n := by
  have key : ∀ {a : BitVec 64} {n c k : Nat}, HoldsAt d a (vecsB W n c k) → k + n ≤ 63 → c = 116 + k → (∀ i < n, (colP (k + i), 0x40000) ∈ colsB) → ∀ i < n, ∃ b : BitVec 64,
      UsizeAt d (off a (24 * i + 8)) b.toNat ∧ UsizeAt d (off a (24 * i + 16)) (colL W (c + i)).length ∧ b ≠ 0 ∧ b.toNat % 8 = 0 ∧ KsAt d b (colL W (c + i)) ∧
        ∃ n, (b, n) ∈ colsB ∧ 8 * (colL W (c + i)).length ≤ n := fun {a n c k} h hk hc hm i hi ↦ by
    obtain ⟨⟨-, -, g1, g2, -, -, g3, g4⟩, -⟩ := vecs_at hW h hi hk
    have e : ∀ j, off (off a (24 * i)) j = off a (24 * i + j) := fun j ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at g1 g2
    have hl := colL_le hW (c + i)
    exact ⟨_, g1, g2, g3, g4, by subst hc; rw [Nat.add_assoc]; exact col_at H hW (by omega), _, hm i hi, by omega⟩
  intro s hs
  simp only [ProverX64V3Clmul.Shim.ProveJoin.BusInputs.virtSides, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨aV0, vec H (by decide +kernel) (by decide), key (k := 0) (big H (e := (aV0, 864, vecsB W 36 116 0)) 7 rfl) (by decide) rfl (by decide +kernel)⟩
  · exact ⟨aV1, vec H (by decide +kernel) (by decide), key (k := 36) (big H (e := (aV1, 648, vecsB W 27 152 36)) 8 rfl) (by decide) rfl (by decide +kernel)⟩

/-! ## The bytecode -/

theorem code_at (hW : Honest W) : UsizeAt d 0x100088#64 0x101000 ∧ UsizeAt d 0x100090#64 W.layout.bytecode.length ∧ KsAt d 0x101000#64 W.layout.bytecode := by
  have h1 := H (0x100088#64, 16, [0x101000, 32].flatMap w) (List.mem_append_left _ List.mem_cons_self)
  have h2 := H (0x101000#64, 256, W.layout.bytecode.flatMap K.toBytes) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hW.code_length]
  exact ⟨ProverAsm.Witness.LayoutBuild.usz_ws h1 0 _ (by decide) (by decide) rfl (by decide), ProverAsm.Witness.LayoutBuild.usz_ws h1 1 _ (by decide) (by decide) rfl (by decide),
    noWrap_of (by rw [hW.code_length]; decide), h2⟩

end

#guard_axioms committed_at
#guard_axioms ps_at
#guard_axioms sides_at
#guard_axioms columns_at
#guard_axioms virt_at

end ProverAsm.Witness.CommitTwo
