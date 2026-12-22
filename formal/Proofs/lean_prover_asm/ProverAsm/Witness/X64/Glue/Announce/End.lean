module

public import ProverAsm.Witness.X64.Glue.Announce.Run

/-!
# The announce fragment's end: `AnnouncePost` at the stop's cut

- `s8_words`: the `ProverState`'s sponge at the stop, from the cut's words: the fifth scalar's permutation, the last
  four scalars waiting;
- `cut_words`, `cut_word`: words a cut holds in the frame, as bytes;
- `dirty_post`: the cut's dirty ranges are the return slot, the clobbered slots and the `ProverState`;
- `end_post`: at the stop's cut, `AnnouncePost`.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Transcript
open ProverAsm.Transcript.X64Tier (inRange_add InRange.exists apart_of_bytes)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The sponge at the stop: the fifth scalar's permutation, the last four scalars waiting. -/
def s8 (x : Ctx) : Sponge := ⟨x.K2, (x.xs.drop 4).map (·, dsObserve), none⟩

theorem stSyms_eight {i : Nat} (hi : i < 30) :
    (stSyms (vars 95 3) (rateOf ((scalars.drop 4).take 4)) (vars 114 9) 4).getD i (.lit 0) =
      if i = 0 then .lit 0 else if i < 4 then .var (94 + i) else if i < 20 then
        (if (i - 4) % 4 = 0 then .var (26 + (i - 4) / 4) else if (i - 4) % 4 = 3 then .lit 1 else .lit 0)
      else if i < 29 then .var (94 + i) else .lit 4 := by
  interval_cases i <;> rfl

theorem lanes8 (x : Ctx) {j : Nat} (hj : j < 16) :
    (pendingLanes ((x.xs.drop 4).map (·, dsObserve))).getD j 0 =
      if j % 4 = 0 then UInt64.ofNat (x.words.getD (4 + j / 4) 0) else if j % 4 = 3 then 1 else 0 := by
  have hl : x.words.length = 8 := by rw [Ctx.words, List.length_map]; rfl
  show (pendingLanes (((x.words.map LeanVM.Protocol.Verifier.eOfNat).drop 4).map (·, dsObserve))).getD j 0 = _
  generalize x.words = ws at hl ⊢
  match ws, hl with
  | [_, _, _, _, _, _, _, _], _ =>
    interval_cases j <;> simp [pendingLanes, LeanVM.Protocol.Verifier.eOfNat, ofK, E.limb, dsObserve] <;> rfl

section
variable [Kraken.Labels]

/-- **The sponge at the stop**, from the cut's words. -/
theorem s8_words {x : Ctx} {g : Nat → BitVec 64} (hB : Base x g) (hS2 : Sp2 x g) {env : Env} (hv : env.vars = g) :
    (stSyms (vars 95 3) (rateOf ((scalars.drop 4).take 4)) (vars 114 9) 4).map (fun v ↦ UInt64.ofBitVec (v.eval env)) =
      stWords [UInt64.ofBitVec (g 95), UInt64.ofBitVec (g 96), UInt64.ofBitVec (g 97)] (duplexInput (s8 x))
        (s8 x).pending.length := by
  have hlen : (stSyms (vars 95 3) (rateOf ((scalars.drop 4).take 4)) (vars 114 9) 4).length = 30 := rfl
  have hf := @stSyms_eight
  generalize stSyms (vars 95 3) (rateOf ((scalars.drop 4).take 4)) (vars 114 9) 4 = L at hlen hf ⊢
  generalize hW : stWords [UInt64.ofBitVec (g 95), UInt64.ofBitVec (g 96), UInt64.ofBitVec (g 97)]
    (duplexInput (s8 x)) (s8 x).pending.length = W
  have hWl : W.length = 30 := by rw [← hW, length_stWords rfl]
  have hWg := fun i (hi : i < 30) ↦ (congrArg (fun l ↦ l.getD i 0) hW).symm.trans (stWords_getD rfl _ _ hi)
  apply List.ext_getElem (by rw [List.length_map, hlen, hWl])
  intro i h1 h2
  have hi : i < 30 := by simpa [hlen] using h1
  have e1 : L[i]'(by rw [hlen]; exact hi) = L.getD i (.lit 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi), Option.getD_some]
  have e2 : W[i] = W.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [List.getElem_map, e1, e2, hf hi, hWg i hi]
  have hpl : (s8 x).pending.length = 4 := by simp [s8, length_xs]
  by_cases h0 : i = 0
  · simp [h0, Sym.eval]
  by_cases h4 : i < 4
  · simp only [h0, h4, ↓reduceIte, Sym.eval, hv]
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl
  by_cases h20 : i < 20
  · simp only [h0, h4, h20, show i < 29 by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [duplexInput, Vector.getElem_ofFn, show i - 4 < 16 by omega, ↓reduceIte, s8]
    rw [lanes8 x (by omega)]
    by_cases hm0 : (i - 4) % 4 = 0
    · simp only [hm0, ↓reduceIte, Sym.eval, hv]
      rw [show 26 + (i - 4) / 4 = 22 + (4 + (i - 4) / 4) by omega, hB.scal _ (by omega)]
      rfl
    · by_cases hm3 : (i - 4) % 4 = 3
      · simp [hm3, Sym.eval]
      · simp [hm0, hm3, Sym.eval]
  by_cases h29 : i < 29
  · simp only [h0, h4, h20, h29, ↓reduceIte, Sym.eval, hv]
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [duplexInput, Vector.getElem_ofFn, show ¬ i - 4 < 16 by omega, ↓reduceIte, s8]
    rw [show 94 + i = 114 + (i - 20) by omega, hS2 _ (by omega), show 16 + (i - 20) = i - 4 by omega]
  · simp only [h0, h4, h20, h29, ↓reduceIte, Sym.eval, hpl]
    rfl

end

/-- The frame's ranges the fragment changes, as `AnnouncePost` names them: but the return slot, each a range of
`proveAnnounceLoc`'s clobbered slots or the `ProverState`'s, region offsets the frame's plus `8`. -/
def frameOffs : List (Nat × Nat) :=
  [(112, 8), (128, 8), (144, 8), (192, 32), (480, 240), (848, 8), (880, 8), (896, 24), (1336, 32), (960, 288)]

theorem dirtyF_offs : ∀ q ∈ dirtyF, q = (0, 0, 8) ∨
    ∃ p ∈ frameOffs, q.1 = 0 ∧ q.2.1 = p.1 + 8 ∧ q.2.2 ≤ p.1 + 8 + p.2 := by
  unfold dirtyF frameOffs; decide

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A word a cut holds in the frame.** -/
theorem cut_word {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {o : Nat} {v : Sym}
    (hw : fw o v ∈ A.words) : WordAt st.data.dmem (frameAt x.m0 o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  refine ProverAsm.Transcript.X64Tier.wordAt_of_bytes fun i hi ↦ ?_
  have := At2.word hA hw i hi
  rw [← frameAt_base hA hrs st.data o, addr_add]
  rw [show (fw o v).off + i = o + 8 + i from rfl] at this
  exact this

/-- **Words a cut holds in the frame**, from `o(%rsp)` on. -/
theorem cut_words {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {o : Nat} :
    ∀ {vs : List Sym}, (∀ i < vs.length, fw (o + 8 * i) (vs.getD i (.lit 0)) ∈ A.words) →
      BytesAt st.data.dmem (frameAt x.m0 o)
        (wordsBytes (vs.map fun v ↦ UInt64.ofBitVec (v.eval (A.envAt k g st.data))))
  | [], _ => fun i hi ↦ by simp [wordsBytes] at hi
  | v :: vs, h => by
    simp only [List.map_cons, wordsBytes, List.flatMap_cons]
    refine ProverAsm.Transcript.X64Tier.BytesAt.append (fun t ht ↦ ?_) ?_
    · have ht8 : t < 8 := by simpa [wordBytes] using ht
      have := At2.word hA (h 0 (by simp)) t ht8
      rw [← frameAt_base hA hrs st.data o, addr_add]
      simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at this
      rw [show (fw o v).off + t = o + 8 + t from rfl] at this
      refine this.trans ?_
      simp [NativeRustcProverX64.Transcript.wordBytes_toBitVec]
      rfl
    · rw [show (wordBytes (UInt64.ofBitVec (v.eval (A.envAt k g st.data)))).length = 8 by simp [wordBytes], frameAt_add]
      exact cut_words hA hrs (o := o + 8) (vs := vs) fun i hi ↦ by
        have := h (i + 1) (by simp; omega)
        rwa [show o + 8 * (i + 1) = o + 8 + 8 * i by omega, List.getD_cons_succ] at this

omit [Host] in
/-- The announced scalars, as `AnnouncePost` names them. -/
theorem announceScalars_eq (x : Ctx) :
    announceScalars (proveAnnounceLoc.logMem x.m0) (proveAnnounceLoc.rows x.m0) (proveAnnounceLoc.rate x.m0) = x.xs :=
  rfl

/-- A byte of the cut's dirty ranges: the return slot, a clobbered slot or the `ProverState`. -/
theorem Ok.dirty_post (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no cE (PE x) g st) {a : BitVec 64} (h : InLim (cE.envAt k g st.data) cE.dirty a) :
    scratch x.m0 x.S a ∨ InRange (frameAt x.m0 960) psSize a ∨ ProverAsm.Statement.Commit.X64.InRegions (proveAnnounceLoc.frame x.m0) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb0 : (cE.envAt k g st.data).regions[0]? = some (fragBase x.m0, 2896) := by
    show (cE.regions g)[0]? = _
    rw [Cut.regions_get, ← base17 hA]; rfl
  have h0 := hx.r0
  have hS := hx.S8
  simp only [Ctx.r0] at h0
  have hfb : (fragBase x.m0).toNat = (rspOf x.m0).toNat - 8 := fragBase_toNat (by omega)
  rcases dirtyF_offs q hq with rfl | ⟨p, hp, hq0, hlo, hhi⟩
  · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    have hsub := sub_toNat (x := rspOf x.m0) (n := x.S) (by omega)
    simp only at h1 h2
    unfold scratch
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hp' : p.1 + p.2 ≤ 2888 := by
      have : ∀ p ∈ frameOffs, p.1 + p.2 ≤ 2888 := by unfold frameOffs; decide
      exact this p hp
    have hin : InRange (frameAt x.m0 p.1) p.2 a := by
      have hf := frameAt_toNat hx (o := p.1) (by omega)
      rw [inRange_iff (by rw [hf]; simp only [Ctx.r0]; omega), hf]
      simp only [Ctx.r0]
      omega
    have : p = (960, 288) ∨ p ∈ [(112, 8), (128, 8), (144, 8), (192, 32), (480, 240), (848, 8), (880, 8), (896, 24),
        (1336, 32)] := by
      simp only [frameOffs, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      tauto
    rcases this with rfl | hp
    · exact .inr (.inl hin)
    · exact .inr (.inr ⟨(frameAt x.m0 p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hin⟩)

/-- **The fragment's end**: at the stop's cut, `AnnouncePost`. -/
theorem end_post (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no cE (PE x) g st) :
    AnnouncePost x.rt x.S x.σ x.T x.pool x.wp x.cell x.sc proveAnnounceLoc x.iv x.pi x.pl x.m0 st.data := by
  obtain ⟨hdf, hB, hS1, hS2, ⟨σ', hrt⟩, hbs, h192⟩ := hA.p
  have hrs : cE.rs = rs0 ∨ cE.rs = rsJ := .inl rfl
  let En := cE.envAt k g st.data
  have hv : En.vars = g := envAt_vars
  dsimp only [AnnouncePost]
  rw [announceScalars_eq, announcedSponge_eq]
  have hcap : 0 < (g 50).toNat := by omega
  have hblk : (⟨g 50, g 21⟩ : VecHdr).block 1 = [(g 21, 1 * (g 50).toNat)] :=
    ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt hcap
  have hbl : (g 21, 1 * (g 50).toNat) ∈ (⟨g 50, g 21⟩ : VecHdr).block 1 := by rw [hblk]; simp
  have hlive := hrt.blk_live hbl
  have hlm := hrt.1.2.1.2.2 _ hlive
  have hbyte : ∀ i < (g 50).toNat, Old x (g 21 + BitVec.ofNat 64 i) := fun i hi ↦ (hrt.blk_byte hi).1
  have hpsN : ∀ p, InRange (frameAt x.m0 960) psSize p → Near x p := fun p h ↦
    hx.frame_near (o := 960) (n := 288) (by omega) h
  have hw : ∀ {o : Nat} {v : Sym}, fw o v ∈ cE.words → WordAt st.data.dmem (frameAt x.m0 o) 8 (v.eval En).toNat :=
    fun h ↦ cut_word hA hrs h
  have hpi := hx.piAt
  refine ⟨σ', ⟨⟨g 50, g 21⟩, ⟨0, 8⟩, []⟩, ?_, ?_, ?_, ?_, hdf, hrt.1, hrt.2.1, hA.kept, ?_, hrt.2.2.2.1, ?_,
    hrt.2.2.2.2.1, ?_, ?_⟩
  · rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 0 8) (by decide)]
    show En.base 0 + BitVec.ofInt 64 8 = _
    rw [base0 hA hrs, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, fragBase_add _ (le_refl _)]
    rw [show BitVec.ofNat 64 (8 - 8) = 0#64 from rfl, BitVec.add_zero]
  · intro r hr
    simp only [proveAnnounceLoc, List.mem_singleton] at hr
    subst hr
    exact hA.m.regs .rbp (.lit 2305843009213693951) (by decide)
  · intro sl hsl
    simp only [proveAnnounceLoc, List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl
    · have := hw (o := 912) (v := .var 30) (by decide)
      rw [show (Sym.var 30).eval En = g 30 from congrFun hv 30, hB.pi 0 (by decide)] at this
      simp only
      rw [hpi.1.2]
      exact this
    · have := hw (o := 1336) (v := .var 31) (by decide)
      rw [show (Sym.var 31).eval En = g 31 from congrFun hv 31, hB.pi 1 (by decide)] at this
      simp only
      rw [hpi.2.1.2]
      exact this
    · have := hw (o := 128) (v := .var 32) (by decide)
      rw [show (Sym.var 32).eval En = g 32 from congrFun hv 32, hB.pi 2 (by decide)] at this
      simp only
      rw [hpi.2.2.2.1.2]
      exact this
    · have := hw (o := 904) (v := .var 33) (by decide)
      rw [show (Sym.var 33).eval En = g 33 from congrFun hv 33, hB.pi 3 (by decide)] at this
      simp only
      rw [hpi.2.2.2.2.1.2]
      exact this
    · exact hw (o := 848) (v := .lit 2) (by decide)
    · exact hw (o := 880) (v := .lit 0) (by decide)
  · have := hw (o := 896) (v := .var 51) (by decide)
    rwa [show (Sym.var 51).eval En = g 51 from congrFun hv 51, hB.size, BitVec.toNat_ofNat, placedWords,
      Nat.mod_mod] at this
  · refine hA.frame.mono fun a h ↦ ?_
    rcases h with h | h | h | h
    · rcases hx.dirty_post hA h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    · exact h.elim
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        exact ProverAsm.Transcript.X64Tier.InRange.mono h (by omega)
    · exact .inr (.inr (.inl h))
  · -- the `ProverState`
    have hsp := s8_words hB hS2 hv
    have hfs : FsAt st.data.dmem (frameAt x.m0 960) (s8 x) := by
      refine fsAt_of_words (sp := [UInt64.ofBitVec (g 95), UInt64.ofBitVec (g 96), UInt64.ofBitVec (g 97)]) rfl rfl
        (by simp [s8, length_xs, rateScalars]) ?_
      rw [← hsp]
      refine cut_words hA hrs fun i hi ↦ ?_
      have hi' : i < 30 := by
        have : (stSyms (vars 95 3) (rateOf ((scalars.drop 4).take 4)) (vars 114 9) 4).length = 30 := rfl
        omega
      have : fw (960 + 8 * i) ((stSyms (vars 95 3) (rateOf ((scalars.drop 4).take 4)) (vars 114 9) 4).getD i (.lit 0))
          ∈ psStW 8 := List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩
      simp only [cE, List.mem_append]
      exact .inl (.inl (.inr this))
    have hpb : x.proofBytes 8 = x.xs.flatMap LeanVM.Parameters.E.toBytes := by
      simp only [Ctx.proofBytes]
      rw [List.take_of_length_le (by rw [length_xs])]
    have hlen : (x.xs.flatMap LeanVM.Parameters.E.toBytes).length = 192 := by
      rw [← hpb, length_proofBytes x (le_refl _)]
    have hpsA : proveAnnounceLoc.ps x.m0 = frameAt x.m0 960 := rfl
    rw [hpsA]
    have e1 : frameAt x.m0 960 + BitVec.ofNat 64 proofOff = frameAt x.m0 1200 := frameAt_add _ _ _
    have e2 : frameAt x.m0 960 + BitVec.ofNat 64 openingsOff = frameAt x.m0 1224 := frameAt_add _ _ _
    have e8 : ∀ o, frameAt x.m0 o + 8#64 = frameAt x.m0 (o + 8) := fun o ↦ frameAt_add _ _ _
    have e16 : ∀ o, frameAt x.m0 o + 16#64 = frameAt x.m0 (o + 16) := fun o ↦ frameAt_add _ _ _
    have hnw : NoWrap (frameAt x.m0 960) psSize := by
      have := hx.r0
      unfold NoWrap; rw [frameAt_toNat hx (by omega)]; simp only [Ctx.r0, psSize] at *; omega
    refine ⟨hfs, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, le_refl _⟩, fun b hb ↦ by simp [VecHdr.block] at hb, rfl,
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
    · rw [e1]
      have := hw (o := 1200) (v := .var 50) (by decide)
      rwa [show (Sym.var 50).eval En = g 50 from congrFun hv 50] at this
    · rw [e1, e8]
      have := hw (o := 1208) (v := .var 21) (by decide)
      rwa [show (Sym.var 21).eval En = g 21 from congrFun hv 21] at this
    · rw [e1, e16, hlen]
      exact hw (o := 1216) (v := .lit 192) (by decide)
    · rw [hlen]; omega
    · intro b hb
      rw [hblk, List.mem_singleton] at hb
      subst hb
      exact ⟨hlive, hlm.1, hlm.2.1⟩
    · rw [← hpb]; exact hbs
    · rw [e2]; exact hw (o := 1224) (v := .lit 0) (by decide)
    · rw [e2, e8]; exact hw (o := 1232) (v := .lit 8) (by decide)
    · rw [e2, e16]; exact hw (o := 1240) (v := .lit 0) (by decide)
    · -- the `ProverState` apart from the proof's block
      have hb1 : (PsHeap.blocks ⟨⟨g 50, g 21⟩, ⟨0, 8⟩, []⟩) = [(g 21, 1 * (g 50).toNat)] := by
        simp only [PsHeap.blocks, hblk, List.flatMap_nil, List.append_nil]
        simp [VecHdr.block]
      rw [hb1]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hnw
        · exact hlm.2.1
      · simp only [List.mem_singleton] at hb
        subst hb
        refine ProverAsm.Transcript.X64Tier.Apart.symm (apart_of_bytes (by simpa using hcap) (by show 0 < psSize; decide) hlm.2.1
          fun i hi hin ↦ hx.near_not_old (hpsN _ hin) (hbyte i (by simpa using hi)))
  · rw [hblk]
    refine .inr fun b hb ↦ ?_
    rw [List.mem_singleton] at hb
    subst hb
    refine ⟨hlm.1, hlm.2.1, fun i hi ↦ ⟨?_, hrt.1.2.1.1 _ hlive i hi, fun hs ↦ ?_⟩⟩
    · rcases hbyte i (by simpa using hi) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact hx.near_not_old (hx.scratchRet_near hs) (hbyte i (by simpa using hi))
  · intro p ⟨r, hr, hp⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    exact hx.near_not_old (hpsN p hp) (hrt.2.2.2.1 p ho)

end

end

end ProverAsm.Witness.X64.Glue.Announce
