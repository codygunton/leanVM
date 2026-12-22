module

public import ProverAsm.Witness.X64.Glue.Announce.Duplex
public meta import ProverAsm.Witness.X64.Glue.Announce.Walks

/-!
# `FiatShamirState::new`: the seed's `duplex`

- `frame_words`: words a leaf holds in the frame, as bytes;
- `seed_lanes`: the lanes the walk stores (`seedSyms`) are the seed's (`seedInput`);
- `c0_step`: from the chain's start, the seed's `duplex` (`DuplexRawSpec`) to `cD1r`, the state at `480(%rsp)` the
  seed's permutation (`StGhosts 64 K1`);
- `cD1r_cD1`: `cD1r` restated as `cD1`.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Transcript
open ProverAsm.Transcript.X64Tier (BytesAt.append)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

theorem seedSyms_get {n : Nat} (hn : n < 25) :
    seedSyms.getD n (.lit 0) = if n < 4 then .var (34 + n) else if n < 8 then .var (26 + n) else .lit 0 := by
  interval_cases n <;> rfl

theorem length_seedSyms : seedSyms.length = 25 := rfl

theorem wordsBytes_one (w : UInt64) : wordsBytes [w] = wordBytes w := by simp [wordsBytes]

section
variable [Kraken.Labels] {x : Ctx}

/-- **The seed's lanes**: the walk's words `seedSyms`, the IV's and the public input's ghosts and zeros, are the
lanes of `seedInput`. -/
theorem seed_lanes {g : Nat → BitVec 64} (hB : Base x g) {env : Env} (hv : env.vars = g) :
    seedSyms.map (fun v ↦ UInt64.ofBitVec (v.eval env)) = (seedInput x.iv x.pi).toList := by
  apply List.ext_getElem (by simp [length_seedSyms])
  intro n h1 h2
  have hn : n < 25 := by simpa [length_seedSyms] using h1
  rw [List.getElem_map, Vector.getElem_toList]
  simp only [seedInput, Vector.getElem_ofFn]
  have hn' : n < seedSyms.length := by rw [length_seedSyms]; exact hn
  have hs : seedSyms[n] = if n < 4 then .var (34 + n) else if n < 8 then .var (26 + n) else .lit 0 := by
    rw [← seedSyms_get hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn', Option.getD_some]
  simp only [hs]
  by_cases h4 : n < 4
  · simp only [h4, ↓reduceIte, ↓reduceDIte, Sym.eval, hv]
    rw [hB.iv n h4]
  · by_cases h8 : n < 8
    · simp only [h4, h8, ↓reduceIte, ↓reduceDIte, Sym.eval, hv]
      rw [show 26 + n = 30 + (n - 4) by omega, hB.pi (n - 4) (by omega)]
    · simp only [h4, h8, ↓reduceIte, ↓reduceDIte, Sym.eval]
      rfl

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **Words a leaf holds in the frame**, from `o(%rsp)` on. -/
theorem frame_words {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {o : Nat} {vs : List Sym} (ho : o + 8 + 8 * vs.length ≤ 2896)
    (hw : ∀ i < vs.length, ∀ t < 8, findWrite 0 (o + 8 + 8 * i + t) (S.mem ++ S.known) = some (vs.getD i (.lit 0), t)) :
    BytesAt d.dmem (frameAt x.m0 o) (wordsBytes (vs.map fun v ↦ UInt64.ofBitVec (v.eval (A.envAt k g st.data)))) := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some ((A.envAt k g st.data).base 0, 2896) := by
    have : (A.envAt k g st.data).regions[0]? = some (g 17, 2896) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get]
      rcases hrs with hrs | hrs <;> rw [hrs] <;> rfl
    rw [this, Env.base_eq this]
  rw [← frameAt_base hA hrs st.data o]
  exact words_of_find hm hb0 ho hw

omit [Host] in
/-- The bytes of the frame, whatever they are, `n` of them from `o(%rsp)`. -/
theorem frame_any {d : MachineData} {o n : Nat} (h : Mapped d.dmem (frameAt x.m0 o) n) :
    BytesAt d.dmem (frameAt x.m0 o) ((List.range n).map fun i ↦ (d.dmem.get? (frameAt x.m0 o + BitVec.ofNat 64 i)).getD 0) := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hv]
  rfl


/-- `1216(%rsp)` is 16-aligned. -/
theorem frameAlign_ok (hx : Ok x) {B : Cut2} (hb : B.bounds = [frameAlign]) {g : Nat → BitVec 64} {d : MachineData}
    (h0 : (B.envAt k g d).base 0 = fragBase x.m0) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hb, List.mem_singleton] at hq
  subst hq
  have h0' := hx.r0
  simp only [frameAlign, alignFactAt, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h0]
  rw [show BitVec.ofInt 64 ((1224 : Nat) : Int) = BitVec.ofNat 64 1224 from rfl, fragBase_add _ (by omega),
    BitVec.toNat_and, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_add_ofNat _ _ (by simp only [Ctx.r0] at h0'; omega)]
  simp only [Ctx.r0] at h0'
  omega

/-- **The seed's `duplex`**: from the chain's start, `FiatShamirState::new`'s state at `480(%rsp)` (the IV and the
public input in lanes `0..8`) permuted, at `cD1r`. -/
theorem c0_step (hp : Placed code k) (hx : Ok x) (hdr : DuplexRawSpec) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no c0 (P0 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no cD1r (P1r x) g' st') st := by
  obtain ⟨hdf, hB, hrt⟩ := hA.p
  have hrs : c0.rs = rs0 ∨ c0.rs = rsJ := .inl rfl
  have hnJ : c0.rs ≠ rsJ := by show rs0 ≠ rsJ; decide
  refine At2.walk hp hA w0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let E := c0.envAt k g st.data
  have hv : E.vars = g := envAt_vars
  obtain ⟨r0, rdi, rsi⟩ := w0_regs
  have hwi := w0_leaf
  have hr1 := rsp_call hA hrs hm r0
  have hdi : reg st1.data .rdi = frameAt x.m0 1344 := reg_frame hA hrs hm (o := 1344) rdi
  have hsi : reg st1.data .rsi = frameAt x.m0 480 := reg_frame hA hrs hm (o := 480) rsi
  have hrt1 := hx.leaf_rt hA hrs hrt (fun h ↦ absurd h hnJ) hm hwi
  obtain ⟨hstk, hrc, hmfs, hmout, hdisj⟩ := hx.duplex_frame hA hrs (by decide) (by decide) hm hwi hr1 hrt1
    (o := 480) (u := 1344) (by omega) (by omega) (by omega)
  -- the state's bytes: the tag, the spare words, the seed's lanes, the count
  have htag := frame_words hA hrs hm (o := 480) (vs := [.lit 0]) (by simp) fun i hi t ht ↦ by
    obtain rfl : i = 0 := by simpa using hi
    exact w0_tag t ht
  have hlanes := frame_words hA hrs hm (o := 512) (vs := seedSyms) (by simp [length_seedSyms]) w0_lanes
  have hcnt := frame_words hA hrs hm (o := 712) (vs := [.lit 0]) (by simp) fun i hi t ht ↦ by
    obtain rfl : i = 0 := by simpa using hi
    exact w0_count t ht
  have hspare := frame_any (x := x) (d := st1.data) (o := 488) (n := 24) fun i hi ↦ by
    have := hmfs (8 + i) (by omega)
    rwa [frameAt_add, show 480 + (8 + i) = 488 + i by omega, ← frameAt_add] at this
  rw [seed_lanes hB hv] at hlanes
  simp only [List.map_cons, List.map_nil, Sym.eval, wordsBytes_one] at htag hcnt
  have hraw : RawFsAt st1.data.dmem (frameAt x.m0 480) none (seedInput x.iv x.pi) 0 := by
    refine ⟨(List.range 24).map fun i ↦ (st1.data.dmem.get? (frameAt x.m0 488 + BitVec.ofNat 64 i)).getD 0,
      by simp, ?_⟩
    unfold groundBytes
    have hw8 : ∀ w : UInt64, (wordBytes w).length = 8 := fun w ↦ by simp [wordBytes]
    refine BytesAt.append (BytesAt.append (BytesAt.append ?_ ?_) ?_) ?_
    · exact htag
    · rw [hw8, frameAt_add]
      exact hspare
    · rw [List.length_append, hw8, List.length_map, List.length_range, frameAt_add]
      exact hlanes
    · rw [List.length_append, List.length_append, hw8, List.length_map, List.length_range, lanesBytes,
        List.length_flatMap]
      simp only [hw8, List.map_const', List.sum_replicate, Vector.length_toList, smul_eq_mul]
      rw [frameAt_add]
      exact hcnt
  have hpre : DuplexRawPre none (seedInput x.iv x.pi) 0 st1.data := by
    dsimp only [DuplexRawPre]
    rw [hdi, hsi]
    exact ⟨hm.df.trans hdf, hstk, hrc, hraw, hmout, hdisj⟩
  have hb0 : E.regions[0]? = some (fragBase x.m0, 2896) := by
    show (c0.regions g)[0]? = _
    rw [Cut.regions_get, ← base17 hA]; rfl
  have hnw0 := hA.wf.noWrap _ _ _ hb0
  refine (At2.call hA hm hpc (hdr none (seedInput x.iv x.pi) 0) hpre rfl (σ := []) (res := [])
    (resM := stRes 480 64) (p := 3) (lim := limW) (clim := [(0, 488, 728), (0, 1352, 1376)]) (cp := [])
    (Rc := scratch st1.data duplexStack) w0_call fun st2 hpost ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  obtain ⟨-, hfs2, hso, hsv, hdf2⟩ := hpost
  rw [hsi] at hfs2
  rw [hdi, hsi] at hso
  have hg : ∀ j, j < 64 ∨ 94 ≤ j → gC [] [] (stRes 480 64) E st2.data j = g j := fun j hj ↦
    (gC_stRes_out (by omega)).trans (congrFun hv j)
  have hrt2 : Rt0 x st2.data := hrt1.keep hx hsv.2 hso fun a h ↦ by
    rcases h with h | h | h
    · exact .inl (hx.frame_near (o := 480) (n := 240) (by omega) h)
    · exact .inl (hx.frame_near (o := 1344) (n := 24) (by omega) h)
    · exact .inl (hx.callee_near' hx.sd hr1 h)
  have hcl : ∀ (o n lo : Nat), o + 8 = lo → o + n ≤ 2888 → (lo, lo + n) = (lo, lo + n) → ∀ a,
      InRange (frameAt x.m0 o) n a → InLim E [(0, lo, lo + n)] a := fun o n lo hlo hon _ a h ↦ by
    rw [← frameAt_base hA hrs st.data o, base0 hA hrs, hlo] at h
    exact inLim_off hb0 hnw0 (by omega) h
  refine ⟨hx.duplex_eff hA hrs hB (fun h ↦ absurd h hnJ) hr1
      (fun a h ↦ ProverAsm.Transcript.X64Tier.inLim_of_mem (by simp) (hcl 480 240 488 rfl (by omega) rfl a h))
      (fun a h ↦ ProverAsm.Transcript.X64Tier.inLim_of_mem (by simp) (hcl 1344 24 1352 rfl (by omega) rfl a h))
      hso hsv, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq), ?_, ?_, ?_⟩
  · refine frameAlign_ok hx rfl ?_
    have : (cD1r.envAt k (gC [] [] (stRes 480 64) E st2.data) st2.data).regions[0]? =
        some (gC [] [] (stRes 480 64) E st2.data 17, 2896) := rfl
    rw [Env.base_eq this, hg 17 (by omega), base17 hA]
  · rintro a (⟨q, hq, b, sz, hb, h1, h2⟩ | ha)
    · have hq3 : q.1 < 3 := by
        have := regions_lt hb
        simpa [c0, rs0] using this
      have hc : ∀ q ∈ c0.dirty ++ limW ++ [(0, 488, 728), (0, 1352, 1376)], q.1 < 3 →
          covered [] (exOf [] (stRes 480 64)) c0 cD1r q = true := by decide +kernel
      exact .inl (covered_spec (gC_gok [] [] (stRes 480 64) _ st2.data) (hc q hq hq3)
        ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · exact ha.elim
  · refine ⟨hdf2, hB.congr2 fun i hi ↦ hg i (by omega), hrt2, ?_⟩
    obtain ⟨sp, hsp, hbytes⟩ := words_of_fsAt hfs2 rfl
    refine ⟨sp, hsp, fun i hi ↦ ?_⟩
    rw [gC_stRes_in hi]
    have := word_of_wordsBytes hbytes (i := i) (by rw [length_stWords hsp]; exact hi)
    rw [frameAt_add, ← frameAt_base hA hrs st.data] at this
    rw [show 480 + 8 + 8 * i = 480 + 8 * i + 8 by omega]
    exact this

end

end

end ProverAsm.Witness.X64.Glue.Announce
