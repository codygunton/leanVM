module

public import ProverAsm.Witness.X64.Glue.Announce.Seed
public meta import ProverAsm.Witness.X64.Glue.Announce.Walks

/-!
# A state's words after `duplex`, and the fifth scalar's `duplex`

- `stWords_getD`: a state's 30 words, one by one;
- `stW_relit`: the words a call left (`stRaw`) restated as the permuted sponge's (`stW`, the rate zero);
- `cD1r_cD1`, `cD2r_cD2`: after the seed's and the fifth scalar's `duplex`;
- `cM4_step`: the fourth push, then the fifth scalar's `duplex` on the state with four scalars waiting.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- A state's words, one by one: the tag, the spare words, the lanes, the count. -/
theorem stWords_getD {sp : List UInt64} (hsp : sp.length = 3) (L : KeccakState) (n : Nat) {i : Nat} (hi : i < 30) :
    (stWords sp L n).getD i 0 = if i = 0 then 0 else if i < 4 then sp.getD (i - 1) 0 else if i < 29 then
      L.toList.getD (i - 4) 0 else n.toUInt64 := by
  obtain ⟨s0, s1, s2, rfl⟩ : ∃ a b c, sp = [a, b, c] := by
    match sp, hsp with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have hL : L.toList.length = 25 := by simp
  unfold stWords
  by_cases h0 : i = 0
  · subst h0; rfl
  by_cases h4 : i < 4
  · obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl
  have e : (0 :: [s0, s1, s2] ++ L.toList ++ [n.toUInt64]) = ([0, s0, s1, s2] ++ L.toList) ++ [n.toUInt64] := rfl
  by_cases h29 : i < 29
  · simp only [h0, h4, h29, ↓reduceIte]
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hL]; omega),
      List.getElem?_append_right (by simp; omega)]
    rfl
  · obtain rfl : i = 29 := by omega
    simp only [h0, h4, h29, ↓reduceIte]
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hL])]
    simp [hL]

/-- The lanes of a sponge with nothing waiting: the rate zero, the capacity the state's. -/
theorem duplexInput_empty (K : KeccakState) (gr : Option E) {j : Nat} (hj : j < 25) :
    (duplexInput ⟨K, [], gr⟩).toList.getD j 0 = if j < 16 then 0 else Keccak.lane K j := by
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hj, Option.getD_some]
  simp only [duplexInput, Vector.getElem_ofFn, pendingLanes, List.flatMap_nil, List.getD_nil]

/-- The words of `stW o (vars (a + 1) 3) [] (vars (a + 20) 9) 0` (a permuted state, its rate zero). -/
theorem stSyms_zero {a i : Nat} (hi : i < 30) :
    (stSyms (vars (a + 1) 3) [] (vars (a + 20) 9) 0).getD i (.lit 0) =
      if i = 0 then .lit 0 else if i < 4 then .var (a + i) else if i < 20 then .lit 0 else if i < 29 then
        .var (a + i) else .lit 0 := by
  interval_cases i <;> rfl

section
variable [Kraken.Labels]

/-- **The words a call left, restated**: a permuted sponge's words (its rate zero) from the ghosts that hold its
state's words. -/
theorem stW_relit {o a : Nat} {env : Env} {K : KeccakState} (hS : StGhosts a K env.vars) :
    ∀ w ∈ stW o (vars (a + 1) 3) [] (vars (a + 20) 9) 0, ∃ w' ∈ stRaw o a, w'.r = w.r ∧ w'.off = w.off ∧
      w'.n = w.n ∧ w'.v.eval env = w.v.eval env := by
  obtain ⟨sp, hsp, hg⟩ := hS
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have hi := List.mem_range.mp hi
  refine ⟨fw (o + 8 * i) ((vars a 30).getD i (.lit 0)), List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
    rfl, rfl, rfl, ?_⟩
  have hv : (vars a 30).getD i (.lit 0) = .var (a + i) := by
    simp [vars, List.getD_eq_getElem?_getD, hi]
  show ((vars a 30).getD i (.lit 0)).eval env = ((stSyms (vars (a + 1) 3) [] (vars (a + 20) 9) 0).getD i (.lit 0)).eval env
  rw [hv, stSyms_zero hi]
  show env.vars (a + i) = _
  rw [hg i hi, stWords_getD hsp _ _ hi]
  by_cases h0 : i = 0
  · simp [h0, Sym.eval]
  by_cases h4 : i < 4
  · simp only [h0, h4, ↓reduceIte, Sym.eval]
    rw [hg i hi, stWords_getD hsp _ _ hi]
    simp [h0, h4]
  by_cases h20 : i < 20
  · simp only [h0, h4, h20, ↓reduceIte, show i < 29 by omega, Sym.eval]
    rw [duplexInput_empty _ _ (by omega)]
    simp [show i - 4 < 16 by omega]
  by_cases h29 : i < 29
  · simp only [h0, h4, h20, h29, ↓reduceIte, Sym.eval]
    rw [hg i hi, stWords_getD hsp _ _ hi]
    simp [h0, h4, h29]
  · simp only [h0, h4, h20, h29, ↓reduceIte, Sym.eval]
    rfl

omit [Kraken.Labels] in
/-- The capacity's lanes from the ghosts that hold a permuted state's words. -/
theorem sp_of_stGhosts {a : Nat} {K : KeccakState} {g : Nat → BitVec 64} (hS : StGhosts a K g) :
    ∀ i < 9, g (a + 20 + i) = (Keccak.lane K (16 + i)).toBitVec := by
  obtain ⟨sp, hsp, hg⟩ := hS
  intro i hi
  rw [show a + 20 + i = a + (20 + i) by omega, hg _ (by omega), stWords_getD hsp _ _ (by omega)]
  simp only [show 20 + i ≠ 0 by omega, show ¬ 20 + i < 4 by omega, show 20 + i < 29 by omega, ↓reduceIte]
  rw [duplexInput_empty _ _ (by omega)]
  simp only [show 20 + i - 4 = 16 + i by omega, show ¬ 16 + i < 16 by omega, ↓reduceIte]

end


/-! ## The fifth scalar's `duplex` -/

/-- The sponge at the fifth scalar's `absorb`: the seed's permutation, the first four scalars waiting. -/
def s4 (x : Ctx) : Sponge := ⟨x.K1, (x.xs.take 4).map (·, dsObserve), none⟩

theorem stSyms_four {i : Nat} (hi : i < 30) :
    (stSyms (vars 65 3) (rateOf (scalars.take 4)) (vars 84 9) 4).getD i (.lit 0) =
      if i = 0 then .lit 0 else if i < 4 then .var (64 + i) else if i < 20 then
        (if (i - 4) % 4 = 0 then .var (22 + (i - 4) / 4) else if (i - 4) % 4 = 3 then .lit 1 else .lit 0)
      else if i < 29 then .var (64 + i) else .lit 4 := by
  interval_cases i <;> rfl

theorem lanes4 (x : Ctx) {j : Nat} (hj : j < 16) :
    (pendingLanes ((x.xs.take 4).map (·, dsObserve))).getD j 0 =
      if j % 4 = 0 then UInt64.ofNat (x.words.getD (j / 4) 0) else if j % 4 = 3 then 1 else 0 := by
  have hl : x.words.length = 8 := by rw [Ctx.words, List.length_map]; rfl
  show (pendingLanes (((x.words.map LeanVM.Protocol.Verifier.eOfNat).take 4).map (·, dsObserve))).getD j 0 = _
  generalize x.words = ws at hl ⊢
  match ws, hl with
  | [_, _, _, _, _, _, _, _], _ =>
    interval_cases j <;> simp [pendingLanes, LeanVM.Protocol.Verifier.eOfNat, ofK, E.limb, dsObserve] <;> rfl

section
variable [Kraken.Labels]

/-- **The state at the fifth scalar's `absorb`**, from the walk's words. -/
theorem s4_words {x : Ctx} {g : Nat → BitVec 64} (hB : Base x g) (hS1 : Sp1 x g) {env : Env} (hv : env.vars = g) :
    (stSyms (vars 65 3) (rateOf (scalars.take 4)) (vars 84 9) 4).map (fun v ↦ UInt64.ofBitVec (v.eval env)) =
      stWords [UInt64.ofBitVec (g 65), UInt64.ofBitVec (g 66), UInt64.ofBitVec (g 67)] (duplexInput (s4 x))
        (s4 x).pending.length := by
  have hlen : (stSyms (vars 65 3) (rateOf (scalars.take 4)) (vars 84 9) 4).length = 30 := rfl
  have hf := @stSyms_four
  generalize stSyms (vars 65 3) (rateOf (scalars.take 4)) (vars 84 9) 4 = L at hlen hf ⊢
  generalize hW : stWords [UInt64.ofBitVec (g 65), UInt64.ofBitVec (g 66), UInt64.ofBitVec (g 67)]
    (duplexInput (s4 x)) (s4 x).pending.length = W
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
  have hpl : (s4 x).pending.length = 4 := by simp [s4, length_xs]
  by_cases h0 : i = 0
  · simp [h0, Sym.eval]
  by_cases h4 : i < 4
  · simp only [h0, h4, ↓reduceIte, Sym.eval, hv]
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl
  by_cases h20 : i < 20
  · simp only [h0, h4, h20, show i < 29 by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [duplexInput, Vector.getElem_ofFn, show i - 4 < 16 by omega, ↓reduceIte, s4]
    rw [lanes4 x (by omega)]
    by_cases hm0 : (i - 4) % 4 = 0
    · simp only [hm0, ↓reduceIte, Sym.eval, hv]
      rw [hB.scal _ (by omega)]
      rfl
    · by_cases hm3 : (i - 4) % 4 = 3
      · simp [hm3, Sym.eval]
      · simp [hm0, hm3, Sym.eval]
  by_cases h29 : i < 29
  · simp only [h0, h4, h20, h29, ↓reduceIte, Sym.eval, hv]
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [duplexInput, Vector.getElem_ofFn, show ¬ i - 4 < 16 by omega, ↓reduceIte, s4]
    rw [show 64 + i = 84 + (i - 20) by omega, hS1 _ (by omega), show 16 + (i - 20) = i - 4 by omega]
  · simp only [h0, h4, h20, h29, ↓reduceIte, Sym.eval, hpl]
    rfl

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **After the seed's `duplex`**, restated: the rate zero, the capacity's lanes `Sp1`. -/
theorem cD1r_cD1 {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 8 x.Out no cD1r (P1r x) g st) :
    At2 k x.m0 8 x.Out no cD1 (P1 x) g st := by
  obtain ⟨hdf, hB, hrt, hS⟩ := hA.p
  have hv : (cD1r.envAt k g st.data).vars = g := envAt_vars
  have hA' := At2.relitW hA (ws := inW ++ slotW ++ stW 480 (vars 65 3) [] (vars 84 9) 0) fun w hw ↦ by
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, List.mem_append_left _ hw, rfl, rfl, rfl, rfl⟩
    · obtain ⟨w', h1, h2⟩ := stW_relit (o := 480) (a := 64) (env := cD1r.envAt k g st.data) (by rw [hv]; exact hS) w hw
      exact ⟨w', List.mem_append_right _ h1, h2⟩
  exact { hA' with p := ⟨hdf, hB, hrt, fun i hi ↦ by have := sp_of_stGhosts hS i hi; simpa using this⟩ }

/-- **After the fifth scalar's `duplex`**, restated: the rate zero, the capacity's lanes `Sp2`. -/
theorem cD2r_cD2 {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 8 x.Out no cD2r (PD2r x) g st) :
    At2 k x.m0 8 x.Out no cD2 (PD2 x) g st := by
  obtain ⟨hdf, hB, hS1, hrt, hbs, h96, hS⟩ := hA.p
  have hv : (cD2r.envAt k g st.data).vars = g := envAt_vars
  have hsub : ∀ w, w ∈ inW ∨ w ∈ slotW ∨ w ∈ keptW ∨ w ∈ stRaw 960 94 ∨ w ∈ vecW 96 → w ∈ cD2r.words := by
    intro w h
    simp only [cD2r, List.mem_append]
    tauto
  have hA' := At2.relitW hA (ws := inW ++ slotW ++ keptW ++ stW 960 (vars 95 3) [] (vars 114 9) 0 ++ vecW 96)
    fun w hw ↦ by
      simp only [List.mem_append] at hw
      rcases hw with (((hw | hw) | hw) | hw) | hw
      · exact ⟨w, hsub w (.inl hw), rfl, rfl, rfl, rfl⟩
      · exact ⟨w, hsub w (.inr (.inl hw)), rfl, rfl, rfl, rfl⟩
      · exact ⟨w, hsub w (.inr (.inr (.inl hw))), rfl, rfl, rfl, rfl⟩
      · obtain ⟨w', h1, h2⟩ := stW_relit (o := 960) (a := 94) (env := cD2r.envAt k g st.data)
          (by rw [hv]; exact hS) w hw
        exact ⟨w', hsub w' (.inr (.inr (.inr (.inl h1)))), h2⟩
      · exact ⟨w, hsub w (.inr (.inr (.inr (.inr hw)))), rfl, rfl, rfl, rfl⟩
  exact { hA' with p := ⟨hdf, hB, hS1, fun i hi ↦ by have := sp_of_stGhosts hS i hi; simpa using this, hrt, hbs, h96⟩ }

/-- **The fourth push, then the fifth scalar's `duplex`**: the state with the first four scalars waiting permuted,
at `cD2r`. -/
theorem cM4_step (hp : Placed code k) (hx : Ok x) (hdup : DuplexSpec) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no (cM 4) (PM x 4) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 8 x.Out no cD2r (PD2r x) g' st') st := by
  obtain ⟨⟨hdf, hB, hS1, -, ⟨σc, hrt⟩, hprf⟩, h20⟩ := hA.p
  have hrs : (cM 4).rs = rs0 ∨ (cM 4).rs = rsJ := .inr rfl
  have hroom : 24 * 4 ≤ (g 50).toNat := hprf.2
  have hslotb : (cM 4).rs = rsJ → ∀ i < 24, ProverAsm.Statement.TranscriptTier.InRegions
      ((⟨g 50, g 21⟩ : VecHdr).block 1) (g 20 + BitVec.ofNat 64 i) := fun _ i hi ↦
    slot_in_block (j := 4) (by omega) hroom h20 hi
  have hslotO : (cM 4).rs = rsJ → ∀ i < 24, Old x (g 20 + BitVec.ofNat 64 i) := fun _ i hi ↦
    slot_old hrt (j := 4) (by omega) hroom h20 hi
  refine At2.walk hp hA wM4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let E := (cM 4).envAt k g st.data
  have hv : E.vars = g := envAt_vars
  obtain ⟨hwi, r0, rdi, rsi⟩ := wM4_leaf
  have hr1 := rsp_call hA hrs hm r0
  have hdi : reg st1.data .rdi = frameAt x.m0 480 := reg_frame hA hrs hm (o := 480) rdi
  have hsi : reg st1.data .rsi = frameAt x.m0 960 := reg_frame hA hrs hm (o := 960) rsi
  have hrt1 := hx.leaf_rt hA hrs hrt hslotb hm hwi
  have hbytes := hx.push_bytes hA rfl hB (j := 4) (by omega) (by omega) hrt hprf h20 hm hwi wM4_slot
  obtain ⟨hstk, hrc, hmfs, hmout, hdisj⟩ := hx.duplex_frame hA hrs (by decide) (by decide) hm hwi hr1 hrt1
    (o := 960) (u := 480) (by omega) (by omega) (by omega)
  have hw4 := frame_words hA hrs hm (o := 960) (vs := stSyms (vars 65 3) (rateOf (scalars.take 4)) (vars 84 9) 4)
    (by decide) (fun i hi t ht ↦ wM4_state i hi t ht)
  rw [s4_words hB hS1 hv] at hw4
  have hfs : FsAt st1.data.dmem (frameAt x.m0 960) (s4 x) :=
    fsAt_of_words (by rfl) rfl (by simp [s4, length_xs, rateScalars]) hw4
  have hpre : DuplexPre (s4 x) st1.data := by
    dsimp only [DuplexPre]
    rw [hdi, hsi]
    exact ⟨hm.df.trans hdf, hstk, hrc, hfs, hmout, hdisj⟩
  have hb0 : E.regions[0]? = some (fragBase x.m0, 2896) := by
    show ((cM 4).regions g)[0]? = _
    rw [Cut.regions_get, ← base17 hA]; rfl
  have hnw0 := hA.wf.noWrap _ _ _ hb0
  have hcl : ∀ (o n lo : Nat), o + 8 = lo → o + n ≤ 2888 → ∀ a,
      InRange (frameAt x.m0 o) n a → InLim E [(0, lo, lo + n)] a := fun o n lo hlo hon a h ↦ by
    rw [← frameAt_base hA hrs st.data o, base0 hA hrs, hlo] at h
    exact inLim_off hb0 hnw0 (by omega) h
  refine (At2.call hA hm hpc (hdup (s4 x)) hpre rfl (σ := []) (res := [])
    (resM := stRes 960 94) (p := 3) (lim := limW) (clim := [(0, 968, 1208), (0, 488, 512)]) (cp := [])
    (Rc := scratch st1.data duplexStack) wM4_call fun st2 hpost ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  obtain ⟨-, hfs2, hso, hsv, hdf2⟩ := hpost
  rw [hsi] at hfs2
  rw [hdi, hsi] at hso
  have hg : ∀ j, j < 94 ∨ 124 ≤ j → gC [] [] (stRes 960 94) E st2.data j = g j := fun j hj ↦
    (gC_stRes_out (by omega)).trans (congrFun hv j)
  have hR : ∀ a, (InRange (frameAt x.m0 960) 240 a ∨ InRange (frameAt x.m0 480) 24 a ∨
      scratch st1.data duplexStack a) → Near x a := fun a h ↦ by
    rcases h with h | h | h
    · exact hx.frame_near (o := 960) (n := 240) (by omega) h
    · exact hx.frame_near (o := 480) (n := 24) (by omega) h
    · exact hx.callee_near' hx.sd hr1 h
  have hrt2 : RtB x σc ⟨g 50, g 21⟩ st2.data := hrt1.keep hx hsv.2 hso fun a h ↦ .inl (hR a h)
  have hbytes2 : BytesAt st2.data.dmem (g 21) (x.proofBytes 4) :=
    bytes_keep hx hbytes (by omega) hrt1 (by omega) hso fun a h ↦ .inl (hR a h)
  refine ⟨hx.duplex_eff hA hrs hB hslotO hr1
      (fun a h ↦ ProverAsm.Transcript.X64Tier.inLim_of_mem (by simp) (hcl 960 240 968 rfl (by omega) a h))
      (fun a h ↦ ProverAsm.Transcript.X64Tier.inLim_of_mem (by simp) (hcl 480 24 488 rfl (by omega) a h))
      hso hsv, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      ?_, ?_⟩
  · rintro a (⟨q, hq, b, sz, hb, h1, h2⟩ | ha)
    · have hc : ∀ q ∈ (cM 4).dirty ++ limW ++ [(0, 968, 1208), (0, 488, 512)],
          (q.1 < 3 ∧ covered [] (exOf [] (stRes 960 94)) (cM 4) cD2r q = true) ∨ (q.1 = 3 ∧ q.2.2 ≤ 24) := by
        decide +kernel
      rcases hc q hq with ⟨-, hc⟩ | ⟨hq3, hle⟩
      · exact .inl (covered_spec (gC_gok [] [] (stRes 960 94) _ st2.data) hc
          ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
      · have hb' : ((cM 4).regions g)[q.1]? = some (b, sz) := hb
        rw [hq3] at hb'
        obtain ⟨-, hJ, rfl, rfl⟩ := (regions_cases hrs hb').resolve_left (by omega) |>.resolve_left (by omega)
          |>.resolve_left (by omega)
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 20) (n := 24) (a := a) (by omega) (by omega)
        rcases hslotO hJ i hi with h | h
        · exact .inr (.inr (.inl (.inl h)))
        · exact .inr (.inr (.inr h))
    · exact ha.elim
  · have h50 := hg 50 (by omega)
    have h21 := hg 21 (by omega)
    refine ⟨hdf2, hB.congr2 fun i hi ↦ hg i (by omega), fun i hi ↦ by rw [hg _ (by omega)]; exact hS1 i hi,
      ⟨σc, by rw [h50, h21]; exact hrt2⟩, by rw [h21]; exact hbytes2, by rw [h50]; omega, ?_⟩
    obtain ⟨sp, hsp, hbs⟩ := words_of_fsAt hfs2 rfl
    refine ⟨sp, hsp, fun i hi ↦ ?_⟩
    rw [gC_stRes_in94 hi]
    have := word_of_wordsBytes hbs (i := i) (by rw [length_stWords hsp]; exact hi)
    rw [frameAt_add, ← frameAt_base hA hrs st.data] at this
    rw [show 960 + 8 + 8 * i = 960 + 8 * i + 8 by omega]
    exact this

end

end

end ProverAsm.Witness.X64.Glue.Announce
