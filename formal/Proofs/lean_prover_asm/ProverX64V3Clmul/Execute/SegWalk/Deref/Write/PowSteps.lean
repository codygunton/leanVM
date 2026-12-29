module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowLeaves
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Call
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `g_note(k)`, `g_pow(k)`, generic in `k`

`Pc` and `Fp` run one code with their `k` (`pc + 2`, `fp`), its `k / 64` and `k % 64` as the code
forms them (`KSyms`). Its steps, from the write's entry to `put`'s entry (`POut`):

- `cov_step`: `k` covered, to the product's cut (`PCov`);
- `abandon_step`: `k` not covered, the flag `abandoned` set: `g_pow(k)` is `1` (`powOf_uncovered`);
- `ins_step`: the cache's insert of `g^k` (`cacheInsert_seg`), `g_note(k)` done (`PIns`);
- `pow_step`: the product again after the insert (`PPow`);
- `out_step`: `g^k` into R13 (`powOf_covered`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt covers_iff
  gNote_covered word_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Gh PF Stepped WP keptGh cut_rsp stepped_write
  stepped_keep stepped_withQ)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **`k`'s parts as the code forms them**: `kHi` and `kLo` are `k / 64` and `k % 64` under the
kit's ghosts. -/
structure KSyms [Kraken.Labels] (W : WCtx) (j : Nat) (kHi kLo : Sym) : Prop where
  hi : ∀ env : Env, Gh (px W) env.vars → kHi.eval env = BitVec.ofNat 64 (j / 64)
  lo : ∀ env : Env, Gh (px W) env.vars → kLo.eval env = BitVec.ofNat 64 (j % 64)

end

public section

variable [Host] {E : RunCfg} {k : Nat} {W : WCtx}

/-! ## The segment given up -/

/-- **The flag `abandoned` set**: memory changed on the footprint only at `264` of the segment,
which holds `1`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.abandon_foot {σ : RtState}
    {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64}
    {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 264#64) 1 p →
      d'.get? p = d.get? p) (h1 : d'.get? (sa + 264#64) = some 1) :
    SegHeld σ d' sa h s.abandon pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hseg : ∀ p, InRange sa segBytes p → Foot sa h s pg pgt ga n gh tb p := fun p hp ↦
    .inl ⟨_, List.mem_cons_self, hp⟩
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 264 ∨ 265 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (hseg p (inRange_of_off hnwS hk' hp))
      (not_both_off hnwS (o := o) (o' := 264) (k' := 1) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  refine H.scalars hk (fun p hp hsc ↦ hag p hp fun h' ↦ hsc ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hout 248 8 (by decide) (by decide)),
      WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      by simpa [SegMem.abandon] using wordAt1_of h1,
      WordAt.of_agree sc.nbump (hout 265 1 (by decide) (by decide))⟩
  have hb : sa + 264#64 = (sa + 248#64) + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc]; rfl
  rw [hb] at h'
  exact inRange_of_off hnw (by decide) h'

/-! ## The edges -/

omit [Host] in
theorem σCov_eq (kHi kLo gt : Sym) : σCov kHi kLo gt =
    [(59, .bin .add .W64 (.var 58) (.bin .mul .W64 kHi (.lit 8))),
      (60, .bin .add .W64 (.bin .add .W64 gt (.bin .mul .W64 kLo (.lit 8))) (.lit 136))] := rfl

omit [Host] in
theorem σCov_ge (kHi kLo gt : Sym) : ∀ q ∈ σCov kHi kLo gt, 59 ≤ q.1 ∧ q.1 ≤ 62 := by
  rw [σCov_eq]; simp

/-- The stride's and the first power's ghosts at a cover edge. -/
theorem cov_ghosts {j : Nat} {kHi kLo gt : Sym} (hK : KSyms W j kHi kLo) (hj : j < 2 ^ 32)
    {env : Env} (hg : Gh (px W) env.vars) (hgt : gt.eval env = W.c.ga) :
    gOf (σCov kHi kLo gt) env 59 = strideA W j ∧ gOf (σCov kHi kLo gt) env 60 = firstA W j := by
  have hw := wgh hg
  refine ⟨?_, ?_⟩
  · show (sv (σCov kHi kLo gt) 59).eval env = _
    rw [σCov_eq]
    simp only [sv, List.lookup, beq_self_eq_true, Option.getD_some]
    rw [stride_eval (hK.hi env hg) hj, show env.vars 58 = W.c.gh.strides from hw.sp]
  · show (sv (σCov kHi kLo gt) 60).eval env = _
    rw [σCov_eq]
    simp only [sv, List.lookup, show (60 == 59) = false from rfl, beq_self_eq_true,
      Option.getD_some]
    rw [first_eval (hK.lo env hg), hgt]

/-- The product's cut's aliases: the stride's and the first power's addresses its regions' bases. -/
theorem cov_aliases {j : Nat} {kHi kLo gt : Sym} (hK : KSyms W j kHi kLo) (hj : j < 2 ^ 32)
    {B : Cut2} (hBrs : B.rs = rsCov) {g' : Nat → BitVec 64} (hg' : Gh (px W) g')
    (h59 : g' 59 = strideA W j) (h60 : g' 60 = firstA W j) {d : MachineData}
    (hgt : gt.eval (B.envAt k g' d) = W.c.ga) :
    ∀ q ∈ covAliases kHi kLo gt, q.1.eval (B.envAt k g' d) =
      (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hreg := regions_rsCov' (k := k) hBrs hg' h59 h60 (d := d)
  have hg'' : Gh (px W) (B.envAt k g' d).vars := hg'
  intro q hq
  simp only [covAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · dsimp only
    rw [stride_eval (hK.hi _ hg'') hj, Env.base_eq (by rw [hreg]; rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (B.envAt k g' d).vars 58 = W.c.gh.strides from (wgh hg'').sp]
  · dsimp only
    rw [first_eval (hK.lo _ hg''), Env.base_eq (by rw [hreg]; rfl), hgt,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **`k` covered: to the product's cut** (from any cut over `rsW`, the walk writing at most
`a3`'s copy). -/
theorem cov_step (H : WPre W) {j : Nat} {kHi kLo : Sym} (hK : KSyms W j kHi kLo)
    (hj : j < 2 ^ 32) (hcv : W.s.mem.g.covers j = true) {A B : Cut2} (hArs : A.rs = rsW)
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (hBrs : B.rs = rsCov) (hBro : B.ro = [2, 3, 4, 5])
    (hBb : B.born = []) (hBbd : B.bounds = lkBound) (hBal : B.aliases = covAliases kHi kLo)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A (PF (px W) frW W.s fun _ ↦ True) g st)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σCov kHi kLo) A B 4 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered (σCov kHi kLo) [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 32 ≤ q.2.1 ∧ q.2.2 ≤ 40) : AtW k W B (PCov W j) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hA' : A.rs = rsW ++ [] := by rw [hArs, List.append_nil]
  have hg' := gh_over (k := k) (B := A) (σCov_ge kHi kLo (.ptr 2 0)) hg (d := st.data)
  have hgt : (Sym.ptr 2 0).eval (A.envAt k g st.data) = W.c.ga := by
    show (A.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
    rw [(base_rsW (k := k) hArs hg).2.2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨h59, h60⟩ := cov_ghosts hK hj hg hgt
  have hj64 : j / 64 < W.s.mem.g.strides.size := (covers_iff _ _).1 hcv
  refine ⟨_, cov_leaf H hBrs hBro hBb hBbd hA hm hpc hok hcov hj64 hg' h59 h60 ?_
    ⟨⟨hg', hm.df.trans hdf, stepped_lim H hA' hArsp hA hg hst rfl hm
      (FrameAddress.edgeOk2_lim hok) hlimF⟩, hcv, h59, h60⟩⟩
  rw [hBal]
  refine cov_aliases hK hj hBrs hg' h59 h60 ?_
  show (B.envAt k _ st'.data).base 2 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (by rw [regions_rsCov' (k := k) hBrs hg' h59 h60]; rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
theorem σOut_ge (v : Sym) : ∀ q ∈ σOut v, 59 ≤ q.1 ∧ q.1 ≤ 62 := by simp [σOut]

/-- The write's frame range lies in the frame. -/
theorem frIn (H : WPre W) : PutKit.FrIn (px W) frW :=
  PutKit.frIn_of (hframe H) fun q hq ↦ by
    simp only [frW, List.mem_singleton] at hq; subst hq; decide

/-- **`k` not covered: the segment gives up**, a leaf from a cut over `rsW` at `put`'s entry
(over `rsW`, no bounds), the walk writing the flag `abandoned` and at most `a3`'s copy; `g_pow(k)`
is `1`. -/
theorem abandon_step (H : WPre W) {j : Nat} (hcv : W.s.mem.g.covers j = false) {A B : Cut2}
    (hArs : A.rs = rsW) (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (hBrs : B.rs = rsW)
    (hBbd : B.bounds = []) (hBal : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A (PF (px W) frW W.s fun _ ↦ True) g st)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σOut (.lit 1)) A B 4 S (limAb ++ lim) = true)
    (hcov : (A.dirty ++ (limAb ++ lim)).all (covered (σOut (.lit 1)) [] A B) = true)
    (hab : findWrite 1 264 S.mem = some (.lit 1, 0))
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 32 ≤ q.2.1 ∧ q.2.2 ≤ 40) : AtW k W B (POut W j) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hA.p
  have HF := hframe H
  have hreg := regions_rsW' (k := k) hArs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).regions[1]? = some (W.c.sa, 272) := by rw [hreg]; rfl
  have hnwS : NoWrap W.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  -- The walk's writes: the flag, `a3`'s copy.
  have hY : ∀ p, InLim (A.envAt k g st.data) (limAb ++ lim) p →
      InRange (W.c.sa + 264#64) 1 p ∨
        (InRange (frameReg W.c.R).1 (frameReg W.c.R).2 p ∧ WP (px W) frW p) := by
    rintro p ⟨⟨r, lo, hi⟩, hq, b, sz, hb, h1, h2⟩
    rcases List.mem_append.1 hq with hq | hq
    · simp only [limAb, List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      rw [hb1] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      left
      have e : (W.c.sa + 264#64).toNat = W.c.sa.toNat + 264 :=
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 264) (by unfold NoWrap segBytes at hnwS; omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (show NoWrap _ 1 by
        unfold NoWrap segBytes at hnwS; unfold NoWrap; rw [e]; omega), e]
      omega
    · obtain ⟨hq0, hlo, hhi⟩ := hlimF _ hq
      dsimp only at hq0 hlo hhi h1 h2
      subst hq0
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (lim24_in H hlo hhi h1 h2)
  have h264seg : ∀ p, InRange (W.c.sa + 264#64) 1 p → InRange W.c.sa segBytes p := fun p hp ↦
    inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp
  have h1 : st'.data.dmem.get? (W.c.sa + 264#64) = some 1 := by
    have h := hm.bytesAt_write hb1 (o := 264) (n := 1) (v := .lit 1) (by decide)
      (fun i hi ↦ by interval_cases i; exact hab) 0 (by simp)
    rw [BitVec.add_zero] at h
    rw [show (264#64 : BitVec 64) = BitVec.ofNat 64 264 from rfl, h]
    simp only [List.getElem_map, List.getElem_range, Sym.eval]
    decide
  have hstep : Stepped (px W) frW W.s.abandon (fun _ ↦ True) st'.data := by
    refine stepped_write HF (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (cut_rsp (B := A) (rest := [(50, 648), (51, 16)]) (by rw [hArs]; rfl) hArsp hA hg) hk hW (fun p hp ↦ ?_) (fun σ3 h3 tb3 hs3 _ ↦ ⟨?_, trivial⟩)
      rfl rfl
    · rcases hY p hp with h | ⟨hf, hw⟩
      · exact ⟨.inl (h264seg p h), fun hf ↦ absurd (h264seg p h)
          (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap hnwS
            (H.frame.seg _ List.mem_cons_self) hf)⟩
      · exact ⟨.inr hf, fun _ ↦ hw⟩
    · refine hs3.held.abandon_foot hk (fun p hfoot h264 ↦ hW p fun hl ↦ ?_) h1
      rcases hY p hl with h | ⟨hf, -⟩
      · exact h264 h
      · exact PutKit.frame_not_foot (X := px W) HF hs3 hf hfoot
  have hg' := gh_over (k := k) (B := A) (σOut_ge (.lit 1)) hg (d := st.data)
  refine ⟨_, w_leaf H hBrs (.inl hBbd) hA hm hpc hok hcov hg' (fun q hq ↦ by
    rw [hBal] at hq; cases hq) ⟨⟨hg', hm.df.trans hdf, ?_⟩, ?_⟩⟩
  · rw [powOf_uncovered hcv]; exact hstep
  · rw [powOf_uncovered hcv]
    rfl

/-- **The cache's insert of `g^k`**: a call leaf from a product's cut (`PCov`) to the cut after
it (over `rsW`, the table's pointer the call's memory result, ghost 62), `g_note(k)` done, or a stop
entry in the insert. EDX is `k` (`hrdx`). -/
theorem ins_step (hF : E.Full) (hI : HIn E (pctx W)) (H : WPre W) (hcs : CacheSound W.s) (hCi : CacheInsertE E W.c.rt W.c.S) {j : Nat} (hj : j < 2 ^ 32)
    {A B : Cut2} (hArs : A.rs = rsCov) (hAd : A.dirty = dirtyW) (hAb : A.born = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (hBrs : B.rs = rsW) (hBbd : B.bounds = []) (hBal : B.aliases = insAlias)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A (PCov W j) g st)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    (hl : l = cacheInsertLabel)
    (hok : callOk2 [] [] resIns A B B.rs.length S limIns climIns [] = true)
    (hlim : writesWithin S limIns = true)
    (hcov : (A.dirty ++ limIns ++ climIns).all (covered [] (exOf [] resIns) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 192))
    {rdx : Sym} (hrdxS : S.reg .rdx = some rdx)
    (hrdx : ∀ env : Env, Gh (px W) env.vars → rdx.eval env = BitVec.ofNat 64 j)
    (hrsi : S.reg .rsi = some powT) :
    Eventually E.tr (fun st2 ↦ AtW k W B (PIns W j) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨⟨hg, hdf, hst⟩, hcv, h59, h60⟩ := hA.p
  have HF := hframe H
  subst hl
  have hj64 : j / 64 < W.s.mem.g.strides.size := (covers_iff _ _).1 hcv
  have hreg := regions_rsCov' (k := k) hArs hg h59 h60 (d := st.data)
  have hArs' : A.rs = PutKit.rs ++ [(50, 648), (51, 16), (59, 8), (60, 8)] := by rw [hArs]; rfl
  have hb1 : (A.envAt k g st.data).base 1 = W.c.sa := Env.base_eq (by rw [hreg]; rfl)
  -- The key and the exponent.
  obtain ⟨hl4, hl5⟩ := pow_words H hArs hAd hA hg hj64 h59 h60
  have hkey : ProverAsm.FieldE.kOf (reg st1.data .rsi) = W.s.mem.g.pow j := by
    rw [show reg st1.data .rsi = st1.data.regs.get64 .rsi from rfl, hm.regs .rsi _ hrsi, powT,
      ProverX64V3Clmul.Field.Inv.eval_mulT]
    show ProverAsm.FieldE.kOf (ProverAsm.FieldE.mul64 ((A.envAt k g st.data).load 4 0 8)
      ((A.envAt k g st.data).load 5 0 8)) = _
    rw [hl4, hl5]
    exact pow_eq (by rw [getElem!_pos W.s.mem.g.strides _ hj64]) rfl
  have he : ((reg st1.data .rdx).setWidth 32).toNat = j := by
    rw [show reg st1.data .rdx = st1.data.regs.get64 .rdx from rfl, hm.regs .rdx _ hrdxS,
      hrdx _ hg, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt hj
  have hnote : cacheNote W.s (cacheArgs st1.data).1 (cacheArgs st1.data).2 = W.s.gNote j := by
    rw [gNote_covered hcv, ← hkey, ← he]
    rfl
  refine (seg_callKeep hF hI (X := px W) (fr := frW) (P' := PIns W j) HF (frIn H) hArs' hAb hA hg hdf
    (fun r b n hb hr i hi ↦ ?_) hst (cut_rsp hArs' hArsp hA hg) rfl hm hpc hi hok hlim hcov hrsp
    (fun a ha ↦ ?_)
    (fun _ _ q hq ↦ by rw [hBbd] at hq; cases hq)
    (hspec := fun σ2 h2 tb2 m hP ↦ cacheInsert_segE hCi σ2 W.c.sa h2 W.s W.c.pg W.c.pgt W.c.ga
      W.c.n W.c.gh tb2 m hP)
    (fun σ2 h2 tb2 _ hpre hr he ↦ have hdi := ?_; ⟨⟨hpre, hdi⟩, hI.cacheInAt he (H.on.held.disj.1 _ List.mem_cons_self) hr hdi hpre.toSegOn rfl, hcs⟩)
    (fun σ2 h2 tb2 d2 _ hq ↦ ⟨_, _, hq, fun σ3 h3 tb3 hs3 _ hdf3 ↦ ?_⟩)).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · -- The regions from 2 on: the table, the lookup, the stride, the first power.
    obtain ⟨hwS, -⟩ := stride_facts H hj64
    obtain ⟨hwF, -⟩ := first_facts H j
    have hlk := H.on.consts.1 spillLabel spill_mem
    rw [hreg] at hb
    have hr6 : r < 6 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases r <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · exact H.on.held.mapped (W.c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self) i hi
    · show (W.m.dmem.get? _).isSome = true
      rw [hlk.1 i (by simp [Field.Inv.spillBytes]; omega)]; rfl
    · exact hwS.1 i hi
    · exact hwF.1 i hi
  · have hnwS : NoWrap W.c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 ha
    exact FrameAddress.inLim_of (b := W.c.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
      (by unfold segBytes at h2; omega)
  · show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 192 = _
    rw [hb1]
    rfl
  · -- After the call: the table's pointer (ghost 62), the kit's ghosts, `g_note(k)`.
    have hothers : ∀ j', j' ≠ 62 → gC [] [] resIns (A.envAt k g st.data) d2 j' = g j' :=
      fun j' hj' ↦ by
        simp only [gC, resIns, List.find?]
        rw [show (62 == j') = false from beq_false_of_ne (Ne.symm hj')]
        rfl
    have h62 : gC [] [] resIns (A.envAt k g st.data) d2 62 = W.c.ga := by
      simp only [gC, resIns, List.find?, beq_self_eq_true]
      have hw : WordAt d2.dmem (W.c.sa + 184#64) 8 W.c.ga.toNat := hs3.held.full.g
      rw [hb1, show BitVec.ofNat 64 184 = 184#64 from rfl, word_of_wordAt hw,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hg' : Gh (px W) (gC [] [] resIns (A.envAt k g st.data) d2) :=
      gh_keep hg fun j' hj' ↦ hothers j' (by
        rcases hj' with hj' | hj'
        · simp only [keptGh, List.mem_cons, List.not_mem_nil, or_false] at hj'; omega
        · omega)
    refine ⟨hg', fun q hq ↦ ?_, ⟨hg', hdf3, by rw [← hnote]; exact ⟨σ3, h3, tb3, hs3, trivial⟩⟩,
      hcv, h62⟩
    rw [hBal, insAlias, List.mem_singleton] at hq
    subst hq
    show gC [] [] resIns (A.envAt k g st.data) d2 62 = _ + BitVec.ofInt 64 0
    rw [h62, (base_rsW (k := k) hBrs hg').2.2.1, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]


/-- **The product again after the insert**: from the cut after the insert (`PIns`) to the
product's (`PPow`), the walk writing nothing. -/
theorem pow_step (H : WPre W) {j : Nat} {kHi kLo : Sym} (hK : KSyms W j kHi kLo)
    (hj : j < 2 ^ 32) {A B : Cut2} (hArs : A.rs = rsW) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    (hBrs : B.rs = rsCov) (hBro : B.ro = [2, 3, 4, 5]) (hBb : B.born = [])
    (hBbd : B.bounds = lkBound) (hBal : B.aliases = covAliases kHi kLo (.var 62) ++ insAlias)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A (PIns W j) g st)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 (σCov kHi kLo (.var 62)) A B 4 S [] = true)
    (hcov : A.dirty.all (covered (σCov kHi kLo (.var 62)) [] A B) = true) :
    AtW k W B (PPow W j) st' := by
  obtain ⟨⟨hg, hdf, hst⟩, hcv, h62⟩ := hA.p
  have hA' : A.rs = rsW ++ [] := by rw [hArs, List.append_nil]
  have hg' := gh_over (k := k) (B := A) (σCov_ge kHi kLo (.var 62)) hg (d := st.data)
  have h62' : gOf (σCov kHi kLo (.var 62)) (A.envAt k g st.data) 62 = W.c.ga := by
    rw [gOf_none (by rw [σCov_eq]; rfl)]; exact h62
  obtain ⟨h59, h60⟩ := cov_ghosts hK hj (env := A.envAt k g st.data) hg (gt := .var 62) h62
  have hj64 : j / 64 < W.s.mem.g.strides.size := (covers_iff _ _).1 hcv
  have hst' : Stepped (px W) frW (W.s.gNote j) (fun _ ↦ True) st'.data :=
    stepped_lim H hA' hArsp hA hg hst (keeps_gNote W.s j).own hm
      (FrameAddress.edgeOk2_lim hok) (fun _ h ↦ by cases h)
  refine ⟨_, cov_leaf H hBrs hBro hBb hBbd hA hm hpc
    (lim := []) hok (by simpa using hcov) hj64 hg' h59
    h60 ?_ ⟨⟨⟨hg', hm.df.trans hdf, hst'⟩, hcv, h62'⟩, h59, h60⟩⟩
  have hreg := regions_rsCov' (k := k) hBrs hg' h59 h60 (d := st'.data)
  rw [hBal]
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact cov_aliases hK hj hBrs hg' h59 h60 (gt := .var 62) (by exact h62') q hq
  · rw [insAlias, List.mem_singleton] at hq
    subst hq
    show gOf _ _ 62 = _ + BitVec.ofInt 64 0
    rw [h62', Env.base_eq (by rw [hreg]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

omit [Host] in
/-- A lane of `kOf x` is `x`. -/
theorem kOf_lane (x : BitVec 64) : (ProverAsm.FieldE.kOf x).lane.toBitVec = x := rfl

/-- **`g^k` into R13**: from the product's cut (`PPow`) to `put`'s entry (`POut`), the walk
writing nothing, R13 the product. -/
theorem out_step (H : WPre W) {j : Nat} {A B : Cut2} (hArs : A.rs = rsCov)
    (hAd : A.dirty = dirtyW) (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (hBrs : B.rs = rsW)
    (hBbd : B.bounds = []) (hBal : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A (PPow W j) g st)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 (σOut powT) A B 4 S [] = true)
    (hcov : A.dirty.all (covered (σOut powT) [] A B) = true) : AtW k W B (POut W j) st' := by
  obtain ⟨⟨⟨hg, hdf, hst⟩, hcv, -⟩, h59, h60⟩ := hA.p
  have hA' : A.rs = rsW ++ [(59, 8), (60, 8)] := hArs
  have hj64 : j / 64 < W.s.mem.g.strides.size := (covers_iff _ _).1 hcv
  have hg' := gh_over (k := k) (B := A) (σOut_ge powT) hg (d := st.data)
  obtain ⟨hl4, hl5⟩ := pow_words H hArs hAd hA hg hj64 h59 h60
  have hp1 : (powOf W.s j).1 = W.s.mem.g.pow j := congrArg Prod.fst (powOf_covered hcv)
  have hp2 : (powOf W.s j).2 = W.s.gNote j := congrArg Prod.snd (powOf_covered hcv)
  have h61 : gOf (σOut powT) (A.envAt k g st.data) 61 = (powOf W.s j).1.lane.toBitVec := by
    show powT.eval _ = _
    rw [powT, ProverX64V3Clmul.Field.Inv.eval_mulT, hp1]
    show ProverAsm.FieldE.mul64 ((A.envAt k g st.data).load 4 0 8)
      ((A.envAt k g st.data).load 5 0 8) = _
    rw [← pow_eq (W := W) (a := (A.envAt k g st.data).load 4 0 8)
      (b := (A.envAt k g st.data).load 5 0 8) (by rw [hl4, getElem!_pos W.s.mem.g.strides _ hj64])
      hl5, kOf_lane]
  have hst' : Stepped (px W) frW (W.s.gNote j) (fun _ ↦ True) st'.data :=
    stepped_lim H hA' hArsp hA hg hst (keeps_gNote W.s j).own hm
      (FrameAddress.edgeOk2_lim hok) (fun _ h ↦ by cases h)
  refine ⟨_, w_leaf H hBrs (.inl hBbd) hA hm hpc (lim := []) hok
    (by simpa using hcov) hg' (fun q hq ↦ by rw [hBal] at hq; cases hq)
    ⟨⟨hg', hm.df.trans hdf, hp2 ▸ hst'⟩, h61⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
