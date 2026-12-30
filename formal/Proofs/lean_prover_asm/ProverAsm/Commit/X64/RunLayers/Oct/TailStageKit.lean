module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailInv
public import ProverAsm.Commit.X64.RunLayers.Learn
public meta import ProverAsm.Commit.X64.RunLayers.Learn
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailCuts

/-!
# The radix-8 closure: a group's last lanes, the schedule's step

The cuts of the tail's schedule (`cT q`, tables `stg q`): their half-rows are lanes of the schedule after its first
butterflies, below `n` (`PTc q`); at the outputs `cO big` also, with `r ≥ 4` (`big`), the rows' first halves at lane
`c` (`PO`). The code tests each twiddle and skips its products when it is zero: `zTest`, sound by `zTest_ok`.

`altOk`: the Boolean for a leaf into cut `q'` that skips the twiddles `sk`. `tl_leaf`: such a leaf gives `q'`'s facts,
from the loads' cuts and from the schedule's. `stg_run`: the walk from a cut of the schedule.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **At the schedule's cut `q`**, group `i`, lane `c`: its half-rows, and its twiddles the code found zero. -/
def PTc [Host] (q S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (i c : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  TailG S a m0 s g d i c ∧ c < a.n ∧ a.shape.Rows m0.dmem d.dmem i c ∧
    LanesG a.shape m0.dmem i c a.n 200 g (laneL (stg q).Y (stg q).F) ∧ ∀ k ∈ (stg q).z, a.tws.getD k 0 = 0

/-- **At the schedule's cut `q`.** -/
def PT [Host] (q S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i c, PTc q S a m0 s i c g d

/-- **The outputs** (`cO big`): `big` when `r ≥ 4`, then the rows' first halves at lane `c`. -/
def PO [Host] (S : Nat) (a : OctArgs) (m0 : MachineData) (s big : Bool) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ i c, PTc 11 S a m0 s i c g d ∧ (big = true ↔ c + 4 ≤ a.n) ∧ (big = true → ChunkG a g i c)

/-- **The edge into the schedule's cut `q`**: its half-rows' words, with `big` the rows' first halves at lane `c`. -/
def tlσ (big : Bool) (q : Nat) (Sy : SState) : List (Nat × Sym) :=
  laneσ (stg q).Y (stg q).F Sy ++ if big then chσ else []

/-- **The leaves from the schedule's cut `q`**: the next cut and the twiddles whose products the leaf skips. -/
def nxt : Nat → List (Nat × List Nat)
  | 0 => [(1, [])]
  | 1 => [(2, [])]
  | 2 => [(3, [1]), (3, [])]
  | 3 => [(4, [2]), (5, [2]), (4, []), (5, [])]
  | 4 => [(6, []), (7, [])]
  | 5 => [(6, [3]), (7, [3])]
  | 6 => [(8, []), (9, [])]
  | 7 => [(8, [4]), (9, [4])]
  | 8 => [(10, [])]
  | 9 => [(10, [5])]
  | _ => [(11, [6]), (11, [])]

/-- **A leaf into the schedule's cut `alt.1`** that skips the products by the twiddles `alt.2`: the leaf's tests or the
cut's facts (`zA`) find these and the new cut's `z` zero; the new half-rows are the butterflies' of the old words `src`
of the entries `LA`. -/
def altOk (w big : Bool) (A : Cut2) (LA : List (Nat × Nat × Nat)) (src : Nat → Nat → Nat → Nat → Sym)
    (zA : List Nat) (alt : Nat × List Nat) (lf : Leaf) : Bool :=
  lf.stop == .at (stg alt.1).i && alt.2.all (fun k => zTest k lf.conds || zA.contains k) &&
    (stg alt.1).z.all (fun k => zTest k lf.conds || zA.contains k) &&
    edgeOkF 18 (tlσ big alt.1 lf.S) A (cTb w big alt.1) 14 lf.S frL &&
    (frD ++ frL).all (covered (tlσ big alt.1 lf.S) [] A (cTb w big alt.1)) &&
    (laneL (stg alt.1).Y (stg alt.1).F).all
      (entryOk 200 radix8Schedule 8 LA src (tlσ big alt.1 lf.S) twS (fk alt.2))

section
variable [Kraken.Labels]

/-- **A leaf whose tests find twiddle `k` zero**: its word is zero. -/
theorem zTest_ok {E : Env} {cs : List (SBool × Bool)} {k : Nat} (hz : zTest k cs = true)
    (hc : CondsOk E cs) : k < 7 ∧ (twS k).eval E = 0 := by
  simp only [zTest, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨hk, hz⟩ := hz
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hz
  have hv : p.1.eval E = p.2 := mem_of_allOf hc hp
  have ht : (tstS k).eval E = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hpe
    rcases hpe with rfl | rfl
    · exact hv
    · exact not_false hv
  refine ⟨hk, ?_⟩
  have hand : ∀ x : BitVec 64,
      CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true → x = 0 :=
    fun x hx => (and_zero _ hx).mpr rfl
  interval_cases k
  · exact hand (E.vars 30) ht
  · exact hand (E.vars 31) ht
  · exact xor_zero (x := E.vars 50) (y := E.vars 31) ht
  · exact hand (E.vars 32) ht
  · exact xor_zero (x := E.vars 51) (y := E.vars 32) ht
  · exact xor_zero (x := E.vars 52) (y := E.vars 32) ht
  · exact xor_zero (x := ce0S.eval E) (y := E.vars 52) ht

end

/-- An edge's word for a ghost its first part does not set. -/
theorem sv_append {σ σ' : List (Nat × Sym)} {j : Nat} (hσ : ∀ q ∈ σ, q.1 ≠ j) : sv (σ ++ σ') j = sv σ' j := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    have h1 := hσ q List.mem_cons_self
    have h2 := ih fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold sv at h2 ⊢
    simp only [List.cons_append, List.lookup, show (j == q.1) = false from beq_false_of_ne (Ne.symm h1)]
    exact h2

theorem chσ_keys : ∀ q ∈ chσ, 94 ≤ q.1 ∧ q.1 < 110 := by decide +kernel
theorem sv_chσ : ∀ j < 8, sv chσ (94 + j) = a8 (60 + j) := by decide +kernel

/-- The ghosts of the edge into a cut of the schedule. -/
theorem tlσ_keys {big : Bool} {q : Nat} {Sy : SState} :
    ∀ p ∈ tlσ big q Sy, (94 ≤ p.1 ∧ p.1 < 110) ∨ 200 ≤ p.1 := fun p hp => by
  rcases List.mem_append.mp hp with hp | hp
  · exact .inr (laneσ_keys p hp)
  · cases big with
    | false => simp at hp
    | true => exact .inl (chσ_keys p hp)

/-- With `big` it sets the rows' first halves at lane `c`. -/
theorem tlσ_ch {q : Nat} {Sy : SState} : ∀ j < 8, sv (tlσ true q Sy) (94 + j) = a8 (60 + j) := fun j hj =>
  (sv_append fun p hp => by have := laneσ_keys p hp; omega).trans (sv_chσ j hj)

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **A leaf into a cut of the schedule**, from a cut whose first regions are `R14`'s and whose words `src` are lanes of
the schedule. -/
theorem tl_leaf (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {s w big : Bool}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hcn : c < a.n)
    (hrows : a.shape.Rows m0.dmem st.data.dmem i c) {L : List (Nat × Nat)}
    (hR : A.regions g = R14 a m0 ++ L.map fun p => (g p.1, p.2))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x)
    {LA : List (Nat × Nat × Nat)} {src : Nat → Nat → Nat → Nat → Sym}
    (hLA : LanesAt a.shape m0.dmem i c a.n src (A.envAt k g st.data) LA) {zA : List Nat}
    (hzA : ∀ k ∈ zA, a.tws.getD k 0 = 0) (hbig : big = true → c + 4 ≤ a.n) {alt : Nat × List Nat} {lf : Leaf}
    (hok : altOk w big A LA src zA alt lf = true) (hm : Match (A.envAt k g st.data) lf.S st'.data)
    (hcs : CondsOk (A.envAt k g st.data) lf.conds) (hpc : lf.stop.Ok (A.envAt k g st.data) k st') :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cTb w big alt.1)
      (fun g' d => PTc alt.1 S a m0 s i c g' d ∧ (big = true → ChunkG a g' i c)) g' st' ∧ g' 57 = g 57 := by
  obtain ⟨hb, hG⟩ := ht.base
  have hP := ht.1
  have hL := ht.2.2.2.2.1
  let E := A.envAt k g st.data
  have hscr := frames_scr (R := R14 a m0) (E := E) h hS rfl rfl hR (lim := frL) (by decide)
  simp only [altOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨hst, hsk, hzB, hedge, hcov, hlan⟩ := hok
  rw [hst] at hpc
  have hzero : ∀ k, (zTest k lf.conds || zA.contains k) = true → a.tws.getD k 0 = 0 := fun k hk => by
    rcases (Bool.or_eq_true _ _).mp hk with hk | hk
    · obtain ⟨h7, h0⟩ := zTest_ok hk hcs
      exact tw_zero (twS_val h hP rfl k h7) h0
    · exact hzA k (List.contains_iff_mem.mp hk)
  have hz : ∀ k, fk alt.2 k = false → a.shape.tws.getD k 0 = 0 := fun k hk =>
    hzero k (List.all_eq_true.mp hsk k (List.contains_iff_mem.mp (by simpa [fk] using hk)))
  have hlow : ∀ j < 94, gOf (tlσ big alt.1 lf.S) E j = g j := fun j hj => gOf_below hj fun q hq => by
    have := tlσ_keys q hq
    omega
  have hcov' : ∀ x, InLim E (A.dirty ++ frL) x →
      InLim ((cTb w big alt.1).envAt k (gOf (tlσ big alt.1 lf.S) E) st'.data) (cTb w big alt.1).dirty x ∨
        InRange a.blk (8 * a.be) x := fun x hx => by
    rcases inLim_append.mp hx with hx | hx
    · exact (hd x hx).imp_left fun hx => covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inl hx))
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inr hx)))
  have hch : big = true → ChunkG a (gOf (tlσ big alt.1 lf.S) E) i c := fun hb1 j hj => by
    subst hb1
    show (sv (tlσ true alt.1 lf.S) (94 + j)).eval E = _
    rw [tlσ_ch j hj]
    exact a8_eval (hL.2.1 j hj) hL.2.2.1
  have hQ : OctBase S a m0 st'.data →
      (PTc alt.1 S a m0 s i c (gOf (tlσ big alt.1 lf.S) E) st'.data ∧
        (big = true → ChunkG a (gOf (tlσ big alt.1 lf.S) E) i c)) ∧ gOf (tlσ big alt.1 lf.S) E 57 = g 57 := fun hb' =>
    ⟨⟨⟨ht.keep rfl tlσ_keys hb', hcn, rows_of_scr h hA.wf hm (writes_of_edgeOkF hedge) hscr hrows,
      lanes_step hLA (fun k _ => twS_all h hP rfl k) hz rfl rfl hlan,
      fun k hk => hzero k (List.all_eq_true.mp hzB k hk)⟩, hch⟩, hlow 57 (by omega)⟩
  cases big with
  | false =>
    exact At2.split' (to_rs14 h hS hA hb hG hm hpc hedge (fun x hx => .inr (hscr x hx)) hcov' (List.append_nil _) rfl
      (List.append_nil _) (fun j hj => hlow j (by omega)) (Q := fun g' d => (PTc alt.1 S a m0 s i c g' d ∧
        (false = true → ChunkG a g' i c)) ∧ g' 57 = g 57) hQ)
  | true =>
    exact At2.split' (to_lp h hS hA hb hG hm hpc hedge (X := ldX false) (Y := ldY false)
      (fun x hx => .inr (hscr x hx)) hcov' rfl rfl rfl (fun j hj => hlow j (by omega))
      (Q := fun g' d => (PTc alt.1 S a m0 s i c g' d ∧ (true = true → ChunkG a g' i c)) ∧ g' 57 = g 57)
      fun hb' hR' => ⟨fresh_ld h hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl hR' rfl (List.append_nil _).symm ht.2.1
        (hbig rfl) (hch rfl) (fun h => nomatch h),
        al_ld (s := false) (s' := s) rfl (hL.of_low hlow) (fun h => nomatch h) (hch rfl) (fun h => nomatch h),
        hQ hb'⟩)

omit [Host] in
/-- Without a source, group `i`'s rows do not name the source's words. -/
theorem LaneG.of_none {g g' : Nat → BitVec 64} {i c : Nat} (hL : LaneG a g false i c)
    (he : ∀ j, j < 79 ∨ 93 ≤ j → g' j = g j) : LaneG a g' false i c := by
  obtain ⟨h57, hrow, h76, hs⟩ := hL
  refine ⟨h57.of_eq fun j _ => he j (by omega), fun j hj => (he _ (by omega)).trans (hrow j hj),
    (he 76 (by omega)).trans h76, ?_⟩
  revert hs
  cases a.src with
  | none => exact fun ⟨h1, h2, h3⟩ => ⟨h1, (he 59 (by omega)).trans h2, (he 93 (by omega)).trans h3⟩
  | some q => exact fun hs => absurd hs.1 (by decide)

omit [Host] in
theorem srcGh_keys : ∀ w ∈ srcGh, 79 ≤ w.2.2 ∧ w.2.2 < 93 := by decide +kernel

omit [Host] in
/-- **The schedule's cuts name the source's words in each case**: these are free ghosts of the cut that does not. -/
theorem cT_learn : ∀ q < 11, learnOk (cTb false false q) srcGh = true ∧
    (cT q).words.all (fun w => (srcGh.foldl learn (cTb false false q)).words.contains w) = true := by
  heavy_decide

omit [Host] in
theorem learn_words (c : Cut2) : ∀ ws : List (Nat × Nat × Nat),
    { ws.foldl learn c with words := c.words } = c := fun ws => by
  induction ws generalizing c with
  | nil => rfl
  | cons w ws ih =>
    have h := ih (learn c w)
    show { ws.foldl learn (learn c w) with words := c.words } = c
    have e : { ws.foldl learn (learn c w) with words := c.words } =
        { { ws.foldl learn (learn c w) with words := (learn c w).words } with words := c.words } := rfl
    rw [e, h]
    rfl

/-- **From the loads into the schedule**: at a cut of the schedule with or without a source, the machine is at the cut
that both share. -/
theorem to_cT {s : Bool} {q : Nat} (hq : q < 11) {i c : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cTb s false q) (PTc q S a m0 s i c) g st) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cT q) (PTc q S a m0 s i c) g' st ∧ g' 57 = g 57 := by
  cases s with
  | true => exact ⟨g, hA, rfl⟩
  | false =>
    obtain ⟨hok, hw⟩ := cT_learn q hq
    obtain ⟨g', h1, h2⟩ := At2.learnAll (fun _ _ _ => Iff.rfl) srcGh hA hok fun g' hg' => by
      have he : ∀ j, j < 79 ∨ 93 ≤ j → g' j = g j := fun j hj => hg' j fun w hw e => by
        have := srcGh_keys w hw
        omega
      obtain ⟨ht, hcn, hrows, hl, hz⟩ := hA.p
      have hb := ht.base.1
      obtain ⟨hP, hi, hc, hnc, hL, hv⟩ := ht
      refine ⟨⟨hP.of_low (fun j hj => he j (by omega)) hb, hi, hc, hnc, hL.of_none he, fun j x hx => ?_⟩, hcn, hrows,
        fun e h t ht hn => ?_, hz⟩
      · have hj := tA_dom hx
        simp only [tD, List.mem_cons, List.not_mem_nil, or_false] at hj
        rw [he j (by omega)]
        exact hv j x hx
      · refine Eq.trans ?_ (hl e h t ht hn)
        unfold kg
        rw [he _ (.inr (by unfold gh; omega))]
    refine ⟨g', ?_, h2 57 fun w hw e => by have := srcGh_keys w hw; omega⟩
    have h3 := At2.withWords h1 (ws := (cT q).words) fun w h => List.contains_iff_mem.mp (List.all_eq_true.mp hw w h)
    have e : { srcGh.foldl learn (cTb false false q) with words := (cT q).words } = cT q := by
      have := learn_words (cTb false false q) srcGh
      show { { srcGh.foldl learn (cTb false false q) with words := (cTb false false q).words } with
        words := (cT q).words } = _
      rw [this]
      rfl
    rwa [e] at h3

/-- **The schedule's walk from its cut `q`**, its leaves checked by `altOk`. -/
theorem stg_run {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (C : OConf tr Rd Wr S a m0) (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s big : Bool} {q : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cT q) P g st) {i c : Nat} (hP : PTc q S a m0 s i c g st.data)
    (hbig : big = true → c + 4 ≤ a.n) {cs : List Nat} {lv : List Leaf}
    (hw : run code jt cs (cT q).i (cT q).S = some lv) {alts : List (Nat × List Nat)}
    (hchk : lv.all (fun lf => retB (cT q) lf.stop && (false || alts.any fun al =>
      altOk true big (cT q) (laneL (stg q).Y (stg q).F) (ghS 200) (stg q).z al lf)) = true) :
    Eventually tr (fun st' => ∃ al ∈ alts, ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cTb true big al.1)
      (fun g' d => PTc al.1 S a m0 s i c g' d ∧ (big = true → ChunkG a g' i c)) g' st' ∧ g' 57 = g 57) st := by
  obtain ⟨ht, hcn, hrows, hl, hz⟩ := hP
  have hrs : (cT q).rs = rs14 := List.append_nil _
  obtain ⟨hR, -, -⟩ := regs14 h hS hrs hA ht.base.2
  refine At2.walkT C.lift hp hA (in14A C h hS hA hrs ht.base.2 roB_lo) hw (dead := fun _ => false) hchk
    (fun _ _ hf => (Bool.false_ne_true hf).elim) fun lf _ hlv st' ⟨hm, hcs, hpc⟩ => ?_
  obtain ⟨al, hal, hok⟩ := List.any_eq_true.mp hlv
  exact .done _ ⟨al, hal, tl_leaf h hS hA ht hcn hrows hR (fun x hx => .inl hx) hl.at hz hbig hok hm hcs hpc⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
