module

public import ProverAsm.Layout.FillJob.Block.Set.Row
public import ProverAsm.Layout.FillJob.Block.Run

/-!
# `SET`'s block closure: the five sites

`SET`'s sites (`sites`) through the generic kit (`Block.SiteSteps`): their cuts have the shared layout (`gC_cut`,
`cC_cut`, `rC_cut`, `loC_cut`), site `s`'s index at its cuts is `(idxOf s).2` (`setIx`). The edge from site `s`'s
value
sets it and, but before site 3, the next site's index, a field of the row (`nlOf`); site `s + 1`'s row facts follow
(`next_tf`).

- `op_step`: from the `Op`'s tag check, a stop for a tag not `SET`'s, or site 1's start;
- `gC_next`, `rC_next`, `loC_next`: from site `s ≤ 4`'s value to site `s + 1`'s start;
- `cC_step`: past the `Once` word, at each site;
- `gC5_step`, `rC5_step`, `loC5_step`: from site 5's value, the row's eight values stored, to the end or the next
  row's
  head (`Block.row_end`).
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (runRows setRow setRowOf)

@[expose] public section

/-- What an edge from site `s`'s value `v` sets: the value; but before site 3, the next site's index (ghost 38). -/
def nlOf (s : Nat) (v : Sym) : List (Nat × Sym) :=
  (valG s, v) :: (if s + 1 = 3 then [] else [(38, idxL (s + 1))])

/-- What such an edge keeps of `TF`'s ghosts. -/
def kpOf (s : Nat) : List Nat := tfKeep.filter fun x => x != valG s && x != 38

theorem tfKeep_45 : ∀ x ∈ tfKeep, x ≠ 44 ∧ x ≠ 45 := by decide

theorem getD_of_lt {α : Type} [Inhabited α] {a : Array α} {i : Nat} (h : i < a.size) : a.getD i default = a[i] := by
  simp [Array.getD, h]

/-! ## The sites' cuts -/

theorem gC_cut (s : Nat) : GCut shape (gC s) (idxOf s).2 := ⟨rfl, rfl, rfl, rfl⟩

theorem cC_cut (s : Nat) : CCut shape (cC s) (idxOf s).2 := ⟨rfl, rfl, rfl, rfl⟩

theorem rC_cut (s : Nat) : RCut shape (rC s) := ⟨rfl, rfl, rfl, rfl⟩

theorem loC_cut (s : Nat) : LoCut shape (loC s) := ⟨rfl, rfl, rfl, rfl⟩

section
variable [Kraken.Labels] {B : Blk}

omit [Kraken.Labels] in
/-- **Every site's index is below `2^32`**: a field of the row, or the `Op`'s offset. -/
theorem tf_x_lt {j s : Nat} {g : Nat → BitVec 64} {d : MachineData} (hT : TF B j s g d) (n : Nat) :
    xOf B j n < 2 ^ 32 := by
  obtain ⟨-, hra, -, -, ho, -⟩ := hT
  have hsr := hra.1
  unfold xOf
  split
  · exact wordAt4_lt hsr.1
  · exact wordAt4_lt hsr.2.1
  · exact ho
  · exact wordAt4_lt hsr.2.2.1
  · exact wordAt4_lt hsr.2.2.2

/-- **Site `s`'s index at its cuts**: `o` at site 3, else ghost 38. -/
theorem idxOf_eval {j s : Nat} {g : Nat → BitVec 64} {d : MachineData} (E : Env) (hT : TF B j s g d)
    (hE : E.vars = g) : (idxOf s).2.eval E = BitVec.ofNat 64 (xOf B j s) := by
  obtain ⟨-, -, -, g28, -, -, -, -, -, g38⟩ := hT
  unfold idxOf
  split
  · show E.vars 28 = _
    rw [hE]
    exact g28
  · show E.vars 38 = _
    rw [hE]
    exact g38 ‹_›

/-- **`SET`'s sites' indices.** -/
def setIx : SiteIx shape sites where
  idx := fun s => (idxOf s).2
  idx_eval := fun E _ hT hE => idxOf_eval E hT hE
  row90 := fun hT => hT.1
  x_lt := fun _ hT n => tf_x_lt hT n

/-- **Site `s + 1`'s row facts** from site `s`'s (`1 ≤ s ≤ 4`), its value `v`, and the next index but at site 3. -/
theorem next_tf {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4) {v : Sym} {E : Env} {g : Nat → BitVec 64} {d : MachineData}
    {Q : Nat → Prop} :
    NextTF sites B s (fun j => TF B j s g d ∧ Q j ∧ v.eval E = kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
      (idxL (s + 1)).eval E = BitVec.ofNat 64 (xOf B j (s + 1))) (kpOf s) (nlOf s v) E g d := by
  rintro j ⟨hT, -, hv, h38⟩ g' d' hk hn hrd
  obtain ⟨g90, hra, hop, g28, ho, g29, g30, g31, hvals, -⟩ := hT
  have e : ∀ x ∈ tfKeep, x ≠ valG s → x ≠ 38 → g' x = g x := fun x hx h1 h2 =>
    hk x (List.mem_filter.mpr ⟨hx, by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨h1, h2⟩⟩)
  have e' : ∀ x ∈ tfKeep, x < 32 ∨ 38 < x → g' x = g x := fun x hx h =>
    e x hx (by simp only [valG]; omega) (by omega)
  refine ⟨by rw [e' 90 (by decide) (by omega), e' 23 (by decide) (by omega)]; exact g90,
    by rw [e' 23 (by decide) (by omega)]; exact rowAt_agree hra hrd, hop, (e' 28 (by decide) (by omega)).trans g28, ho,
    (e' 29 (by decide) (by omega)).trans g29, (e' 30 (by decide) (by omega)).trans g30,
    (e' 31 (by decide) (by omega)).trans g31, fun s' hs' hs1 => ?_, fun h => ?_⟩
  · rcases Nat.lt_or_ge s' s with hlt | hge
    · rw [e _ (valG_mem hs1 (by omega)) (by simp only [valG]; omega) (by simp only [valG]; omega)]
      exact hvals s' (by omega) hs1
    · obtain rfl : s' = s := by omega
      rw [hn (valG s', v) (List.mem_cons_self ..)]
      exact hv
  · rw [hn (38, idxL (s + 1)) (by simp [nlOf, h])]
    exact h38

end

section
variable [Host] {k : Nat} {B : Blk} {g : Nat → BitVec 64} {st : MachineState}

/-- **Site `n`'s index as the walks test it**, `1 ≤ n`, at a cut whose region 6 is the row. -/
theorem idxL_eval {c : Cut2} {l : List (Nat × Nat)} (hrs : c.rs = Block.baseRs shape.fs shape.sz ++ (23,
    shape.rowSz) :: l)
    {j s : Nat} {d : MachineData} (hT : TF B j s g d) {n : Nat} (h1 : 1 ≤ n) :
    (idxL n).eval (c.envAt k g d) = BitVec.ofNat 64 (xOf B j n) := by
  obtain ⟨-, hra, -, g28, -⟩ := hT
  have hsr := hra.1
  have w : ∀ {o v : Nat}, WordAt d.dmem (g 23 + BitVec.ofNat 64 o) 4 v →
      (c.envAt k g d).load 6 o 4 = BitVec.ofNat 64 v := fun h =>
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by rw [base6 hrs]; exact h)
  match n, h1 with
  | 1, _ => exact w (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsr.1)
  | 2, _ => exact w hsr.2.1
  | 3, _ => exact g28
  | 4, _ => exact w hsr.2.2.1
  | n + 5, _ => exact w hsr.2.2.2

/-! ## The `Op`'s tag check -/

/-- **From the `Op`'s tag check**: a stop for a tag not `SET`'s, or site 1's start. -/
theorem op_step (hst : B.Stops) (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) (hA : AtC shape B k opC
    (AtOp B) g st) :
    Eventually (B.tr shape) (fun st' => B.Stp st' ∨ SiteIn shape sites B k 1 (gC 1) (cC 1) g st') st := by
  obtain ⟨hgh, hcom, j, hrow, hra, e90, e38, -, hpcl, hop, -⟩ := hA.p
  have hc : shape.IsCut opC = true := by decide
  obtain ⟨e2, e3⟩ := by simpa only [Bool.and_eq_true] using wOp_edges
  obtain ⟨⟨⟨-, -⟩, f2⟩, f3⟩ := by simpa only [Bool.and_eq_true] using wOp_frame
  set E := opC.envAt k g st.data with hE
  obtain ⟨gb, -, hl48, hlen, -⟩ := gpow_cut hpre hS8 hc hA hgh.2.2.1
  have hon := once_cut (k := k) hpre hS8 hc hgh.2.2.2.2 hcom
  have hx32 : xOf B j 1 < 2 ^ 32 := wordAt4_lt hra.1.1
  have hcnd : (leS (.load 3 48 8) (.var 38)).eval E = decide (B.a.gpow.size ≤ xOf B j 1) :=
    leCond_eval hl48 e38 hlen (by omega)
  -- the tag `SET`'s: site 1's row facts
  have hT : ∀ {σ : List (Nat × Sym)}, svKeep σ [23, 38, 90] = true →
      svIs σ [(28, .load 7 4 4), (29, .load 7 8 8), (30, .load 7 16 8), (31, .load 7 24 8)] = true →
      (SBool.not (.cmp .eq .W8 (.load 7 0 1) (.lit 2))).eval E = false → ∀ d' : MachineData,
      (∀ q, B.a.reads q → d'.dmem.get? q = st.data.dmem.get? q) → TF B j 1 (gOf σ E) d' := by
    intro σ hk his ht d' hrd
    have hopE : OpAt E.mem0 (E.base 7) B.a.prog[(row B j).pc] := hop
    obtain ⟨o, kk, hok⟩ := OpAt.set_of_tag hopE (by simpa only [SBool.eval, Sym.eval, Bool.not_eq_false'] using ht)
    have hop' : OpAt E.mem0 (E.base 7) (.set o kk) := hok ▸ hopE
    have hgd : B.a.prog.getD (row B j).pc default = .set o kk := by
      rw [← hok]; exact getD_of_lt hpcl
    have hops : ops B j = (o, kk) := by simp only [ops, hgd]
    have e : ∀ x ∈ [23, 38, 90], gOf σ E x = g x := fun x hx => gOf_svKeep hk hx
    refine ⟨by rw [e 90 (by decide), e 23 (by decide)]; exact e90,
      by rw [e 23 (by decide)]; exact rowAt_agree hra hrd, by rw [hops]; exact hgd, ?_, ?_, ?_, ?_, ?_,
      fun s' hs' h1 => absurd hs' (by omega), fun _ => (e 38 (by decide)).trans e38⟩ <;> rw [hops]
    · exact (gOf_svIs (e := .load 7 4 4) his (by simp)).trans (OpAt.load_set_o hop')
    · exact wordAt4_lt hop'.2.2.2.1
    · exact (gOf_svIs (e := .load 7 8 8) his (by simp)).trans (OpAt.load_set_limb hop' 0)
    · exact (gOf_svIs (e := .load 7 16 8) his (by simp)).trans (OpAt.load_set_limb hop' 1)
    · exact (gOf_svIs (e := .load 7 24 8) his (by simp)).trans (OpAt.load_set_limb hop' 2)
  have hin : B.start + j < fillRows .set B.a.trace := by
    have h1 := hrow.2.1
    have h2 : B.cnt shape ≤ fillRows .set B.a.trace - B.start := Nat.min_le_right _ _
    omega
  refine At2.walkR (B.lift shape) hp hA (cut_in hpre hS8 hc hA) (cuts := cuts) (jt := jumpTable code) wOp
    ⟨trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st' h => (panic_leaf hst hpre hS8 hc hA h.1 wOp_stops (stop_site hp (by decide)) h.2.2 fun hf => by
        obtain ⟨o, kk, he⟩ := (hf .set _ hin).2
        have hopE : OpAt E.mem0 (E.base 7) B.a.prog[(row B j).pc] := hop
        have ht := h.2.1.1
        have hw := ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf E 7 0 (n := 1) (by decide)
        rw [show E.base 7 + BitVec.ofNat 64 0 = E.base 7 from BitVec.add_zero _, OpAt.tag hopE, ← getD_of_lt hpcl,
          show B.a.prog.getD (row B j).pc default = _ from he] at hw
        have hw' : E.load 7 0 1 = BitVec.ofNat 64 2 := BitVec.eq_of_toNat_eq (by rw [hw]; rfl)
        simp only [SBool.eval, Sym.eval] at ht
        rw [hw'] at ht
        exact absurd ht (by decide)).monoR fun _ h => .inl h,
      fun _ ⟨_, ⟨c1, _⟩, _⟩ => absurd (c1.symm.trans hon) (by decide), fun st' ⟨hm, ⟨_, c2, c3, _⟩, hpc⟩ => ?_,
      fun st' ⟨hm, ⟨c2, c3, _⟩, hpc⟩ => ?_, trivial⟩
  · -- past the `Once` word
    have h40 := tIs_of (E := E) (σ := σOp_2) (by decide +kernel)
    exact .done _ (.inr ⟨_, .inr (next_c setIx hpre hS8 hc (cC_cut 1) hA hgh hcom hrow hm hpc e2 le_rfl f2
      (by decide +kernel) h40.1 h40.2 (of_decide_eq_true (hcnd.symm.trans c2))
      (hT (by decide +kernel) (by decide +kernel) c3 _)), rfl⟩)
  · -- `gpow[pc]`'s load
    exact .done _ (.inr ⟨_, .inl (next_g setIx hpre hS8 hc le_rfl (gC_cut 1) hA hgh hcom hrow hm hpc e3 f3
      (by decide +kernel) (nx := .var 38) (L := .load 3 48 8)
      (by show svIs σOp_3 (gIs (.var 38) (.load 3 48 8) false) = true; decide +kernel) e38 hl48
      (Nat.lt_of_not_le (of_decide_eq_false (hcnd.symm.trans c2)))
      (hT (by decide +kernel) (by decide +kernel) c3 _)), rfl⟩)

/-! ## From a site's value to the next site -/

/-- **From a cut with site `s`'s value `v`, `gpow`'s length `L` tested `≤`** (`1 ≤ s ≤ 4`): site `s + 1`'s start. -/
theorem vA_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4)
    {A : Cut2} (hc : shape.IsCut A = true) {il : Label} {ri : Nat} (hret : A.ret = ri)
    {l : List (Nat × Nat)} (hrs : A.rs = Block.baseRs shape.fs shape.sz ++ (23, shape.rowSz) :: l) {ph : Nat}
        {v L : Sym}
    {jt : List (Nat × Nat)} {cs : List Nat} {S0 S1 S2 : SState} {σ1 σ2 : List (Nat × Sym)}
    (hw : run code jt cs A.i A.S = some
      [⟨[(onceS, true), (leS L (idxL (s + 1)), true)], S0, .call il ri⟩,
        ⟨[(onceS, false), (leS L (idxL (s + 1)), true)], S1, .at (cC (s + 1)).i⟩,
        ⟨[(leS L (idxL (s + 1)), false)], S2, .at (gC (s + 1)).i⟩])
    (he : (edgeOk2 σ1 A (cC (s + 1)) 7 S1 dirtyAll && edgeOk2 σ2 A (gC (s + 1)) 7 S2 dirtyAll) = true)
    (hf : (frameOk true S0 && frameOk true S1 && frameOk true S2) = true)
    (hk : (svKeep σ1 (rowKeep ++ kpOf s) && svKeep σ2 (rowKeep ++ kpOf s)) = true)
    (his : (svIs σ1 (nlOf s v ++ tIs) && svIs σ2 (nlOf s v ++ gIs (idxL (s + 1)) L (s + 1 == 5))) = true)
    (hA : AtC shape B k A (AtSite shape sites B s ph) g st)
    (hv : ∀ j, Gh shape B g → Com shape B st.data → TF B j s g st.data →
      PhaseF B (xOf B j s) (s == 5) ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
        L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size) :
    Eventually (B.tr shape) (fun st' => B.Stp st' ∨
      SiteIn shape sites B k (s + 1) (gC (s + 1)) (cC (s + 1)) g st') st := by
  obtain ⟨hgh, hcom, j, hrow, hT, hph⟩ := hA.p
  have hv' := hv j hgh hcom hT hph
  simp only [Bool.and_eq_true] at hf
  exact gA_step setIx hp hpre hS8 hc hret (gC_cut (s + 1)) (cC_cut (s + 1)) hw he
    (by rw [Bool.and_eq_true]; exact ⟨hf.1.2, hf.2⟩) hk his hA
    (R := fun j => TF B j s g st.data ∧ PhaseF B (xOf B j s) (s == 5) ph g st.data ∧
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
      (idxL (s + 1)).eval (A.envAt k g st.data) = BitVec.ofNat 64 (xOf B j (s + 1)))
    ⟨hgh, hcom, j, hrow, hT, hph, hv'.1, idxL_eval hrs hT (by omega)⟩
    (fun _ _ => hv'.2) (fun j hR => ⟨hR.2.2.2, by have := tf_x_lt hR.1 (s + 1); show xOf B j (s + 1) < _; omega⟩)
    (next_tf h1 h4)

/-- **From a cut with site `s`'s value `v`, `gpow`'s length `L` tested `>`** (`1 ≤ s ≤ 4`): site `s + 1`'s start. -/
theorem vB_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4)
    {A : Cut2} (hc : shape.IsCut A = true) {il : Label} {ri : Nat} (hret : A.ret = ri)
    {l : List (Nat × Nat)} (hrs : A.rs = Block.baseRs shape.fs shape.sz ++ (23, shape.rowSz) :: l) {ph : Nat}
        {v L : Sym}
    {jt : List (Nat × Nat)} {cs : List Nat} {S0 S1 S2 : SState} {σ0 σ2 : List (Nat × Sym)}
    (hw : run code jt cs A.i A.S = some
      [⟨[(gtS L (idxL (s + 1)), true)], S0, .at (gC (s + 1)).i⟩,
        ⟨[(onceS, true), (gtS L (idxL (s + 1)), false)], S1, .call il ri⟩,
        ⟨[(onceS, false), (gtS L (idxL (s + 1)), false)], S2, .at (cC (s + 1)).i⟩])
    {p2 : Nat} (he : (edgeOk2 σ0 A (gC (s + 1)) 7 S0 dirtyAll && edgeOk2 σ2 A (cC (s + 1)) p2 S2 dirtyAll) = true)
    (hp2 : 7 ≤ p2) (hf : (frameOk true S0 && frameOk true S1 && frameOk true S2) = true)
    (hk : (svKeep σ0 (rowKeep ++ kpOf s) && svKeep σ2 (rowKeep ++ kpOf s)) = true)
    (his : (svIs σ0 (nlOf s v ++ gIs (idxL (s + 1)) L (s + 1 == 5)) && svIs σ2 (nlOf s v)) = true)
    (hA : AtC shape B k A (AtSite shape sites B s ph) g st)
    (hT2 : gOf σ2 (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8 ∧
      gOf σ2 (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8)
    (hv : ∀ j, Gh shape B g → Com shape B st.data → TF B j s g st.data →
      PhaseF B (xOf B j s) (s == 5) ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
        L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size) :
    Eventually (B.tr shape) (fun st' => B.Stp st' ∨
      SiteIn shape sites B k (s + 1) (gC (s + 1)) (cC (s + 1)) g st') st := by
  obtain ⟨hgh, hcom, j, hrow, hT, hph⟩ := hA.p
  have hv' := hv j hgh hcom hT hph
  simp only [Bool.and_eq_true] at hf
  exact nB_step setIx hp hpre hS8 hc hret (gC_cut (s + 1)) (cC_cut (s + 1))
    (R := fun j => TF B j s g st.data ∧ PhaseF B (xOf B j s) (s == 5) ph g st.data ∧
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
      (idxL (s + 1)).eval (A.envAt k g st.data) = BitVec.ofNat 64 (xOf B j (s + 1)))
    hw he hp2 (by rw [Bool.and_eq_true]; exact ⟨hf.1.1, hf.2⟩) hk his hA
    ⟨hgh, hcom, j, hrow, hT, hph, hv'.1, idxL_eval hrs hT (by omega)⟩ hT2
    (fun _ _ => hv'.2) (fun j hR => ⟨hR.2.2.2, by have := tf_x_lt hR.1 (s + 1); show xOf B j (s + 1) < _; omega⟩)
    (next_tf h1 h4)

/-- **The value and `gpow`'s length at `gpow[x]`'s load**, site `s ≤ 4`. -/
theorem gC_vl (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} (h4 : s ≤ 4) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtC shape B k (gC s) P g st) (j : Nat) (hgh : Gh shape B g) (_ : Com shape B st.data)
    (hT : TF B j s g st.data) (hph : PhaseF B (xOf B j s) (s == 5) 0 g st.data) :
    (Sym.load 7 0 8).eval ((gC s).envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
      (Sym.var 43).eval ((gC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size := by
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut hpre hS8 (gC_cut s).1 hA hgh.2.2.1
  rw [show (s == 5) = false from beq_false_of_ne (by omega)] at hph
  exact ⟨gC_val (gC_cut s) hA hph (idxOf_eval _ hT rfl), len43 hph hlen⟩

/-- **The value and `gpow`'s length after `clmul`.** -/
theorem rC_vl (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtC shape B k (rC s) P g st) (j : Nat) (hgh : Gh shape B g) (_ : Com shape B st.data)
    (_ : TF B j s g st.data) (hph : PhaseF B (xOf B j s) (s == 5) 3 g st.data) :
    (redS (.var 44) (.var 45)).eval ((rC s).envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
      (Sym.load 3 48 8).eval ((rC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size := by
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut hpre hS8 (rC_cut s).1 hA hgh.2.2.1
  exact ⟨rC_val (sh := shape) hph _ rfl rfl, hl48⟩

/-- **The value and `gpow`'s length at `TABLES[0][x]`'s load.** -/
theorem loC_vl (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtC shape B k (loC s) P g st) (j : Nat) (hgh : Gh shape B g) (hcom : Com shape B st.data)
    (_ : TF B j s g st.data) (hph : PhaseF B (xOf B j s) (s == 5) 4 g st.data) :
    (Sym.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8).eval ((loC s).envAt k g st.data) =
        kWord ((B.a.ctx .set).gAt (xOf B j s)) ∧
      (Sym.load 3 48 8).eval ((loC s).envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size := by
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut hpre hS8 (loC_cut s).1 hA hgh.2.2.1
  exact ⟨loC_val hpre hS8 (loC_cut s) hA hgh.2.2.2.2 hcom hph, hl48⟩

/-- A site's start, as `SET`'s steps give it. -/
abbrev SiteInS (B : Blk) (k s : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  SiteIn shape sites B k s (gC s) (cC s) g st

/-- **From `gpow[x]`'s load at sites 1 to 4**: site `s + 1`'s start. -/
theorem gC_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4)
    (hA : AtC shape B k (gC s) (AtSite shape sites B s 0) g st) :
    Eventually (B.tr shape) (fun st' => B.Stp st' ∨ SiteInS B k (s + 1) g st') st := by
  have hc := (gC_cut s).1
  have hv := gC_vl hpre hS8 h4 hA
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl
  · exact vA_step hp hpre hS8 h1 h4 hc rfl rfl wG1 wG1_edges wG1_frame (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 h1 h4 hc rfl rfl wG2 wG2_edges wG2_frame (by decide +kernel) (by decide +kernel) hA hv
  · exact vA_step hp hpre hS8 h1 h4 hc rfl rfl wG3 wG3_edges wG3_frame (by decide +kernel) (by decide +kernel) hA hv
  · exact vB_step hp hpre hS8 h1 h4 hc rfl rfl wG4 wG4_edges le_rfl wG4_frame (by decide +kernel) (by decide +kernel) hA
      (tIs_of (by decide +kernel)) hv

/-- **From after `clmul` at sites 1 to 4**: site `s + 1`'s start. -/
theorem rC_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4)
    (hA : AtC shape B k (rC s) (AtSite shape sites B s 3) g st) :
    Eventually (B.tr shape) (fun st' => B.Stp st' ∨ SiteInS B k (s + 1) g st') st := by
  have hc := (rC_cut s).1
  have hv := rC_vl hpre hS8 hA
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl
  · exact vB_step (ph := 3) hp hpre hS8 h1 h4 hc rfl rfl wR1 wR1_edges le_rfl wR1_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 h1 h4 hc rfl rfl wR2 wR2_edges le_rfl wR2_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 h1 h4 hc rfl rfl wR3 wR3_edges le_rfl wR3_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_of (by decide +kernel)) hv
  · exact vB_step (ph := 3) hp hpre hS8 h1 h4 hc rfl rfl wR4 wR4_edges le_rfl wR4_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_of (by decide +kernel)) hv

/-- **From `TABLES[0][x]`'s load at sites 1 to 4**: site `s + 1`'s start. -/
theorem loC_next (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4)
    (hA : AtC shape B k (loC s) (AtSite shape sites B s 4) g st) :
    Eventually (B.tr shape) (fun st' => B.Stp st' ∨ SiteInS B k (s + 1) g st') st := by
  have hc := (loC_cut s).1
  have hv := loC_vl hpre hS8 hA
  have hL := loC_cut s
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl
  · exact vB_step (ph := 4) hp hpre hS8 h1 h4 hc rfl rfl wLo1 wLo1_edges (by decide) wLo1_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 h1 h4 hc rfl rfl wLo2 wLo2_edges (by decide) wLo2_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 h1 h4 hc rfl rfl wLo3 wLo3_edges (by decide) wLo3_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv
  · exact vB_step (ph := 4) hp hpre hS8 h1 h4 hc rfl rfl wLo4 wLo4_edges (by decide) wLo4_frame (by decide +kernel)
      (by decide +kernel) hA (tIs_lo hL hA (by decide +kernel) (by decide +kernel)) hv

/-- **From past the `Once` word, at each site.** -/
theorem cC_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : B.Clmul shape Sc)
    (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h5 : s ≤ 5)
    (hA : AtC shape B k (cC s) (AtSite shape sites B s 1) g st) :
    Eventually (B.tr shape) (fun st' => B.Stp st' ∨ ∃ g',
      (AtC shape B k (loC s) (AtSite shape sites B s 4) g' st' ∨
        AtC shape B k (rC s) (AtSite shape sites B s 3) g' st') ∧ g' 26 = g 26) st := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with rfl | rfl | rfl | rfl | rfl
  · exact c_step setIx hp hpre hS8 hcl hSc h1 (cC_cut _) (loC_cut _) (rC_cut _) rfl tfKeep_45 wC1 wC1_edges
      wC1_frame wC_rsp.1 ⟨wC_args.1, wC_args.2.1⟩
      (by show (svKeep σC1_1 (rowKeep ++ 40 :: tfKeep) && svIs σC1_1 [(50, (idxOf 1).2)] &&
            svKeep σC1_4 (rowKeep ++ tfKeep)) = true
          decide +kernel) hA
  · exact c_step setIx hp hpre hS8 hcl hSc h1 (cC_cut _) (loC_cut _) (rC_cut _) rfl tfKeep_45 wC2 wC2_edges
      wC2_frame wC_rsp.2.1 ⟨wC_args.2.2.1, wC_args.2.2.2.1⟩
      (by show (svKeep σC2_1 (rowKeep ++ 40 :: tfKeep) && svIs σC2_1 [(50, (idxOf 2).2)] &&
            svKeep σC2_4 (rowKeep ++ tfKeep)) = true
          decide +kernel) hA
  · exact c_step setIx hp hpre hS8 hcl hSc h1 (cC_cut _) (loC_cut _) (rC_cut _) rfl tfKeep_45 wC3 wC3_edges
      wC3_frame wC_rsp.2.2.1 ⟨wC_args.2.2.2.2.1, wC_args.2.2.2.2.2.1⟩
      (by show (svKeep σC3_1 (rowKeep ++ 40 :: tfKeep) && svIs σC3_1 [(50, (idxOf 3).2)] &&
            svKeep σC3_4 (rowKeep ++ tfKeep)) = true
          decide +kernel) hA
  · exact c_step setIx hp hpre hS8 hcl hSc h1 (cC_cut _) (loC_cut _) (rC_cut _) rfl tfKeep_45 wC4 wC4_edges
      wC4_frame wC_rsp.2.2.2.1 ⟨wC_args.2.2.2.2.2.2.1, wC_args.2.2.2.2.2.2.2.1⟩
      (by show (svKeep σC4_1 (rowKeep ++ 40 :: tfKeep) && svIs σC4_1 [(50, (idxOf 4).2)] &&
            svKeep σC4_4 (rowKeep ++ tfKeep)) = true
          decide +kernel) hA
  · exact c_step setIx hp hpre hS8 hcl hSc h1 (cC_cut _) (loC_cut _) (rC_cut _) rfl tfKeep_45 wC5 wC5_edges
      wC5_frame wC_rsp.2.2.2.2 ⟨wC_args.2.2.2.2.2.2.2.2.1, wC_args.2.2.2.2.2.2.2.2.2⟩
      (by show (svKeep σC5_1 (rowKeep ++ 40 :: tfKeep) && svIs σC5_1 [(50, (idxOf 5).2)] &&
            svKeep σC5_4 (rowKeep ++ tfKeep)) = true
          decide +kernel) hA

/-! ## From site 5's value: the row's stores -/

/-- **The row's stored values** at site 5, its value `v`: the row's (`setRowOf`), column by column. -/
theorem rowS_eval {E : Env} (hE : E.vars = g) {j : Nat} {d : MachineData} (hT : TF B j 5 g d) {v : Sym}
    (hv : v.eval E = kWord ((B.a.ctx .set).gAt (xOf B j 5))) {c : Nat} (hc : c < 8) :
    ((rowS v).getD c (.lit 0)).eval E = kWord ((setRowOf (B.a.ctx .set) (row B j)).getD c 0) := by
  subst hE
  obtain ⟨-, -, hop, -, -, g29, g30, g31, hvals, -⟩ := hT
  have hrow : setRowOf (B.a.ctx .set) (row B j) = #[(B.a.ctx .set).gAt (row B j).pc, (B.a.ctx .set).gAt (row B j).fp,
      (B.a.ctx .set).gAt (ops B j).1, (ops B j).2.limb 0, (ops B j).2.limb 1, (ops B j).2.limb 2,
      (B.a.ctx .set).gAt (row B j).r, (B.a.ctx .set).gAt (row B j).bytecodeRead] := by
    unfold setRowOf
    rw [show (B.a.ctx .set).prog.getD (row B j).pc default = _ from hop]
  rw [hrow]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hvals 1 (by decide) le_rfl
  · exact hvals 2 (by decide) (by decide)
  · exact hvals 3 (by decide) (by decide)
  · exact g29
  · exact g30
  · exact g31
  · exact hvals 4 (by decide) (by decide)
  · exact hv

/-- The end or the next row's head, from a row of `g`. -/
abbrev RowNext (B : Blk) (k : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Block.RowNext shape B k FillPieces.setTl loopC g st'

/-- **From site 5's value** `v`: the row's stores, then the end or the next row's head. -/
theorem s5_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {A : Cut2} (hc : shape.IsCut A = true)
    {ph : Nat} {v : Sym} {cs : List Nat} {S0 : SState} {σ : List (Nat × Sym)}
    (hA : AtC shape B k A (AtSite shape sites B 5 ph) g st)
    (hv : ∀ j, Gh shape B g → Com shape B st.data → TF B j 5 g st.data →
      PhaseF B (xOf B j 5) (5 == 5) ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j 5)))
    (hw : run code (jumpTable code) cs A.i A.S = some
      [⟨[(endS, true)], S0, .at FillPieces.setTl⟩, ⟨[(endS, false)], S0, .at loopC.i⟩])
    (he : edgeOk2 σ A loopC 6 S0 dirtyAll = true) (hf : frameOk false S0 = true)
    (hst : storesOk S0.mem 0 288 (.var 26) (rowS v) = true) (hrsp : S0.reg .rsp = some (.ptr 0 8))
    (hk : svKeep σ [17, 18, 19, 20, 21, 22, 27, 36] = true)
    (his : svIs σ [(26, .bin .add .W64 (.var 26) (.lit 1)),
      (24, chunkOf (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)))] = true) :
    Eventually (B.tr shape) (RowNext B k g) st := by
  obtain ⟨hgh, hcom, j, hrow, hT, hph⟩ := hA.p
  exact row_end hp hpre hS8 (rowsAt_reads hpre.2.1) le_rfl hc loop_cut hA
    (Q := fun j => TF B j 5 g st.data ∧
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .set).gAt (xOf B j 5)))
    ⟨hgh, hcom, j, hrow, hT, hv j hgh hcom hT hph⟩ (row := fun j => setRowOf (B.a.ctx .set) (row B j))
    (fun j => colsBlock_succ (fun x => setRowOf (B.a.ctx .set) (B.a.trace.set.getD x default)) B.start j (padBuf .set))
    (fun _ hQ _ hc => rowS_eval rfl hQ.1 hQ.2 hc) hw he hf rfl hst hrsp hk rfl his

/-- **From `gpow[x]`'s load at site 5.** -/
theorem gC5_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S)
    (hA : AtC shape B k (gC 5) (AtSite shape sites B 5 0) g st) : Eventually (B.tr shape) (RowNext B k g) st :=
  s5_step hp hpre hS8 (gC_cut 5).1 hA (fun _ _ _ hT hph => gC_val (gC_cut 5) hA hph (idxOf_eval _ hT rfl))
    wG5 wG5_edges wG5_frame w5_stores.1 w5_stores.2.2.2.1 (by decide +kernel) (by decide +kernel)

/-- **From after `clmul` at site 5.** -/
theorem rC5_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S)
    (hA : AtC shape B k (rC 5) (AtSite shape sites B 5 3) g st) : Eventually (B.tr shape) (RowNext B k g) st :=
  s5_step hp hpre hS8 (rC_cut 5).1 hA (fun _ _ _ _ hph => rC_val (sh := shape) hph _ rfl rfl)
    wR5 wR5_edges wR5_frame w5_stores.2.1 w5_stores.2.2.2.2.1 (by decide +kernel) (by decide +kernel)

/-- **From `TABLES[0][x]`'s load at site 5.** -/
theorem loC5_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S)
    (hA : AtC shape B k (loC 5) (AtSite shape sites B 5 4) g st) : Eventually (B.tr shape) (RowNext B k g) st :=
  s5_step hp hpre hS8 (loC_cut 5).1 hA
    (fun _ hgh hcom _ hph => loC_val hpre hS8 (loC_cut 5) hA hgh.2.2.2.2 hcom hph)
    wLo5 wLo5_edges wLo5_frame w5_stores.2.2.1 w5_stores.2.2.2.2.2 (by decide +kernel) (by decide +kernel)

end

end

end ProverAsm.Layout.FillJob.Block.Set
