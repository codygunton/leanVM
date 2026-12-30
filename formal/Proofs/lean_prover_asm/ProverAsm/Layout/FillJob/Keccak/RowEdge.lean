module

public import ProverAsm.Layout.FillJob.Keccak.RowFacts
public import ProverAsm.Layout.FillJob.Keccak.StepKit
public import ProverAsm.Layout.FillJob.Block.FrameFast
public import ProverAsm.Layout.FillJob.Block.SiteNext
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `KECCAK`'s rows: an edge within a row

`rowEdgeOk`: the decidable part of an edge from cut `A` to cut `B` of one row, under ghosts `σ` (`edgeOkF`, the kept
ghosts, `B`'s aliases and bounds from `A`'s by substitution, the writes below the lanes and off the live slots).
`row_edge`: with it, a leaf of `A` at `B` is at `B`, given `B`'s regions from 25 on and its facts; `RowIn` is kept.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff)
open ProverAsm.Statement.Build.X64 (tableFillTables keccakRunsTables keccakWindowsTables)

@[expose] public section

/-- A cut of a row: `KECCAK`'s shape, the regions below 25 those of every cut and the row's. -/
def rowCut (c : Cut2) : Bool := shape.IsCut c && c.rs.take 25 == baseRs ++ rowRs

/-- A cut of a row. -/
abbrev RCut (c : Cut2) : Prop := rowCut c = true

theorem RCut.k {c : Cut2} (h : RCut c) : KCut c := by
  have h : rowCut c = true := h
  simp only [rowCut, Bool.and_eq_true] at h
  exact h.1

theorem RCut.rs {c : Cut2} (h : RCut c) {r : Nat} (hr : r < 25) : c.rs[r]? = (baseRs ++ rowRs)[r]? := by
  have h : rowCut c = true := h
  simp only [rowCut, Bool.and_eq_true, beq_iff_eq] at h
  have h2 := h.2
  rw [← h2, List.getElem?_take_of_lt hr]

/-- An alias's or bound's key: over ghosts not in `ex` (those a call gives), the bases of the regions below 25, and
the
words `aliL`. -/
def keyOk (ex : List Nat) : Sym → Bool
  | .var x => !ex.contains x
  | .lit _ => true
  | .ptr r _ => decide (r < 25)
  | .load r o n => aliL.contains (r, o, n)
  | .bin _ _ a b => keyOk ex a && keyOk ex b
  | .un _ _ a => keyOk ex a
  | _ => false

/-- A key with the ghosts `σ` gives in place of its own. -/
def substK (σ : List (Nat × Sym)) : Sym → Sym
  | .var x => sv σ x
  | .bin op w a b => .bin op w (substK σ a) (substK σ b)
  | .un op w a => .un op w (substK σ a)
  | e => e

/-- **`B`'s aliases from `A`'s**: an alias of a region below 25 is one of `A`'s after substitution; the key of a
region
from 25 on is the ghost the edge gives its base. -/
def alOk (ex : List Nat) (σ : List (Nat × Sym)) (A B : Cut2) : Bool :=
  B.aliases.all fun q => keyOk ex q.1 &&
    ((decide (q.2.1 < 25) && A.aliases.lookup (substK σ q.1) == some q.2) ||
      (Nat.ble 25 q.2.1 && q.2.2 == 0 && match B.rs[q.2.1]? with
        | some (v, _) => !ex.contains v && sv σ v == substK σ q.1
        | none => false))

/-- The table at region `r`, `7 ≤ r < 21`: the windows', then the product's constants'. -/
def cstTab (r : Nat) : Label × List UInt8 :=
  if r = 7 then keccakWindowsTables.getD 1 default else if r = 8 then keccakWindowsTables.getD 0 default
  else keccakRunsTables.getD (if r = 20 then 14 else r - 7) default

/-- **`B`'s bounds from `A`'s** after substitution (most edges: the same bounds, the substitution keeping them), or
facts of the constants' tables. -/
def bdOk (ex : List Nat) (σ : List (Nat × Sym)) (A B : Cut2) : Bool :=
  (A.bounds == B.bounds && B.bounds.all fun q => keyOk ex q.1 && substK σ q.1 == q.1) ||
    B.bounds.all fun q => tabAl.contains q || (keyOk ex q.1 && A.bounds.contains (substK σ q.1, q.2))

/-- The decidable part of an edge within a row, `B`'s regions below `p` `A`'s. -/
def rowEdgeOk (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (p : Nat := 25) : Bool :=
  edgeOkF 18 σ A B p S dirtyAll && svKeep σ rKeep && alOk [] σ A B && bdOk [] σ A B && shape.frameOkF false S &&
    writesWithin S [(0, 0, 3600)]

end

public section

theorem cstTab_mem {r : Nat} (h7 : 7 ≤ r) (h21 : r < 21) : cstTab r ∈ tableFillTables := by
  have hw : keccakWindowsTables ⊆ tableFillTables := fun t ht => List.mem_append_right _ ht
  have hk : keccakRunsTables ⊆ tableFillTables := fun t ht =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))
  have hl : keccakRunsTables.length = 15 := rfl
  unfold cstTab
  split
  · exact hw (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · split
    · exact hw (List.mem_cons_self ..)
    · refine hk ?_
      have hi : (if r = 20 then 14 else r - 7) < keccakRunsTables.length := by rw [hl]; split <;> omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi

theorem cstTab_base [Kraken.Labels] (y : FillEnv) (m0 : MachineData) :
    ∀ r, 7 ≤ r → r < 21 → baseG r ∈ keepG ∧ startG y m0 (baseG r) = addrOf (cstTab r).1
  | 7, _, _ | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
  | 17, _, _ | 18, _, _ | 19, _, _ | 20, _, _ => ⟨by decide, rfl⟩
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ | 4, h, _ | 5, h, _ | 6, h, _ => absurd h (by decide)
  | _ + 21, _, h => absurd h (by omega)

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- The base of a region below 25 at a row's cut. -/
theorem base_row [Host] {c : Cut2} (hc : RCut c) {r : Nat} (hr : r < 25) (g : Nat → BitVec 64)
    (d : MachineData) : (c.envAt k g d).base r = g (baseG r) := by
  have h : (baseRs ++ rowRs)[r]? = some ((baseRs ++ rowRs).getD r (0, 0)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h := by
      show r < (baseRs ++ rowRs).length
      exact Nat.lt_of_lt_of_eq hr (by decide))]
    rfl
  exact base_of (v := baseG r) (n := ((baseRs ++ rowRs).getD r (0, 0)).2) ((hc.rs hr).trans h) g d

omit [Host] in
theorem baseG_keep : ∀ r < 25, baseG r ∈ rKeep := by decide

/-- A word of bytes the claims read, loaded at a row's cut. -/
theorem load_same (hJ : Start J) {A B : Cut2} (hcA : RCut A) (hcB : RCut B)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) (hC : Common J g' d) (hg : ∀ x ∈ rKeep, g' x = g x) {r o n : Nat}
    (hr : r < 25) (hrd : ∀ u < n, Fr J (g (baseG r) + BitVec.ofNat 64 o + BitVec.ofNat 64 u)) :
    (B.envAt k g' d).load r o n = (A.envAt k g st.data).load r o n := by
  unfold Env.load
  rw [base_row hcB hr, base_row hcA hr, hg _ (baseG_keep r hr)]
  congr 2
  refine List.map_congr_left fun u hu => ?_
  have hu' := hrd u (List.mem_range.mp hu)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hu'
  have e1 := reads_same hJ.pre hJ.s8 hcA.k hA hu'
  have e2 := BlockMem.reads hJ.pre hJ.s8 hC.1.1 (.inl hu')
  show (d.dmem.get? _).getD 0 = (st.data.dmem.get? _).getD 0
  exact congrArg (·.getD 0) (e2.trans e1.symm)

/-- **A key at `B`** is its substitution at `A`, `B`'s ghosts `g'` those `σ` gives but `ex`. -/
theorem substK_eval (hJ : Start J) {A B : Cut2} (hcA : RCut A) (hcB : RCut B)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {σ : List (Nat × Sym)} {ex : List Nat}
    (hC : Common J g' d) (hg : ∀ x ∈ rKeep, g' x = g x)
    (hv : ∀ x, x ∉ ex → g' x = gOf σ (A.envAt k g st.data) x)
    (hR : ∀ p ∈ aliL, ∀ u < p.2.2,
      Fr J (g (baseG p.1) + BitVec.ofNat 64 p.2.1 + BitVec.ofNat 64 u)) : ∀ e : Sym, keyOk ex e = true →
      e.eval (B.envAt k g' d) = (substK σ e).eval (A.envAt k g st.data)
  | .var x, h => hv x (by
      simp only [keyOk, Bool.not_eq_true'] at h
      exact fun hm => by rw [List.contains_iff_mem.mpr hm] at h; cases h)
  | .lit _, _ => rfl
  | .ptr r o, h => by
    have hr : r < 25 := of_decide_eq_true h
    show (B.envAt k _ d).base r + _ = (A.envAt k g st.data).base r + _
    rw [base_row hcB hr, base_row hcA hr, hg _ (baseG_keep r hr)]
  | .load r o n, h => by
    have hm : (r, o, n) ∈ aliL := List.contains_iff_mem.mp h
    exact load_same hJ hcA hcB hA hC hg (aliL_base _ hm).2 (hR _ hm)
  | .bin op w a b, h => by
    simp only [keyOk, Bool.and_eq_true] at h
    simp only [Sym.eval, substK, substK_eval hJ hcA hcB hA hC hg hv hR a h.1,
      substK_eval hJ hcA hcB hA hC hg hv hR b h.2]
  | .un op w a, h => by
    simp only [keyOk] at h
    simp only [Sym.eval, substK, substK_eval hJ hcA hcB hA hC hg hv hR a h]
  | .reg _, h | .label _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [keyOk] at h

/-- **The constants' tables are aligned** at a row's cut. -/
theorem tab_al (hJ : Start J) {B : Cut2} (hcB : RCut B) {g' : Nat → BitVec 64} {d : MachineData} (hC : Common J g' d) :
    ∀ q ∈ tabAl, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi12 : i < 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  obtain ⟨hk, hs⟩ := cstTab_base J.y J.m0 (9 + i) (by omega) (by omega)
  have hm := List.mem_append_left ProverAsm.Statement.Keccak.keccakFTables
    (List.mem_append_left ProverAsm.Statement.Build.X64.unwrittenCellTables (cstTab_mem (r := 9 + i) (by omega) (by
    omega)))
  have ha := (hJ.pre.2.1.2.2.2.2.2.1 _ hm).2
  have h16 : ∀ i ∈ [1, 2, 3], 16 ∣ ProverAsm.Statement.tableAlign (cstTab (9 + i)).1 := by decide +kernel
  have ha : (addrOf (cstTab (9 + i)).1).toNat % 16 = 0 :=
    Nat.mod_eq_zero_of_dvd ((h16 i hi).trans (Nat.dvd_of_mod_eq_zero ha))
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [base_row hcB (by omega), hC.2.2 _ hk, hs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_and,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`B`'s aliases and bounds hold** at its ghosts, from `A`'s. -/
theorem al_bd (hJ : Start J) {A B : Cut2} (hcA : RCut A) (hcB : RCut B)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {σ : List (Nat × Sym)} {ex : List Nat}
    (hC : Common J g' d) (hg : ∀ x ∈ rKeep, g' x = g x)
    (hv : ∀ x, x ∉ ex → g' x = gOf σ (A.envAt k g st.data) x)
    (hR : ∀ p ∈ aliL, ∀ u < p.2.2,
      Fr J (g (baseG p.1) + BitVec.ofNat 64 p.2.1 + BitVec.ofNat 64 u)) (hal : alOk ex σ A B = true)
          (hbd : bdOk ex σ A B = true) :
    (∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have hq' := List.all_eq_true.mp hal q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq] at hq'
    obtain ⟨hk, hq'⟩ := hq'
    rw [substK_eval hJ hcA hcB hA hC hg hv hR q.1 hk]
    rcases hq' with ⟨hr, hl⟩ | ⟨⟨hr, h0⟩, hb⟩
    · rw [hA.m.aliases _ q.2.1 q.2.2 hl, base_row hcA hr, base_row hcB hr, hg _ (baseG_keep _ hr)]
    · split at hb
      · rename_i v n hv'
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
        rw [base_of hv', h0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← hb.2,
          hv v fun hm => by have h := hb.1; rw [List.contains_iff_mem.mpr hm] at h; cases h]
        rfl
      · cases hb
  · have hq' : q ∈ tabAl ∨ keyOk ex q.1 = true ∧ (substK σ q.1, q.2) ∈ A.bounds := by
      simp only [bdOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hbd
      rcases hbd with ⟨he, h⟩ | h
      · exact .inr ⟨(h q hq).1, by rw [(h q hq).2, he]; exact hq⟩
      · exact h q hq
    rcases hq' with hq' | hq'
    · exact tab_al hJ hcB hC q hq'
    rw [substK_eval hJ hcA hcB hA hC hg hv hR q.1 hq'.1]
    exact hA.m.bounds _ _ hq'.2

/-- The frame from `3592` after a leaf that writes below it. -/
theorem hi_same (hJ : Start J) {A : Cut2} (hcA : KCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S [(0, 0, 3600)] = true) {o : Nat}
    (ho : o < frameSize) (h3 : 3592 ≤ o) :
    d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
  frame_same hJ hA hcA.r0 hm hw ho (.inr (by omega))

/-- What an edge within a row gives. -/
structure RowEdge (J : Job) (k j : Nat) (A B : Cut2) (σ : List (Nat × Sym)) (g : Nat → BitVec 64) (d d' : MachineData) :
    Prop where
  keep : ∀ x ∈ rKeep, gOf σ (A.envAt k g d) x = g x
  row : RowIn J j (gOf σ (A.envAt k g d)) d'

/-- **The row's facts after an edge.** -/
theorem rowEdge (hJ : Start J) {A B : Cut2} (hcA : RCut A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} (hR : RowIn J j g st.data) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {σ : List (Nat × Sym)} {p : Nat}
    (h : rowEdgeOk σ A B S p = true) :
    RowEdge J k j A B σ g st.data d := by
  simp only [rowEdgeOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hk⟩, -⟩, -⟩, hf⟩, hw⟩ := h
  have hg : ∀ x ∈ rKeep, gOf σ (A.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hk hx
  exact ⟨hg, hR.keep (common_leaf hJ hcA.k hA hR.com hm (b := false) (Shape.frameOk_of_F hf) fun x hx =>
    hg x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) hg fun o ho h3 => hi_same hJ hcA.k hA hm hw ho h3⟩

/-- **A leaf of a row's cut at another cut of the row**, given its regions from `p` on, bytes the claims read or
`TABLES`' buffers, and its facts. -/
theorem row_edge (hJ : Start J) {A B : Cut2} (hcA : RCut A) (hcB : RCut B)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} (hR : RowIn J j g st.data) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {p : Nat} (hp : 25 ≤ p) (h : rowEdgeOk σ A B S p = true)
    (hnew : ∀ r, p ≤ r → ∀ b n, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      Mapped st'.data.dmem b n ∧ ∀ i < n, Fr J (b + BitVec.ofNat 64 i) ∨ InRegions J.tb (b + BitVec.ofNat 64 i))
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k J.m0 8 J.Out H0 B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hE := rowEdge hJ hcA hA hR hm h
  simp only [rowEdgeOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hok, -⟩, hal⟩, hbd⟩, -⟩, -⟩ := h
  have h17 := hE.keep 17 (by decide)
  have hab := al_bd (B := B) hJ hcA hcB hA hE.row.com hE.keep (ex := []) (fun _ _ => rfl) hR.ali hal hbd
  exact hA.next hm hpc (edgeOk2_of_edgeOkF hok)
    (fresh_bytesN hJ.pre hJ.s8 hcB.k (by omega) (h17.trans (base17 hA)) hnew) hab.1 hab.2
    (fun a h => dirty_cov (H := H0) hcA.k hcB.k h17 (fun _ hq => hq) a h fun _ h => h) hP

end

end

end ProverAsm.Layout.FillJob.Keccak
