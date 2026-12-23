module

public import ProverAsm.Bus.X64.Sort.QsK.Edges
public import ProverAsm.Bus.X64.Sort.Qs.Leaf

/-!
# The small sort inlined in a quicksort: its regions by their place

Past the frame, each region of the small sort's cuts is a part of the slice or of the stack below the frame, born.
A `Loc` names such a part by its byte; `RegsIn` says a cut's regions are such parts. `to_cutL` takes a leaf to a cut
whose regions are the parts `locs`, each inside (`Loc.Ok`) and two apart unless both read only (`Loc.Disj`), the
source's writes inside its own regions (`limOk_of_regsIn`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- A part of the slice from its byte `o`, or of the stack below the frame from byte `o` of `rspOf m0 - S`. -/
inductive Loc where
  | sl (o : Nat)
  | stk (o : Nat)

/-- The part's address. -/
def Loc.addr (m0 : MachineData) (S : Nat) : Loc → BitVec 64
  | .sl o => reg m0 .rdi + BitVec.ofNat 64 o
  | .stk o => rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 o

/-- `n` bytes from the part, inside the slice or the stack below the frame. -/
def Loc.Ok {α : Type} (sz F S : Nat) (xs : List α) : Loc → Nat → Prop
  | .sl o, n => 0 < n ∧ o + n ≤ sz * xs.length
  | .stk o, n => 0 < n ∧ o + n ≤ S - F

/-- Two parts apart: one of the slice and one of the stack always, two of one by their bytes. -/
def Loc.Disj : Loc → Nat → Loc → Nat → Prop
  | .sl a, n, .sl b, m => a + n ≤ b ∨ b + m ≤ a
  | .stk a, n, .stk b, m => a + n ≤ b ∨ b + m ≤ a
  | _, _, _, _ => True

/-- A cut's regions past the frame: parts of the slice or the stack below the frame. -/
def RegsIn [Kraken.Labels] {α : Type} (sz F S : Nat) (xs : List α) (m0 : MachineData) (c : Cut2)
    (g : Nat → BitVec 64) : Prop :=
  ∀ r, 1 ≤ r → ∀ b n, (c.regions g)[r]? = some (b, n) → InSl sz xs m0 b n ∨ InStk F S m0 b n

/-- The parts `locs`, each inside, two apart unless both read only (`ro`, by region). -/
def LocsOk {α : Type} (sz F S : Nat) (xs : List α) (ro : List Nat) (locs : List (Loc × Nat)) : Prop :=
  (∀ p ∈ locs, p.1.Ok sz F S xs p.2) ∧ ∀ i j (hi : i < locs.length) (hj : j < locs.length), i < j →
    (i + 1 ∉ ro ∨ j + 1 ∉ ro) → Loc.Disj locs[i].1 locs[i].2 locs[j].1 locs[j].2

theorem limOf_cov {A : Cut2} {F : Nat} (hA0 : A.rs[0]? = some (17, F + 8)) :
    ∀ q ∈ limOf A, (q.1 = 0 ∧ q.2.2 ≤ F) ∨ (1 ≤ q.1 ∧ ∃ p, A.rs[q.1]? = some p ∧ q.2.2 = p.2) := by
  intro q hq
  simp only [limOf, List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hq
  obtain ⟨⟨p, r⟩, hp, he⟩ := hq
  dsimp only at hp he
  by_cases h0 : r = 0
  · subst h0
    rw [hA0] at hp
    cases hp
    simp only [↓reduceIte, Option.some.injEq] at he
    subst he
    exact .inl ⟨rfl, by simp⟩
  · simp only [h0, ↓reduceIte] at he
    split at he
    · cases he
    · cases he
      exact .inr ⟨by omega, p, hp, rfl⟩

section
variable [Host] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz F : Nat} {Le : α → α → Prop}
  {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List α} {m0 : MachineData}

omit [Host] in
theorem Loc.in {l : Loc} {n : Nat} (h : l.Ok sz F S xs n) :
    InSl sz xs m0 (l.addr m0 S) n ∨ InStk F S m0 (l.addr m0 S) n := by
  cases l with
  | sl o => exact .inl ⟨o, h.2, rfl⟩
  | stk o => exact .inr ⟨o, h.2, rfl⟩

theorem Loc.apart (hpre : Pre At sz Le rt S L σ xs m0) {l l2 : Loc} {n n2 : Nat} (h1 : l.Ok sz F S xs n)
    (h2 : l2.Ok sz F S xs n2) (h : Loc.Disj l n l2 n2) :
    Apart (l.addr m0 S) n (l2.addr m0 S) n2 ∧ Apart (l2.addr m0 S) n2 (l.addr m0 S) n := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hend := slice_end hpre.1.1
  cases l with
  | sl o =>
    cases l2 with
    | sl o2 =>
      obtain ⟨-, h1⟩ := h1
      obtain ⟨-, h2⟩ := h2
      unfold Apart Loc.addr
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      simp only [Loc.Disj] at h
      omega
    | stk o2 => exact InSl.apart_stk hpre ⟨o, h1.2, rfl⟩ ⟨o2, h2.2, rfl⟩
  | stk o =>
    cases l2 with
    | sl o2 => exact (InSl.apart_stk hpre ⟨o2, h2.2, rfl⟩ ⟨o, h1.2, rfl⟩).symm
    | stk o2 =>
      obtain ⟨-, h1⟩ := h1
      obtain ⟨-, h2⟩ := h2
      unfold Apart Loc.addr
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega),
        rsp_sub hS0]
      simp only [Loc.Disj] at h
      omega

theorem limOk_of_regsIn {A : Cut2} {g : Nat → BitVec 64} (hA0 : A.rs[0]? = some (17, F + 8))
    (h : RegsIn sz F S xs m0 A g) : LimOkS sz F S xs m0 A g (limOf A) := by
  intro q hq
  rcases limOf_cov hA0 q hq with h0 | ⟨h1, p, hp, he⟩
  · exact .inl h0
  · refine .inr ⟨g p.1, p.2, ?_, he.le, h q.1 h1 _ _ ?_⟩ <;>
      rw [Cut.regions_get, hp] <;> rfl

variable {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **A leaf at a cut of parts `locs`**: past the frame its regions the parts `locs`, all born, each inside and two
apart unless both read only; the cut's regions then such parts. -/
theorem to_cutL (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ sz F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {B : Cut2}
    {P' : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState} {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ' : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A B 1 Sy lim = true) (hl : LimOkS sz F S xs m0 A g lim)
    (hB0 : B.rs[0]? = some (17, F + 8)) (hBd : B.dirty = [(0, 0, F)]) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hborn : ∀ r, 1 ≤ r → r < B.rs.length → r ∈ B.born) {locs : List (Loc × Nat)}
    (hR : (B.regions (gOf σ' (A.envAt k g st.data))).drop 1 = locs.map fun p => (p.1.addr m0 S, p.2))
    (hlo : LocsOk sz F S xs B.ro locs)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtQ sz F k S σ xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' ∧
      RegsIn sz F S xs m0 B (gOf σ' (A.envAt k g st.data)) := by
  set g' := gOf σ' (A.envAt k g st.data)
  have hget : ∀ r, 1 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      ∃ (hr : r - 1 < locs.length), b = locs[r - 1].1.addr m0 S ∧ n = locs[r - 1].2 ∧ r < B.rs.length := by
    intro r hr b n hb
    have h1 : (B.regions g')[r]? = ((B.regions g').drop 1)[r - 1]? := by
      rw [List.getElem?_drop]; congr 1; omega
    rw [h1, hR, List.getElem?_map] at hb
    have hlt : r - 1 < locs.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
    rw [List.getElem?_eq_getElem hlt] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    have hrs : r < B.rs.length := by
      have := congrArg List.length hR
      simp only [List.length_drop, List.length_map, Cut.regions, List.length_map] at this
      omega
    exact ⟨hlt, hb.1.symm, hb.2.symm, hrs⟩
  have hok' : ∀ r, 1 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      ∃ (hr : r - 1 < locs.length), b = locs[r - 1].1.addr m0 S ∧ n = locs[r - 1].2 ∧ r < B.rs.length ∧
        locs[r - 1].1.Ok sz F S xs locs[r - 1].2 := by
    intro r hr b n hb
    obtain ⟨hlt, h1, h2, h3⟩ := hget r hr b n hb
    exact ⟨hlt, h1, h2, h3, hlo.1 _ (List.getElem_mem hlt)⟩
  have hin : RegsIn sz F S xs m0 B g' := fun r hr b n hb => by
    obtain ⟨hlt, rfl, rfl, -, hO⟩ := hok' r hr b n hb
    exact Loc.in hO
  refine ⟨to_cutS hpre hS hA hA0 hAd hm hpc hok hl hB0 hBd h17 (fun r hr b n hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_) hal hbd hP, hin⟩
  · obtain ⟨hlt, rfl, rfl, hrs, hO⟩ := hok' r hr b n hb
    rcases Loc.in hO with h | h
    · exact (regOk_of_sl hpre h (by cases h' : locs[r - 1].1 <;> rw [h'] at hO <;> exact hO.1)
        (hborn r hr hrs)).s
    · exact regOk_of_stk hpre h (by cases h' : locs[r - 1].1 <;> rw [h'] at hO <;> exact hO.1) (hborn r hr hrs)
  · obtain ⟨hlt, rfl, rfl, -, hO⟩ := hok' r hr b n hb
    obtain ⟨hlt2, rfl, rfl, -, hO2⟩ := hok' r2 hr2 b2 n2 hb2
    rcases Nat.lt_or_gt_of_ne (show r - 1 ≠ r2 - 1 by omega) with h | h
    · exact (Loc.apart hpre hO hO2 (hlo.2 _ _ hlt hlt2 h (by
        rcases hro with h' | h' <;> [exact .inl (by rwa [show r - 1 + 1 = r by omega]);
          exact .inr (by rwa [show r2 - 1 + 1 = r2 by omega])]))).1
    · exact (Loc.apart hpre hO2 hO (hlo.2 _ _ hlt2 hlt h (by
        rcases hro with h' | h' <;> [exact .inr (by rwa [show r - 1 + 1 = r by omega]);
          exact .inl (by rwa [show r2 - 1 + 1 = r2 by omega])]))).2

end

end

end ProverAsm.Bus.X64.Sort.QsK
