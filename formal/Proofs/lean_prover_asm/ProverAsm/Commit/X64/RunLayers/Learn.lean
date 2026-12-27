module

public import Elf.X64.Sym.Cfg.Div
import ProverAsm.Heavy

/-!
# A cut that names more words of memory

A cut names words of its regions by ghosts. `At2.learnAll`: where a cut does not mention some ghosts, it holds with
these ghosts set to words of its regions, and with the words named by them. So one walk from the cut that names the
words serves the cut that does not. `At2.withWords`: a cut holds with fewer words.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The cut that also names the word at offset `w.2.1` of region `w.1` by ghost `w.2.2`. -/
def learn (c : Cut2) (w : Nat × Nat × Nat) : Cut2 := { c with words := ⟨w.1, w.2.1, 8, .var w.2.2⟩ :: c.words }

/-- The words are of the cut's regions, and their ghosts new, one after the other. -/
def learnOk : Cut2 → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | c, w :: ws => decide (18 ≤ w.2.2) && c.rs.all (fun p => decide (p.1 ≠ w.2.2)) && stFree (some w.2.2) c.S &&
      decide (w.2.1 + 8 ≤ sizeAt c.toCut w.1) && learnOk (learn c w) ws

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)} {st : MachineState}

/-- **A cut with fewer words.** -/
theorem At2.withWords {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 k m0 fsz Out H c P g st rel) {ws : List Write} (hw : ∀ w ∈ ws, w ∈ c.words) :
    At2 k m0 fsz Out H { c with words := ws } P g st rel :=
  have hm := hA.m
  ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩, { hm with known := fun w h => hm.known w (hw w h) },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- One word more. -/
theorem At2.learn1 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 k m0 fsz Out H c P g st rel) (hH : ∀ g g' a, H g' a ↔ H g a) {w : Nat × Nat × Nat} (h18 : 18 ≤ w.2.2)
    (hrs : ∀ p ∈ c.rs, p.1 ≠ w.2.2) (hS : stFree (some w.2.2) c.S = true) (ho : w.2.1 + 8 ≤ sizeAt c.toCut w.1)
    (hP : ∀ x, P (setG g w.2.2 x) st.data) :
    ∃ x, At2 k m0 fsz Out H (learn c w) P (setG g w.2.2 x) st rel := by
  let E := c.envAt k g st.data
  have hU := hA.update (x := E.load w.1 w.2.1 8) h18 hrs hS (fun a => hH _ _ a) (hP _)
  refine ⟨E.load w.1 w.2.1 8, hU.pc, hU.fixed, ⟨hU.wf.noWrap, hU.wf.mapped, hU.wf.disjointOf⟩,
    { hU.m with known := fun v hv i hi => ?_ }, hU.kept, hU.frame, hU.outer, hU.born, hU.p⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · -- the new word
    have hi : i < 8 := hi
    obtain ⟨q, hq⟩ : ∃ q, c.rs[w.1]? = some q := by
      cases hc : c.rs[w.1]? with
      | some q => exact ⟨q, rfl⟩
      | none =>
        have h0 : sizeAt c.toCut w.1 = 0 := by
          unfold sizeAt
          rw [hc]
          rfl
        omega
    have hsz : sizeAt c.toCut w.1 = q.2 := by
      unfold sizeAt
      rw [hq]
      rfl
    have hreg : E.regions[w.1]? = some (g q.1, q.2) := (Cut.regions_get c.toCut g w.1).trans (by rw [hq]; rfl)
    have hmap : (st.data.dmem.get? (g q.1 + BitVec.ofNat 64 (w.2.1 + i))).isSome = true :=
      hA.wf.mapped w.1 _ _ hreg (w.2.1 + i) (by omega)
    have hb : E.base w.1 = g q.1 := Env.base_eq hreg
    have hby := byteOf_load (env := E) (r := w.1) (off := w.2.1) hi (Nat.le_refl 8)
    have hbase : ((learn c w).envAt k (setG g w.2.2 (E.load w.1 w.2.1 8)) st.data).base w.1 = E.base w.1 := by
      show ((c.envAt k (setG g w.2.2 (E.load w.1 w.2.1 8)) st.data)).base w.1 = _
      rw [envAt_setG hrs]
      rfl
    show st.data.dmem.get? (((learn c w).envAt k (setG g w.2.2 (E.load w.1 w.2.1 8)) st.data).base w.1 +
      BitVec.ofNat 64 (w.2.1 + i)) = some (byteOf (setG g w.2.2 (E.load w.1 w.2.1 8) w.2.2) i)
    rw [setG_eq, hbase, hby, hb]
    show st.data.dmem.get? _ = some ((st.data.dmem.get? _).getD 0)
    cases hc : st.data.dmem.get? (g q.1 + BitVec.ofNat 64 (w.2.1 + i)) with
    | some v => rfl
    | none =>
      rw [hc] at hmap
      cases hmap
  · exact hU.m.known v hv i hi

/-- **A cut with the words `ws` named**, by ghosts that it does not mention. -/
theorem At2.learnAll (hH : ∀ g g' a, H g' a ↔ H g a) {P : (Nat → BitVec 64) → MachineData → Prop} :
    ∀ (ws : List (Nat × Nat × Nat)) {c : Cut2} {g : Nat → BitVec 64}, At2 k m0 fsz Out H c P g st rel →
      learnOk c ws = true →
      (∀ g', (∀ i, (∀ w ∈ ws, i ≠ w.2.2) → g' i = g i) → P g' st.data) →
      ∃ g', At2 k m0 fsz Out H (ws.foldl learn c) P g' st rel ∧ ∀ i, (∀ w ∈ ws, i ≠ w.2.2) → g' i = g i
  | [], _, g, hA, _, _ => ⟨g, hA, fun _ _ => rfl⟩
  | w :: ws, c, g, hA, hok, hP => by
    simp only [learnOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨h18, hrs⟩, hS⟩, ho⟩, hok⟩ := hok
    have ne : ∀ {x i}, (∀ v ∈ w :: ws, i ≠ v.2.2) → setG g w.2.2 x i = g i := fun h =>
      setG_ne (h w List.mem_cons_self)
    obtain ⟨x, h1⟩ := At2.learn1 hA hH h18 hrs hS ho fun x => hP _ fun i h => ne h
    obtain ⟨g', h2, h3⟩ := At2.learnAll hH ws h1 hok fun g' hg' => hP g' fun i h =>
      (hg' i fun v hv => h v (List.mem_cons_of_mem _ hv)).trans (ne h)
    exact ⟨g', h2, fun i h => (h3 i fun v hv => h v (List.mem_cons_of_mem _ hv)).trans (ne h)⟩

end

#guard_axioms At2.learnAll

end ProverAsm.Commit.X64.RunLayers
