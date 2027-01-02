module

public import ProverAsm.Whir.Rec.Commit.State
public import ProverAsm.Contract.Whir.RecImage
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A level's next commitment: words that the code reads outside its frame

- `cfg_read`, `cfg_word`: a word of the configuration's arrays.
- `got_read`, `got_word`: a GOT slot of the runtime. `topo_read`, `topo_words`: `TOPOLOGY`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

set_option linter.unusedSectionVars false

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f : Nat}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m

theorem inRange_part {a : BitVec 64} {n o k : Nat} (hw : NoWrap a n) (hk : o + k ≤ n) {q : BitVec 64} (h : InRange (off a o) k q) : InRange a n q := by
  have e : o < 2 ^ 64 ∨ k = 0 := by unfold NoWrap at hw; omega
  by_cases h0 : k = 0
  · subst h0
    exact absurd h (Nat.not_lt_zero _)
  · unfold NoWrap at hw
    have e1 : (off a o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1] at h
    rw [inRange_iff (by omega)]
    omega

/-- A byte of the configuration, now as at the entry. -/
theorem cfg_byte (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home') (h : Kept') {r : BitVec 64 × Nat} (hr : r ∈ a.configBufs.regions a.levels.length) {q : BitVec 64} (hq : InRange r.1 r.2 q)
    (hm : (m0.dmem.get? q).isSome) : m.dmem.get? q = m0.dmem.get? q ∧ ¬ scratchRet m0 S q ∧ ¬ InRange (off (rspOf m0) 8) 8 q := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, htk⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, hscr, ⟨-, -, -, hsh, -, -⟩⟩ := hE.pre
  have hmem : r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have h1 := hreg.1 r hmem
  have hown : ¬ σ.own q := by
    have := h1.2.1 _ hq
    rwa [off, eq_add_off] at this
  have hstk : ¬ scratchRet m0 S q := fun hx ↦ by
    have hr1 := H.rsp
    exact not_both_of_apart h1.1.2 h1.1.1 (by unfold NoWrap; rw [H.sub (Nat.le_refl _)]; omega) hq hx
  have hpool : ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q) := fun hx ↦ (hsh q hx).2.2.2 ⟨r, List.mem_append_right _ hmem, hq⟩
  have hsep : ∀ b ∈ (a.ps, proverStateBytes) :: (a.owned ++ a.psBufs.blocks), ¬ InRange b.1 b.2 q := fun b hb hx ↦ by
    have hp : ((a.regions ++ a.owned) ++ a.psBufs.blocks).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := hreg.2
    have hr' : r ∈ a.regions := List.mem_append_right _ hr
    have ha : Apart b.1 b.2 r.1 r.2 := by
      rcases List.mem_cons.mp hb with rfl | hb
      · have h2 := (List.pairwise_append.mp (List.pairwise_append.mp hp).1).1
        exact (List.pairwise_append.mp h2).2.2 _ (by simp) r hr
      · rw [List.append_assoc] at hp
        exact Or.symm ((List.pairwise_append.mp hp).2.2 r hr' b hb)
    have hb' : b ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
      rw [List.append_assoc]
      exact (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_append_left _ (by simp [RecArgs.regions])) (List.mem_append_right _)
    exact not_both_of_apart ha (hreg.1 b hb').1.1 h1.1.1 hx hq
  refine ⟨h.quiet hm hown hstk (fun hx ↦ hscr q hx ⟨r, List.mem_append_left _ hmem, hq⟩) (fun hx ↦ hpool (.inl (.inl hx))) (fun h2 hx ↦ hpool (.inr (hx.elim (fun hx ↦ .inr ⟨h2, hx⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩)))
    ?_ fun ⟨b, hb, hx⟩ ↦ hsep b hb hx, hstk, fun hx ↦ (hE.arg.2.2 q hx).2.1 ⟨r, ?_, hq⟩⟩
  · rintro rfl
    exact (htk _ (.inr (.inr (by simp [InRange])))).1 ⟨r, List.mem_append_right _ (List.mem_append_left _ hmem), hq⟩
  · rw [List.append_assoc, List.append_assoc]
    exact List.mem_append_right _ (by rw [← List.append_assoc]; exact hmem)

/-- **Word `j` of an array of the configuration.** -/
theorem cfg_word (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home') (h : Kept') {b : BitVec 64} {ns : List Nat} (hr : (b, 8 * a.levels.length) ∈ a.configBufs.regions a.levels.length)
    (hl : ns.length = a.levels.length) (hu : UsizesAt m0.dmem b ns) {j : Nat} (hj : j < ns.length) :
    WordAt m.dmem (off b (8 * j)) 8 ns[j] ∧ ReadOk S 8 m0 m.dmem (off b (8 * j), 8) := by
  have hw : NoWrap b (8 * a.levels.length) := hl ▸ hu.1
  have h0 := ProverAsm.Bus.X64.wordAt_of_usizeAt (hu.2 j hj)
  have hb : (off b (8 * j)).toNat = b.toNat + 8 * j := toNat_add_ofNat _ _ (by unfold NoWrap at hw; omega)
  have hk : ∀ q, InRange (off b (8 * j)) 8 q → m.dmem.get? q = m0.dmem.get? q ∧ ¬ scratchRet m0 S q ∧ ¬ InRange (off (rspOf m0) 8) 8 q := fun q hq ↦
    cfg_byte hE H h hr (inRange_part hw (by omega) hq) (mapped_in h0.1 hq)
  have h1 : WordAt m.dmem (off b (8 * j)) 8 ns[j] := h0.of_agree fun i hi ↦ (hk _ (inRange_lt' hi)).1
  exact ⟨h1, by show 0 < 8; decide, by unfold NoWrap at hw ⊢; simp only; rw [hb]; omega, h1.1, fun q hq ↦ (hk q hq).2⟩

/-- The next level's folds and rate. -/
theorem cfg_next (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home') (h : Kept') {i : Nat} {next : Whir.Level} (hn : a.levels[i + 1]? = some next) :
    (WordAt m.dmem (off a.configBufs.folds (8 * (i + 1))) 8 next.fold ∧ ReadOk S 8 m0 m.dmem (off a.configBufs.folds (8 * (i + 1)), 8)) ∧
      (WordAt m.dmem (off a.configBufs.rates (8 * (i + 1))) 8 next.logInvRate ∧ ReadOk S 8 m0 m.dmem (off a.configBufs.rates (8 * (i + 1)), 8)) ∧
        Apart (off a.configBufs.folds (8 * (i + 1))) 8 (off a.configBufs.rates (8 * (i + 1))) 8 := by
  obtain ⟨-, -, -, -, -, -, ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hE.pre
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hn
  have w1 := cfg_word hE H h (b := a.configBufs.rates) (by simp [ConfigBufs.regions]) (by simp) h1 (j := i + 1) (by simpa using hl)
  have w2 := cfg_word hE H h (b := a.configBufs.folds) (by simp [ConfigBufs.regions]) (by simp) h2 (j := i + 1) (by simpa using hl)
  rw [List.getElem_map] at w1 w2
  refine ⟨w2, w1, ?_⟩
  have hp : (a.configBufs.regions a.levels.length).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    have := (List.pairwise_append.mp (List.pairwise_append.mp hreg.2).1).1
    exact (List.pairwise_append.mp this).2.1
  have ha : Apart a.configBufs.rates (8 * a.levels.length) a.configBufs.folds (8 * a.levels.length) := (List.pairwise_cons.mp hp).1 (a.configBufs.folds, 8 * a.levels.length) (by simp)
  have e1 : NoWrap a.configBufs.rates (8 * a.levels.length) := by simpa using h1.1
  have e2 : NoWrap a.configBufs.folds (8 * a.levels.length) := by simpa using h2.1
  have f1 : (off a.configBufs.rates (8 * (i + 1))).toNat = a.configBufs.rates.toNat + 8 * (i + 1) := toNat_add_ofNat _ _ (by unfold NoWrap at e1; omega)
  have f2 : (off a.configBufs.folds (8 * (i + 1))).toNat = a.configBufs.folds.toNat + 8 * (i + 1) := toNat_add_ofNat _ _ (by unfold NoWrap at e2; omega)
  unfold Apart at ha ⊢
  rw [f1, f2]
  omega

end

end

end ProverAsm.Whir.Rec.Commit
