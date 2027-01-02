module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsJob
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitJoin
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Claims
import ProverAsm.Runtime.EndState

/-!
# `Witness::prove`'s `BitFold` dispatch: the blocks that the claims keep (x86-64)

Each claim keeps two blocks for each of its groups' `BitFold`s (`OpenFolds.FoldsAt`). Which worker runs which groups is not known, so the blocks are
named by the group:

- `foldsNb`: the blocks of all groups' `BitFold`s, in the groups' order; `foldsNb_zip`: as `P883` lists them;
- `FoldsNew`: each group's `BitFold` in the output, and its blocks new blocks of the run, none empty, pairwise apart;
- `foldsNew_of`: from the claims' ends, for any tiling of the groups.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- The blocks of the `BitFold`s, whose places `tn` says, group by group. -/
def foldsNb (c : Call) (tn : Nat → BitVec 64 × BitVec 64) : List Region :=
  (List.range (nG c)).flatMap fun t ↦ foldBl (rowM c ((groupsM c).getD t (0, []))) (tn t)

/-- **What the dispatch's claims leave** in memory `d`, from the head's `d0` (runtime `σc`, lines `lines`) to the runtime `σ'` with the lines `lines'`:
each group's `BitFold` in the output, its blocks new blocks of the run, none empty, pairwise apart. -/
structure FoldsNew [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (tn : Nat → BitVec 64 × BitVec 64) (d : DataMem) : Prop where
  fold : ∀ t < nG c, FoldAt d (g 108 + BitVec.ofNat 64 (56 * t)) (rowM c ((groupsM c).getD t (0, []))) (tn t).1 (tn t).2
  new : NewBlocks c σc lines d0 σ' lines' (foldsNb c tn)
  pos : ∀ b ∈ foldsNb c tn, 0 < b.2
  apart : (foldsNb c tn).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2

end

public section

/-- The blocks as `P883` lists them. -/
theorem foldsNb_zip {c : Call} {tn : Nat → BitVec 64 × BitVec 64} :
    ((groupsM c).zip ((List.range (nG c)).map tn)).flatMap (fun x ↦ foldBl (rowM c x.1) x.2) = foldsNb c tn := by
  have e : (groupsM c).zip ((List.range (nG c)).map tn) = (List.range (nG c)).map fun t ↦ ((groupsM c).getD t (0, []), tn t) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    have hi : i < (groupsM c).length := by simpa using h2
    rw [List.getElem_zip, List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [e, List.flatMap_map]
  rfl

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {sps : List (BitVec 64)} {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}

/-- **The groups' `BitFold`s from the claims' ends**: each claim of a tiling kept its blocks, live in `σ'`, in no worker's line, new or an old line's;
no block is two claims'. -/
theorem foldsNew_of {d0 : MachineData} {d : DataMem} {cs : List Claim} {gs : Claim → List (BitVec 64 × Nat)} {T : Nat} (ht : Tiles T 0 (nG c) cs)
    (hQ : ∀ cl ∈ cs, OpenFolds.foldsQ (layF c g sps) cl (gs cl) d ∧ ∀ b ∈ gs cl, b ∈ σ'.live ∧ (∀ w < c.X.T, b ∉ lineTok (lines' w)) ∧
      (b ∉ σc.live ∨ ∃ w < c.X.T, b ∈ lineTok (lines w)))
    (hdis : ∀ cl ∈ cs, ∀ cl' ∈ cs, cl ≠ cl' → ∀ b ∈ gs cl, b ∉ gs cl') (hla : LiveApart σ' d)
    (hln : ∀ w < c.X.T, 0 < (lines' w).2 → lineBlock (lines' w) ∈ σ'.live)
    (hborn : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ p, InRange b.1 b.2 p → RtMem σc c.X.T lines d0.dmem p) :
    ∃ tn, FoldsNew c g σc lines d0 σ' lines' tn d := by
  have hF : ∀ cl, ∃ f : Nat → BitVec 64 × BitVec 64, cl ∈ cs → gs cl = (layF c g sps).blks f cl.start (cl.stop - cl.start) ∧
      (∀ u < cl.stop - cl.start, FoldAt d ((layF c g sps).outA (cl.start + u)) ((layF c g sps).row (cl.start + u)) (f (cl.start + u)).1 (f (cl.start + u)).2) ∧
      (∀ b ∈ gs cl, 0 < b.2) ∧ (gs cl).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := fun cl ↦ by
    by_cases h : cl ∈ cs
    · obtain ⟨⟨f, e, h1, h2, h3⟩, -⟩ := hQ cl h
      exact ⟨f, fun _ ↦ ⟨e, h1, fun b hb ↦ (h2 b hb).2.2, h3⟩⟩
    · exact ⟨fun _ ↦ (0, 0), fun h' ↦ absurd h' h⟩
  choose F hF using hF
  have hC : ∀ t, ∃ cl : Claim, t < nG c → cl ∈ cs ∧ cl.start ≤ t ∧ t < cl.stop := fun t ↦ by
    by_cases h : t < nG c
    · obtain ⟨cl, h1, h2, h3⟩ := OpenFolds.tiles_cover ht (Nat.zero_le t) h
      exact ⟨cl, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨⟨0, 0, 0⟩, fun h' ↦ absurd h' h⟩
  choose C hC using hC
  have hm : ∀ t < nG c, ∀ b ∈ foldBl (rowM c ((groupsM c).getD t (0, []))) (F (C t) t), b ∈ gs (C t) ∧
      (b = (layF c g sps).nB t (F (C t) t).2 ∨ b = (layF c g sps).tB t (F (C t) t).1) := fun t h b hb ↦ by
    obtain ⟨h1, h2, h3⟩ := hC t h
    have hx := OpenFolds.blks_mem (layF c g sps) (F (C t)) (C t).start (n := (C t).stop - (C t).start) (u := t - (C t).start) (by omega)
    rw [show (C t).start + (t - (C t).start) = t by omega, ← (hF _ h1).1] at hx
    simp only [foldBl, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨hx.1, .inr rfl⟩
    · exact ⟨hx.2, .inl rfl⟩
  have hsym : ∀ {a b : BitVec 64 × Nat}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ Or.symm h
  have hmem : ∀ {b}, b ∈ foldsNb c (fun t ↦ F (C t) t) → ∃ t < nG c, b ∈ foldBl (rowM c ((groupsM c).getD t (0, []))) (F (C t) t) := fun hb ↦ by
    obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hb
    exact ⟨t, List.mem_range.1 ht, hb⟩
  refine ⟨fun t ↦ F (C t) t, fun t h ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hC t h
    have := (hF _ h1).2.1 (t - (C t).start) (by omega)
    rwa [show (C t).start + (t - (C t).start) = t by omega] at this
  · obtain ⟨t, h, hb⟩ := hmem hb
    obtain ⟨h1, -⟩ := hm t h b hb
    obtain ⟨b1, b2, b3⟩ := (hQ _ (hC t h).1).2 b h1
    have hnw := (hla.2.2 b b1).2.1
    refine ⟨b1, fun p hp ↦ ⟨?_, fun i hi hin ↦ ?_⟩⟩
    · rcases b3 with b3 | ⟨w, hw, b3⟩
      · exact hborn b b1 b3 p hp
      · unfold lineTok at b3
        split at b3
        · exact .inr (.inr ⟨w, hw, List.mem_singleton.1 b3 ▸ hp⟩)
        · exact absurd b3 List.not_mem_nil
    · have h0 : 0 < (lines' i).2 := by
        by_contra h0
        have : (lineBlock (lines' i)).2 = 0 := by show lineBytes * (lines' i).2 = 0; rw [Nat.le_zero.mp (Nat.not_lt.mp h0), Nat.mul_zero]
        unfold InRange at hin
        omega
      have hl := hln i hi h0
      have hne : b ≠ lineBlock (lines' i) := fun e ↦ b2 i hi (by unfold lineTok; rw [ite_eq_left h0, e]; exact List.mem_singleton_self _)
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (live_apart hla.2.1 b b1 _ hl hne) hnw (hla.2.2 _ hl).2.1 hin hp
  · obtain ⟨t, h, hb⟩ := hmem hb
    exact (hF _ (hC t h).1).2.2.1 b (hm t h b hb).1
  · refine List.pairwise_flatMap.2 ⟨fun t h ↦ ?_, List.pairwise_lt_range.imp_of_mem fun {t t'} h h' hlt a ha b hb ↦ ?_⟩
    · have h := List.mem_range.1 h
      obtain ⟨h1, h2, h3⟩ := hC t h
      have hp := (hF _ h1).2.2.2
      rw [(hF _ h1).1] at hp
      have := (OpenFolds.blks_pair (layF c g sps) hp).1 (t - (C t).start) (by omega)
      rw [show (C t).start + (t - (C t).start) = t by omega] at this
      exact List.pairwise_cons.2 ⟨fun x hx ↦ by rw [List.mem_singleton.1 hx]; exact hsym this, List.pairwise_singleton _ _⟩
    · have h := List.mem_range.1 h
      have h' := List.mem_range.1 h'
      obtain ⟨a1, a2⟩ := hm t h a ha
      obtain ⟨b1, b2⟩ := hm t' h' b hb
      obtain ⟨h1, h2, h3⟩ := hC t h
      obtain ⟨h1', h2', h3'⟩ := hC t' h'
      by_cases e : C t = C t'
      · have hp := (hF _ h1').2.2.2
        rw [(hF _ h1').1] at hp
        rw [e] at a2 h2 h3
        refine hsym ((OpenFolds.blks_pair (layF c g sps) hp).2 (t' - (C t').start) (by omega) (t - (C t').start) (by omega) b a ?_ ?_)
        · rwa [show (C t').start + (t' - (C t').start) = t' by omega]
        · rwa [show (C t').start + (t - (C t').start) = t by omega]
      · exact live_apart hla.2.1 a ((hQ _ h1).2 a a1).1 b ((hQ _ h1').2 b b1).1 fun e' ↦ hdis _ h1 _ h1' e a a1 (e' ▸ b1)

end

#guard_axioms foldsNew_of

end ProverX64V3Clmul.KeccakGkr.Prove
