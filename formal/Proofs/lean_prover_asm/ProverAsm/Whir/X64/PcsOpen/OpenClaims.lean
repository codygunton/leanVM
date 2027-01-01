module

public import ProverAsm.Whir.X64.PcsOpen.OpenPreAt
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Contract.Layout.ArgsUnique

/-!
# `pcs::open`: the claims and the configuration that it built

The new blocks as regions, and their content: the `StackClaim`s with the out-of-domain one as the last, and the `WhirConfig`.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## The new blocks as regions -/

theorem pt_pairwise : ∀ {ps : List (BitVec 64 × StackPoint)}, (∀ p ∈ ps, 8 ≤ p.1.toNat ∧ (p.2.lowPoint.length = 0 → p.1 = 8)) → ((ptBlocks ps).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) → (ptRs ps).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  | [], _, _ => List.Pairwise.nil
  | p :: ps, h, hp => by
    have hps := fun q hq => h q (List.mem_cons_of_mem _ hq)
    by_cases h0 : 0 < p.2.lowPoint.length
    · have e : ptBlocks (p :: ps) = (p.1, 24 * p.2.lowPoint.length) :: ptBlocks ps := by unfold ptBlocks; simp [h0]
      rw [e] at hp
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, pt_pairwise hps h2⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      by_cases hq0 : 0 < q.2.lowPoint.length
      · exact h1 _ (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hq0⟩, rfl⟩)
      · have e1 := (hps q hq).2 (by omega)
        have := (h p List.mem_cons_self).1
        refine .inr ?_
        show q.1.toNat + 24 * q.2.lowPoint.length ≤ p.1.toNat
        rw [e1, show (8 : BitVec 64).toNat = 8 from rfl]; omega
    · have e : ptBlocks (p :: ps) = ptBlocks ps := by unfold ptBlocks; simp [h0]
      rw [e] at hp
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, pt_pairwise hps hp⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have e1 := (h p List.mem_cons_self).2 (by omega)
      have := (hps q hq).1
      refine .inl ?_
      show p.1.toNat + 24 * p.2.lowPoint.length ≤ q.1.toNat
      rw [e1, show (8 : BitVec 64).toNat = 8 from rfl]; omega

theorem ge8 {x : BitVec 64} (h : x ≠ 0) (h8 : x.toNat % 8 = 0) : 8 ≤ x.toNat := by
  have : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
  omega

/-- A list pairwise apart stays so when each region becomes the start of its own. -/
theorem apart_start {x y x' y' : BitVec 64 × Nat} (h : Apart x.1 x.2 y.1 y.2) (e1 : x'.1 = x.1) (e2 : x'.2 ≤ x.2) (e3 : y'.1 = y.1) (e4 : y'.2 ≤ y.2) : Apart x'.1 x'.2 y'.1 y'.2 := by
  unfold Apart at h ⊢; rw [e1, e3]; omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {txt : List (BitVec 64 × List UInt8)} {σ : RtState} {d : MachineData}
  {g : Nat → BitVec 64} {c : Nat} {ps : List (BitVec 64 × StackPoint)}

/-- What the copied points give, the out-of-domain one with them. -/
def PtsOk (ps : List (BitVec 64 × StackPoint)) : Prop := ∀ p ∈ ps, p.1 ≠ 0 ∧ p.1.toNat % 8 = 0 ∧ (p.2.lowPoint.length = 0 → p.1 = 8)

omit [Kraken.Labels] in
theorem news_ok (hps : PtsOk ps) (hL : 0 < (Whir.ladderShape a.μ a.ρ).length ∧ (Whir.ladderShape a.μ a.ρ).length ≤ c) : ∀ r ∈ newRs a g ps, NewReg (copyBlocks a g c ps) r := by
  intro r hr
  simp only [newRs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | hr | rfl | rfl
  · exact .inl ⟨by show 0 < 56 * _; omega, _, List.mem_cons_self, rfl, le_rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    by_cases h0 : 0 < p.2.lowPoint.length
    · exact .inl ⟨by show 0 < 24 * _; omega, _, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using h0⟩, rfl⟩)), rfl, le_rfl⟩
    · exact .inr (Prod.ext ((hps p hp).2.2 (by omega)) (show 24 * _ = 0 by omega))
  · exact .inl ⟨by show 0 < 8 * _; omega, (g 40, 8 * c), List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl, by show 8 * _ ≤ 8 * _; omega⟩
  · exact .inl ⟨by show 0 < 8 * _; omega, (g 41, 8 * c), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, by show 8 * _ ≤ 8 * _; omega⟩

omit [Kraken.Labels] in
theorem news_pairwise (hps : PtsOk ps) (hL : (Whir.ladderShape a.μ a.ρ).length ≤ c) (h8 : 8 ≤ (g 45).toNat ∧ 8 ≤ (g 40).toNat ∧ 8 ≤ (g 41).toNat) (hp : (copyBlocks a g c ps).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) :
    (newRs a g ps).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
  rw [List.pairwise_append] at h2
  obtain ⟨h2, h3, h4⟩ := h2
  have pt : ∀ r ∈ ptRs ps, r ∈ ptBlocks ps ∨ r = (8, 0) := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    by_cases h0 : 0 < p.2.lowPoint.length
    · exact .inl (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using h0⟩, rfl⟩)
    · exact .inr (Prod.ext ((hps p hp).2.2 (by omega)) (show 24 * _ = 0 by omega))
  have e40 : ∀ r ∈ [(g 40, 8 * (Whir.ladderShape a.μ a.ρ).length), (g 41, 8 * (Whir.ladderShape a.μ a.ρ).length)], ∃ x ∈ ladBlocks g c, r.1 = x.1 ∧ r.2 ≤ x.2 ∧ 8 ≤ r.1.toNat := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(g 40, 8 * c), List.mem_cons_self, rfl, by show 8 * _ ≤ 8 * _; omega, h8.2.1⟩
    · exact ⟨(g 41, 8 * c), List.mem_cons_of_mem _ List.mem_cons_self, rfl, by show 8 * _ ≤ 8 * _; omega, h8.2.2⟩
  refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_append.mpr ⟨pt_pairwise (fun p hp => ⟨ge8 (hps p hp).1 (hps p hp).2.1, (hps p hp).2.2⟩) h2, ?_, fun r hr x hx => ?_⟩⟩
  · rcases List.mem_append.mp hr with hr | hr
    · rcases pt r hr with hr | rfl
      · exact h1 r (List.mem_append_left _ hr)
      · exact .inr h8.1
    · obtain ⟨x, hx, e1, e2, -⟩ := e40 r hr
      exact apart_start (h1 x (List.mem_append_right _ hx)) rfl le_rfl e1 e2
  · exact List.pairwise_pair.mpr (apart_start (List.pairwise_pair (R := fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2).mp h3) rfl (by show 8 * _ ≤ 8 * _; omega) rfl (by show 8 * _ ≤ 8 * _; omega))
  · obtain ⟨y, hy, e1, e2, e3⟩ := e40 x hx
    rcases pt r hr with hr | rfl
    · exact apart_start (h4 r hr y hy) rfl le_rfl e1 e2
    · exact .inl e3

/-! ## Their content -/

omit [Kraken.Labels] in
theorem Us.sub {d : DataMem} {b : BitVec 64} {ws : List Nat} (h : BytesAt d b (wordsLE ws)) (hw : ∀ w ∈ ws, w < 2 ^ 64) (i : Nat) (hi : i < ws.length) : UsizeAt d (off b (8 * i)) ws[i] := us_of_bytes hw h i hi

omit [Kraken.Labels] in
/-- **The claims, each with its point.** -/
theorem claims_at {B : BitVec 64} (hw : NoWrap B (56 * ps.length)) (hps : PtsOk ps) (hws : ∀ p ∈ ps, ∀ w ∈ claimWords p.1 p.2, w < 2 ^ 64) (hlen : ∀ p ∈ ps, p.2.lowPoint.length < 2 ^ 63 ∧ NoWrap p.1 (24 * p.2.lowPoint.length))
    (h1 : ∀ t ∈ slotText B ps, BytesAt d.dmem t.1 t.2) (h2 : ∀ t ∈ ptText ps, BytesAt d.dmem t.1 t.2) : StackClaimsAt d.dmem B (ps.map (·.1)) (ps.map (·.2)) := by
  refine ⟨by rw [List.length_map]; exact hw, by rw [List.length_map, List.length_map], fun i hi hi' => ?_⟩
  have hi0 : i < ps.length := by rwa [List.length_map] at hi
  have hm : ps[i] ∈ ps := List.getElem_mem hi0
  have hb := h1 _ (List.mem_mapIdx.mpr ⟨i, hi0, rfl⟩)
  have u := fun j hj => Us.sub hb (hws _ hm) j hj
  simp only [List.getElem_map]
  have hp := hps _ hm
  have hl := hlen _ hm
  refine ⟨⟨⟨ps[i].2.lowPoint.length, ?_, u 1 (by show 1 < 7; decide), u 2 (by show 2 < 7; decide), le_rfl, hl.1, hp.1, hp.2.1⟩, hl.2, ?_⟩, u 3 (by show 3 < 7; decide), ?_⟩
  · have := u 0 (by show 0 < 7; decide)
    rwa [show off (off B (56 * i)) (8 * 0) = off B (56 * i) from BitVec.add_zero _] at this
  · by_cases h0 : 0 < ps[i].2.lowPoint.length
    · exact h2 _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hm, by simpa using h0⟩, rfl⟩)
    · rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)]
      exact fun _ hi => absurd hi (Nat.not_lt_zero _)
  · rw [toBytes_words]
    refine us_bytes fun j hj => ?_
    have h3 : j < 3 := hj
    have := u (4 + j) (by show 4 + j < 7; omega)
    rw [show off (off (off B (56 * i)) 32) (8 * j) = off (off B (56 * i)) (8 * (4 + j)) by unfold off; rw [BitVec.add_assoc _ (BitVec.ofNat 64 32), ← BitVec.ofNat_add, show 32 + 8 * j = 8 * (4 + j) by omega]]
    interval_cases j <;> exact this

omit [Kraken.Labels] in
theorem zip_maps : ∀ {xs : List (Nat × Nat)} {qs : List Nat}, xs.length = qs.length → (List.zipWith (fun (g : Nat × Nat) q ↦ (⟨g.1, g.2, q⟩ : Whir.Level)) xs qs).map (·.fold) = xs.map (·.1) ∧
    (List.zipWith (fun (g : Nat × Nat) q ↦ (⟨g.1, g.2, q⟩ : Whir.Level)) xs qs).map (·.logInvRate) = xs.map (·.2) ∧ (List.zipWith (fun (g : Nat × Nat) q ↦ (⟨g.1, g.2, q⟩ : Whir.Level)) xs qs).map (·.queries) = qs
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, q :: qs, h => by
    obtain ⟨h1, h2, h3⟩ := zip_maps (Nat.succ.inj h)
    simp only [List.zipWith_cons_cons, List.map_cons, h1, h2, h3, and_self]

end
end
end ProverAsm.Whir.X64.PcsOpen
