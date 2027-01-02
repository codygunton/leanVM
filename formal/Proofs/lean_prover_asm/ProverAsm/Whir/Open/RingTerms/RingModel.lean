module

public import ProverAsm.Whir.Open.RingTerms.Point
public import ProverAsm.Whir.Open.Claims.NewLast
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The ring of the terms: its model and its layout

- `ringed_all`, `openLanes_eq`: the terms and the lanes' factors of the cut at 3438.
- `slot_ring`: a `Ring` from its fifteen words and its parts.
- `Built.push_ring`: the first ring goes to its place.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (vecBlock_one vecBlock_none)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks

@[expose] public section

/-- **The ring of the one ring claim.** -/
def ringOf (a : OpenArgs) : Ring := { fold := lowWeights a, eHi := highTable a, point := a.point, xOffset := ringBlock a.μ a.layout % 2 ^ openLane a, first := a.rest.length }

/-- The lanes' factors of the ring claim. -/
def ringLane (a : OpenArgs) : List Factor := ((ringFacs a).drop 10).drop (openLane a - 10)

/-- The terms with the ring. -/
def ringedTerms (a : OpenArgs) : Model.Whir.StackOpen.Terms := { activeTerms a with rings := [ringOf a] }

/-- The ring's fifteen words. -/
def ringSlot (a : OpenArgs) (t N hp zp : BitVec 64) (hcap : Nat) : List (Nat × Nat) :=
  [(0, 128), (8, t.toNat), (16, 128), (24, 3072), (32, N.toNat), (40, 3072), (48, 128), (56, hcap), (64, hp.toNat), (72, 2 ^ (openLane a - 10)), (80, a.point.length), (88, zp.toNat), (96, a.point.length),
    (104, ringBlock a.μ a.layout % 2 ^ openLane a), (112, a.rest.length)]

end

public section

theorem lane_min {a : OpenArgs} (h : 16 ≤ a.μ) : min (openLane a) lowVarsMax = lowVarsMax := Nat.min_eq_right (by unfold openLane lowVarsMax; omega)

section
attribute [local irreducible] extendTable

theorem ring_step (a : OpenArgs) (lanes : Array E) : [openRing a].zipIdx.foldl (ringStep a.μ (openLane a) lowVarsMax a.rest.length (ringOffset a.μ a.layout)) ([], lanes) = ([ringOf a], extendTable lanes (ringLane a)) := rfl

theorem openLanes_eq (a : OpenArgs) : openLanes a = extendTable (openClaims a).2.1 (ringLane a) := congrArg Prod.snd (ring_step a _)

theorem ringed_all {a : OpenArgs} (h : 16 ≤ a.μ) : ringedTerms a = (openBasis a).terms := by
  have hr : (openBasis a).terms.rings = [ringOf a] := by
    have hp : (openPoints a).length = a.rest.length := by rw [openPoints, List.length_map]
    unfold openBasis initialBasis
    simp only [lane_min h, hp, ring_step]
  unfold ringedTerms activeTerms
  rw [← hr]

end

section
variable {d : DataMem} {v p : BitVec 64}

/-- A `Vec` whose elements have no fact. -/
theorem vec_units {c size al : Nat} (hc : UsizeAt d v c) (hp : UsizeAt d (off v 8) p.toNat) (hl : UsizeAt d (off v 16) c) (h63 : c < 2 ^ 63) (h0 : p ≠ 0) (ha : p.toNat % al = 0) (hw : NoWrap p (size * c)) :
    VecOfAt d v p size al (fun _ (_ : Unit) ↦ True) (List.replicate c ()) :=
  ⟨⟨_, hc, by rw [List.length_replicate], h63⟩, hp, by rw [List.length_replicate]; exact hl, h0, ha, by rw [List.length_replicate]; exact hw, fun _ _ ↦ trivial⟩

theorem Elems.vec {xs : List E} {c : Nat} (h : Elems d p xs) (hc : UsizeAt d v c) (hp : UsizeAt d (off v 8) p.toNat) (hl : UsizeAt d (off v 16) xs.length) (h63 : c < 2 ^ 63) (hle : xs.length ≤ c) : VecEOf d v xs :=
  ⟨p, ⟨_, hc, hle, h63⟩, hp, hl, h.ne, h.align, h.es.1, fun _ hi ↦ esBytes_get h.es.2 hi⟩

end

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k cap hcap rcap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b tp t N hp zp q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

/-- **The ring** from the words of its place and its parts. -/
theorem slot_ring {d : DataMem} {s : BitVec 64} (b1 : 16 ≤ a.μ) (u : ∀ w ∈ ringSlot a t N hp zp hcap, UsizeAt d (off s w.1) w.2) (hf : FoldBytes a t N d) (hh : Elems d hp (highTable a).toList) (hz : Elems d zp a.point)
    (hhc : 2 ^ (openLane a - 10) ≤ hcap ∧ hcap < 2 ^ 63) (hfew : 24 * a.point.length < 2 ^ 63) (ht : t ≠ 0 ∧ NoWrap t 795648) (hN : N ≠ 0 ∧ NoWrap N 196608) :
    RingAt d s (ringOf a) ∧ ringBlocks d s = [(t, 795648), (N, 196608), (hp, 24 * hcap)] ++ pointBlock a zp := by
  have hlw : (lowWeights a).size / 8 = 128 := by rw [lowWeights_size b1]
  have hhs : (highTable a).toList.length = 2 ^ (openLane a - 10) := by rw [Array.length_toList, highTable_size b1]
  have hp2 : 0 < 2 ^ (openLane a - 10) := Nat.two_pow_pos _
  have U : ∀ i (hi : i < 15), UsizeAt d (off s ((ringSlot a t N hp zp hcap)[i]'hi).1) ((ringSlot a t N hp zp hcap)[i]'hi).2 := fun i hi ↦ u _ (List.getElem_mem hi)
  have u0 : UsizeAt d s 128 := by have := u (0, 128) List.mem_cons_self; rwa [off_zero] at this
  have u1 : UsizeAt d (off s 8) t.toNat := U 1 (by decide)
  have u2 : UsizeAt d (off s 16) 128 := U 2 (by decide)
  have u3 : UsizeAt d (off s 24) 3072 := U 3 (by decide)
  have u4 : UsizeAt d (off (off s 24) 8) N.toNat := by rw [off_off]; exact U 4 (by decide)
  have u5 : UsizeAt d (off (off s 24) 16) 3072 := by rw [off_off]; exact U 5 (by decide)
  have u6 : UsizeAt d (off s 48) 128 := U 6 (by decide)
  have u7 : UsizeAt d (off s 56) hcap := U 7 (by decide)
  have u8 : UsizeAt d (off (off s 56) 8) hp.toNat := by rw [off_off]; exact U 8 (by decide)
  have u9 : UsizeAt d (off (off s 56) 16) (2 ^ (openLane a - 10)) := by rw [off_off]; exact U 9 (by decide)
  have u10 : UsizeAt d (off s 80) a.point.length := U 10 (by decide)
  have u11 : UsizeAt d (off (off s 80) 8) zp.toNat := by rw [off_off]; exact U 11 (by decide)
  have u12 : UsizeAt d (off (off s 80) 16) a.point.length := by rw [off_off]; exact U 12 (by decide)
  have u13 : UsizeAt d (off s 104) (ringBlock a.μ a.layout % 2 ^ openLane a) := U 13 (by decide)
  have u14 : UsizeAt d (off s 112) a.rest.length := U 14 (by decide)
  refine ⟨⟨⟨⟨t, ?_, hf.look⟩, ⟨N, ?_, hf.nib⟩, ?_⟩, hh.vec u7 u8 (by rw [hhs]; exact u9) hhc.2 (by rw [hhs]; exact hhc.1), hz.vec u10 u11 u12 (by show a.point.length < _; omega) (Nat.le_refl _), u13, u14⟩, ?_⟩
  · show VecOfAt d s t (24 * 259) 8 _ (List.replicate ((lowWeights a).size / 8) ())
    rw [hlw]
    exact vec_units u0 u1 u2 (by decide) ht.1 hf.align ht.2
  · show VecOfAt d (off s 24) N 64 1 _ (List.replicate (24 * ((lowWeights a).size / 8)) ())
    rw [hlw]
    exact vec_units u3 u4 u5 (by decide) hN.1 (Nat.mod_one _) hN.2
  · show UsizeAt d (off s 48) ((lowWeights a).size / 8)
    rw [hlw]
    exact u6
  · unfold ringBlocks pointBlock
    rw [vecBlock_one u0 u1 (by decide), vecBlock_one u3 u4 (by decide), vecBlock_one u7 u8 (by omega)]
    by_cases h0 : a.point.length = 0
    · rw [ite_eq_left h0, vecBlock_none (h0 ▸ u10)]
      rfl
    · rw [ite_eq_right h0, vecBlock_one u10 u11 h0]
      rfl

theorem _root_.ProverAsm.Whir.Open.Built.rgs (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) : ∀ b ∈ ringsBlocks m.dmem (ofr m0 5320) Te.rings.length, b ∈ own ∧ b ∉ x := fun b hb ↦ by
  refine B.held (List.mem_append_left _ ((rings_perm _ _ _ _).mem_iff.mpr (List.mem_append_left _ ?_)))
  rwa [ofr_off]

/-- **The first ring**: after a step that writes its place, at the start of the rings' buffer at `q`, and the length. Its blocks `Nw` were among the body's others, `x`. -/
theorem _root_.ProverAsm.Whir.Open.Built.push_ring {P : Ring} {Nw : List (BitVec 64 × Nat)} {L more' : List (Nat × Nat)} {m' : MachineData} (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) (h0 : Te.rings = [])
    (c0 : UsizeAt m.dmem (ofr m0 5320) rcap) (c3 : UsizeAt m.dmem (ofr m0 5328) q.toNat) (hroom : 0 < rcap) (hc63 : rcap < 2 ^ 63) (hal : q.toNat % 8 = 0)
    (k1 : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m') (k2 : Same m0 a.ps L (own.filter (· ∉ [(q, 120 * rcap)])) m.dmem m'.dmem) (hL : keepsBut L 72 96 = true)
    (he : Eqs m.dmem m'.dmem (ofr m0 5320) 16) (hlen : UsizeAt m'.dmem (ofr m0 5336) 1) (hring : RingAt m'.dmem q P) (hN : ringBlocks m'.dmem q = Nw) (hpm : (x' ++ Nw).Perm x) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x' { Te with rings := [P] } F more' m' := by
  have hxo : ∀ c ∈ x, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hrg := B.rgs
  have hnd := (((rings_perm m.dmem (ofr m0 5248) Te.patterns.length Te.rings.length).append_right (vecBlock m.dmem (ofr m0 11864) 24)).append_left x).nodup_iff.mp B.busy_nodup
  have hl0 : Te.rings.length = 0 := by rw [h0]; rfl
  have c3' : UsizeAt m.dmem (off (ofr m0 5320) 8) q.toNat := by rw [ofr_off]; exact c3
  have hV : vecBlock m.dmem (ofr m0 5320) 120 = [(q, 120 * rcap)] := vecBlock_one c0 c3' (by omega)
  have hB0 : ringsBlocks m.dmem (ofr m0 5320) Te.rings.length = [(q, 120 * rcap)] := by rw [hl0]; unfold ringsBlocks; rw [hV]; rfl
  rw [ofr_off, hB0] at hnd
  rw [hB0] at hrg
  have hqo : (q, 120 * rcap) ∈ own := (hrg _ List.mem_cons_self).1
  have hlq := own_live B.mid.kept hqo
  simp only at hlq
  have d0 := (he.mono (k := 8) (by decide)).usize c0
  have d3 := (he.sub (o := 8) (k := 8) (by decide)).usize c3'
  have hvn : VecOfAt m'.dmem (ofr m0 5320) q 120 8 (RingAt m'.dmem) [P] :=
    ⟨⟨rcap, d0, hroom, hc63⟩, d3, by rw [ofr_off]; exact hlen, hlq.2.2.1, hal, by show NoWrap q 120; unfold NoWrap; omega, fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      rw [Nat.mul_zero, off_zero]
      exact hring⟩
  have hp2 : (x' ++ ([(q, 120 * rcap)] ++ Nw)).Perm (x ++ [(q, 120 * rcap)]) := by
    refine (List.perm_append_comm.append_left x').trans ?_
    rw [← List.append_assoc]
    exact hpm.append_right _
  have hnd2 : (x ++ [(q, 120 * rcap)]).Nodup := by
    rw [List.append_assoc, ← List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).1
  refine B.set_rings (old := [(q, 120 * rcap)]) (new := [(q, 120 * rcap)] ++ Nw) (Q := []) (rs := [P]) k1 ⟨k2.frame, k2.held.sub fun c hc ↦ ?_, k2.state⟩ hL
    ⟨fun _ hc _ ↦ hc, fun c hc ↦ (List.mem_append.mp (hp2.mem_iff.mp hc)).elim (hxo c) fun hc ↦ (hrg c hc).1, hp2.nodup_iff.mpr hnd2, fun c hc ↦ .inl (hp2.mem_iff.mp hc)⟩ (by rw [hB0, List.append_nil]) ?_ ⟨q, hvn⟩ hm
  · obtain ⟨y1, y2⟩ := List.mem_filter.mp hc
    exact List.mem_filter.mpr ⟨y1, decide_eq_true fun h ↦ of_decide_eq_true y2 (List.mem_append_right _ h)⟩
  · have hV2 : vecBlock m'.dmem (ofr m0 5320) 120 = [(q, 120 * rcap)] := vecBlock_one d0 d3 (by omega)
    have hb0 := hvn.base 0 rfl
    rw [Nat.mul_zero, off_zero] at hb0
    rw [List.append_nil, List.length_singleton, show 1 = 0 + 1 from rfl, ringsBlocks_succ, hb0, hN]
    unfold ringsBlocks
    rw [hV2]
    exact .refl _

end

#guard_axioms slot_ring
#guard_axioms Built.push_ring

end ProverAsm.Whir.Open.RingTerms
