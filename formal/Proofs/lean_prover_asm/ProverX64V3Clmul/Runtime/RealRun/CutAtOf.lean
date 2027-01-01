module

public import ProverX64V3Clmul.Runtime.RealRun.CutStateOf
public import ProverX64V3Clmul.Runtime.RealRun.CutAt
public import ProverAsm.Witness.X64.Lanes.Call
public import Elf.X64.Sym.Cfg.RtKeep
import ProverAsm.Heavy

/-!
# `CutAt.lean`'s checks give `At2`

`at2_of`: `cutParts`, the place of the code and the cut's own facts give `At2`. `sameOut_of`, `keptOut_of`: `sameOutB` and `keptOutB`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ v, o = some v ∧ p v = true := by
  cases o with
  | none => cases h
  | some v => exact ⟨v, rfl, h⟩

theorem symV_eval [Kraken.Labels] {env : Env} {rs : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (h1 : env.regions = rs) (h2 : env.vars = g) :
    ∀ (x : Sym) {v : BitVec 64}, symV rs g x = some v → x.eval env = v
  | .lit _, _, h => by rw [Sym.eval]; simpa only [symV, Option.some.injEq] using h
  | .var _, _, h => by rw [Sym.eval, h2]; simpa only [symV, Option.some.injEq] using h
  | .ptr _ _, _, h => by rw [Sym.eval, Env.base, h1]; simpa only [symV, baseAt, Option.some.injEq] using h
  | .label _, _, h => by rw [Sym.eval]; simpa only [symV, Option.some.injEq] using h
  | .bin _ _ a b, v, h => by
    rw [symV] at h
    split at h
    · rename_i x y hx hy
      rw [Sym.eval, symV_eval h1 h2 a hx, symV_eval h1 h2 b hy]
      exact Option.some.inj h
    · cases h
  | .reg _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h | .un _ _ _, _, h | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h => by cases h

section
variable [Kraken.Labels] {R : Rec} {s0 s : Stop} {free rel : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}

theorem sameOut_of (hf : fits s0.dataRegions = true) (h : sameOutB R s0 s free = true) (h1 : ∀ q, InRegions free q → P q) (h2 : ∀ q, (s0.σP R).own q → P q)
    (h3 : ∀ q, (s0.data.dmem.get? q).isNone → P q) : SameOutside s0.data.dmem s.data.dmem P := fun q hP ↦ by
  simp only [sameOutB, Bool.and_eq_true] at h
  obtain ⟨⟨m1, m2⟩, m3⟩ := h
  have hm : (s0.data.dmem.get? q).isSome := by
    by_contra hm
    exact hP (h3 q (by rw [← Option.not_isSome, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hm))
  have free := fun h ↦ hP (h1 q h)
  rcases notOwn_cases fun h ↦ hP (h2 q h) with hc | ⟨b, hb, hin⟩ | ⟨r, hr, hin⟩
  · obtain ⟨g, hg, hin, -⟩ := region_of hf hm
    have h := List.all_eq_true.mp m1 g hg
    rw [Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.elim (fun h ↦ absurd ⟨_, h, hin⟩ hc) fun h ↦ (sameOff_of (r := (BitVec.ofNat 64 g.base, g.size)) h hin).resolve_right free
  · exact (sameOff_of (List.all_eq_true.mp m2 b hb) hin).resolve_right free
  · exact (sameOff_of (List.all_eq_true.mp m3 r hr) hin).resolve_right free

theorem keptOut_of (hf : fits s0.dataRegions = true) (h : keptOutB R s0 s rel = true) (h1 : ∀ q, InRegions rel q → P q) (h2 : ∀ q, (s0.σP R).own q → P q) :
    KeptOff P s0.data.dmem s.data.dmem := fun q hP hm ↦ by
  simp only [keptOutB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  rcases notOwn_cases fun h ↦ hP (h2 q h) with hc | ⟨b, hb, hin⟩ | ⟨r, hr, hin⟩
  · obtain ⟨g, hg, hin, -⟩ := region_of hf hm
    have h := List.all_eq_true.mp k1 g hg
    rw [Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.elim (fun h ↦ absurd ⟨_, h, hin⟩ hc) fun h ↦ isSome_of_mapped (mappedAt_of h) hin
  · rcases goneOf_spec _ (s.liveBV.getD []) hb with h | h
    · exact isSome_of_mapped (liveMapped_of (σ := s.σP R) k3 b h).1 hin
    · exact absurd (h1 q ⟨b, List.contains_iff_mem.mp (List.all_eq_true.mp k2 b h), hin⟩) hP
  · exact isSome_of_mapped (mappedAt_of (List.all_eq_true.mp k4 r hr)) hin

end

theorem fixed_of {s0 : Stop} {fsz : Nat} {g : Nat → BitVec 64} (h : mappedAtB s0 (s0.reg .rsp) 8 = true) : Fixed s0.data fsz (fixG s0 fsz g) where
  regs r := by
    show _ = reg s0.data r
    rw [Stop.reg_data]
    cases r <;> rfl
  ret := by
    rw [Stop.rsp_data, ProverAsm.Witness.X64.Lanes.Call.word_eq (mappedAt_of h), wordOf_data (fits_of_mapped h)]
    rfl
  base := by
    rw [Stop.rsp_data]
    exact BitVec.sub_add_cancel _ _

section
variable [Host] {R : Rec} {s0 s : Stop} {A : Cut2} {g : Nat → BitVec 64} {k : Nat}

theorem cutWf_of (h : cutWfB s A g = true) : (A.envAt k g s.data).WFRo := by
  simp only [cutWfB, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have one : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (A.regions g)[r]? = some (b, n) → NoWrap b n ∧ Mapped s.data.dmem b n := fun hr ↦ by
    have := List.all_eq_true.mp h1 _ (List.mem_of_getElem? hr)
    rw [Bool.and_eq_true] at this
    exact ⟨noWrap_of this.1, mappedAt_of this.2⟩
  refine ⟨fun r b n hr ↦ (one hr).1, fun r b n hr ↦ (one hr).2, fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩
  have hr : (A.regions g)[r]? = some (b, n) := hr
  have hr' : (A.regions g)[r']? = some (b', n') := hr'
  have h := List.all_eq_true.mp h2 r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
  rw [Bool.or_eq_true, List.contains_iff_mem] at h
  have h := List.all_eq_true.mp (h.resolve_left hro) r' (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr').1)
  rw [Bool.or_eq_true, beq_iff_eq, hr, hr'] at h
  exact apart_of (h.resolve_left hne)

theorem cutMatch_of (h : cutMatchB s A g = true) : Match (A.envAt k g s.data) A.S s.data := by
  simp only [cutMatchB, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have ev : ∀ {x : Sym} {v : BitVec 64}, symV (A.regions g) g x = some v → x.eval (A.envAt k g s.data) = v := fun h ↦ symV_eval (env := A.envAt k g s.data) rfl rfl _ h
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp ↦ ?_
  · refine Eq.trans ?_ (ev (beq_iff_eq.mp (List.all_eq_true.mp h1 p hp))).symm
    exact Stop.reg_data ..
  · obtain ⟨v, hv, hb⟩ := any_some (List.all_eq_true.mp h2 w hw)
    have := bytes_of hb i (by rw [List.length_map, List.length_range]; exact hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [show w.v.eval (A.env g s.data _) = v from ev hv]
    refine Eq.trans this ?_
    simp only [List.getElem_map, List.getElem_range]
  · exact beq_iff_eq.mp (List.all_eq_true.mp h3 p hp)
  · exact ev (beq_iff_eq.mp (List.all_eq_true.mp h4 p hp))
  · rw [h5] at hp; cases hp
  · obtain ⟨v, hv, hb⟩ := any_some (List.all_eq_true.mp h6 p hp)
    rw [show p.1.eval (A.env g s.data _) = v from ev hv]
    exact of_decide_eq_true hb

theorem inLim_of {d : MachineData} {lim : List (Nat × Nat × Nat)} (h : dirtyOkB (A.regions g) lim = true) {q : BitVec 64} (hq : InRegions (dirtyR (A.regions g) lim) q) : InLim (A.envAt k g d) lim q := by
  obtain ⟨_, hr, hin⟩ := hq
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
  obtain ⟨b, hb, h⟩ := any_some (List.all_eq_true.mp h l hl)
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hn : b.1.toNat + b.2 ≤ 2 ^ 64 := noWrap_of h3
  have e : baseAt (A.regions g) l.1 = b.1 := by rw [baseAt, hb]; rfl
  refine ⟨l, hl, b.1, b.2, hb, ?_⟩
  rw [e] at hin
  have e2 : (b.1 + BitVec.ofNat 64 l.2.1).toNat = b.1.toNat + l.2.1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  have := inRange_toNat (show NoWrap (b.1 + BitVec.ofNat 64 l.2.1) (l.2.2 - l.2.1) by unfold NoWrap; omega) hin
  omega

/-- **`At2` at the cut**, from `cutParts`, the place of the code (`hpc`) and the cut's own facts (`hP`). -/
theorem at2_of {fsz : Nat} {out rel : List (BitVec 64 × Nat)} {Out Rel : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (h : (cutParts R s0 s fsz A g out rel).all (·.2 ()) = true) (hpc : pcB s (k + A.i) = true) (ho : ∀ q, Out q ↔ (s0.σP R).own q ∨ InRegions out q)
    (hr : ∀ q, (s0.σP R).own q ∨ InRegions rel q → Rel q) (hP : P (fixG s0 fsz g) s.data) :
    At2 k s0.data fsz Out H A P (fixG s0 fsz g) ⟨s.data, Int64.ofNat s.pc⟩ (rtRel Rel) := by
  simp only [cutParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7, h8⟩ := h
  have hf := fits_of_mapped h1
  refine ⟨of_decide_eq_true hpc, fixed_of h1, cutWf_of h2, cutMatch_of h3, KeptOff.rel (keptOut_of hf h4 (fun q h ↦ hr q (.inr h)) fun q h ↦ hr q (.inl h)),
    sameOut_of hf h6 (fun q hq ↦ ?_) (fun q hq ↦ .inr (.inr (.inl ((ho q).mpr (.inl hq))))) fun q hq ↦ .inr (.inr (.inr hq)), fun r b n hb _ i hi hq ↦ ?_, fun r hb ↦ ?_, hP⟩
  · rw [inRegions_append] at hq
    exact hq.elim (fun hq ↦ .inl (inLim_of h5 hq)) fun hq ↦ .inr (.inr (.inl ((ho q).mpr (.inr hq))))
  · have h := List.all_eq_true.mp h7 _ (List.mem_of_getElem? hb)
    rw [Bool.and_eq_true] at h
    have hin : InRange b n (b + BitVec.ofNat 64 i) := inRange_lt hi
    exact ((ho _).mp hq).elim (offOwn_of h.1 hin) (regionsApart_of h.2 _ ⟨_, List.mem_singleton_self _, hin⟩)
  · rw [h8] at hb; cases hb

end

end

end ProverX64V3Clmul.Runtime.RealRun

#guard_axioms ProverX64V3Clmul.Runtime.RealRun.at2_of
