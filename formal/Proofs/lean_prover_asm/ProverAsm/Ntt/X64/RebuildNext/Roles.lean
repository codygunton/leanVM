module

public import ProverAsm.Ntt.X64.RebuildNext.Step

/-!
# `next`, x86v3clmul: the regions before `malloc`, by role

The cuts up to the call of `malloc` have regions that are each one of the call's named regions
(`Rg`): the frame, the result, the iterator, `next`, the GOT slot, `&g` twice, `rows`, or a chunk
of the slice. The written ones (`Rg.rw`) are apart from every other (`Rg.apart_rw`); all are clean
(`Rg.clean`). `fresh_roles`, `wf_roles`: a cut whose regions are roles, its read-only regions the
roles not written, has fresh regions and well-formed regions.
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext

@[expose] public section

/-- A region of the cuts before `malloc`, by its role. -/
inductive Rg where
  | frame | out | it | np | got | gp | gp2 | rp
  /-- The `w` bytes at offset `o` of the slice. -/
  | slice (o w : Nat)
  deriving DecidableEq

/-- The role's region. -/
def Rg.addr [Kraken.Labels] (c : Call) : Rg → BitVec 64 × Nat
  | .frame => (c.base, 88)
  | .out => (c.out, 48)
  | .it => (c.it, 48)
  | .np => (c.x.np, 8)
  | .got => (gotAddr "malloc", 8)
  | .gp => (c.x.gp, 8)
  | .gp2 => (c.x.gp2, 8)
  | .rp => (c.x.rp, 8)
  | .slice o w => (off c.x.ptr o, w)

/-- The roles the function writes. -/
def Rg.rw : Rg → Bool
  | .frame | .out | .it | .np => true
  | _ => false

/-- A chunk of the slice is in it and not empty. -/
def Rg.Ok (c : Call) : Rg → Prop
  | .slice o w => o + w ≤ 8 * c.len ∧ 0 < w
  | _ => True

section
variable [Kraken.Labels] {c : Call}

theorem Rg.clean (he : Entry c) : ∀ x : Rg, x.Ok c → Clean c (x.addr c).1 (x.addr c).2
  | .frame, _ => he.frame_clean
  | .out, _ => he.out_clean
  | .it, _ => he.it_clean
  | .np, _ => he.np_clean
  | .got, _ => he.got_clean
  | .gp, _ => he.gp_clean
  | .gp2, _ => he.gp2_clean
  | .rp, _ => he.rp_clean
  | .slice _ _, h => src_clean he h.1 h.2

theorem Rg.pos : ∀ x : Rg, x.Ok c → 0 < (x.addr c).2
  | .slice _ _, h => h.2
  | .frame, _ | .out, _ | .it, _ | .np, _ | .got, _ | .gp, _ | .gp2, _ | .rp, _ => by
    simp [Rg.addr]

/-- The pairs of named regions the contract makes apart. -/
theorem out_it (he : Entry c) : Apart c.out 48 c.it 48 := by
  have := he.rw.2
  simp only [rwRegions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at this
  exact this.1.1

theorem out_np (he : Entry c) : Apart c.out 48 c.x.np 8 := by
  have := he.rw.2
  simp only [rwRegions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at this
  exact this.1.2

theorem it_np (he : Entry c) : Apart c.it 48 c.x.np 8 := by
  have := he.rw.2
  simp only [rwRegions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at this
  exact this.2.1

/-- A written region apart from a read one: the read regions by name. -/
theorem rw_ro (he : Entry c) {r : BitVec 64 × Nat} (hr : r ∈ rwRegions c.m0 c.x) :
    Apart r.1 r.2 c.x.gp 8 ∧ Apart r.1 r.2 c.x.gp2 8 ∧ Apart r.1 r.2 c.x.rp 8 ∧
      Apart r.1 r.2 (gotAddr "malloc") 8 :=
  ⟨he.rwro r hr (c.x.gp, 8) (by simp [roRegions]), he.rwro r hr (c.x.gp2, 8) (by simp [roRegions]),
    he.rwro r hr (c.x.rp, 8) (by simp [roRegions]),
    Apart.symm' (he.got_apart r (List.mem_append_left _ hr))⟩

theorem frame_ro (he : Entry c) :
    Apart c.base 88 c.x.gp 8 ∧ Apart c.base 88 c.x.gp2 8 ∧ Apart c.base 88 c.x.rp 8 ∧
      Apart c.base 88 (gotAddr "malloc") 8 :=
  ⟨Apart.symm' (he.apart_frame (he.ro (c.x.gp, 8) (by simp [roRegions])).1),
    Apart.symm' (he.apart_frame (he.ro (c.x.gp2, 8) (by simp [roRegions])).1),
    Apart.symm' (he.apart_frame (he.ro (c.x.rp, 8) (by simp [roRegions])).1),
    Apart.symm' he.got_apart_frame⟩

/-- **A written region is apart from every other role.** -/
theorem Rg.apart_rw (he : Entry c) {x y : Rg} (hx : x.rw = true) (hne : x ≠ y) (hy : y.Ok c) :
    Apart (x.addr c).1 (x.addr c).2 (y.addr c).1 (y.addr c).2 := by
  have hfo := he.apart_frame (he.rw_off (c.out, 48) (by simp [rwRegions])).1
  have hfi := he.apart_frame (he.rw_off (c.it, 48) (by simp [rwRegions])).1
  have hfn := he.apart_frame (he.rw_off (c.x.np, 8) (by simp [rwRegions])).1
  have ho := rw_ro he (r := (c.out, 48)) (by simp [rwRegions])
  have hi := rw_ro he (r := (c.it, 48)) (by simp [rwRegions])
  have hn := rw_ro he (r := (c.x.np, 8)) (by simp [rwRegions])
  have hf := frame_ro he
  have hsl : ∀ o w, (Rg.slice o w).Ok c → ∀ x : Rg, x.rw = true →
      Apart (x.addr c).1 (x.addr c).2 (off c.x.ptr o) w := fun o w h x hx => by
    refine Apart.symm' (src_apart he h.1 h.2 ?_)
    cases x <;> simp only [Rg.rw, Bool.false_eq_true] at hx
    · exact he.apart_frame (slice_off he)
    · exact rwro_slice he (r := (c.out, 48)) (by simp [rwRegions])
    · exact rwro_slice he (r := (c.it, 48)) (by simp [rwRegions])
    · exact rwro_slice he (r := (c.x.np, 8)) (by simp [rwRegions])
  cases y with
  | slice o w => exact hsl o w hy x hx
  | _ =>
    cases x <;> simp only [Rg.rw, Bool.false_eq_true] at hx <;>
      first
      | exact absurd rfl hne
      | simp only [Rg.addr]
        first
        | exact hfo | exact hfi | exact hfn | exact hf.1 | exact hf.2.1 | exact hf.2.2.1
        | exact hf.2.2.2 | exact Apart.symm' hfo | exact Apart.symm' hfi | exact Apart.symm' hfn
        | exact out_it he | exact out_np he | exact it_np he | exact Apart.symm' (out_it he)
        | exact Apart.symm' (out_np he) | exact Apart.symm' (it_np he)
        | exact ho.1 | exact ho.2.1 | exact ho.2.2.1 | exact ho.2.2.2
        | exact hi.1 | exact hi.2.1 | exact hi.2.2.1 | exact hi.2.2.2
        | exact hn.1 | exact hn.2.1 | exact hn.2.2.1 | exact hn.2.2.2

/-- Two roles at distinct places of a list without repeats, one written: apart. -/
theorem roles_apart (he : Entry c) {roles : List Rg} (hnd : roles.Nodup)
    (hok : ∀ x ∈ roles, x.Ok c) {r r2 : Nat} (hr : r < roles.length) (hr2 : r2 < roles.length)
    (hne : r ≠ r2) (hrw : roles[r].rw = true ∨ roles[r2].rw = true) :
    Apart (roles[r].addr c).1 (roles[r].addr c).2 (roles[r2].addr c).1 (roles[r2].addr c).2 := by
  have hd : roles[r] ≠ roles[r2] := fun h => hne ((List.Nodup.getElem_inj_iff hnd).mp h)
  rcases hrw with h | h
  · exact Rg.apart_rw he h hd (hok _ (List.getElem_mem _))
  · exact Apart.symm' (Rg.apart_rw he h (Ne.symm hd) (hok _ (List.getElem_mem _)))

end

/-- **The regions of an environment whose regions are roles are well formed.** -/
theorem wf_roles [Kraken.Labels] {c : Call} (he : Entry c) {E : Env} {roles : List Rg}
    (hreg : E.regions = roles.map (·.addr c))
    (hro : ∀ r (h : r < roles.length), r ∈ E.roRegions ↔ roles[r].rw = false) (hnd : roles.Nodup)
    (hok : ∀ x ∈ roles, x.Ok c) (hmem : Mapped c.m0.dmem = Mapped E.mem0) : E.WFRo := by
  have get : ∀ {r b n}, E.regions[r]? = some (b, n) →
      ∃ h : r < roles.length, roles[r].addr c = (b, n) := fun {r b n} hb => by
    rw [hreg, List.getElem?_map] at hb
    cases h : roles[r]? with
    | none => rw [h] at hb; cases hb
    | some x =>
      rw [h] at hb
      obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨hr, Option.some.inj hb⟩
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r2 b b2 n n2 hr hne hb hb2 => ?_⟩
  · obtain ⟨hr, hbn⟩ := get hb
    have := (Rg.clean he _ (hok _ (List.getElem_mem hr))).1
    rwa [hbn] at this
  · obtain ⟨hr, hbn⟩ := get hb
    have := (Rg.clean he _ (hok _ (List.getElem_mem hr))).2.1
    rw [hbn, hmem] at this
    exact this
  · obtain ⟨h1, hbn⟩ := get hb
    obtain ⟨h2, hbn2⟩ := get hb2
    have := roles_apart he hnd hok h1 h2 hne (.inl (by
      cases h : roles[r].rw
      · exact absurd ((hro r h1).mpr h) hr
      · rfl))
    rw [hbn, hbn2] at this
    exact this

section
variable [Host] {c : Call}

/-- **The new regions of a cut whose regions are roles are fresh.** -/
theorem fresh_roles (he : Entry c) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    {roles : List Rg} (hreg : B.regions g' = roles.map (·.addr c))
    (hro : ∀ r (h : r < roles.length), r ∈ B.ro ↔ roles[r].rw = false) (hnd : roles.Nodup)
    (hok : ∀ x ∈ roles, x.Ok c) (hborn : B.born = []) (hkd : Kept c.m0.dmem d.dmem) (p : Nat) :
    Fresh2 c.m0 d (Out c) B g' p := by
  intro r _ b n hb
  rw [hreg, List.getElem?_map] at hb
  obtain ⟨hr, hbn⟩ : ∃ h : r < roles.length, roles[r].addr c = (b, n) := by
    cases h : roles[r]? with
    | none => rw [h] at hb; cases hb
    | some x =>
      rw [h] at hb
      obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨hr, Option.some.inj hb⟩
  have hc := Rg.clean he _ (hok _ (List.getElem_mem hr))
  rw [hbn] at hc
  refine ⟨fun i hi => hkd _ (hc.2.1 i hi), hc.1, fun r2 b2 n2 hne hb2 hro2 => ?_,
    fun _ => hc.2.2, fun h => by simp [hborn] at h⟩
  rw [hreg, List.getElem?_map] at hb2
  obtain ⟨hr2, hbn2⟩ : ∃ h : r2 < roles.length, roles[r2].addr c = (b2, n2) := by
    cases h : roles[r2]? with
    | none => rw [h] at hb2; cases hb2
    | some x =>
      rw [h] at hb2
      obtain ⟨hr2, rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨hr2, Option.some.inj hb2⟩
  have := roles_apart he hnd hok hr hr2 (Ne.symm hne) (by
    rcases hro2 with h | h
    · exact .inl (by simpa [hro r hr] using h)
    · exact .inr (by simpa [hro r2 hr2] using h))
  rwa [hbn, hbn2] at this

end

end

end ProverAsm.Ntt.X64.RebuildNext
