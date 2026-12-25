module

public import ProverX64V3Clmul.Execute.ExecOnce.Facts0

/-!
# `execute_once` (x86-64): the entry's cut, and facts every step of part P0 uses

- `entry_regions`, `entry_clean`, `entry_at`: the entry's cut holds at the entry (`Pe`): the frame,
  the result, the program, the public input, the `Vec` and the GOT slots, each clean, the frame, the
  result and the `Vec` apart from every other region;
- `cut_ghosts`: every cut's first ten regions (`baseRs`) are the entry's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint)
open ProverX64V3Clmul.Execute.SegRun (Fr)

@[expose] public section

/-- The entry's label regions: the GOT slots. -/
abbrev labs : List (Label × Nat) := gotLabs gotSyms

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : Call) : Nat → BitVec 64 := entryG c.m0 frameSize labs

end

public section

section
variable [Kraken.Labels] {c : Call}

theorem entry_regions (c : Call) :
    entry.regions (gE c) = [(c.fr.base, frameSize + 8), (c.res, 296), (c.prog, 216), (c.pub, 48),
      (c.vec, 24), (gotAddr "malloc", 8), (gotAddr "calloc", 8), (gotAddr "free", 8),
      (gotAddr "memcpy", 8), (gotAddr "bcmp", 8)] := rfl

/-- Each region of the entry's cut is clean. -/
theorem entry_clean (he : Entry c) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entry.regions (gE c))[r]? = some (b, n)) : c.fr.Clean b n := by
  rw [entry_regions] at hr
  match r, hr with
  | 0, hr => cases hr; exact he.ok.frame_clean
  | 1, hr => cases hr; exact he.ok.clean_of_area he.res
  | 2, hr => cases hr; exact he.ok.clean_of_area he.prog
  | 3, hr => cases hr; exact he.ok.clean_of_area he.pub
  | 4, hr => cases hr; exact he.ok.clean_of_area he.vec
  | 5, hr => cases hr; exact he.ok.got_clean (by decide)
  | 6, hr => cases hr; exact he.ok.got_clean (by decide)
  | 7, hr => cases hr; exact he.ok.got_clean (by decide)
  | 8, hr => cases hr; exact he.ok.got_clean (by decide)
  | 9, hr => cases hr; exact he.ok.got_clean (by decide)

/-- A region off the GOT slots is apart from one of them. -/
theorem got_apart {a : BitVec 64} {n : Nat} (hn : 0 < n) (h : GotApart a n) {l : Label}
    (hl : l ∈ runtimeSyms) : Apart a n (gotAddr l) 8 :=
  apart_of_bytes hn (by decide) fun i hi => h l hl i hi

/-- The four argument regions are pairwise apart. -/
theorem Entry.args_apart (he : Entry c) :
    Apart c.res 296 c.prog 216 ∧ Apart c.res 296 c.pub 48 ∧ Apart c.res 296 c.vec 24 ∧
      Apart c.prog 216 c.vec 24 ∧ Apart c.pub 48 c.vec 24 := by
  have h := he.disj.2
  rw [List.pairwise_cons] at h
  obtain ⟨h1, h⟩ := h
  rw [List.pairwise_cons] at h
  obtain ⟨h2, h⟩ := h
  rw [List.pairwise_cons] at h
  obtain ⟨h3, -⟩ := h
  exact ⟨h1 (c.prog, 216) (by simp), h1 (c.pub, 48) (by simp), h1 (c.vec, 24) (by simp),
    h2 (c.vec, 24) (by simp), h3 (c.vec, 24) (by simp)⟩

end

variable {c : Call} [Host] {k : Nat}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} :
    At2 k c.m0 frameSize c.fr.Out H entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  refine At2.entry2 (P := Pe c) (H := H) (k := k) (m0 := c.m0) (fsz := frameSize) (rest := argRs)
    (labs := labs) (lw := gotWords 4 gotSyms) (ret := 0) (ro := baseRo)
    ⟨fun r b n hr => (entry_clean he (by exact hr)).1,
      fun r b n hr => (entry_clean he (by exact hr)).2.1,
      fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (fun w hw i hi => ?_) (fun r b n hr i hi => (entry_clean he (r := r) (by exact hr)).2.2 i hi) rfl
  · change (entry.regions (gE c))[r]? = _ at hr
    change (entry.regions (gE c))[r']? = _ at hr'
    rw [entry_regions] at hr hr'
    have hro' : r ∉ ([2, 3, 5, 6, 7, 8, 9] : List Nat) := by exact hro
    obtain ⟨a12, a13, a14, a24, a34⟩ := he.args_apart
    have f1 := he.ok.area_frame he.res
    have f2 := he.ok.area_frame he.prog
    have f3 := he.ok.area_frame he.pub
    have f4 := he.ok.area_frame he.vec
    have g0 : ∀ l ∈ runtimeSyms, Apart c.fr.base (frameSize + 8) (gotAddr l) 8 :=
      fun l hl => he.ok.frame_got hl
    have g1 : ∀ l ∈ runtimeSyms, Apart c.res 296 (gotAddr l) 8 :=
      fun l hl => got_apart (by decide) he.resGot hl
    have g4 : ∀ l ∈ runtimeSyms, Apart c.vec 24 (gotAddr l) 8 :=
      fun l hl => got_apart (by decide) he.vecGot hl
    match r, r', hr, hr' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hr, hr' => cases hr; cases hr'; exact f1
    | 0, 2, hr, hr' => cases hr; cases hr'; exact f2
    | 0, 3, hr, hr' => cases hr; cases hr'; exact f3
    | 0, 4, hr, hr' => cases hr; cases hr'; exact f4
    | 0, 5, hr, hr' => cases hr; cases hr'; exact g0 _ (by decide)
    | 0, 6, hr, hr' => cases hr; cases hr'; exact g0 _ (by decide)
    | 0, 7, hr, hr' => cases hr; cases hr'; exact g0 _ (by decide)
    | 0, 8, hr, hr' => cases hr; cases hr'; exact g0 _ (by decide)
    | 0, 9, hr, hr' => cases hr; cases hr'; exact g0 _ (by decide)
    | 1, 0, hr, hr' => cases hr; cases hr'; exact Apart.symm' f1
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hr, hr' => cases hr; cases hr'; exact a12
    | 1, 3, hr, hr' => cases hr; cases hr'; exact a13
    | 1, 4, hr, hr' => cases hr; cases hr'; exact a14
    | 1, 5, hr, hr' => cases hr; cases hr'; exact g1 _ (by decide)
    | 1, 6, hr, hr' => cases hr; cases hr'; exact g1 _ (by decide)
    | 1, 7, hr, hr' => cases hr; cases hr'; exact g1 _ (by decide)
    | 1, 8, hr, hr' => cases hr; cases hr'; exact g1 _ (by decide)
    | 1, 9, hr, hr' => cases hr; cases hr'; exact g1 _ (by decide)
    | 4, 0, hr, hr' => cases hr; cases hr'; exact Apart.symm' f4
    | 4, 1, hr, hr' => cases hr; cases hr'; exact Apart.symm' a14
    | 4, 2, hr, hr' => cases hr; cases hr'; exact Apart.symm' a24
    | 4, 3, hr, hr' => cases hr; cases hr'; exact Apart.symm' a34
    | 4, 4, _, _ => exact absurd rfl hne
    | 4, 5, hr, hr' => cases hr; cases hr'; exact g4 _ (by decide)
    | 4, 6, hr, hr' => cases hr; cases hr'; exact g4 _ (by decide)
    | 4, 7, hr, hr' => cases hr; cases hr'; exact g4 _ (by decide)
    | 4, 8, hr, hr' => cases hr; cases hr'; exact g4 _ (by decide)
    | 4, 9, hr, hr' => cases hr; cases hr'; exact g4 _ (by decide)
    | 2, _, _, _ => exact absurd (by decide) hro'
    | 3, _, _, _ => exact absurd (by decide) hro'
    | 5, _, _, _ => exact absurd (by decide) hro'
    | 6, _, _, _ => exact absurd (by decide) hro'
    | 7, _, _, _ => exact absurd (by decide) hro'
    | 8, _, _, _ => exact absurd (by decide) hro'
    | 9, _, _, _ => exact absurd (by decide) hro'
  · have hb : ∀ j (hj : j < labs.length),
        ((Cut2.entry frameSize argRs labs (gotWords 4 gotSyms) 0 baseRo).envAt k
          (entryG c.m0 frameSize labs) c.m0).base (5 + j) =
          (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj =>
      entry_label_base (rest := argRs) hj
    have got : ∀ l ∈ runtimeSyms, ∀ i < 8, c.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.label! l).toBitVec i) := fun l hl i hi => by
      rw [Nat.zero_add]; exact bytes_of_wordAt (he.ok.2.2.2.2.1.1 l hl).1 i hi
    simp only [gotWords, gotSyms, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 0 (by decide)]; exact got "malloc" (by decide) i hi
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 1 (by decide)]; exact got "calloc" (by decide) i hi
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 2 (by decide)]; exact got "free" (by decide) i hi
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 3 (by decide)]; exact got "memcpy" (by decide) i hi
    · show c.m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = _
      rw [hb 4 (by decide)]; exact got "bcmp" (by decide) i hi

/-! ## Facts every step uses -/

section

/-- Region 0 of a cut: the frame. -/
theorem region0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize c.fr.Out H B P g st) :
    (B.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get, hrs]
  simp only [baseRs, List.cons_append, List.getElem?_cons_zero, Option.map_some,
    hA.fixed.base_eq]

/-- **The runtime after a leaf** whose writes are in the ranges `lim`, each in a region whose bytes
are safe. -/
theorem rtNow_leaf {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.fr.Out H B P g st) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    (hrt : c.fr.RtNow σ' bl st.data) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true)
    (hs : ∀ q ∈ lim, ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i)) : c.fr.RtNow σ' bl d' := by
  refine hrt.keep (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    (fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_) fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  · obtain ⟨hle, hsafe⟩ := hs q hq b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hsafe i hi
  · obtain ⟨hle, -⟩ := hs q hq b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hA.wf.mapped _ b sz hb i hi

/-- The frame's range is writable. -/
theorem frame_writes (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.fr.Out H B P g st) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    {d : MachineData} (hrt : c.fr.RtNow σ' bl d) :
    ∀ q ∈ lim0, ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i) := fun q hq b n hb => by
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  have h0 := hb
  rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  exact ⟨Nat.le_add_right _ _, fun i hi => he.ok.safe_frame hrt.own hi⟩

/-- **Windows of witness entries**, a cut's new regions from `p` (at least `10`) on: data memory,
not wrapping, read-only and apart from the frame, the result and the `Vec` (the cut's writable
regions), none of their bytes outer memory. -/
theorem fresh_win (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hro : ∀ j, j ∈ baseRo ∨ (10 ≤ j ∧ j < B.rs.length) → j ∈ B.ro) (hborn : B.born = []) {g' : Nat → BitVec 64}
    {p : Nat} (hp : 10 ≤ p) (h17 : g' 17 = c.fr.base) (hrdi : g' Reg64.rdi.idx = c.res)
    (hr9 : g' Reg64.r9.idx = c.vec)
    (hw : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → ∃ i < c.n, b = c.entryAt i ∧ n = 48)
    {d : MachineData} (hk : Kept c.m0.dmem d.dmem) : Fresh2 c.m0 d c.fr.Out B g' p := by
  have hlen : ∀ r b n, (B.regions g')[r]? = some (b, n) → r < B.rs.length := fun r b n h => by
    rw [Cut.regions_get] at h
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  intro r hr b n hb
  have hrl := hlen r b n hb
  obtain ⟨i, hi, rfl, rfl⟩ := hw r hr b n hb
  obtain ⟨harea, hres, hvec⟩ := he.wit i hi
  have hcl := he.ok.clean_of_area harea
  refine ⟨mapped_kept hk hcl.2.1, hcl.1, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ => hcl.2.2,
    fun h => by simp [hborn] at h⟩
  have hrro : r ∈ B.ro := hro r (.inr ⟨by omega, hrl⟩)
  have hr2 : r2 ∉ B.ro := hro2.resolve_left (fun h => h hrro)
  have hlt : r2 < 10 := by
    rcases Nat.lt_or_ge r2 10 with h | h
    · exact h
    · exact absurd (hro r2 (.inr ⟨h, hlen r2 b2 n2 hb2⟩)) hr2
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at hb2
  have nro : ∀ j ∈ baseRo, r2 ≠ j := fun j hj h => hr2 (h ▸ hro j (.inl hj))
  match r2, hlt, hb2 with
  | 0, _, hb2 =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h17]; exact Apart.symm' (he.ok.area_frame harea)
  | 1, _, hb2 =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [hrdi]; exact hres
  | 4, _, hb2 =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [hr9]; exact hvec
  | 2, _, _ => exact absurd rfl (nro 2 (by decide))
  | 3, _, _ => exact absurd rfl (nro 3 (by decide))
  | 5, _, _ => exact absurd rfl (nro 5 (by decide))
  | 6, _, _ => exact absurd rfl (nro 6 (by decide))
  | 7, _, _ => exact absurd rfl (nro 7 (by decide))
  | 8, _, _ => exact absurd rfl (nro 8 (by decide))
  | 9, _, _ => exact absurd rfl (nro 9 (by decide))

/-- A cut's region `0`, the frame, in its environment. -/
theorem env_region0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (g : Nat → BitVec 64) (d : MachineData) :
    (B.envAt k g d).regions[0]? = some (g 17, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get, hrs]
  rfl

/-- **The frame's writes are covered** at an edge between two cuts whose dirty range is the
frame, the frame's base ghost kept. -/
theorem frame_cov {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = baseRs ++ mA)
    (hrsB : B.rs = baseRs ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    {g g' : Nat → BitVec 64} (h17 : g' 17 = g 17) {d d' : MachineData} (a : BitVec 64)
    (h : InLim (A.envAt k g d) (A.dirty ++ lim0) a ∨ heap c g a) :
    InLim (B.envAt k g' d') B.dirty a ∨ heap c g' a := by
  rcases h with h | h
  · left
    rw [hdB]
    have hl : InLim (A.envAt k g d) lim0 a := by
      rw [hdA, inLim_append, or_self] at h; exact h
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hl
    rw [lim0, List.mem_singleton] at hq
    subst hq
    rw [env_region0 hrsA, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_singleton_self _, _, _, env_region0 hrsB g' d', by rw [h17]; exact h1,
      by rw [h17]; exact h2⟩
  · exact .inr h

/-- **An area's bytes are as at the entry** at a cut whose dirty range is the frame. -/
theorem area_same (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize c.fr.Out (heap c) B P g st) {a : BitVec 64}
    {n : Nat} (ha : c.fr.Area a n) {i : Nat} (hi : i < n) :
    st.data.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  have hcl := he.ok.clean_of_area ha
  refine hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [hd, lim0, List.mem_singleton] at hq
    subst hq
    rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hap := he.ok.area_frame ha
    have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
    exact Apart.not_inRange (Apart.symm' hap) hcl.1 hfn hi
      (by rw [inRange_iff hfn]; dsimp only at h1 h2; omega)
  · exact Fr.heapish_not_clean h hcl hi rfl
  · exact hcl.2.2 i hi h
  · have := hcl.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

end

end

end ProverX64V3Clmul.Execute.ExecOnce
