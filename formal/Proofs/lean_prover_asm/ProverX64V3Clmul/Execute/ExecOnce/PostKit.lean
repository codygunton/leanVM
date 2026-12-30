module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts4
public import ProverX64V3Clmul.Execute.ExecOnce.Fmt0

/-!
# `execute_once` (x86-64): the kit of the steps past the dispatch

- `AtD`: a cut whose heap part has the bytes `D` that the dispatch may have changed;
- `EoLabs`: the two label regions past the dispatch are areas of the entry;
- `env_bases`, `frameAl_carry`, `area_sameD`, `rs2_clean`, `frame_covD`: what an edge between two such cuts asks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun (Fr)

@[expose] public section

/-- At cut `B` with facts `P`, ghosts `g`, the heap part `heap c ∨ D`. -/
abbrev AtD [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (B : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize c.fr.Out (fun g a ↦ heap c g a ∨ D a) B P g st c.fr.rel

/-- **The label regions past the dispatch** (`rs2`'s 10 and 11) are areas of the entry:
`RawTable::NEW`'s template and `.LCPI475_0`. -/
structure EoLabs [Kraken.Labels] (c : Call) : Prop where
  table : c.fr.Area (addrOf anon15) 32
  lcpi : c.fr.Area (addrOf lcpi0) 16

end

public section

/-- The ghosts below `σ`'s are kept. -/
theorem gOf_below [Kraken.Labels] {σ : List (Nat × Sym)} {E : Env} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1)
    {j : Nat} (hj : j < n) : gOf σ E j = E.vars j := by
  have h : σ.lookup j = none := List.lookup_eq_none_iff.mpr fun q hq ↦ by
    have := hσ q hq
    simp only [bne_iff_ne, ne_eq]
    omega
  unfold gOf sv
  rw [h]
  rfl

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop}

/-- The frame's and `.LCPI475_0`'s bases at a cut past the dispatch. -/
theorem env_bases {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs2 ++ more)
    (g : Nat → BitVec 64) (d : MachineData) :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 11 = g 156 := by
  have h : ∀ (r : Nat) (p : Nat × Nat), r < rs2.length → rs2[r]? = some p →
      (B.envAt k g d).base r = g p.1 := fun r p hr hp ↦ by
    refine Env.base_eq (n := p.2) ?_
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left hr, hp]
    rfl
  exact ⟨h 0 (17, frameSize + 8) (by decide) rfl, h 11 (156, 16) (by decide) rfl⟩

/-- **The frame's alignment facts carry** between two cuts past the dispatch. -/
theorem frameAl_carry {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2 ++ mB) {g g' : Nat → BitVec 64} {d d' : MachineData} (h17 : g' 17 = g 17)
    (h156 : g' 156 = g 156) (h : ∀ q ∈ frameAl, (q.1.eval (A.envAt k g d)).toNat < q.2) :
    ∀ q ∈ frameAl, (q.1.eval (B.envAt k g' d')).toNat < q.2 := fun q hq ↦ by
  obtain ⟨a0, a11⟩ := env_bases (k := k) hrsA g d
  obtain ⟨b0, b11⟩ := env_bases (k := k) hrsB g' d'
  have h0 := b0.trans (h17.trans a0.symm)
  have h11 := b11.trans (h156.trans a11.symm)
  have e : q.1.eval (B.envAt k g' d') = q.1.eval (A.envAt k g d) := by
    simp only [frameAl, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [alignFactAt, alignFact, Sym.eval, h0, h11]
  rw [e]
  exact h q hq

/-- **An area's bytes are as at the entry**, off `D`, at a cut whose dirty range is the frame. -/
theorem area_sameD (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtD k c D B P g st) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n)
    {i : Nat} (hi : i < n) (hD : ¬D (a + BitVec.ofNat 64 i)) :
    st.data.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  have hcl := he.ok.clean_of_area ha
  refine hA.frame _ fun h ↦ ?_
  rcases h with h | (h | h) | h | h
  · rw [hd] at h
    exact not_frame he hrs (hA.fixed.base_eq.trans rfl) ha hi h
  · exact Fr.heapish_not_clean h hcl hi rfl
  · exact hD h
  · exact hcl.2.2 i hi h
  · have := hcl.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- **Every region of a cut past the dispatch, without a window, is clean.** -/
theorem rs2_clean (he : Entry c) (hl : EoLabs c) {B : Cut2} (hrs : B.rs = rs2)
    (hlb : B.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtD k c D B P g st) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (B.envAt k g st.data).regions[r]? = some (b, n)) : c.fr.Clean b n := by
  have hb := Env.base_eq hr
  have hlab : ∀ (l : Label) (j : Nat), labels2.lookup l = some j →
      (B.envAt k g st.data).base j = (Kraken.label! l).toBitVec :=
    fun l j h ↦ hA.m.labels _ _ (by show B.labels.lookup _ = _; rw [hlb]; exact h)
  have hreg : (B.envAt k g st.data).regions = rs2.map fun p ↦ (g p.1, p.2) := by
    show B.regions g = _
    rw [Cut.regions, hrs]
  rw [hreg] at hr
  simp only [rs2, baseRs, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hr
  have hfx := hA.fixed
  match r, hr, hb with
  | 0, hr, _ =>
    cases hr; rw [show g 17 = c.fr.base from hfx.base_eq.trans rfl]; exact he.ok.frame_clean
  | 1, hr, _ => cases hr; rw [hfx.regs .rdi]; exact he.ok.clean_of_area he.res
  | 2, hr, _ => cases hr; rw [hfx.regs .rsi]; exact he.ok.clean_of_area he.prog
  | 3, hr, _ => cases hr; rw [hfx.regs .r8]; exact he.ok.clean_of_area he.pub
  | 4, hr, _ => cases hr; rw [hfx.regs .r9]; exact he.ok.clean_of_area he.vec
  | 5, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "malloc") 5 (by decide)]; exact he.ok.got_clean (by decide)
  | 6, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "calloc") 6 (by decide)]; exact he.ok.got_clean (by decide)
  | 7, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "free") 7 (by decide)]; exact he.ok.got_clean (by decide)
  | 8, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "memcpy") 8 (by decide)]; exact he.ok.got_clean (by decide)
  | 9, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "bcmp") 9 (by decide)]; exact he.ok.got_clean (by decide)
  | 10, hr, hb => cases hr; rw [← hb, hlab anon15 10 (by decide)]; exact he.ok.clean_of_area hl.table
  | 11, hr, hb => cases hr; rw [← hb, hlab lcpi0 11 (by decide)]; exact he.ok.clean_of_area hl.lcpi
  | _ + 12, hr, _ => simp at hr

/-- The frame's writes are covered at an edge between two cuts whose dirty range is the frame, the
heap part `heap c ∨ D`. -/
theorem frame_covD {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = baseRs ++ mA)
    (hrsB : B.rs = baseRs ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    {g g' : Nat → BitVec 64} (h17 : g' 17 = g 17) {d d' : MachineData} (a : BitVec 64)
    (h : InLim (A.envAt k g d) (A.dirty ++ lim0) a ∨ heap c g a ∨ D a) :
    InLim (B.envAt k g' d') B.dirty a ∨ heap c g' a ∨ D a := by
  rcases h with h | h | h
  · exact (frame_cov (c := c) hrsA hrsB hdA hdB h17 a (.inl h)).imp_right .inl
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end

end ProverX64V3Clmul.Execute.ExecOnce
