module

public import ProverX64V3Clmul.Execute.ExecOnce.HeldStep

/-!
# `execute_once` (x86-64): windows over the function's blocks, past the dispatch

A cut past the dispatch has the twelve regions `rs2` and, from region 12 on, windows. `fresh_blk` gives the one
new window of an edge when it lies in a block of the function's (born, region 12): the block's bytes are heap
(`Fr.Heapish`), so apart from the twelve regions, which are clean (`rs2_base_clean`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-- The ghosts of `rs2`'s regions are kept by an edge that names none of them. -/
theorem rs2_gOf [Kraken.Labels] {σ : List (Nat × Sym)} {E : Env}
    (h : (rs2.all fun q ↦ (σ.lookup q.1).isNone) = true) : ∀ q ∈ rs2, gOf σ E q.1 = E.vars q.1 := fun q hq ↦ by
  have h' := List.all_eq_true.mp h q hq
  unfold gOf sv
  rw [Option.isNone_iff_eq_none.mp h']
  rfl

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop}

/-- **The regions `rs2` of a cut past the dispatch are clean**, whatever windows follow. -/
theorem rs2_base_clean (he : Entry c) (hl : EoLabs c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = rs2 ++ more) (hlb : B.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtD k c D B P g st) {r : Nat} (hr12 : r < 12)
    {b : BitVec 64} {n : Nat} (hr : (B.envAt k g st.data).regions[r]? = some (b, n)) : c.fr.Clean b n := by
  have hb := Env.base_eq hr
  have hlab : ∀ (l : Label) (j : Nat), labels2.lookup l = some j →
      (B.envAt k g st.data).base j = (Kraken.label! l).toBitVec :=
    fun l j h ↦ hA.m.labels _ _ (by show B.labels.lookup _ = _; rw [hlb]; exact h)
  have hreg : (B.envAt k g st.data).regions[r]? = (rs2.map fun p ↦ (g p.1, p.2))[r]? := by
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (show r < rs2.length from hr12), List.getElem?_map]
  rw [hreg] at hr
  simp only [rs2, baseRs, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hr
  have hfx := hA.fixed
  match r, hr12, hr, hb with
  | 0, _, hr, _ =>
    cases hr; rw [show g 17 = c.fr.base from hfx.base_eq.trans rfl]; exact he.ok.frame_clean
  | 1, _, hr, _ => cases hr; rw [hfx.regs .rdi]; exact he.ok.clean_of_area he.res
  | 2, _, hr, _ => cases hr; rw [hfx.regs .rsi]; exact he.ok.clean_of_area he.prog
  | 3, _, hr, _ => cases hr; rw [hfx.regs .r8]; exact he.ok.clean_of_area he.pub
  | 4, _, hr, _ => cases hr; rw [hfx.regs .r9]; exact he.ok.clean_of_area he.vec
  | 5, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "malloc") 5 (by decide)]; exact he.ok.got_clean (by decide)
  | 6, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "calloc") 6 (by decide)]; exact he.ok.got_clean (by decide)
  | 7, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "free") 7 (by decide)]; exact he.ok.got_clean (by decide)
  | 8, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "memcpy") 8 (by decide)]; exact he.ok.got_clean (by decide)
  | 9, _, hr, hb =>
    cases hr; rw [← hb, hlab (gotLabel "bcmp") 9 (by decide)]; exact he.ok.got_clean (by decide)
  | 10, _, hr, hb => cases hr; rw [← hb, hlab anon15 10 (by decide)]; exact he.ok.clean_of_area hl.table
  | 11, _, hr, hb => cases hr; rw [← hb, hlab lcpi0 11 (by decide)]; exact he.ok.clean_of_area hl.lcpi
  | _ + 12, h, _, _ => exact absurd h (by omega)

/-- **A new window in a block of the function's** (region 12, born): `n` heap bytes at ghost `w`, data memory in
`d`, not wrapping. -/
theorem fresh_blk (he : Entry c) (hl : EoLabs c) {A B : Cut2} {more : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ more) (hlb : A.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st : MachineState} (hA : AtD k c D A P g st) {w n : Nat}
    (hrsB : B.rs = rs2 ++ [(w, n)]) (hborn : B.born = [12]) (hg : ∀ q ∈ rs2, g' q.1 = g q.1) (hn : 0 < n)
    {d : MachineData} (hnw : NoWrap (g' w) n) (hmap : Mapped d.dmem (g' w) n)
    (hheap : ∀ i < n, c.fr.Heapish (g' w + BitVec.ofNat 64 i)) : Fresh2 c.m0 d c.fr.Out B g' 12 := by
  have hlen : ∀ r b sz, (B.regions g')[r]? = some (b, sz) → r < 13 := fun r b sz h ↦ by
    by_contra hc
    rw [Cut.regions_get, hrsB, List.getElem?_eq_none (show 13 ≤ r by omega)] at h
    cases h
  have hpos : ∀ q ∈ rs2, 0 < q.2 := by decide
  intro r hr b sz hb
  obtain rfl : r = 12 := by have := hlen r b sz hb; omega
  have hb' : some (g' w, n) = some (b, sz) := by
    rw [← hb, Cut.regions_get, hrsB]
    rfl
  rw [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_,
    fun h ↦ absurd (by rw [hborn]; exact List.mem_singleton_self _) h, fun _ i hi ↦ ?_⟩
  · have hr2 : r2 < rs2.length := by
      have := hlen r2 b2 n2 hb2
      show r2 < 12
      omega
    rw [Cut.regions_get, hrsB, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2] at hb2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
    rw [hg _ (List.getElem_mem hr2)] at hb2
    have hA2 : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := by
      show (A.regions g)[r2]? = _
      rw [Cut.regions_get, hrsA, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2]
      simp only [Option.map_some, hb2.1, hb2.2]
    exact Fr.apart_of_heapish hn (hb2.2 ▸ hpos _ (List.getElem_mem hr2)) hheap
      (rs2_base_clean he hl hrsA hlb hA hr2 hA2)
  · exact (hheap i hi).elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (Option.isNone_iff_eq_none.mp h)

end

end ProverX64V3Clmul.Execute.ExecOnce
