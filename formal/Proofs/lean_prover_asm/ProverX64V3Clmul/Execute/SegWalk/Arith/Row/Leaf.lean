module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Evals
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: a leaf's frame

- `leaf_seg`: a leaf from a cut whose machine is on its segment, its writes the segment's, a
  region's from `3` on that a call on the segment writes, or frame bytes off the rows' area: the
  machine on its segment after it;
- `apart_sub`, `nw_sub`: a sub-range of a region;
- `not_O_pgt`: the page table's slice is not the callees' outer memory;
- `fresh2_at`: `Fresh2` for a cut's one new region.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **A sub-range of a region that does not wrap**: `len > 0` bytes at `o`. -/
theorem nw_sub {b : BitVec 64} {n o len : Nat} (hnw : NoWrap b n) (hol : o + len ≤ n)
    (hlen : 0 < len) :
    NoWrap (b + BitVec.ofNat 64 o) len ∧ (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  unfold NoWrap at *
  have e : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_of_lt (by omega)
  exact ⟨by rw [e]; omega, e⟩

/-- **A sub-range of a region apart from another** is apart from it. -/
theorem apart_sub {b x : BitVec 64} {n m o len : Nat} (hnw : NoWrap b n) (hol : o + len ≤ n)
    (hlen : 0 < len) (h : Apart b n x m) : Apart (b + BitVec.ofNat 64 o) len x m := by
  have e := (nw_sub hnw hol hlen).2
  unfold Apart at *
  rw [e]
  omega

/-- The piece's cuts. -/
@[expose] def cuts : List Cut2 :=
  [entry, pageCut, cellCut, overRet, pendCut, pendStore, endCut] ++
    [mulT, xorT].flatMap fun T ↦ [tagCut T, loopCut T, grownCut T, bodyCut T, drainedCut T,
      mretCut T, pushedCut T, hdrStore T, hdrCut T, rowCut T]

/-- **RSP at every cut** is region 0's `8`. -/
theorem rsp_cuts : ∀ B ∈ cuts, B.S.reg .rsp = some (.ptr 0 8) := by decide +kernel

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **A leaf from a cut whose machine is on its segment as `sc`**, its writes in the segment, in
the ranges from region `3` on (what a call on the segment writes, `hhi`) and frame bytes off the
rows' area: the machine on its segment as `sc'` after it, given `sc'` held there. -/
theorem leaf_seg (P : r.Pre) {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    {σc : RtState} {hc : SegHdrs} {sc sc' : SegMem GPow} {tbc : Option GPowHdr}
    (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true) (hl : limOk lim = true)
    (hhi : ∀ a, InLim (A.envAt k g st.data) (lim.filter (3 ≤ ·.1)) a →
      SegW r.c.sa hc sc.seg r.c.pg r.c.n a)
    (hown : sc'.seg.own = sc.seg.own) (hg : sc'.mem.g = sc.mem.g) {hc' : SegHdrs}
    (hH : SegHeld σc d'.dmem r.c.sa hc' sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc)
    (hb : hc'.blocks = hc.blocks := by rfl)
    (he : ∀ c ∈ emptyCtrls hc', c ∈ emptyCtrls hc := by exact fun _ h ↦ h) :
    r.Seg σc hc' sc' tbc d' := by
  obtain ⟨hg0, hdf, -⟩ := hA.p
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg0 (d := st.data)
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  refine Seg.write P hS (rsp_at hrs hrsp hA) hdf (X := fun a ↦ InRange r.c.sa 272 a ∨
    InLim (A.envAt k g st.data) (lim.filter (3 ≤ ·.1)) a) hk (hso.mono fun a ha ↦ ?_) hown hg ?_ hH hb he
  · rcases inLim_cls P h0 h1 hl ha with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  · rintro a (h | h)
    · exact .inl h
    · exact hhi a h

/-- A leaf without writes keeps the machine on its segment. -/
theorem leaf_seg0 (P : r.Pre) {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr}
    (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    (hok : edgeOk2 σ A B p S [] = true) :
    r.Seg σc hc sc tbc d' ∧ ∀ a, d'.dmem.get? a = st.data.dmem.get? a := by
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have he : ∀ a, d'.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hso a fun ⟨q, hq, _⟩ ↦ by cases hq
  exact ⟨leaf_seg P hrs hrsp hA hS hm hok rfl (fun a ⟨q, hq, _⟩ ↦ by cases hq) rfl rfl
    (hS.step.held.agree hk fun a _ ↦ he a), he⟩

/-- **The page table's slice is not the callees' outer memory.** -/
theorem not_O_pgt (P : r.Pre) {p : BitVec 64} (hp : InRange r.c.pgt (8 * r.c.n) p) : ¬ r.O p := by
  have H := P.on.held
  have hx : (r.c.pgt, 8 * r.c.n) ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh
      r.s.mem.g := by simp [segRegions]
  have hnw : NoWrap r.c.pgt (8 * r.c.n) := H.disj.1 _ hx
  -- The slice is apart from the pages and the blocks.
  have hap : ∀ y ∈ pageRegs r.c.pg r.c.n ++ r.h.blocks ++ r.c.gh.blocks r.s.mem.g,
      Apart r.c.pgt (8 * r.c.n) y.1 y.2 := by
    have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      H.disj.2).2).2).1
    exact h2
  have hpos : 0 < 8 * r.c.n := by have := H.pagesPos; omega
  obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_toNat hnw).1 hp).1 ((inRange_toNat hnw).1 hp).2
  rintro (hO | hR)
  · refine FrameAddress.not_out P.hf hnw (fun j hj ho ↦ H.notOwned _ ⟨_, hx, inRange_off0 hj⟩ ho)
      (FrameAddress.below_of_window P.hf (P.on.stack _ hx)) (fun y hy ↦ hap y (by
        simp only [List.mem_append] at hy ⊢; tauto))
      (fun y hy ↦ by rw [List.mem_singleton.1 hy]; exact H.offTable _ hx) i hi hO
  · obtain ⟨b, hb, hin⟩ := hR
    exact not_inRange_of_apart' (P.rows.live b hb).2.2 hnw (P.off.seg b hb _ hx) hin
      (inRange_off0 hi)

end RC

/-- **`Fresh2` for a cut's new region at `p`** (`B`'s regions the base ones, then `more`, the new
one last): data memory now, not wrapping, apart from the frame, the segment, the GOT slot unless
both are read-only, and `more`'s; not the outer memory if not born, else outer memory or unmapped
at the entry. -/
theorem RC.fresh2_at {B : Cut2} {more : List (Nat × Nat)} {j len : Nat}
    (hrs : B.rs = rs0 ++ more ++ [(j, len)]) (h2ro : 2 ∈ B.ro) {g' : Nat → BitVec 64}
    (hg : r.Gh g') {d : MachineData}
    (hmap : Mapped d.dmem (g' j) len) (hnw : NoWrap (g' j) len)
    (hF : Apart (g' j) len (r.c.R - 8#64) 2808) (hS : Apart (g' j) len r.c.sa 272)
    (hG : (3 + more.length) ∉ B.ro → Apart (g' j) len (gotAddr "malloc") 8)
    (hM : ∀ q ∈ more, Apart (g' j) len (g' q.1) q.2)
    (hout : (3 + more.length) ∉ B.born → ∀ i < len, ¬ r.O (g' j + BitVec.ofNat 64 i))
    (hborn : (3 + more.length) ∈ B.born → ∀ i < len,
      r.O (g' j + BitVec.ofNat 64 i) ∨ r.m.dmem.get? (g' j + BitVec.ofNat 64 i) = none) :
    Fresh2 r.m d r.O B g' (3 + more.length) := by
  intro q hq b n hb
  rw [Cut.regions_get, hrs] at hb
  have hlen : (rs0 ++ more ++ [(j, len)]).length = 3 + more.length + 1 := by
    simp [rs0]; omega
  have hq' : q = 3 + more.length := by
    rcases Nat.lt_or_ge q (3 + more.length + 1) with h | h
    · omega
    · rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  subst hq'
  have e : (rs0 ++ more ++ [(j, len)])[3 + more.length]? = some (j, len) := by
    have h3 : (rs0 ++ more).length = 3 + more.length := by
      simp only [List.length_append, rs0, List.length_cons, List.length_nil]
    rw [List.getElem?_append_right (by omega), h3, Nat.sub_self]; rfl
  rw [e] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro ↦ ?_, hout, hborn⟩
  rw [Cut.regions_get, hrs] at hb2
  rcases Nat.lt_or_ge r2 3 with h3 | h3
  · rw [List.append_assoc, List.getElem?_append_left (by simp [rs0]; omega)] at hb2
    interval_cases r2 <;>
      simp only [rs0, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · rw [hg.base]; exact hF
    · rw [hg.sa]; exact hS
    · rw [hg.got]
      rcases hro with h' | h'
      · exact hG h'
      · exact absurd h2ro h'
  · have hlt : r2 < 3 + more.length := by
      rcases Nat.lt_or_ge r2 (3 + more.length) with h | h
      · exact h
      · rcases Nat.lt_or_ge r2 (3 + more.length + 1) with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp [rs0]; omega)] at hb2; cases hb2
    rw [List.getElem?_append_left (by simp [rs0]; omega),
      List.getElem?_append_right (by simp [rs0]; omega)] at hb2
    simp only [show rs0.length = 3 from rfl, Option.map_eq_some_iff, Prod.mk.injEq] at hb2
    obtain ⟨x, hx, rfl, rfl⟩ := hb2
    exact hM x (List.mem_of_getElem? hx)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
