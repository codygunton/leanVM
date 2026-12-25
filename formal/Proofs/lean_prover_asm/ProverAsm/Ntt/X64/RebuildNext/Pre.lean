module

public import ProverAsm.Ntt.X64.RebuildNext.Roles

/-!
# `next`, x86v3clmul: the facts before the call of `malloc`

`Pre`: the iterator's targets as ghosts 19 to 24, the slice not empty, the runtime's memory as at
the entry (`OwnSame`). `Ps`: at the scan's head, the index `i` (ghost 26) in the slice, the previous
element (25), `g` (27), the first element (28), element `i`'s address (29), the first `i` elements
with the first's key.

- `keep_pre`, `keep_leaf`: a word of a clean region apart from the frame is as at the entry, at a
  cut and after a leaf that writes the frame only;
- `own_leaf`: a leaf that writes in the cut's regions keeps the runtime's memory;
- `regions_roles`: the regions of the cuts before the call, by role.
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext

@[expose] public section

/-- Before `malloc`: no heap. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The runtime's memory is as at the entry. -/
def OwnSame (c : Call) (d : MachineData) : Prop :=
  ∀ p, c.σ.own p → d.dmem.get? p = c.m0.dmem.get? p

/-- **Before `malloc`**: the iterator's targets, the slice's length, the runtime's memory. -/
structure Pre (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g19 : g 19 = c.x.ptr
  g20 : g 20 = c.x.gp
  g21 : g 21 = c.x.gp2
  g22 : g 22 = c.x.np
  g23 : g 23 = c.x.rp
  g24 : g 24 = BitVec.ofNat 64 c.len
  len1 : 1 ≤ c.len
  own : OwnSame c d

/-- **At the scan's head**: `Pre`, the index `i` (ghost 26) in the slice, the previous element
(25), `g` (27), the first element (28), element `i`'s address (29), the first `i` elements with the
first's key. -/
structure Ps (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pre : Pre c g d
  i1 : 1 ≤ (g 26).toNat
  ilt : (g 26).toNat < c.len
  g25 : g 25 = BitVec.ofNat 64 (c.x.rest.getD ((g 26).toNat - 1) 0)
  g27 : g 27 = BitVec.ofNat 64 c.g
  g28 : g 28 = BitVec.ofNat 64 (c.x.rest.getD 0 0)
  g29 : g 29 = off c.x.ptr (8 * (g 26).toNat)
  same : ∀ j < (g 26).toNat, c.x.rest.getD j 0 / 2 ^ c.g = c.x.rest.getD 0 0 / 2 ^ c.g

/-- The roles of the regions of `scan0`, the base ones then the iterator's targets. -/
def preRoles : List Rg := [.frame, .out, .it, .got, .slice 0 8, .gp, .gp2, .np, .rp]

section
variable [Host] {k : Nat}

/-- The regions of a cut before the call, the base ones then the iterator's targets, by role. -/
theorem regions_roles {c : Call} {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = baseRs ++ itRs ++ more) {g : Nat → BitVec 64} (h17 : g 17 = c.base)
    (h5 : g 5 = c.out) (h4 : g 4 = c.it) (h18 : g 18 = gotAddr "malloc") (h19 : g 19 = c.x.ptr)
    (h20 : g 20 = c.x.gp) (h21 : g 21 = c.x.gp2) (h22 : g 22 = c.x.np) (h23 : g 23 = c.x.rp) :
    A.regions g = preRoles.map (·.addr c) ++ more.map fun p => (g p.1, p.2) := by
  simp [Cut.regions, hrs, baseRs, itRs, preRoles, Rg.addr, h17, h5, h4, h18, h19, h20, h21, h22,
    h23, off]

omit [Host] in
/-- A byte of a frame-only range of the regions is the frame's. -/
theorem inLim_frame {c : Call} {env : Env} {lim : List (Nat × Nat × Nat)}
    (hq : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 88) (h0 : env.regions[0]? = some (c.base, 88)) {a : BitVec 64}
    (h : ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + q.2.2) : c.base.toNat ≤ a.toNat ∧ a.toNat < c.base.toNat + 88 := by
  obtain ⟨q, hql, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq2⟩ := hq q hql
  rw [hq0, h0] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  omega

omit [Host] in
/-- A word of a clean region apart from the frame, none of its bytes in `R`, which holds of frame
bytes and outer memory only. -/
theorem keep_clean {c : Call} {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ a, R a → (c.base.toNat ≤ a.toNat ∧ a.toNat < c.base.toNat + 88) ∨ Out c a ∨ Unm c.m0 a)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) (hfr : Apart b n c.base 88) {o : Nat}
    (ho : o + 8 ≤ n) {v : Nat} (hw : UsizeAt d (off b o) v) : UsizeAt d' (off b o) v := by
  have hnw := hc.1
  unfold NoWrap at hnw
  unfold Apart at hfr
  refine UsizeAt.keep hw hs fun i hi h => ?_
  have hi8 : i < 8 := by simpa [len_wordBytes] using hi
  rw [addr_add] at h
  rcases hR _ h with h | h | h
  · rw [toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact hc.2.2 _ (by omega) h
  · have := hc.2.1 (o + i) (by omega)
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A word as at the entry, at a cut before the call**: in a clean region apart from the frame. -/
theorem keep_pre {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st)
    (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 88)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 88)) {b : BitVec 64} {n : Nat}
    (hc : Clean c b n) (hfr : Apart b n c.base 88) {o : Nat} (ho : o + 8 ≤ n) {v : Nat}
    (hw : UsizeAt c.m0.dmem (off b o) v) : UsizeAt st.data.dmem (off b o) v :=
  keep_clean hA.frame (fun a h => by
    rcases h with h | h | h | h
    · exact .inl (inLim_frame hAd h0 h)
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)) hc hfr ho hw

/-- **A word as at the entry, after a leaf** that writes the frame only. -/
theorem keep_leaf {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH A P g st)
    (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 88)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.base, 88)) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 88) {b : BitVec 64}
    {n : Nat} (hc : Clean c b n) (hfr : Apart b n c.base 88) {o : Nat} (ho : o + 8 ≤ n) {v : Nat}
    (hw : UsizeAt c.m0.dmem (off b o) v) : UsizeAt st'.data.dmem (off b o) v :=
  keep_clean (hm.sameOutside_within hA.wf hlim) (fun _ h => .inl (inLim_frame hl h0 h)) hc hfr ho
    (keep_pre hA hAd h0 hc hfr ho hw)

/-- **A leaf keeps the runtime's memory**: it writes in the cut's regions, none outer memory. -/
theorem own_leaf {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st) (hAborn : A.born = [])
    (hown : OwnSame c st.data) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true)
    (hsz : ∀ q ∈ lim, ∀ b sz, (A.envAt k g st.data).regions[q.1]? = some (b, sz) → q.2.2 ≤ sz) :
    OwnSame c st'.data := fun p hp => by
  refine ((hm.sameOutside_within hA.wf hlim) p fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_).trans (hown p hp)
  have := hsz q hq b sz hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := p) (n := sz) (by omega) (by omega)
  exact hA.outer q.1 b sz hb (by simp [hAborn]) i hi (.inl hp)

end

end

end ProverAsm.Ntt.X64.RebuildNext
