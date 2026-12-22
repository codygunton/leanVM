module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Steps

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the observes' edges

The observes' cuts run as `At2` over the piece's entry `r.m`, the callees' outer memory
`Out r.ctx`, and the heap part `OutU` (what the callees write or hand out, or what was not data
memory): a born region's bytes (an own cell in its page, an overlay cell, an event's slot), dirty at
its cut, are `OutU`'s once the region is dropped.

- `born_outU`: a born region's dirty bytes are `OutU`'s;
- `next_ob`: a leaf at a cut, its frame and segment ranges covered by the edge's check.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out out_frame)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

variable [Host] {k : Nat} {r : PC}

namespace PC

variable {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState}

/-- A cut of the piece's: its dirty ranges are the frame's and segment's, then its born regions
whole. -/
def DirtyOk (A : Cut2) : Prop := A.dirty = dirtyFS ++ A.born.map (bornDirty A.rs)

omit [Host] in
theorem dirtyOk_mk {i : Nat} {more : List (Nat × Nat)} {regs : List (Reg64 × Sym)}
    {ws : List Write} {al : List (Sym × Nat × Int)} {ro born : List Nat} {ret : Nat} :
    DirtyOk (ObsAB.mk i more regs ws al ro born ret) := by unfold DirtyOk; rfl

/-- **A born region's dirty bytes** are `OutU`'s (`At2.born`). -/
theorem born_outU (hA : At2 k r.m 8 (Out r.ctx) r.OutU A Q g st) {a : BitVec 64}
    (ha : InLim (A.envAt k g st.data) (A.born.map (bornDirty A.rs)) a) : r.OutU g a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
  have hb' : (A.regions g)[j]? = some (b, sz) := hb
  rw [Cut.regions_get] at hb'
  cases hrs : A.rs[j]? with
  | none => rw [hrs] at hb'; cases hb'
  | some x =>
    rw [hrs] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    simp only [bornDirty, hrs, Option.map_some, Option.getD_some] at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (n := x.2) (by omega) h2
    have hb2 : (A.regions g)[j]? = some (g x.1, x.2) := by
      rw [Cut.regions_get, hrs]; rfl
    rcases hA.born j hj _ _ hb2 i hi with h | h
    · exact .inl h
    · exact .inr (by unfold Unm; rw [h]; rfl)

/-- **A leaf at a cut** of the piece's: the edge's check, the frame's and segment's dirty ranges
covered by `B`'s (the walk's writes within `A`'s dirty ranges), `B`'s new regions fresh, its
aliases and no bounds; the facts `Q'`. -/
theorem next_ob (hA : At2 k r.m 8 (Out r.ctx) r.OutU A Q g st) (hAd : DirtyOk A)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : edgeOk2 σ A B p S A.dirty = true)
    (hcov : dirtyFS.all (covered σ [] A B) = true)
    (hfr : Fresh2 r.m st'.data (Out r.ctx) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k r.m 8 (Out r.ctx) r.OutU B Q' (gOf σ (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok hfr hal (fun q hq ↦ by rw [hbd] at hq; cases hq) (fun a ha ↦ by
    rcases ha with ha | ha
    · rw [inLim_append, hAd, inLim_append] at ha
      rcases ha with (ha | ha) | (ha | ha)
      · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov ha)
      · exact .inr (born_outU hA ha)
      · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov ha)
      · exact .inr (born_outU hA ha)
    · exact .inr ha) hQ

/-- **A frame byte off the observes' writes is in none of a cut's dirty ranges** (the frame's are
`FrW`'s, the segment is apart, a born region's bytes are `OutU`'s). -/
theorem frame_not_dirty (P : r.Pre) (hA : At2 k r.m 8 (Out r.ctx) r.OutU A Q g st)
    (hAd : DirtyOk A) {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more) (hg : r.Gh g)
    {d : MachineData} {p : BitVec 64} (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hfw : ¬ r.FrW p) : ¬ InLim (A.envAt k g d) A.dirty p := by
  have hR8 : 8 ≤ r.c.R.toNat := by
    have := P.on.rt.1.1; rw [P.pre.rsp] at this; omega
  have hnwF : NoWrap (r.c.R - 8#64) 2808 := P.fr.noWrap
  unfold NoWrap at hnwF
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hpF : r.c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < r.c.R.toNat - 8 + 2808 := by
    have := (ProverX64V3Clmul.Runtime.inRange_iff (a := r.c.R - 8#64) (n := 2808)
      (by omega)).1 hp
    rwa [e8] at this
  have hnotOU : ¬ r.OutU g p := by
    rintro (h | h)
    · have := out_frame P.hf (p - (r.c.R - 8#64)).toNat (by
        show (p - (r.c.R - 8#64)).toNat < 2808
        rw [BitVec.toNat_sub, e8]; omega)
      exact this (by rw [show r.ctx.R = r.c.R from rfl, base_off]; exact h)
    · have := P.fr.mapped (p - (r.c.R - 8#64)).toNat (by
        show (p - (r.c.R - 8#64)).toNat < 2808
        rw [BitVec.toNat_sub, e8]; omega)
      rw [show (frameReg r.c.R).1 = r.c.R - 8#64 from rfl, base_off] at this
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.1 h] at this
      cases this
  intro hin
  rw [hAd, inLim_append] at hin
  rcases hin with ⟨q, hq, b, sz, hb, h1, h2⟩ | hin
  · have hreg := regions_gh (k := k) hrs hg (d := d)
    rw [hreg] at hb
    simp only [dirtyFS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
    · rw [e8] at h1 h2; exact hfw (Or.inl ⟨by omega, by omega⟩)
    · rw [e8] at h1 h2; exact hfw (Or.inr ⟨by omega, by omega⟩)
    · have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
      have hS : InRange r.c.sa 272 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
      exact not_inRange_of_apart' P.fr.noWrap (P.on.held.disj.1 _ List.mem_cons_self)
        (P.fr.seg _ List.mem_cons_self) hp hS
  · exact hnotOU (born_outU hA hin)

end PC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
