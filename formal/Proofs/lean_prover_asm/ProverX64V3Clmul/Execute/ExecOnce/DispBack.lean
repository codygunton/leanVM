module

public import ProverX64V3Clmul.Execute.ExecOnce.DispHead

/-!
# `execute_once` (x86-64): from the dispatch's end to a cut (381)

The kit's end (`AtDoneK`, `Disp.eoK.done = 381`) holds memory facts against the head's data, not a
cut. `toBackD` re-enters execute_once's cuts there: a cut `backC i rg ws` with only the frame
(region `0`, RSP its `8`, the registers `rg`, the frame's words `ws`), its heap part
`heap c ∨ D` for a set `D` the caller names (the bytes a dispatch may change beyond the frame, the
runtime's, the callees' stack and the unmapped: which set that is, the pool's memory and the
scratches' lines or none, is the contract's question, so `D` is a parameter).

- `toBackD`: from a cut whose region `0` is the frame and whose dirty range is the frame's, a run that
  keeps data memory mapped and changes only `R`, every byte of `R` the frame's, heap, `D`, outer or
  unmapped, to `backC`;
- `eo_frame_kept`: at the kit's end, the kit's frame bytes from offset `56` (the code's `40(%rsp)` on,
  past the slots) are as at the head;
- `eo_back`: `toBackD` at the kit's end.
- `eo_backW`: `eo_back` with `D` the dispatch's own writes (`eoDispMem`: the pool's memory, with two
  threads, and the workers' scratch lines, a part of `DispatchMem`); `IN_TASK` back to `0`
  (`DispEff.it`), the rest of the kit's writes the frame's, heap or outer.

The hypotheses `eo_backW` names, each open:

- `EoRtOwn c σc`: the runtime's memory at the head is heap at the entry. Producer: the cut's
  runtime at `tlsC` (`Fr.RtNow.own`), the state `EoPoolSite`'s `HeadInv` names.
- `EoBfHeap c Bf`: the job's output bytes are heap at the entry. A member of the drain set
  (`eo_disp`'s `Bf`, with `hBf`): `Plan::new`'s output in blocks `execute_once` handed out
  (`PlanJob` owner).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK)

@[expose] public section

/-- **A cut after the dispatch** (directive `i`): region `0` the frame only, RSP its `8`, the
registers `rg`, the frame's words `ws`, the frame dirty. -/
def backC (i : Nat) (rg : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := [(17, frameSize + 8)]
  regs := (.rsp, .ptr 0 8) :: rg
  words := ws
  dirty := lim0

/-- **The dispatch's own writes** past the frame, heap and outer memory, from the head's data `d`:
the pool's memory (with two threads) and the workers' scratch lines `lines`; a part of
`DispatchMem`'s (`PoolMem`, and `ScratchFree`'s lines). -/
def eoDispMem (X : DispPool) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d a) ∨
    ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 a

/-- **The runtime's memory at the head is heap at the entry.** Producer: the cut's runtime at
`tlsC` (`Fr.RtNow.own`). -/
def EoRtOwn (c : Call) (σc : RtState) : Prop := ∀ p, σc.own p → c.fr.Heapish p

/-- **The job's output bytes are heap at the entry** (the drain set's `Bf`). Producer: the drain
set, `Plan::new`'s output in blocks `execute_once` handed out. -/
def EoBfHeap (c : Call) (Bf : BitVec 64 → Prop) : Prop := ∀ q, Bf q → c.fr.Heapish q

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **To a cut after the dispatch** (`backC`), its heap part `heap c ∨ D`. -/
theorem toBackD {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hd : A.dirty = lim0) (hborn : 0 ∉ A.born) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtC k c A P g st) {D : BitVec 64 → Prop}
    {i : Nat} {rg : List (Reg64 × Sym)} {ws : List Write}
    (hpc : st'.pc = Host.addrOf (k + i)) (hrsp : rspOf st'.data = g 17 + 8#64)
    (hkept : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hR : ∀ a, R a → ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + frameSize) ∨ heap c g a ∨
      D a ∨ c.fr.Out a ∨ Unm c.m0 a)
    (hrg : ∀ p ∈ rg, st'.data.regs.get64 p.1 = p.2.eval ((backC i rg ws).envAt k g st'.data))
    (hws : ∀ w ∈ ws, ∀ j < w.n,
      st'.data.dmem.get? (((backC i rg ws).envAt k g st'.data).base w.r + BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval ((backC i rg ws).envAt k g st'.data)) j))
    (hP : P' g st'.data) :
    At2 k c.m0 frameSize c.fr.Out (fun g' a ↦ heap c g' a ∨ D a) (backC i rg ws) P' g st' := by
  have hR0 : ∀ r x, ((backC i rg ws).regions g)[r]? = some x → (A.regions g)[r]? = some x ∧ r < 1 := by
    intro r x h
    rw [Cut.regions_get] at h ⊢
    rcases r with _ | r
    · rw [hrs]
      exact ⟨h, Nat.one_pos⟩
    · simp [backC] at h
  have hreg0 : ((backC i rg ws).envAt k g st'.data).regions[0]? = some (g 17, frameSize + 8) := by
    show ((backC i rg ws).regions g)[0]? = _
    rw [Cut.regions_get]
    rfl
  refine ⟨hpc, hA.fixed, ⟨fun r b n h => hA.wf.noWrap r b n (hR0 r _ h).1,
      fun r b n h j hj => hkept _ (hA.wf.mapped r b n (hR0 r _ h).1 j hj),
      fun r r' b b' n n' _ hne h h' => by
        have := (hR0 r _ h).2; have := (hR0 r' _ h').2; omega⟩,
    Cut2.match_of (fun p hp => ?_) (fun w hw j hj => hws w hw j hj) (fun p hp => by cases hp)
      (fun p hp => by cases hp) (fun p hp => by cases hp) (fun p hp => by cases hp),
    hA.kept.trans hkept, (hA.frame.trans hso).mono fun a h => ?_,
    fun r b n h _ => hA.outer r b n (hR0 r _ h).1 fun h' => by
      obtain rfl : r = 0 := by have := (hR0 r _ h).2; omega
      exact hborn h',
    (fun r hr => by cases hr), hP⟩
  · simp only [backC, List.mem_cons] at hp
    rcases hp with rfl | hp
    · show rspOf st'.data = _
      rw [hrsp]
      rfl
    · exact hrg p hp
  · rcases h with (h | h | h | h) | h
    · left
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rw [hd, lim0, List.mem_singleton] at hq
      subst hq
      rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨_, List.mem_singleton_self _, _, _, hreg0, h1, h2⟩
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · rcases hR a h with hf | hh | hD | ho | hu
      · exact .inl ⟨_, List.mem_singleton_self _, _, _, hreg0, by dsimp only; omega,
          by dsimp only; omega⟩
      · exact .inr (.inl (.inl hh))
      · exact .inr (.inl (.inr hD))
      · exact .inr (.inr (.inl ho))
      · exact .inr (.inr (.inr hu))

/-- **The kit's frame past the slots at the dispatch's end**: from the kit's offset `56`, as at the
head. -/
theorem eo_frame_kept {X : DispPool} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st' : MachineState}
    (hI : HeadInv eoK (eoCtx c X) σc lines d0)
    (hBf : ∀ q, Bf q → ¬ eoK.Stk (eoCtx c X) q ∧ ¬ (eoCtx c X).X.Shared lines d0.dmem q)
    (h : AtDoneK eoK k (eoCtx c X) σc lines Bf Val d0 σ' lines' st') {x : Nat} (hx : 56 ≤ x)
    (hx' : x < 2912) :
    st'.data.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 x) =
      d0.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 x) := by
  have hf := hI.fr
  have htop : (eoCtx c X).base.toNat + 2912 ≤ 2 ^ 64 := hf.top
  have hS : eoK.Stk (eoCtx c X) ((eoCtx c X).base + BitVec.ofNat 64 x) := hf.frame_stack hx'
  have hq : ((eoCtx c X).base + BitVec.ofNat 64 x).toNat = (eoCtx c X).base.toNat + x :=
    hf.base_add hx'
  have hall : ∀ s ∈ eoK.slots, s.1 + s.2.1 ≤ 56 := by decide
  refine h.same.2 _ fun hc => ?_
  rcases hc with hw | hb | hr
  · rcases hw with hit | h16 | ⟨s, hs, hin⟩ | ⟨hT, hpm⟩ | hlo
    · exact hI.stackX _ hS (.inl (.inr (.inl (by rw [hit]; exact inRange_self _))))
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h16
      omega
    · have hsl := hall s hs
      have hb1 : ((eoCtx c X).base + BitVec.ofNat 64 s.1).toNat = (eoCtx c X).base.toNat + s.1 :=
        hf.base_add (by show s.1 < 2912; omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb1]; omega), hb1] at hin
      omega
    · exact hI.stackX _ hS (.inl (.inl ⟨hT, hpm⟩))
    · have := (hf.out_stack hlo).2
      omega
  · exact (hBf _ hb).1 hS
  · rcases hr with ho | hn | ⟨i, hi, hin⟩
    · exact hI.stkOwn _ hS ho
    · exact not_isNone_of_isSome (hI.stkMapped _ hS) hn
    · exact hI.stackX _ hS (.inl (.inr (.inr ⟨i, hi, hin⟩)))

/-- **The dispatch's end as a cut** (`backC 381`): from the cut `A` at the head, the kit's end, every
byte the dispatch may change the frame's, heap, `D`, outer or unmapped (`hD`, the caller's choice of
`D`), the registers `rg` and the words `ws` holding there. -/
theorem eo_back {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hd : A.dirty = lim0) (hborn : 0 ∉ A.born) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c A P g st) {X : DispPool} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st' : MachineState}
    (h : AtDoneK eoK k (eoCtx c X) σc lines Bf Val st.data σ' lines' st') {D : BitVec 64 → Prop}
    (hD : ∀ a, (DispW eoK (eoCtx c X) st.data a ∨ Bf a ∨ RtMem σc X.T lines st.data.dmem a) →
      ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + frameSize) ∨ heap c g a ∨ D a ∨
        c.fr.Out a ∨ Unm c.m0 a)
    {rg : List (Reg64 × Sym)} {ws : List Write}
    (hrg : ∀ p ∈ rg, st'.data.regs.get64 p.1 = p.2.eval ((backC eoK.done rg ws).envAt k g st'.data))
    (hws : ∀ w ∈ ws, ∀ j < w.n,
      st'.data.dmem.get? (((backC eoK.done rg ws).envAt k g st'.data).base w.r +
        BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval ((backC eoK.done rg ws).envAt k g st'.data)) j))
    (hP : P' g st'.data) :
    At2 k c.m0 frameSize c.fr.Out (fun g' a ↦ heap c g' a ∨ D a) (backC eoK.done rg ws) P' g st' := by
  refine toBackD hrs hd hborn hA h.pc ?_ h.same.1 h.same.2 hD hrg hws hP
  rw [h.rsp, show g 17 = c.fr.base from hA.fixed.base_eq]
  show c.fr.base - 8#64 + 16#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

omit [Host] in
/-- A byte whose 1-byte word is `0` holds `0`. -/
theorem byte_zero {d : DataMem} {a : BitVec 64} (h : ProverAsm.Runtime.WordAt d a 1 0) :
    d.get? a = some 0 := by
  have h1 := h.1 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h1
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
  have h2 := h.2
  rw [Std.ExtHashMap.get?_eq_getElem?] at hx
  simp [ProverAsm.Runtime.wordOf, hx] at h2
  rw [Std.ExtHashMap.get?_eq_getElem?, hx]
  congr 1
  exact UInt8.toNat_inj.mp h2

/-- **The kit's stack from the callees' bytes up to the slots** is the frame's or outer: below
`c.fr.base` the callees' `c.S` bytes, from it the frame. -/
theorem eo_low (he : Entry c) {X : DispPool} (hf : FrameOk eoK (eoCtx c X)) {a : BitVec 64}
    (h1 : (eoCtx c X).lo.toNat ≤ a.toNat) (h2 : a.toNat < (eoCtx c X).base.toNat + 56) :
    (c.fr.base.toNat ≤ a.toNat ∧ a.toNat < c.fr.base.toNat + frameSize) ∨ c.fr.Out a := by
  have hlo : (eoCtx c X).lo.toNat + (c.S - 8) = (eoCtx c X).base.toNat := hf.lo
  have htop : (eoCtx c X).base.toNat + 2912 ≤ 2 ^ 64 := hf.top
  have hS8 : 8 ≤ c.S := hf.S8
  have hF : frameSize = 2896 := rfl
  have hbn : c.fr.base.toNat = (eoCtx c X).base.toNat + 8 := by
    rw [show c.fr.base = (eoCtx c X).base + BitVec.ofNat 64 8 from (BitVec.sub_add_cancel _ _).symm]
    exact hf.base_add (by show 8 < 2912; omega)
  have r1 : c.S + frameSize ≤ (rspOf c.m0).toNat := he.ok.rsp_toNat.1
  have r3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat =
      (rspOf c.m0).toNat - (c.S + frameSize) := he.ok.rsp_toNat.2.2.1
  have r4 : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := he.ok.rsp_toNat.2.2.2
  by_cases hlt : a.toNat < c.fr.base.toNat
  · right
    show c.σ.own a ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) c.S a
    right
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [r3]; omega), r3]
    omega
  · left
    omega

/-- **The dispatch's end as a cut, its heap part the dispatch's own writes** (`backC 381`, `D` the
`eoDispMem` at the head): `IN_TASK` is `0` at the head (`PubPre`) and at the end (`DispEff.it`);
the kit's frame bytes, slots and callees' stack are the frame's or outer (`eo_low`); the pool's
memory and the lines are `eoDispMem`; the runtime's memory at the head and the job's output heap
(`EoRtOwn`, `EoBfHeap`); unmapped bytes at the head unmapped at the entry. -/
theorem eo_backW (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hd : A.dirty = lim0) (hborn : 0 ∉ A.born) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c A P g st) {X : DispPool} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st' : MachineState}
    (hI : HeadInv eoK (eoCtx c X) σc lines st.data)
    (h : AtDoneK eoK k (eoCtx c X) σc lines Bf Val st.data σ' lines' st')
    (hown : EoRtOwn c σc) (hBfH : EoBfHeap c Bf)
    {rg : List (Reg64 × Sym)} {ws : List Write}
    (hrg : ∀ p ∈ rg, st'.data.regs.get64 p.1 = p.2.eval ((backC eoK.done rg ws).envAt k g st'.data))
    (hws : ∀ w ∈ ws, ∀ j < w.n,
      st'.data.dmem.get? (((backC eoK.done rg ws).envAt k g st'.data).base w.r +
        BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval ((backC eoK.done rg ws).envAt k g st'.data)) j))
    (hP : P' g st'.data) :
    At2 k c.m0 frameSize c.fr.Out (fun g' a ↦ heap c g' a ∨ eoDispMem X lines st.data.dmem a)
      (backC eoK.done rg ws) P' g st' := by
  have hf := hI.fr
  have hlo : (eoCtx c X).lo.toNat + (c.S - 8) = (eoCtx c X).base.toNat := hf.lo
  have htop : (eoCtx c X).base.toNat + 2912 ≤ 2 ^ 64 := hf.top
  have hit0 : st.data.dmem.get? X.it = some 0 := byte_zero hI.pub.inTask
  obtain ⟨m, m', -, -, heff⟩ := h.eff
  have hit1 : st'.data.dmem.get? X.it = some 0 := heff.it
  have hg : g 17 = c.fr.base := hA.fixed.base_eq
  have hall : ∀ s ∈ eoK.slots, s.1 + s.2.1 ≤ 56 := by decide
  refine toBackD hrs hd hborn hA h.pc ?_ h.same.1 (D := eoDispMem X lines st.data.dmem)
    (R := fun a ↦ (DispW eoK (eoCtx c X) st.data a ∨ Bf a ∨ RtMem σc X.T lines st.data.dmem a) ∧
      a ≠ X.it) (fun a ha ↦ ?_) (fun a ha ↦ ?_) hrg hws hP
  · rw [h.rsp, hg]
    show c.fr.base - 8#64 + 16#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · by_cases hx : a = X.it
    · subst hx
      rw [hit1, hit0]
    · exact h.same.2 a fun hc ↦ ha ⟨hc, hx⟩
  · obtain ⟨hc, hx⟩ := ha
    rw [hg]
    have hfo : ∀ {a : BitVec 64}, (eoCtx c X).lo.toNat ≤ a.toNat →
        a.toNat < (eoCtx c X).base.toNat + 56 →
        ((c.fr.base.toNat ≤ a.toNat ∧ a.toNat < c.fr.base.toNat + frameSize) ∨ heap c g a ∨
          eoDispMem X lines st.data.dmem a ∨ c.fr.Out a ∨ Unm c.m0 a) := fun h1 h2 ↦ by
      rcases eo_low he hf h1 h2 with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr (.inl h')))
    rcases hc with (hit | h16 | ⟨s, hs, hin⟩ | hpool | hcl) | hb | (ho | hn | hl)
    · exact absurd hit hx
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h16
      exact hfo (by omega) (by omega)
    · have hsl := hall s hs
      have hb1 : ((eoCtx c X).base + BitVec.ofNat 64 s.1).toNat = (eoCtx c X).base.toNat + s.1 :=
        hf.base_add (by show s.1 < 2912; omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb1]; omega), hb1] at hin
      exact hfo (by omega) (by omega)
    · exact .inr (.inr (.inl (.inl hpool)))
    · obtain ⟨hs, hlt⟩ := hf.out_stack hcl
      rw [hf.stk_iff] at hs
      exact hfo hs.1 (by omega)
    · exact .inr (.inl (hBfH a hb))
    · exact .inr (.inl (hown a ho))
    · exact .inr (.inr (.inr (.inr (isNone_of_kept hA.kept hn))))
    · exact .inr (.inr (.inl (.inr hl)))

end

end ProverX64V3Clmul.Execute.ExecOnce
