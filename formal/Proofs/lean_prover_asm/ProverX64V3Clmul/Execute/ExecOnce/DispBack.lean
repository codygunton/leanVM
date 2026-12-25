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

end

end ProverX64V3Clmul.Execute.ExecOnce
