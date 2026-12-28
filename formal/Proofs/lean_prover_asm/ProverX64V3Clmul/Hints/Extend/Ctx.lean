module

public import ProverX64V3Clmul.Hints.Extend.Ops
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Hints.IndexNew
public import ProverX64V3Clmul.Hints.Hole
public import ProverX64V3Clmul.Hints.RunKit
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Model.Hints.Equiv

/-!
# `GPow::extend`: the call, its entry, and what the run keeps

A call of `GPow::extend` (`Call`): the runtime, the stack `S` below the frame (`Index::insert`'s
`Si + insertFrame`), the runtime's state, the table `t0` in the blocks `h0`, the entry state. Its
entry's facts are `Ctx`, `GPowPre` with the stack.

`Carry c σ h t d` is what the run keeps from the entry to a state `d`, the table `t` in the blocks
`h`, the runtime at `σ`:

- `fr`: the run's effect on the runtime (`KeccakGkr.Frame`): memory changed only on the entry's
  stack, in the `GPow`, and in bytes given to the runtime (`Gg`: the `GPow`, the old blocks, what the
  runtime owned or was unmapped at the entry);
- the frame's words: the pushed registers and the return address;
- the table (`GPowAt`), sound (`GPow.Inv`), its blocks live, apart from the stack and the `GPow`;
- the live blocks the entry's less the old ones, plus the table's (`LiveSwap`), each byte of the
  table's blocks fresh (`FreshB`: the runtime's, unmapped, or an old block's, at the entry).
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters

@[expose] public section

/-- A call of `GPow::extend`. -/
structure Call where
  run : RunCfg
  S : Nat
  Si : Nat
  σ0 : RtState
  h0 : GPowHdr
  t0 : GPow
  m0 : MachineData
  /-- Where a run that does not return may stop. -/
  Stp : MachineState → Prop

namespace Call

variable (c : Call)

/-- The runtime of the call's run. -/
abbrev rt : Runtime := c.run.rt
/-- The call's stack, below RSP. -/
abbrev N : Nat := c.S + extendFrame
/-- `self`. -/
abbrev a : BitVec 64 := reg c.m0 .rdi
/-- The entry's RSP. -/
abbrev r0 : BitVec 64 := rspOf c.m0
/-- The frame's base, `extendFrame` below the entry's RSP: the return slot of the calls. -/
abbrev base : BitVec 64 := stackBelow c.m0 extendFrame
/-- `upto / 64`. -/
abbrev U : Nat := (reg c.m0 .rsi).toNat / 64
/-- The strides' length at the entry. -/
abbrev len0 : Nat := c.t0.strides.size
/-- The old blocks. -/
abbrev old : List Region := c.h0.blocks c.t0
/-- The table after `i` strides pushed. -/
abbrev ext (i : Nat) : GPow := GPow.extendLoop (g ^ 64) i c.t0

end Call

variable [Host]

/-- **The entry's facts.** -/
structure Ctx (c : Call) : Prop where
  pre : GPowPre c.rt c.N c.σ0 c.h0 c.t0 c.m0
  hS : c.S = c.Si + insertFrame
  hSi : insertFrame ≤ c.Si
  /-- The run and its bytes: the stack, the `GPow`'s own, the constants. -/
  ok : c.run.OkW
  budget : c.rt.budget ≤ c.S
  stk : c.run.OnStk c.N c.m0
  self : ∀ q, InRange c.a gpowBytes q → c.run.Mine q
  rd : ∀ q, ConstByte q → ∀ d, c.run.Rd d q

/-- A byte of a block handed out during the run: the runtime's, unmapped, or an old block's, at the
entry. -/
def FreshB (c : Call) (p : BitVec 64) : Prop :=
  c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.old p

/-- What the run gave the runtime: the `GPow`'s bytes and fresh ones. -/
def Gg (c : Call) (p : BitVec 64) : Prop := InRange c.a gpowBytes p ∨ FreshB c p

/-- Where the run writes: the entry's stack and `Gg`. -/
def Ww (c : Call) (p : BitVec 64) : Prop := scratch c.m0 c.N p ∨ Gg c p

/-- The pushed registers, at their offsets from the frame's base. -/
def SavesAt (c : Call) (d : DataMem) : Prop :=
  ∀ x ∈ saved, WordAt d (stackBelow c.m0 extendFrame + BitVec.ofNat 64 x.1) 8 (reg c.m0 x.2).toNat

/-- **What the run keeps.** -/
structure Carry (c : Call) (σ : RtState) (h : GPowHdr) (t : GPow) (d : MachineData) : Prop where
  fr : Frame c.rt c.σ0 σ (Ww c) (Gg c) c.m0 d
  saves : SavesAt c d.dmem
  ret : ∀ j < 8, d.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) = c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)
  gp : GPowAt d.dmem c.a h t
  inv : t.Inv
  live : BlocksLive σ d.dmem (h.blocks t)
  disj : Disjoint (stackRegion c.m0 c.N :: (c.a, gpowBytes) :: h.blocks t)
  own : NotOwned σ [(c.a, gpowBytes)]
  map : Mapped d.dmem c.a gpowBytes
  swap : LiveSwap c.σ0 σ c.old (h.blocks t)
  fresh : ∀ b ∈ h.blocks t, ∀ j < b.2, FreshB c (b.1 + BitVec.ofNat 64 j)
  hole : HoleKept c.m0 d

end

/-! ## Generic facts -/

public section

/-- **Apart by a property**: the bytes of one range have it, none of the other's. -/
theorem apart_of_pred {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : NoWrap a n)
    {P : BitVec 64 → Prop} (hA : ∀ i < n, ¬ P (a + BitVec.ofNat 64 i))
    (hB : ∀ j < n', P (b + BitVec.ofNat 64 j)) : Apart a n b n' :=
  apart_of_notIn hn hn' ha fun j hj hin ↦ by
    obtain ⟨he, hi⟩ := ProverX64V3Clmul.Hints.IndexNewProof.eq_add_of_inRange hin
    exact hA _ hi (he ▸ hB j hj)

/-- A byte of a non-wrapping range is its start plus an offset below its size. -/
theorem inRange_elim {a q : BitVec 64} {n : Nat} (hq : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨_, (ProverX64V3Clmul.Hints.IndexNewProof.eq_add_of_inRange hq).2,
    (ProverX64V3Clmul.Hints.IndexNewProof.eq_add_of_inRange hq).1⟩

/-- Two ranges sharing a byte are not apart. -/
theorem not_apart_of_inRange {a b q : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (h1 : InRange a n q) (h2 : InRange b n' q) : ¬ Apart a n b n' := by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at h2
  unfold Apart
  omega

/-- A byte of a range apart from another is not the other's. -/
theorem not_inRange_of_apart {a b q : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hap : Apart a n b n') (h1 : InRange a n q) : ¬ InRange b n' q :=
  fun h2 ↦ not_apart_of_inRange ha hb h1 h2 hap

/-- **The live blocks across two swaps.** -/
theorem LiveSwap.step {σ0 σ1 σ2 : RtState} {O C X Y C' : List Region} (h1 : LiveSwap σ0 σ1 O C)
    (h2 : LiveSwap σ1 σ2 X Y) (hC : ∀ b, b ∈ C' ↔ (b ∈ C ∧ b ∉ X) ∨ b ∈ Y)
    (hX : ∀ b ∈ σ0.live, b ∉ O → b ∉ X) : LiveSwap σ0 σ2 O C' := by
  intro b
  rw [h2 b, h1 b, hC b]
  constructor
  · rintro (⟨hb | hb, hx⟩ | hb)
    · exact .inl hb
    · exact .inr (.inl ⟨hb, hx⟩)
    · exact .inr (.inr hb)
  · rintro (hb | ⟨hb, hx⟩ | hb)
    · exact .inl ⟨.inl hb, hX b hb.1 hb.2⟩
    · exact .inl ⟨.inr hb, hx⟩
    · exact .inr hb

/-- Two live blocks, distinct, are apart. -/
theorem apart_of_live {σ : RtState} (hd : LiveDisjoint σ) {b b' : Region} (hb : b ∈ σ.live)
    (hb' : b' ∈ σ.live) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  unfold LiveDisjoint at hd
  generalize σ.live = l at hd hb hb'
  induction l with
  | nil => simp at hb
  | cons y l ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hb with rfl | hb1
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact absurd rfl hne
      · exact hd.1 _ hb1'
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact Or.symm (hd.1 _ hb1)
      · exact ih hd.2 hb1 hb1'

end

end ProverX64V3Clmul.Hints.ExtendProof
