module

public import ProverX64V3Clmul.Hints.Insert.Eval
public import ProverX64V3Clmul.Hints.Insert.Stop
public import ProverX64V3Clmul.Hints.Hole

/-!
# `Index::insert`'s invariants (x86-64)

A run of `Index::insert` from its entry `m0` keeps, at each cut:

- the outer memory `OutI`: the runtime's memory at the entry, the stack below the function's frame
  (its callees' `S` bytes), and the old blocks `old`; every heap block the function writes is outer
  memory or was not data memory at the entry;
- the runtime's state (`RtI`): a `KeccakGkr.Frame` from the entry, its writes on the function's
  stack (`WrI`) and its gifts the `Index` and the old blocks (`GI`), the table's blocks live and the
  `Index` not the runtime's, the hole left alone since the entry.

The probe (`tC`, `pC`) keeps a well-formed table `tc` with room for the key in the blocks `hc`
(`TF`, `PF`).
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters

@[expose] public section

/-- The key, the exponent and the `Index`, from the entry. -/
abbrev xOf (m0 : MachineData) : K := ⟨UInt64.ofBitVec (reg m0 .rsi)⟩
abbrev kOf (m0 : MachineData) : Nat := ((reg m0 .rdx).setWidth 32).toNat
abbrev aOf (m0 : MachineData) : BitVec 64 := reg m0 .rdi

/-- The outer memory: the runtime's at the entry, the callees' stack, the old blocks. -/
def OutI (S : Nat) (σ : RtState) (m0 : MachineData) (old : List Region) (p : BitVec 64) : Prop :=
  σ.own p ∨ InRange (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)) S p ∨ InRegions old p

/-- The heap the function may change: the outer memory, and what was not data memory at the entry
(the allocator's new blocks). -/
def HI (S : Nat) (σ : RtState) (m0 : MachineData) (old : List Region) :
    (Nat → BitVec 64) → BitVec 64 → Prop := fun _ p ↦ OutI S σ m0 old p ∨ Unm m0 p

/-- The function's own writes: its stack. -/
def WrI (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 (S + insertFrame) p

/-- What the function gives the runtime: the `Index` and the old blocks. -/
def GI (m0 : MachineData) (old : List Region) (p : BitVec 64) : Prop :=
  InRange (aOf m0) indexBytes p ∨ InRegions old p

/-- **The runtime at a cut**: in a state `σc` with `Q σc`, a `Frame` from the entry, the blocks `bs`
live, the `Index` not the runtime's, the hole left alone since the entry. -/
def RtI [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (old : List Region) (Q : RtState → Prop) (bs : List Region) (d : MachineData) : Prop :=
  ∃ σc, Q σc ∧ Frame rt σ σc (WrI S m0) (GI m0 old) m0 d ∧ BlocksLive σc d.dmem bs ∧
    NotOwned σc [(aOf m0, indexBytes)] ∧ HoleKept m0 d

/-- `t` with `x`'s tag bit set. -/
def tagged (t : Index) (x : K) : Index :=
  ⟨t.slots, t.tags.modify (home t.slots.size x).1 (· ||| (home t.slots.size x).2), t.len⟩

-- `unfold` first: a bare `rfl` here makes the elaborator unfold `Array.modify` (gigabytes).
theorem tagged_slots (t : Index) (x : K) : (tagged t x).slots = t.slots := by unfold tagged; rfl
theorem tagged_len (t : Index) (x : K) : (tagged t x).len = t.len := by unfold tagged; rfl
theorem tagged_tags (t : Index) (x : K) :
    (tagged t x).tags = t.tags.modify (home t.slots.size x).1 (· ||| (home t.slots.size x).2) := by
  unfold tagged; rfl

/-- **The probe's table**, at any cut of it: `tc` well formed with room for the key, not holding it,
in the blocks `hc`, which are apart from the stack and the `Index` and come from the runtime's
memory, unmapped memory or the old blocks; the slot count in ghost 21, `k` in ghost 22's low half. -/
structure Ctx [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (old : List Region) (Q : RtState → Prop) (hc : IndexHdr) (tc : Index) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  df : d.df = false
  n : g 21 = BitVec.ofNat 64 tc.slots.size
  k : (g 22).setWidth 32 = (reg m0 .rdx).setWidth 32
  wf : tc.WF
  room : 2 * (tc.len + 1) ≤ tc.slots.size
  stk : S + insertFrame ≤ (rspOf m0).toNat
  x0 : xOf m0 ≠ 0
  xnew : ∀ j, ¬ tc.Mem (xOf m0) j
  apart : Disjoint (stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) ::
    hc.blocks tc.slots.size)
  src : ∀ p, InRegions (hc.blocks tc.slots.size) p →
    σ.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions old p
  run : RtI rt S σ m0 old Q (hc.blocks tc.slots.size) d

/-- At the probe's start (`tC`): the table `tc`. -/
def TF [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (old : List Region) (Q : RtState → Prop) (hc : IndexHdr) (tc : Index) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Ctx rt S σ m0 old Q hc tc g d ∧ IndexAt d.dmem (aOf m0) hc tc

/-- The home slot of the key. -/
abbrev hhOf (tc : Index) (m0 : MachineData) : Nat := (home tc.slots.size (xOf m0)).1

/-- **In the probe's loop** (`pC`), `j` slots past the home slot, the first empty slot `D` past it:
the tag bit set, ghost 26 the slot, ghost 28 the slots' block. -/
def PF [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (old : List Region) (Q : RtState → Prop) (hc : IndexHdr) (tc : Index) (j D : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ctx rt S σ m0 old Q hc tc g d ∧ IndexAt d.dmem (aOf m0) hc (tagged tc (xOf m0)) ∧
    g 26 = BitVec.ofNat 64 ((hhOf tc m0 + j) % tc.slots.size) ∧ g 28 = hc.slots ∧
    j < D ∧ D < tc.slots.size ∧ (∀ e < D, (tc.slots[(hhOf tc m0 + e) % tc.slots.size]!).1 ≠ 0) ∧
    (tc.slots[(hhOf tc m0 + D) % tc.slots.size]!).1 = 0

/-- **The probe's end**: a stop, or the return with the key placed, the runtime as `RtI` has it. -/
def DoneI [Host] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (old : List Region)
    (Q : RtState → Prop) (hc : IndexHdr) (tc : Index) (st : MachineState) : Prop :=
  AtStop st ∨ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    st.data.df = false ∧ IndexAt st.data.dmem (aOf m0) hc (tc.place (xOf m0) (kOf m0)) ∧
    RtI rt S σ m0 old Q (hc.blocks tc.slots.size) st.data)

end

/-! ## The runtime across the function's own writes -/

public section

/-- **The function's own writes** after a run in `Frame`: memory changed only at bytes `X` the
runtime does not own in `σc` and none of its GOT slots, each the runtime's at the entry, written,
given or not data memory then. -/
theorem Frame.step [Kraken.Labels] {rt : Runtime} {σ σc : RtState} {W G : BitVec 64 → Prop}
    {m d d' : MachineData} (h : Frame rt σ σc W G m d) (hk : Kept d.dmem d'.dmem)
    {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p, X p → (σ.own p ∨ W p ∨ G p ∨ (m.dmem.get? p).isNone) ∧ ¬ σc.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σc W G m d' := by
  obtain ⟨hk0, hinv, hla, hso, hown, hgs⟩ := h
  exact ⟨fun p hp ↦ hk p (hk0 p hp), rt.inv_frame σc _ _ hinv fun p hp ↦ hs p fun hx ↦ (hX p hx).2 hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    fun p hp ↦ (hs p fun hx ↦ hp (hX p hx).1).trans (hso p hp), hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hs hgot⟩

end

end ProverX64V3Clmul.Hints.Insert
