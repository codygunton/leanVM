module

public import ProverAsm.Layout.FillJob.Block.Site
public import ProverAsm.Layout.FillJob.Block.Set.Cuts

/-!
# `SET`'s block closure: the facts at its cuts

The block (`Blk`) of `SET`'s trampoline: its rows `32 t + j` of the trace's `SET` rows, each row's `Op` a `SET` of
offset `o` and immediate `k` (`ops`), the five sites' indices `pc`, `fp`, `o`, `r`, `bytecode_read` (`xOf`).

A row's facts before site `s` (`TF`): the row (region 6, ghost 23, R12 ghost 90), its `Op`, `o` (28, below `2^32`),
the immediate's limbs (29, 30, 31), the values of the sites before `s` (32 … 35, `kWord (g_at x)`), site `s`'s index
(38, but site 3's, `o`).
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (runRows Srow Op)
open ProverAsm.Layout.FillJob.Block (Blk Sites)

@[expose] public section

/-- The block's row `j`. -/
abbrev row (B : Blk) (j : Nat) : Srow := B.a.trace.set.getD (B.start + j) default

/-- The offset and the immediate of the row's `Op`. -/
def ops (B : Blk) (j : Nat) : Nat × LeanVM.Parameters.E :=
  match B.a.prog.getD (row B j).pc default with
  | .set o k => (o, k)
  | _ => (0, 0)

/-- Site `s`'s index of row `j`. -/
def xOf (B : Blk) (j : Nat) : Nat → Nat
  | 1 => (row B j).pc
  | 2 => (row B j).fp
  | 3 => (ops B j).1
  | 4 => (row B j).r
  | _ => (row B j).bytecodeRead

/-- The ghost holding site `s`'s value, `s ≤ 4` (site 5's is no cut's). -/
def valG (s : Nat) : Nat := 31 + s

section
variable [Kraken.Labels] (B : Blk)

/-- **The row** at `a`, row `j` of the block: its 16 bytes are bytes the claims read, not wrapping. -/
def RowAt (j : Nat) (a : BitVec 64) (d : MachineData) : Prop :=
  SrowAt d.dmem a (row B j) ∧ NoWrap a 16 ∧ ∀ i < 16, B.a.reads (a + BitVec.ofNat 64 i)

/-- **A row's facts before site `s`.** -/
def TF (j s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 90 = g 23 ∧ RowAt B j (g 23) d ∧ B.a.prog.getD (row B j).pc default = .set (ops B j).1 (ops B j).2 ∧
    g 28 = BitVec.ofNat 64 (ops B j).1 ∧ (ops B j).1 < 2 ^ 32 ∧ g 29 = kWord ((ops B j).2.limb 0) ∧
    g 30 = kWord ((ops B j).2.limb 1) ∧ g 31 = kWord ((ops B j).2.limb 2) ∧
    (∀ s' < min s 5, 1 ≤ s' → g (valG s') = kWord ((B.a.ctx .set).gAt (xOf B j s'))) ∧
    (s ≠ 3 → g 38 = BitVec.ofNat 64 (xOf B j s))

/-- **The row's `Op`** at `a`: the row's `pc` below the program's length, the `Op` there, its 48 bytes bytes the
claims
read. -/
def OpRowAt (j : Nat) (a : BitVec 64) (d : MachineData) : Prop :=
  ∃ h : (row B j).pc < B.a.prog.size, OpAt d.dmem a B.a.prog[(row B j).pc] ∧
    ∀ i < 48, B.a.reads (a + BitVec.ofNat 64 i)

/-- **The facts at the start**: the regions' bases, the start's memory, `32 t` (ghost 27), the trace rows' count (49),
the height (46), `-32 t` (47), the block's row count (48). -/
def AtHd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh shape B g ∧ d = B.m0 ∧ g 27 = BitVec.ofNat 64 B.start ∧ (g 49).toNat = fillRows .set B.a.trace ∧
    (g 46).toNat = B.a.height ∧ g 47 = BitVec.ofNat 64 ((2 ^ 64 - B.start) % 2 ^ 64) ∧
    (g 48).toNat = min runRows (B.a.height - B.start)

/-- **The facts at the row's load** (`rowC`): the row (region 7, ghost 23). -/
def AtRow (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh shape B g ∧ Com shape B d ∧ ∃ j, RowF shape B j g d ∧ RowAt B j (g 23) d

/-- **The facts at the `Op`'s tag check** (`opC`): the row (region 6, ghost 23, R12 ghost 90), its `pc` (38), the
`Op` (region 7, ghost 25; RAX ghost 54). -/
def AtOp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh shape B g ∧ Com shape B d ∧ ∃ j, RowF shape B j g d ∧ RowAt B j (g 23) d ∧ g 90 = g 23 ∧
    g 38 = BitVec.ofNat 64 (row B j).pc ∧ g 54 = g 25 ∧ OpRowAt B j (g 25) d

end

/-! ## The row's bytes -/

/-- **A row in memories that agree on its 16 bytes.** -/
theorem srowAt_agree {d d' : DataMem} {a : BitVec 64} {r : Srow} (h : SrowAt d a r)
    (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : SrowAt d' a r := by
  obtain ⟨h0, h4, h8, h12⟩ := h
  have hag' : ∀ o, o ≤ 12 → ∀ i < 4, d'.get? (off a o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag _ (by omega)
  exact ⟨wordAt_agree h0 fun i hi => hag i (by omega), wordAt_agree h4 (hag' 4 (by omega)),
    wordAt_agree h8 (hag' 8 (by omega)), wordAt_agree h12 (hag' 12 (by omega))⟩

/-- **A row's 16 bytes** in memory restricted to `R`: the row in memory, its bytes bytes of `R`. -/
theorem srowAt_restrict {d : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64}
    {r : Srow} (h : SrowAt (restrictTo d R) a r) :
    SrowAt d a r ∧ ∀ i < 16, R (a + BitVec.ofNat 64 i) := by
  obtain ⟨h0, h4, h8, h12⟩ := h
  have hz : a = off a 0 := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨w0, r0⟩ := WordAt.of_restrictTo h0
  obtain ⟨w4, r4⟩ := WordAt.of_restrictTo h4
  obtain ⟨w8, r8⟩ := WordAt.of_restrictTo h8
  obtain ⟨w12, r12⟩ := WordAt.of_restrictTo h12
  refine ⟨⟨w0, w4, w8, w12⟩, fun i hi => ?_⟩
  have e : ∀ o j, off a o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases (by omega : i < 4 ∨ 4 ≤ i ∧ i < 8 ∨ 8 ≤ i ∧ i < 12 ∨ 12 ≤ i) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact r0 i h
  · have := r4 (i - 4) (by omega); rwa [e, show 4 + (i - 4) = i by omega] at this
  · have := r8 (i - 8) (by omega); rwa [e, show 8 + (i - 8) = i by omega] at this
  · have := r12 (i - 12) (by omega); rwa [e, show 12 + (i - 12) = i by omega] at this

/-- **The row** where the bytes the claims read are the same. -/
theorem rowAt_agree {B : Blk} {j : Nat} {a : BitVec 64} {d d' : MachineData} (h : RowAt B j a d)
    (hrd : ∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) : RowAt B j a d' :=
  ⟨srowAt_agree h.1 fun i hi => hrd _ (h.2.2 i hi), h.2.1, h.2.2⟩

/-! ## The sites -/

/-- The ghosts `TF` reads. -/
def tfKeep : List Nat := [23, 28, 29, 30, 31, 32, 33, 34, 35, 38, 90]

theorem valG_mem {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4) : valG s ∈ tfKeep := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl <;> decide

/-- **`SET`'s sites.** -/
def sites [Kraken.Labels] : Sites where
  TF := TF
  x := xOf
  last := 5
  keep := tfKeep
  move := by
    intro B j s g g' d d' h hg hrd
    have e : ∀ x ∈ tfKeep, g' x = g x := hg
    obtain ⟨g90, hra, hop, g28, ho, g29, g30, g31, hv, g38⟩ := h
    exact ⟨by rw [e 90 (by decide), e 23 (by decide)]; exact g90,
      by rw [e 23 (by decide)]; exact rowAt_agree hra hrd, hop, (e 28 (by decide)).trans g28, ho,
      (e 29 (by decide)).trans g29, (e 30 (by decide)).trans g30, (e 31 (by decide)).trans g31,
      fun s' hs' h1 => (e _ (valG_mem h1 (by omega))).trans (hv s' hs' h1),
      fun h => (e 38 (by decide)).trans (g38 h)⟩

end

end ProverAsm.Layout.FillJob.Block.Set
