module

public import ProverX64V3Clmul.Execute.WalkMem.Kit
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.GrowRun
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s hint loop's body (x86-64)

`.LBB484_27` (directive 249): the `i`th hint of the pc's list, at `hp + 40 i`, and its stream's
index, at `sp + 4 i`; the index to its slot (`448`), the hint to `96`, the hint's name for
`m.hint` into the `Mem` (`744`, from the two lookup tables `.Lswitch.table…`), then the jump
through `.LJTI484_0` by the hint's tag. `top_step`: from `TopSt`, the hint's handler's entry in
`HintPre` (`Pieces.top`).

The walk's extra regions (`topEx`): `5` the hint (40 bytes), `6` its stream's index (4), `7` and
`8` the names' tables, `9` the jump table; all read-only. The tag (the hint's first `u32`) is
below 16 (`topBd`), which bounds the tables' indexed loads.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (maxSteps)

@[expose] public section

/-- `5 i` as the code forms it. -/
def topI5 : Sym := .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 4))

/-- The hint's address: the hints' pointer (slot `744`) plus `40 i`. -/
def topHintA : Sym := .bin .add .W64 (.load 0 752 8) (.bin .mul .W64 topI5 (.lit 8))

/-- The stream's index's address: the indices' pointer (slot `968`) plus `4 i`. -/
def topSidA : Sym := .bin .add .W64 (.load 0 976 8) (.bin .mul .W64 (.reg .rdx) (.lit 4))

/-- The extra regions' sizes. -/
def topSizes : List Nat := [40, 4, 16, 64, 64]

/-- The read-only regions. -/
def topRo : List Nat := [5, 6, 7, 8, 9]

/-- The label regions. -/
def topLabs : List (Label × Nat) := [(hintNamesLabel, 7), (hintNamesRelLabel, 8), (jtLabel 0, 9)]

/-- The tag's bound. -/
def topBd : List (Sym × Nat) := [(.load 5 0 4, 16)]

/-- The walk's state at the body. -/
def topS : SState :=
  handlerS topSizes topRo [(.rbp, .ptr 2 0)] [] [(topHintA, 5, 0), (topSidA, 6, 0)] topLabs topBd

end

set_option Elab.async false

sym_walk wTop := run ExecuteMem.code jt [] 249 topS

/-- The jump's target: the jump table's base plus its entry at the tag. -/
def topJmp : Sym :=
  .bin .add .W64 (.label (jtLabel 0)) (.un (.sext .W32) .W64 (.loadx 9 0 (.bin .mul .W64 (.load 5 0 4) (.lit 4)) 4))

public section

/-- **The body's leaf**: the jump by the tag; the writes (the hint to `96`, the name to the
`Mem`'s `744`, the index to `448`); R14 the hint, EBX its stream, EAX its tag, RBP the `Mem`. -/
theorem top_leaf : wTop.S0.mem.length = 4 ∧
    (∀ w ∈ wTop.S0.mem, (w.r = 0 ∧ ((w.off = 104 ∧ w.n = 8) ∨ (w.off = 456 ∧ w.n = 8))) ∨
      (w.r = 2 ∧ ((w.off = 744 ∧ w.n = 8) ∨ (w.off = 752 ∧ w.n = 8)))) ∧
    ⟨0, 456, 8, .reg .rdx⟩ ∈ wTop.S0.mem ∧ ⟨0, 104, 8, topHintA⟩ ∈ wTop.S0.mem ∧
    wTop.S0.reg .r14 = some topHintA ∧ wTop.S0.reg .rbx = some (.load 6 0 4) ∧
    wTop.S0.reg .rax = some (.load 5 0 4) ∧ wTop.S0.reg .rbp = some (.ptr 2 0) ∧
    wTop.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-! ## Arithmetic -/

/-- `(i + 4 i) · 8 = 40 i`, as the code forms the hint's offset. -/
theorem i5_mul8 (i : Nat) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (40 * i) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  ring

/-- `i · 4` as `BitVec.ofNat`. -/
theorem mul4 (i : Nat) : BitVec.ofNat 64 i * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * i) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The stream's index's address: `streams + 4 first + 4 i`. -/
theorem sid_addr (b : BitVec 64) (f i : Nat) :
    b + BitVec.ofNat 64 (4 * f) + BitVec.ofNat 64 (4 * i) = b + BitVec.ofNat 64 (4 * (f + i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- **Two ranges that share no byte are apart**, neither wrapping. -/
theorem apart_of_forall {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ j < n, ¬ InRange b k (a + BitVec.ofNat 64 j)) : Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hab : a.toNat ≤ b.toNat
  · have hj := h (b.toNat - a.toNat) (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · have hj := h 0 (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega

end

end ProverX64V3Clmul.Execute.WalkMem
