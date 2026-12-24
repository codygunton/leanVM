module

public import ProverAsm.Witness.X64.Tramp.Interfaces
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Contract

/-!
# `Round::fold`'s pass closure: its kernels' contracts (x86-64)

The closure's write inlines `PowerField::fold_row` (`power.rs`, the x86 kernel), at `N = 1`
(`eq.len() = 2`) and `N = 3` (`eq.len() = 4`): from the row's split constants (`split(eq[b])`,
`reduce4` inlined) and a loop of `400` iterations of four entries, it writes one row. Their contracts
are `CodeRange`s of the closure's code, which the cut proof takes as hypotheses:

- `FoldRow1Spec` (`276 → 132`): after `_39`'s row address, to `_78`;
- `FoldRow3Spec` (`482 → 132`): after `_75`'s bounds check of `eq`, to `_78`.

A row is `4800` words, word `k` of entry `j` at `8 (1600 k + j)`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Witness.X64.Tramp (CodeRange)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass (rowBytes rowWords)

@[expose] public section

/-- A row's words at `a`, as numbers. -/
def rowAt (d : DataMem) (a : BitVec 64) : ℕ → ℕ := fun i ↦ wordOf d (a + BitVec.ofNat 64 (8 * i)) 8

/-- Word `k` of `eq`'s entry `b`, the entries at `e`. -/
def eqwAt (d : DataMem) (e : BitVec 64) : ℕ → ℕ → ℕ := fun b k ↦
  wordOf d (e + BitVec.ofNat 64 (24 * b + 8 * k)) 8

/-- The field at `fp` as the kernels read it: the modulus' three words at `48`, Barrett's third word
at `88`. -/
def KFieldAt (d : DataMem) (fp : BitVec 64) (F : PowerField) : Prop :=
  RoundAdd.WordsAt d (fp + 48#64) 3 F.modulus ∧ WordAt d (fp + 88#64) 8 (F.barrett 2) ∧
    (∀ k < 3, F.modulus k < 2 ^ 64) ∧ F.barrett 2 < 2 ^ 64

/-- The frame's bytes from RSP. -/
abbrev kFrame : Nat := 1464

/-- **A kernel's precondition**, `N` the other rows: the rows `rows b` (`b ≤ N`, each `38400`
bytes), the destination `dst`, apart from the rows, from `eq`'s entries at `e`, from the field's
`96` bytes and from the frame; the field `F` at `R14`; the frame data memory, RSP `16`-aligned, the
frame apart from the rows, `eq`'s entries and the field; the direction flag clear. -/
def KernelPre (N : Nat) (rows : ℕ → BitVec 64) (e : BitVec 64) (F : PowerField) (m : MachineData) :
    Prop :=
  let f := rspOf m; let dst := reg m .r11; let fp := reg m .r14
  (∀ b ≤ N, Mapped m.dmem (rows b) rowBytes ∧ NoWrap (rows b) rowBytes ∧
    Apart dst rowBytes (rows b) rowBytes) ∧
  Mapped m.dmem dst rowBytes ∧ NoWrap dst rowBytes ∧
  Mapped m.dmem e (24 * (N + 1)) ∧ NoWrap e (24 * (N + 1)) ∧ Apart dst rowBytes e (24 * (N + 1)) ∧
  Mapped m.dmem fp 96 ∧ NoWrap fp 96 ∧ Apart dst rowBytes fp 96 ∧ KFieldAt m.dmem fp F ∧
  Mapped m.dmem f kFrame ∧ NoWrap f kFrame ∧ Apart dst rowBytes f kFrame ∧ f.toNat % 16 = 0 ∧
  (∀ b ≤ N, Apart f kFrame (rows b) rowBytes) ∧ Apart f kFrame e (24 * (N + 1)) ∧
  Apart f kFrame fp 96 ∧ m.df = false

/-- **A kernel's postcondition**: the destination holds `fold_row` of the rows at `eq`'s entries
(`foldRowPortable`, the other rows `b + 1` at `eq[b + 1]`); memory changed only there and in the
frame's bytes `48` to `80` and `208` to `1456`; RSP and the registers `keep` kept, the direction
flag kept. -/
def KernelPost (N : Nat) (rows : ℕ → BitVec 64) (e : BitVec 64) (F : PowerField)
    (keep : List Reg64) (m m' : MachineData) : Prop :=
  let f := rspOf m; let dst := reg m .r11
  (∀ i < rowWords, WordAt m'.dmem (dst + BitVec.ofNat 64 (8 * i)) 8
    (F.foldRowPortable (fun _ ↦ 0) (rowAt m.dmem (rows 0)) N
      (fun b ↦ (rowAt m.dmem (rows (b + 1)), eqwAt m.dmem e (b + 1))) RoundAdd.width i)) ∧
  rspOf m' = f ∧ (∀ r ∈ keep, reg m' r = reg m r) ∧ m'.df = m.df ∧ Kept m.dmem m'.dmem ∧
  SameOutside m.dmem m'.dmem (fun p ↦ InRange dst rowBytes p ∨ InRange (f + 48#64) 32 p ∨
    InRange (f + 208#64) 1248 p)

/-- `N = 1`'s rows: RBX and RAX. -/
def rows1 (m : MachineData) : ℕ → BitVec 64 := fun b ↦ if b = 0 then reg m .rbx else reg m .rax

/-- `N = 1`'s entries: the data of the `Vec` whose address is the frame's word `136`. -/
def eq1 (m : MachineData) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf m.dmem (BitVec.ofNat 64 (wordOf m.dmem (rspOf m + 136#64) 8) + 8#64) 8)

/-- The registers `N = 1` keeps. -/
def keep1 : List Reg64 := [.rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- **`fold_row` at `N = 1`** (`276 → 132`): the `Vec`'s word `136` and its data `8` bytes in
the frame and `eq`, mapped. -/
def FoldRow1Spec [Host] (k : Nat) (F : PowerField) : Prop :=
  CodeRange k 276 132
    (fun m ↦ Mapped m.dmem (rspOf m + 136#64) 8 ∧
      Mapped m.dmem (BitVec.ofNat 64 (wordOf m.dmem (rspOf m + 136#64) 8) + 8#64) 8 ∧
      KernelPre 1 (rows1 m) (eq1 m) F m)
    (fun m m' ↦ KernelPost 1 (rows1 m) (eq1 m) F keep1 m m')

/-- `N = 3`'s rows: RBX, R8, R10, RAX. -/
def rows3 (m : MachineData) : ℕ → BitVec 64 := fun b ↦
  if b = 0 then reg m .rbx else if b = 1 then reg m .r8 else if b = 2 then reg m .r10
  else reg m .rax

/-- The registers `N = 3` keeps. -/
def keep3 : List Reg64 := [.rbx, .rcx, .rsi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15]

/-- **`fold_row` at `N = 3`** (`482 → 132`): `eq`'s entries at R12. -/
def FoldRow3Spec [Host] (k : Nat) (F : PowerField) : Prop :=
  CodeRange k 482 132 (fun m ↦ KernelPre 3 (rows3 m) (reg m .r12) F m)
    (fun m m' ↦ KernelPost 3 (rows3 m) (reg m .r12) F keep3 m m')

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
