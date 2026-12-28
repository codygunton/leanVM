module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.CallPre
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `Mem::spread` (x86-64): the body's frame

The frame (`360` bytes at `F`, region 0 of the walks; code offset `o` is frame offset `o + 8`)
holds, in the body:

| frame offset | code | what |
|---|---|---|
| `8` | `0(%rsp)` | the moved `Vec`'s capacity (`0` for none) |
| `16` | `8(%rsp)` | the stack's pointer, as last read |
| `24` | `16(%rsp)` | the moved `Vec`'s pointer |
| `32`, `40`, `48` | `24`, `32`, `40` | the stack `todo`: capacity, pointer, length (never read) |
| `56` | `48(%rsp)` | `out` |
| `64`, `72` | `56`, `64` | the moved `Vec`'s length and pointer |
| `80`, `88`, `96` | `72`, `80`, `88` | `v`'s lanes `c2`, `c1`, `c0` |
| `304` to `352` | | RBX, R12, R13, R14, R15, RBP pushed |
| `352` | | the return address |

`Saved0 c d`: the pushed registers and the return address, as at the entry. `VFrame c d`: `v`'s
lanes. `StackAt c th todo d`: the stack `todo` (top last) in its `Vec<u32>` `th`; `TodoAt` with its
pointer also at `16`. `Head c s th todo st`: the loop's head (`.LMemSpread_2`, directive `29`), RBP
the stack's length. `Top c s th todo st`: the pop (`.LMemSpread_3`, `34`), RAX the stack's pointer;
the entry comes here first, without the pointer at `16`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverAsm.Statement.RawVec (RawVecAt)

@[expose] public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A `Vec`'s block, of capacity not `0`. -/
theorem VecHdr.block_of_ne {h : VecHdr} {n : Nat} (hc : h.cap ≠ 0) :
    h.block n = [(h.ptr, n * h.cap.toNat)] := by
  unfold VecHdr.block
  split
  · exact absurd ‹_› hc
  · rfl

omit [Kraken.Labels] in
/-- A `Vec`'s block, of capacity `0`: none. -/
theorem VecHdr.block_of_eq {h : VecHdr} {n : Nat} (hc : h.cap = 0) : h.block n = [] := by
  unfold VecHdr.block
  split
  · rfl
  · exact absurd hc ‹_›

/-- The registers `Mem::spread` pushes, in their frame slots' order from `304`. -/
def pushed : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

/-- **The pushed registers and the return address**, as at the entry. -/
def Saved0 (c : SCtx) (d : DataMem) : Prop :=
  (∀ j (hj : j < 6), WordAt d (c.F + BitVec.ofNat 64 (304 + 8 * j)) 8
      (reg c.m0 (pushed[j]'(by simp [pushed]; omega))).toNat) ∧
    ∀ i < 8, d.get? (c.F + BitVec.ofNat 64 (352 + i)) = c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i)

/-- **`v`'s lanes** in the frame. -/
def VFrame (c : SCtx) (d : DataMem) : Prop :=
  WordAt d (c.F + 96#64) 8 c.v.c0.lane.toNat ∧ WordAt d (c.F + 88#64) 8 c.v.c1.lane.toNat ∧
    WordAt d (c.F + 80#64) 8 c.v.c2.lane.toNat

/-- **The stack `todo`** (its top last) in the `Vec<u32>` `th`, its capacity and pointer at the
frame's `32` and `40` (the code keeps its length in RBP: the length's word at `48` is written,
never read); its block below `2^63` bytes. -/
def StackAt (c : SCtx) (th : VecHdr) (todo : List Nat) (d : DataMem) : Prop :=
  RawVecAt d (c.F + 32#64) th ∧ todo.length ≤ th.cap.toNat ∧ 4 * th.cap.toNat < 2 ^ 63 ∧
    ∀ i (hi : i < todo.length), WordAt d (th.ptr + BitVec.ofNat 64 (4 * i)) 4 (todo.reverse[i]'(by
      simpa using hi))

/-- The stack `todo` in `th`, its pointer also at the frame's `16`. -/
def TodoAt (c : SCtx) (th : VecHdr) (todo : List Nat) (d : DataMem) : Prop :=
  StackAt c th todo d ∧ WordAt d (c.F + 16#64) 8 th.ptr.toNat

/-- **The body's registers**: RSP at the frame's `8`, R12 the `Mem`, R15 `v`. -/
def BodyRegs (c : SCtx) (m : MachineData) : Prop :=
  rspOf m = c.F + 8#64 ∧ reg m .r12 = c.ma ∧ reg m .r15 = c.vp

/-- **The loop's head** (directive `29`): the run's invariant with the stack's block the only one
of `spread`'s own; the frame's `out`, `v`, the stack, the pushed registers; RBP the stack's length;
the stack's cells `u32`s. -/
structure Head (c : SCtx) (s : St) (th : VecHdr) (todo : List Nat) (m : MachineData) : Prop where
  inv : SInv c s (th.block 4) m
  regs : BodyRegs c m
  rbp : reg m .rbp = BitVec.ofNat 64 todo.length
  out : WordAt m.dmem (c.F + 56#64) 8 c.out.toNat
  v : VFrame c m.dmem
  stack : TodoAt c th todo m.dmem
  saved : Saved0 c m.dmem
  cells : ∀ p ∈ todo, p < 2 ^ 32

/-- **The pop** (directive `34`): the head's facts, RAX the stack's pointer, not necessarily at the
frame's `16`. -/
structure Top (c : SCtx) (s : St) (th : VecHdr) (todo : List Nat) (m : MachineData) : Prop where
  inv : SInv c s (th.block 4) m
  regs : BodyRegs c m
  rbp : reg m .rbp = BitVec.ofNat 64 todo.length
  rax : reg m .rax = th.ptr
  out : WordAt m.dmem (c.F + 56#64) 8 c.out.toNat
  v : VFrame c m.dmem
  stack : StackAt c th todo m.dmem
  saved : Saved0 c m.dmem
  cells : ∀ p ∈ todo, p < 2 ^ 32

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
