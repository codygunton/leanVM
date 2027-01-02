module

public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Contract
public import ProverAsm.Runtime.X64.CallR
public import Bridge.ProverX64V3Clmul.Code.Whir.FoldAndMsgLsbClosure0

/-!
# `fold_and_msg_lsb`'s chunk closure: its contract (x86-64)

`|ci, fc, bc|` (`pcs/src/whir.rs`): chunk `ci` of the two folded tables, `n` elements of each, and the two sums of the next message over them. The code folds `256` elements at a
time; with the stream flag set it folds them on its stack and copies them to the tables by non-temporal stores, with `memcpy` for the bytes before the first line and after the last.

- `TaskAt`: the arguments; `TaskPre`, `TaskPost`. The code panics if the second table's chunk is shorter than the first's; the premises say that the lengths are the same.
- `TaskRun`: **the contract**, under any step relation that takes the function's steps within its bytes and, if it streams, a call of `memcpy`.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Whir.AdjacentDots
open ProverX64V3Clmul.KeccakGkr.RowsSums (sumsByte F192sAt limb)

@[expose] public section

/-- The function's frame, with the two arguments and the return address that a call of the inner closure pushes, and that closure's stack. -/
abbrev taskStack : Nat := 13672

/-- **The arguments**: the place of the sums, the environment, the two tables and their length, the scalar's place, the stream flag's place and value, the two output chunks, their
length, and the chunk's number. -/
structure TaskAt where
  out : BitVec 64
  env : BitVec 64
  fp : BitVec 64
  bp : BitVec 64
  N : Nat
  rp : BitVec 64
  fl : BitVec 64
  stream : Bool
  fc : BitVec 64
  bc : BitVec 64
  n : Nat
  ci : Nat

namespace TaskAt
variable (A : TaskAt)

/-- The first element of the tables that the chunk folds. -/
def s : Nat := 4096 * A.ci

/-- What it only reads: the environment, the scalar, the flag, the tables, the constants, `memcpy`'s GOT slot, and the argument above the return address of the call at `m`. -/
def R [Kraken.Labels] (m : MachineData) (q : BitVec 64) : Prop :=
  InRange A.env 48 q ∨ InRange A.rp 24 q ∨ InRange A.fl 1 q ∨ InRange A.fp (24 * A.N) q ∨ InRange A.bp (24 * A.N) q ∨ StageAt.Consts q ∨ InRange (gotAddr "memcpy") 8 q ∨
    InRange (rspOf m + 8#64) 8 q

/-- What it writes: the chunks, and the sums. -/
def O (q : BitVec 64) : Prop := InRange A.fc (24 * A.n) q ∨ InRange A.bc (24 * A.n) q ∨ InRange A.out 96 q

end TaskAt

/-- **What it finds**, with `S` bytes of stack. -/
structure TaskPre [Kraken.Labels] (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) : Prop where
  rdi : reg m .rdi = A.out
  rsi : reg m .rsi = A.env
  rdx : reg m .rdx = BitVec.ofNat 64 A.ci
  rcx : reg m .rcx = A.fc
  r8 : reg m .r8 = BitVec.ofNat 64 A.n
  r9 : reg m .r9 = A.bc
  /-- The second chunk's length, on the stack: **the first's**. -/
  len : WordAt m.dmem (rspOf m + 8#64) 8 A.n
  /-- The pairs are in the tables. -/
  le : A.s + 2 * A.n ≤ A.N
  pos : 0 < A.n
  env : WordAt m.dmem A.env 8 A.fp.toNat ∧ WordAt m.dmem (A.env + 8#64) 8 A.N ∧ WordAt m.dmem (A.env + 16#64) 8 A.rp.toNat ∧ WordAt m.dmem (A.env + 24#64) 8 A.bp.toNat ∧
    WordAt m.dmem (A.env + 32#64) 8 A.N ∧ WordAt m.dmem (A.env + 40#64) 8 A.fl.toNat
  scalar : ∀ l < 3, WordAt m.dmem (A.rp + BitVec.ofNat 64 (8 * l)) 8 (limb r l).toNat
  flag : m.dmem.get? A.fl = some (if A.stream then 1 else 0)
  f : F192sAt m.dmem A.fp A.N F
  b : F192sAt m.dmem A.bp A.N G
  consts : ConstsAt m.dmem
  got : WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat
  noWrap : NoWrap A.env 48 ∧ NoWrap A.rp 24 ∧ NoWrap A.fl 1 ∧ NoWrap A.fp (24 * A.N) ∧ NoWrap A.bp (24 * A.N) ∧ NoWrap (gotAddr "memcpy") 8 ∧ NoWrap (rspOf m) 16
  noWrapO : NoWrap A.fc (24 * A.n) ∧ NoWrap A.bc (24 * A.n) ∧ NoWrap A.out 96
  /-- Elements are on `8` bytes. -/
  align : A.fc.toNat % 8 = 0 ∧ A.bc.toNat % 8 = 0
  mapped : ∀ q, A.O q → (m.dmem.get? q).isSome
  stack : StackOk m S
  rule : CallRule m
  /-- The chunks and the sums are apart. -/
  apart : ∀ q, (InRange A.fc (24 * A.n) q → ¬ InRange A.bc (24 * A.n) q ∧ ¬ InRange A.out 96 q) ∧ (InRange A.bc (24 * A.n) q → ¬ InRange A.out 96 q)
  offR : ∀ q, A.O q → ¬ A.R m q ∧ ¬ scratchRet m S q
  readOff : ∀ q, A.R m q → ¬ scratchRet m S q

/-- **What it leaves**: the folds, and the sums over their pairs of neighbours. -/
structure TaskPost (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m m' : MachineData) : Prop where
  fc : F192sAt m'.dmem A.fc A.n (foldF F r A.s)
  bc : F192sAt m'.dmem A.bc A.n (foldF G r A.s)
  sums : ∀ i < 96, m'.dmem.get? (A.out + BitVec.ofNat 64 i) = some (sumsByte (dots (foldF F r A.s) (foldF G r A.s) (A.n / 2)) i)
  same : SameOutside m.dmem m'.dmem fun q ↦ A.O q ∨ scratch m S q
  saved : Saved m m'
  df : m'.df = false

/-- **The contract**, with `S` bytes of stack, of which `memcpy` has `Sm`. -/
def TaskRun [Host] : Prop :=
  ∀ k, Placed FoldAndMsgLsbClosure0.code k → ∀ (C : X64.Conf) (S Sm : Nat) (A : TaskAt) (F G : ℕ → F192) (r : F192) (m : MachineData), taskStack ≤ S → TaskPre A F G r S m →
    (A.stream = true → X64.MemcpyR C Sm ∧ Sm + 12736 ≤ S) → (∀ q, A.R m q ∨ A.O q ∨ scratchRet m S q → C.Rd q) → (∀ q, A.O q ∨ scratchRet m S q → C.Wr q) →
      Eventually C.tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ TaskPost A F G r S m st.data) ⟨m, Host.addrOf k⟩

end

end ProverX64V3Clmul.Whir.FoldMsg
