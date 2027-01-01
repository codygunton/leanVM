module

public import ProverX64V3Clmul.Whir.AdjacentDots.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Words
public import ProverX64V3Clmul.KeccakGkr.RowsSums.TermsSpec
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure02

/-!
# `fold_and_msg_lsb`'s inner closure: its contract (x86-64)

`|fo, bo, at| { fold_adjacent(fo, &f[at], r); fold_adjacent(bo, &b[at], r); adjacent_dots(fo, bo) }` (`pcs/src/whir.rs`): `k` elements of each folded table, `f` and `b` at the
pairs from `at.start` on, and the two sums of the next message over them. The code panics if the range is not in the slices or does not have `2 k` elements; the premises say that
it is and has.

- `foldF F r s j`: element `j` of the fold of the pairs from `s` on; `toE_foldF`: it is the model's.
- `StageAt`: the arguments; `StagePre`, `StagePost`; `StageRun`: **the contract**, under any step relation that takes the function's confined steps.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots
open ProverX64V3Clmul.KeccakGkr.RowsSums (interp sumsByte F192sAt f192Byte limb)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverAsm.Field.Lanes (tab0 tab1)

@[expose] public section

/-- Element `j` of the fold at `r` of the pairs from element `s` on. -/
def foldF (F : ℕ → F192) (r : F192) (s j : ℕ) : F192 := interp (F (s + 2 * j)) (F (s + 2 * j + 1)) r

/-- The reduction's tables, for four lanes and for two. -/
def tab4L : Label := ".LCPI720_0"
def tab2L : Label := ".LCPI720_1"

/-- The closure's stack: `adjacent_dots`', which it ends with; its own frame is smaller. -/
abbrev stageStack : Nat := 920

/-- **The arguments**: the place of the sums, the environment, the two tables and their length, the scalar's place, the two outputs, their length, and the first element's number. -/
structure StageAt where
  out : BitVec 64
  env : BitVec 64
  fp : BitVec 64
  bp : BitVec 64
  N : Nat
  rp : BitVec 64
  fo : BitVec 64
  bo : BitVec 64
  k : Nat
  s : Nat

namespace StageAt
variable (A : StageAt)

/-- The bytes of the code's constants. -/
def Consts [Kraken.Labels] (q : BitVec 64) : Prop := InRange (addrOf tab4L) 32 q ∨ InRange (addrOf tab2L) 16 q ∨ InRange (addrOf dotsOne) 8 q

/-- What it only reads: the environment, the scalar, the tables, the constants, and the range's ends above the return address of the call at `m`. -/
def R [Kraken.Labels] (m : MachineData) (q : BitVec 64) : Prop :=
  InRange A.env 40 q ∨ InRange A.rp 24 q ∨ InRange A.fp (24 * A.N) q ∨ InRange A.bp (24 * A.N) q ∨ Consts q ∨ InRange (rspOf m + 8#64) 16 q

/-- What it writes: the outputs, and the sums. -/
def O (q : BitVec 64) : Prop := InRange A.fo (24 * A.k) q ∨ InRange A.bo (24 * A.k) q ∨ InRange A.out 96 q

def Rd [Kraken.Labels] (m : MachineData) (q : BitVec 64) : Prop := A.R m q ∨ A.O q ∨ scratchRet m stageStack q

def Wr (m : MachineData) (q : BitVec 64) : Prop := A.O q ∨ scratchRet m stageStack q

end StageAt

/-- The constants in memory. -/
structure ConstsAt [Kraken.Labels] (d : DataMem) : Prop where
  tab4 : ∀ i < 4, WordAt d (addrOf tab4L + BitVec.ofNat 64 (8 * i)) 8 (if i % 2 = 0 then tab0 else tab1)
  tab2 : ∀ i < 2, WordAt d (addrOf tab2L + BitVec.ofNat 64 (8 * i)) 8 (if i % 2 = 0 then tab0 else tab1)
  one : WordAt d (addrOf dotsOne) 8 1
  align : (addrOf tab4L).toNat % 32 = 0 ∧ (addrOf tab2L).toNat % 16 = 0
  noWrap : NoWrap (addrOf tab4L) 32 ∧ NoWrap (addrOf tab2L) 16 ∧ NoWrap (addrOf dotsOne) 8

/-- **What it finds.** -/
structure StagePre [Kraken.Labels] (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) : Prop where
  rdi : reg m .rdi = A.out
  rsi : reg m .rsi = A.env
  rdx : reg m .rdx = A.fo
  rcx : reg m .rcx = BitVec.ofNat 64 A.k
  r8 : reg m .r8 = A.bo
  r9 : reg m .r9 = BitVec.ofNat 64 A.k
  /-- The range, on the stack. -/
  start : WordAt m.dmem (rspOf m + 8#64) 8 A.s
  stop : WordAt m.dmem (rspOf m + 16#64) 8 (A.s + 2 * A.k)
  /-- The range is in the tables. -/
  le : A.s + 2 * A.k ≤ A.N
  pos : 0 < A.k
  env : WordAt m.dmem A.env 8 A.fp.toNat ∧ WordAt m.dmem (A.env + 8#64) 8 A.N ∧ WordAt m.dmem (A.env + 16#64) 8 A.rp.toNat ∧ WordAt m.dmem (A.env + 24#64) 8 A.bp.toNat ∧
    WordAt m.dmem (A.env + 32#64) 8 A.N
  scalar : ∀ l < 3, WordAt m.dmem (A.rp + BitVec.ofNat 64 (8 * l)) 8 (limb r l).toNat
  f : F192sAt m.dmem A.fp A.N F
  b : F192sAt m.dmem A.bp A.N G
  consts : ConstsAt m.dmem
  noWrap : NoWrap A.env 40 ∧ NoWrap A.rp 24 ∧ NoWrap A.fp (24 * A.N) ∧ NoWrap A.bp (24 * A.N) ∧ NoWrap (rspOf m) 24
  noWrapO : NoWrap A.fo (24 * A.k) ∧ NoWrap A.bo (24 * A.k) ∧ NoWrap A.out 96
  mapped : ∀ q, A.O q → (m.dmem.get? q).isSome
  stack : StackOk m stageStack
  rule : CallRule m
  /-- The outputs and the sums are apart. -/
  apart : ∀ q, (InRange A.fo (24 * A.k) q → ¬ InRange A.bo (24 * A.k) q ∧ ¬ InRange A.out 96 q) ∧ (InRange A.bo (24 * A.k) q → ¬ InRange A.out 96 q)
  offR : ∀ q, A.O q → ¬ A.R m q ∧ ¬ scratchRet m stageStack q
  readOff : ∀ q, A.R m q → ¬ scratchRet m stageStack q

/-- **What it leaves**: the folds, and the sums over their pairs of neighbours. -/
structure StagePost (A : StageAt) (F G : ℕ → F192) (r : F192) (m m' : MachineData) : Prop where
  fo : F192sAt m'.dmem A.fo A.k (foldF F r A.s)
  bo : F192sAt m'.dmem A.bo A.k (foldF G r A.s)
  sums : ∀ i < 96, m'.dmem.get? (A.out + BitVec.ofNat 64 i) = some (sumsByte (dots (foldF F r A.s) (foldF G r A.s) (A.k / 2)) i)
  same : SameOutside m.dmem m'.dmem fun q ↦ A.O q ∨ scratch m stageStack q
  saved : Saved m m'
  df : m'.df = false

/-- **The contract.** -/
def StageRun [Host] : Prop :=
  ∀ k, Placed Closure0Closure02.code k → ∀ (tr : MachineState → (MachineState → Prop) → Prop) (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData), StagePre A F G r m →
    Lift tr (A.Rd m) (A.Wr m) → Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ StagePost A F G r m st.data) ⟨m, Host.addrOf k⟩

end

public section

/-- The fold is the model's. -/
theorem toE_foldF (F : ℕ → F192) (r : F192) (s j : ℕ) :
    (foldF F r s j).toE = ProverAsm.Model.Whir.Recursive.interp (F (s + 2 * j)).toE (F (s + 2 * j + 1)).toE r.toE := by
  unfold foldF interp ProverAsm.Model.Whir.Recursive.interp
  rw [toE_add, toE_mul, toE_add]

/-- The limbs of an element, read as the model's. -/
theorem limb_toE (x : F192) (l : Nat) : ChunkWalk.limb x.toE l = limb x l := by
  unfold ChunkWalk.limb limb
  split
  · rfl
  · split <;> rfl

end

end ProverX64V3Clmul.Whir.FoldMsg
