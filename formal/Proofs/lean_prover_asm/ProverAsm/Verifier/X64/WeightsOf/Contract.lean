module

public import ProverAsm.Contract.Bus.TableInputs
public import ProverAsm.Model.KeccakGkr.Verifier.Model
public import ProverAsm.Runtime.X64.AllocStop

/-!
# The contract of `verifier::keccak::weights_of`

`weights_of(windows, words, len)` makes the weights of `len` bits from the weights `words` of words, each word a list of windows of bits. It gets the windows from a function, by its address.

- `WindowFnSpec`: what it asks of that function: for a word below `N` it returns the address of the word's windows in a table at `T`, and their number, and writes only its stack.
- `WeightsSpec`: for each such function and each list of at least one and at most `N` words, the result is a new `Vec` of the model's `weightsOf`. The one other end is a refused allocation.

The code stores the zeros eight at a time, so the contract asks a length that is a multiple of eight, at least 16 (the two calls have 1600 and 4096).
-/

namespace ProverAsm.Verifier.X64

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs (bufBlock)
open ProverAsm.Model.KeccakGkr.Stage (weightsOf)

@[expose] public section

/-- `verifier::keccak::weights_of`. -/
def weightsOfLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak10weights_of"

/-- **The windows `wins` of the words below `N` in the table at `T`**: word `w`'s windows from `64 w`, 32 bytes each (slot, first bit, length, first bit in the word), at most two; the words' numbers of windows
after them. -/
def WindowTableAt (d : DataMem) (T : BitVec 64) (wins : Nat → List Window) (N : Nat) : Prop :=
  NoWrap T (72 * N) ∧ ∀ w < N, (wins w).length ≤ 2 ∧ UsizeAt d (off T (64 * N + 8 * w)) (wins w).length ∧ ∀ i (h : i < (wins w).length),
    UsizeAt d (off T (64 * w + 32 * i)) (wins w)[i].slot ∧ UsizeAt d (off T (64 * w + 32 * i + 8)) (wins w)[i].fromBit ∧
      UsizeAt d (off T (64 * w + 32 * i + 16)) (wins w)[i].len ∧ UsizeAt d (off T (64 * w + 32 * i + 24)) (wins w)[i].toBit

section
variable [Kraken.Labels]

/-- The state where the window function is called for the word `w`, with `S` bytes of stack. -/
def WindowFnPre (S : Nat) (T : BitVec 64) (wins : Nat → List Window) (N w : Nat) (m : MachineData) : Prop :=
  StackOk m S ∧ m.df = false ∧ reg m .rdi = BitVec.ofNat 64 w ∧ WindowTableAt m.dmem T wins N ∧ ∀ i < 72 * N, (m.dmem.get? (off T i)).isSome ∧ ¬ scratchRet m S (off T i)

/-- Its return: the windows' address in RAX, their number in RDX. -/
def WindowFnPost (S : Nat) (T : BitVec 64) (wins : Nat → List Window) (w : Nat) (m m' : MachineData) : Prop :=
  reg m' .rax = off T (64 * w) ∧ reg m' .rdx = BitVec.ofNat 64 (wins w).length ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = false ∧
    Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (scratch m S)

/-- **The window function `f`**, with the table at `T`. -/
def WindowFnSpec [Host] (S : Nat) (T : BitVec 64) (wins : Nat → List Window) (N : Nat) (f : Label) : Prop :=
  ∀ w < N, Spec (Kraken.label! f) (WindowFnPre S T wins N w) (WindowFnPost S T wins w)

/-- Two words, as bytes. -/
def quads (ws : List Nat) : List UInt8 := ws.flatMap fun w ↦ (List.range 8).map fun i ↦ UInt8.ofNat (w / 256 ^ i)

/-- The constants that `weights_of` reads. -/
def weightsTables : List (Label × List UInt8) :=
  [(".LCPI1159_0", quads [0x2222222222222222, 0x1111111111111111]), (".LCPI1159_1", quads [0x0001020304050607, 0x08090a0b0c0d0e0f]),
    (".LCPI1159_2", quads [0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f]), (".LCPI1159_3", quads [0xe060a020c0408000, 0xf070b030d0509010]),
    (".LCPI1159_4", quads [0x0e060a020c040800, 0x0f070b030d050901]), (".LCPI1159_5", quads [0x8888888888888888, 0x2222222222222222]),
    (".LCPI1159_6", quads [0x1111111111111111, 0x4444444444444444]),
    (".LCPI1159_7", quads [0x4444444444444444, 0x8888888888888888, 0x2222222222222222, 0x1111111111111111]),
    (".LCPI1159_8", quads [0x1111111111111111, 0x2222222222222222, 0x8888888888888888, 0x4444444444444444]), (".LCPI1159_9", quads [0x8888888888888888, 0x8888888888888888])]

/-- The constants that it loads aligned. -/
def weightsAligned : List (Label × Nat) := [(".LCPI1159_0", 16), (".LCPI1159_1", 16), (".LCPI1159_2", 16), (".LCPI1159_3", 16), (".LCPI1159_4", 16), (".LCPI1159_8", 32)]

/-- What the lengths must meet: each window lies in the `len` bits and in a word. -/
def WindowsFit (wins : Nat → List Window) (n len : Nat) : Prop :=
  ∀ w < n, ∀ x ∈ wins w, 64 * x.slot + x.fromBit + x.len ≤ len ∧ x.toBit + x.len ≤ 64

/-- **`weights_of`'s entry**: the result's 24 bytes at RDI, the address of the window function `f` in RSI, the words at RDX, their number in RCX, the length in R8. -/
structure WeightsPre (rt : Runtime) (S : Nat) (σ : RtState) (T : BitVec 64) (f : Label) (wins : Nat → List Window) (N : Nat) (words : List E) (len : Nat) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  out : Mapped m.dmem (reg m .rdi) 24
  fn : reg m .rsi = addrOf f
  ptr : EsAt m.dmem (reg m .rdx) words
  count : reg m .rcx = BitVec.ofNat 64 words.length ∧ 0 < words.length ∧ words.length ≤ N
  length : reg m .r8 = BitVec.ofNat 64 len ∧ len % 8 = 0 ∧ 16 ≤ len ∧ len < 2 ^ 32
  table : WindowTableAt m.dmem T wins N ∧ Mapped m.dmem T (72 * N)
  fit : WindowsFit wins words.length len
  tables : Statement.TablesAt m S weightsTables
  aligned : ∀ t ∈ weightsAligned, (addrOf t.1).toNat % t.2 = 0
  apart : RegionsRo σ m S [(reg m .rdi, 24)] ((reg m .rdx, 24 * words.length) :: (T, 72 * N) :: Statement.tableRegions weightsTables)

/-- **Its return**: a `Vec` of capacity `len` with the model's weights, its buffer the one new live block. -/
def WeightsPost (rt : Runtime) (S : Nat) (σ : RtState) (wins : Nat → List Window) (words : List E) (len : Nat) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ (σ' : RtState) (p : BitVec 64), RtPost rt S σ σ' (InRange a 24) m m' ∧ NoGift σ σ' m ∧ HoleKept m m' ∧ m'.df = false ∧
    VecEAt m'.dmem a p (weightsOf wins words len).toList ∧ UsizeAt m'.dmem a len ∧ σ'.live = (p, 24 * len) :: σ.live ∧ Fresh S σ σ' m m' p (24 * len)

/-- **`weights_of`'s contract**: for each window function that meets its own with `Sf` bytes of stack, it returns as `WeightsPost`, or stops at a refused allocation. -/
def WeightsSpec [Host] (rt : Runtime) (S Sf : Nat) : Prop :=
  ∀ σ T f wins N words len, WindowFnSpec Sf T wins N f →
    SpecOrStopIn AllocStop (Kraken.label! weightsOfLabel) (WeightsPre rt S σ T f wins N words len) (WeightsPost rt S σ wins words len)

end

/-! ## The model's loop, as the code runs it -/

/-- The bit `z` of the window `x` of a word of weight `y`. -/
def bitStep (y : E) (x : Window) (acc : Array E) (z : Nat) : Array E :=
  acc.modify (64 * x.slot + x.fromBit + z) (· + y * ofK (K.ofLane ((1 : UInt64) <<< (x.toBit + z).toUInt64)))

/-- The window `x`. -/
def winStep (y : E) (acc : Array E) (x : Window) : Array E := (List.range x.len).foldl (bitStep y x) acc

/-- The word `w`. -/
def wordStep (wins : Nat → List Window) (words : List E) (acc : Array E) (w : Nat) : Array E := (wins w).foldl (winStep (words.getD w 0)) acc

/-- After the first `n` words. -/
def accW (wins : Nat → List Window) (words : List E) (len n : Nat) : Array E := (List.range n).foldl (wordStep wins words) (Array.replicate len 0)

/-- After the first `i` windows of the word `w` besides. -/
def accN (wins : Nat → List Window) (words : List E) (len w i : Nat) : Array E := ((wins w).take i).foldl (winStep (words.getD w 0)) (accW wins words len w)

/-- After the first `z` bits of the window `i` besides. -/
def accB (wins : Nat → List Window) (words : List E) (len w i z : Nat) : Array E :=
  (List.range z).foldl (bitStep (words.getD w 0) ((wins w).getD i default)) (accN wins words len w i)

end

public section

variable {wins : Nat → List Window} {words : List E} {len w i z : Nat}

theorem weightsOf_accW : weightsOf wins words len = accW wins words len words.length := rfl

theorem accW_zero : accW wins words len 0 = Array.replicate len 0 := rfl

theorem accN_zero : accN wins words len w 0 = accW wins words len w := rfl

theorem accN_last (h : (wins w).length ≤ i) : accN wins words len w i = accW wins words len (w + 1) := by
  rw [accN, List.take_of_length_le h]
  simp only [accW, List.range_succ, List.foldl_append]
  rfl

theorem accB_zero : accB wins words len w i 0 = accN wins words len w i := rfl

theorem accB_succ : accB wins words len w i (z + 1) = bitStep (words.getD w 0) ((wins w).getD i default) (accB wins words len w i z) z := by
  rw [accB, List.range_succ, List.foldl_append]
  rfl

theorem accB_last (h : i < (wins w).length) (hz : ((wins w).getD i default).len ≤ z) (hz' : z ≤ ((wins w).getD i default).len) :
    accB wins words len w i z = accN wins words len w (i + 1) := by
  obtain rfl : z = ((wins w).getD i default).len := by omega
  rw [accN, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem h]
  simp only [accB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, Option.toList_some, List.foldl_cons, List.foldl_nil]
  rfl

theorem foldl_size {α : Type} {f : Array E → α → Array E} (hf : ∀ a x, (f a x).size = a.size) : ∀ (l : List α) (a : Array E), (l.foldl f a).size = a.size
  | [], _ => rfl
  | x :: l, a => by rw [List.foldl_cons, foldl_size hf l, hf]

theorem bitStep_size (y : E) (x : Window) (a : Array E) (z : Nat) : (bitStep y x a z).size = a.size := Array.size_modify

theorem winStep_size (y : E) (a : Array E) (x : Window) : (winStep y a x).size = a.size := foldl_size (bitStep_size y x) _ _

theorem accW_size : (accW wins words len w).size = len := by
  rw [accW, foldl_size (f := wordStep wins words) fun a x ↦ foldl_size (winStep_size _) _ _, Array.size_replicate]

theorem accB_size : (accB wins words len w i z).size = len := by
  rw [accB, foldl_size (bitStep_size _ _), accN, foldl_size (winStep_size _), accW_size]

end

end ProverAsm.Verifier.X64
