module

public import ProverX64V3Clmul.Field.Powers.Contract
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import ProverAsm.Model.KeccakGkr.Callees.Model
public import ProverAsm.Model.KeccakGkr.Power.Round
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# `Round::add`'s contract (x86-64)

`Round::add(&self, sums: &mut Sums, rows: [&[u64]; 4], eq: F192)` (`keccak_gkr/src/prover.rs:545`),
ingested as `ProverX64V3Clmul.KeccakGkr.RoundAdd`. RDI the `Round`, RSI the sums, RDX the four rows'
slices (a 64-byte array of pointer and length), RCX `&eq`. It computes `quad_sums` over the 25 runs of
64 positions (`power::x86::quad_sums`, inlined, with `roundSources` from its stack constants
`.LCPI240_*`), `to_poly(eq)` by the field's basis tables, and adds each sum's product with it into
`sums` (`add_mul`): the model's `Callees.addQuadW`, on words (`addQuadWords`).

Layouts, from the pinned assembly:

- `Round`: the split weights `Vec<u64>` (`9 · BITS` words) at `24` (pointer `32`, length `40`), the
  constants `Vec<u64>` (`3 · BITS` words) at `48` (pointer `56`, length `64`), `&PowerField` at `72`.
- `PowerField`: the basis tables `Vec<[[u64; 3]; 256]>` at `0` (pointer `8`, count `16`, `24` tables
  of `6144` bytes), the modulus' three words at `48`, Barrett's constant's at `72` (the code reads
  its third word, at `88`).
- `Sums`: eight sums of nine words, 576 bytes.

It calls `memset` once (a frame buffer); its panics (a short row, a slice past its end) are not
reached from the precondition, so the contract has no stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters ProverAsm.Statement.Commit
open LeanVM.Protocol.Verifier
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR)

@[expose] public section

/-- `Round::add`'s label in the pinned prover. -/
def roundAddLabel : Label := "_RNvMs3_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6proverNtB5_5Round3add"

/-- `BITS`: the positions of a row. -/
abbrev width : Nat := keccakBits

/-- The function's stack: six pushes (48 bytes), at most 24 bytes of 32-alignment (RSP is 8 modulo
16 at the entry, so after the pushes), 4736 bytes of locals, and `memset`'s return slot (8). -/
def addFrame : Nat := 4816

/-- The labels of the sources' stack constants, `.LCPI240_0` to `.LCPI240_11`. -/
def srcLabels : List Label :=
  [".LCPI240_0", ".LCPI240_1", ".LCPI240_2", ".LCPI240_3", ".LCPI240_4", ".LCPI240_5", ".LCPI240_6", ".LCPI240_7", ".LCPI240_8", ".LCPI240_9", ".LCPI240_10", ".LCPI240_11"]

/-- Their words, as the pinned assembly writes them: the code stores them, and the words `1280`,
`1344`, as the 25 pairs `roundSources` on its stack. -/
def srcWords : List (List Nat) :=
  [[192, 256, 256, 0], [64, 128, 128, 192], [448, 512, 512, 576], [0, 64, 384, 448],
    [704, 768, 768, 832], [576, 320, 320, 384], [640, 704, 1024, 1088], [832, 896, 896, 640],
    [1216, 960, 960, 1024], [1088, 1152, 1152, 1216], [1472, 1536, 1536, 1280],
    [1344, 1408, 1408, 1472]]

/-- The sources as the code lays them out on its stack, from `RSP + 656`: the constants in the order
it stores them (`.LCPI240_1` at `656`, `.LCPI240_0` at `688`, and so on in pairs), then `1280`,
`1344`. -/
def srcStack : List Nat :=
  ([1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10].flatMap fun i ↦ srcWords.getD i []) ++ [1280, 1344]

/-- **The constants are `roundSources`**: pair `idx` of the stack layout is source `idx`. -/
theorem srcStack_eq : ∀ idx < 25,
    (srcStack.getD (2 * idx) 0, srcStack.getD (2 * idx + 1) 0) = roundSources idx := by
  decide

/-- **`Round::add` on words**: the eight sums plus each quad term times `to_poly(eq)`, from the split
weights `a`, the constants `c`, the rows `t`, the field `F`, its basis tables `tb`. -/
def addQuadWords (F : PowerField) (tb : ℕ → ℕ → Limbs) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ)
    (sums : Fin 8 → ℕ → ℕ) (eq : F192) : Fin 8 → ℕ → ℕ :=
  fun m ↦ addMul 6 3 (F.quadSumsPortable a c t width 64 roundSources m)
    (fun k ↦ (PowerBasis.toPoly tb eq k).toNat) (sums m)

/-- `n` words `f j` at `a`. -/
def WordsAt (d : DataMem) (a : BitVec 64) (n : Nat) (f : ℕ → ℕ) : Prop :=
  NoWrap a (8 * n) ∧ ∀ j < n, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (f j)

/-- The field at `fp`: its `24` basis tables `tb` at `tp`, its modulus and Barrett's constant. -/
def FieldAt (d : DataMem) (fp tp : BitVec 64) (F : PowerField) (tb : ℕ → ℕ → Limbs) : Prop :=
  UsizeAt d (fp + 8#64) tp.toNat ∧ UsizeAt d (fp + 16#64) 24 ∧
    WordsAt d (fp + 48#64) 3 F.modulus ∧ WordAt d (fp + 88#64) 8 (F.barrett 2) ∧
    WordsAt d tp (3 * 256 * 24) (fun n ↦ (tb (n / 768) (n % 768 / 3) (n % 3)).toNat) ∧
    (∀ k < 3, F.modulus k < 2 ^ 64) ∧ F.barrett 2 < 2 ^ 64

/-- **The arguments**: the `Round` at `rd` (weights at `wp`, constants at `cp`, field at `fp`), the
sums at `sp`, the rows' slices at `rows` (row `i` at `tp i`), `eq` at `ep`. -/
structure Args where
  rd : BitVec 64
  wp : BitVec 64
  cp : BitVec 64
  fp : BitVec 64
  tbp : BitVec 64
  sp : BitVec 64
  rows : BitVec 64
  tp : Fin 4 → BitVec 64
  ep : BitVec 64

/-- The regions the function reads and does not write. -/
def Args.reads [Kraken.Labels] (A : Args) : List (BitVec 64 × Nat) :=
  (List.range 12).map (fun i ↦ (addrOf (srcLabels.getD i ""), 32)) ++
  [(A.rd, 80), (A.wp, 8 * 9 * width), (A.cp, 8 * 3 * width), (A.fp, 96),
    (A.tbp, 8 * 3 * 256 * 24), (A.rows, 64), (A.tp 0, 8 * 3 * width), (A.tp 1, 8 * 3 * width),
    (A.tp 2, 8 * 3 * width), (A.tp 3, 8 * 3 * width), (A.ep, 24)]

/-- **`Round::add`'s precondition**, with `S` bytes of stack for `memset`: the runtime's stack and
GOT slot of `memset`, the direction flag clear, RSP 8 modulo 16; the arguments in their registers and
their words;
the sources' constants; the sums' 576 bytes and the regions read data memory, off the stack, the sums
apart from each region read. -/
def AddPre [Kraken.Labels] (S : Nat) (A : Args) (F : PowerField) (tb : ℕ → ℕ → Limbs) (a c : ℕ → ℕ)
    (t : Fin 4 → ℕ → ℕ) (sums : Fin 8 → ℕ → ℕ) (eq : F192) (m : MachineData) : Prop :=
  StackOk m (S + addFrame) ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    GotAt m (S + addFrame) [] ["memset"] ∧
    reg m .rdi = A.rd ∧ reg m .rsi = A.sp ∧ reg m .rdx = A.rows ∧ reg m .rcx = A.ep ∧
    UsizeAt m.dmem (A.rd + 32#64) A.wp.toNat ∧ UsizeAt m.dmem (A.rd + 40#64) (9 * width) ∧
    UsizeAt m.dmem (A.rd + 56#64) A.cp.toNat ∧ UsizeAt m.dmem (A.rd + 64#64) (3 * width) ∧
    UsizeAt m.dmem (A.rd + 72#64) A.fp.toNat ∧
    WordsAt m.dmem A.wp (9 * width) a ∧ WordsAt m.dmem A.cp (3 * width) c ∧
    FieldAt m.dmem A.fp A.tbp F tb ∧
    (∀ i : Fin 4, UsizeAt m.dmem (A.rows + BitVec.ofNat 64 (16 * i.val)) (A.tp i).toNat ∧
      UsizeAt m.dmem (A.rows + BitVec.ofNat 64 (16 * i.val + 8)) (3 * width) ∧
      WordsAt m.dmem (A.tp i) (3 * width) (t i)) ∧
    F192At m.dmem A.ep eq ∧
    (∀ i < 12, (addrOf (srcLabels.getD i "")).toNat % 32 = 0 ∧
      WordsAt m.dmem (addrOf (srcLabels.getD i "")) 4 fun w ↦ (srcWords.getD i []).getD w 0) ∧
    WordsAt m.dmem A.sp 72 (fun n ↦ sums (⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩) (n % 9)) ∧
    (∀ r ∈ A.reads, Apart A.sp 576 r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Mapped m.dmem r.1 r.2) ∧
    ∀ r ∈ (A.sp, 576) :: A.reads,
      Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 (S + addFrame)) (S + addFrame + 8)

/-- **`Round::add`'s postcondition**: the sums `addQuadWords`, memory changed only there and on the
stack, the callee-saved registers and data memory kept, the direction flag clear. -/
def AddPost (S : Nat) (A : Args) (F : PowerField) (tb : ℕ → ℕ → Limbs) (a c : ℕ → ℕ)
    (t : Fin 4 → ℕ → ℕ) (sums : Fin 8 → ℕ → ℕ) (eq : F192) (m m' : MachineData) : Prop :=
  WordsAt m'.dmem A.sp 72 (fun n ↦ addQuadWords F tb a c t sums eq
      ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange A.sp 576 p ∨ scratch m (S + addFrame) p) ∧
    Saved m m' ∧ m'.df = false

/-- **`Round::add`'s contract**: from `AddPre` and the C library's fixed bytes, which `memset` reads, in place and not among the bytes that the
call may write, it returns as `AddPost`. Its panics are not reached. -/
def AddSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ A F tb a c t sums eq, Spec (Kraken.label! roundAddLabel)
    (fun m ↦ AddPre S A F tb a c t sums eq m ∧ rt.DataOk (fun q ↦ InRange A.sp 576 q ∨ scratchRet m (S + addFrame) q) m.dmem)
    (AddPost S A F tb a c t sums eq)

/-- **`Round::add`'s contract under the step relation `tr`**, for a call whose reads are within `Rd` and whose writes
are within `Wr`. -/
def AddSpecR [Host] (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) (S : Nat) : Prop :=
  ∀ A F tb a c t sums eq, SpecR tr (Kraken.label! roundAddLabel)
    (fun m ↦ AddPre S A F tb a c t sums eq m ∧ (∀ r ∈ (A.sp, 576) :: A.reads, ∀ q, InRange r.1 r.2 q → Rd q) ∧
      (∀ q, InRange A.sp 576 q → Wr q) ∧ (∀ q, scratchRet m (S + addFrame) q → Rd q ∧ Wr q) ∧
      ∀ q, InRange (gotAddr "memset") 8 q → Rd q)
    (AddPost S A F tb a c t sums eq)

/-- **`Round::add`'s contract in a confined run**: under every step relation that takes the confined steps, from
`memset`'s contract there. -/
def AddSpecIn [Host] (S : Nat) : Prop :=
  ∀ tr Rd Wr, Lift tr Rd Wr → MemsetR tr Rd Wr S → AddSpecR tr Rd Wr S

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
