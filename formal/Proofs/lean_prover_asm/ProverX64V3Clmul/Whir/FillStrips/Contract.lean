module

public import ProverX64V3Clmul.Whir.SumStrips.Contract
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure1
public import Bridge.ProverAsm.Statement.Commit.Layout
public import ProverAsm.Contract.Sort.Pcs

/-!
# The sparse transposed transform's first pass: the job

`parallel::for_each_chunk(occupied.len(), …)`, the first of `transpose_forward_ntt_sparse_ext` (`crates/prover/pcs/src/whir_induce.rs`). Task `w` is a window of
`2^10` positions. If it holds a nonzero, the claim runs the transform's first ten steps on it (`transpose_window`) and writes the window's `64` strips to `stage`.

- `FillAt`, `FillData`: where the closure finds its data, and the data. `FillData.Fit`: the sizes. `FillSrc`: what memory holds. `FillInv`: the job's invariant.
- `FillData.win`: an occupied window's elements, as in the model's `pass1Task`. `FillData.new`: the new element of `stage` at a place.
- `fillW`, `fillEff`: a claim's bytes of `stage`, and its effect.
- `SortUsizeIn`: the contract of the sort of `usize`s that the closure calls, as a part of a claim.
- `FillStripsRun`: what is to prove, the shape of a claim that allocates (`ClaimRunAlloc`).

The window is `2^10` elements and the strip `2^4`: `log_keep ≥ 10` wherever the prover runs this pass.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.InducePacked
open ProverX64V3Clmul.Whir.SumStrips (tab32)
open ProverAsm.Model.Ntt (AdditiveNtt)
open ProverAsm.Model.Whir.Induce (partitionPoint transposeWindow)
open ProverAsm.Statement.Commit (NttAt nttEvals nttBytes tableBytes)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- Where the closure finds its data. `env` holds ten addresses: those of the window's size, of the vectors `occupied` and `nonzeros`, of the window's
logarithm, of the twiddles' table, of `log_d`, of the number of rows, of the strip's size, of `stage`'s address and of `n_keep`. `occB`, `nzB` and `stage` are
the buffers, `ev` and `tb` those of the twiddles' table. -/
structure FillAt where
  env : BitVec 64
  winP : BitVec 64
  occV : BitVec 64
  nzV : BitVec 64
  lwP : BitVec 64
  ntt : BitVec 64
  ldP : BitVec 64
  rowsP : BitVec 64
  stripP : BitVec 64
  stageP : BitVec 64
  keepP : BitVec 64
  occB : BitVec 64
  nzB : BitVec 64
  ev : BitVec 64
  tb : BitVec 64
  stage : BitVec 64

/-- **The data**: `2^k` rows, `2^R` replicas, the windows that hold a nonzero, and the nonzeros in the order of their positions. -/
structure FillData where
  k : Nat
  R : Nat
  occ : Array Bool
  nz : List (Nat × E)

namespace FillData
variable (D : FillData)

/-- The number of windows. -/
abbrev wins : Nat := 2 ^ (D.R + D.k)
/-- `log_d`. -/
abbrev dim : Nat := D.R + D.k + 10

/-- **The data's sizes.** `occ` marks the windows that hold a nonzero. The prover's domains have at most `2^27` positions. -/
structure Fit : Prop where
  dim : D.dim ≤ 27
  occ : D.occ.size = D.wins
  sorted : D.nz.Pairwise fun a b ↦ a.1 ≤ b.1
  lt : ∀ pv ∈ D.nz, pv.1 < 2 ^ D.dim
  iff : ∀ w < D.wins, D.occ.getD w false = true ↔ ∃ pv ∈ D.nz, pv.1 / 1024 = w

/-- The first nonzero from window `w` on. -/
def first (w : Nat) : Nat := partitionPoint D.nz fun pv ↦ decide (pv.1 < w <<< 10)

/-- The nonzeros of window `w`. -/
def own (w : Nat) : List (Nat × E) := (D.nz.drop (D.first w)).take (D.first (w + 1) - D.first w)

/-- **Window `w` after the steps that stay in it.** -/
def win (w : Nat) : Array E := transposeWindow (AdditiveNtt.standard D.dim) (D.own w) (Array.replicate 1024 0) (w <<< 10) D.dim

/-- The strip's row of `stage` that element `u` is in, among its replica's. -/
abbrev line (u : Nat) : Nat := u % (2 ^ D.k * 1024) / 16

/-- The window of element `u` of `stage`. -/
def winOf (u : Nat) : Nat := u / (2 ^ D.k * 1024) * 2 ^ D.k + D.line u % 2 ^ D.k

/-- **The new element `u` of `stage`**, where its window is occupied. -/
def new (u : Nat) : E := (D.win (D.winOf u)).getD (D.line u / 2 ^ D.k * 16 + u % 16) 0

end FillData

/-- The lanes' first numbers in the twiddle's loops, and their steps. -/
def lanes : List UInt8 := [0, 1, 2, 3].flatMap wordBytes

/-- The one-word constants: the loops' steps and the mask of a shift's count. -/
def consts : List (Label × UInt64) := [(".LCPI688_1", 4), (".LCPI688_2", 8), (".LCPI688_3", 12), (".LCPI688_4", 63), (".LCPI688_5", 16)]

/-- The bytes of a nonzero: its position, then its value. -/
def nzBytes (D : FillData) : List UInt8 := D.nz.flatMap fun pv ↦ wordBytes pv.1.toUInt64 ++ pv.2.toBytes

/-- **The bytes that a claim reads**, besides the GOT's. -/
def fillRd [Kraken.Labels] (A : FillAt) (D : FillData) (p : BitVec 64) : Prop :=
  InRange A.env 80 p ∨ (∃ a ∈ [A.winP, A.lwP, A.ldP, A.rowsP, A.stripP, A.stageP, A.keepP], InRange a 8 p) ∨ (∃ a ∈ [A.occV, A.nzV], InRange a 24 p) ∨
    InRange A.ntt nttBytes p ∨ InRange A.occB D.occ.size p ∨ InRange A.nzB (32 * D.nz.length) p ∨ InRange A.ev (8 * (nttEvals D.dim).length) p ∨
    InRange A.tb (tableBytes * D.dim) p ∨ InRange (addrOf ".LCPI688_0") 32 p ∨ InRange (addrOf ".LCPI688_6") 32 p ∨ ∃ c ∈ consts, InRange (addrOf c.1) 8 p

/-- **What memory holds there.** -/
structure FillSrc [Kraken.Labels] (A : FillAt) (D : FillData) (d : DataMem) : Prop where
  env : ∀ i v, [A.winP, A.occV, A.nzV, A.lwP, A.ntt, A.ldP, A.rowsP, A.stripP, A.stageP, A.keepP][i]? = some v →
    WordAt d (A.env + BitVec.ofNat 64 (8 * i)) 8 v.toNat
  nums : ∀ q ∈ [(A.winP, 1024), (A.lwP, 10), (A.ldP, D.dim), (A.rowsP, 2 ^ D.k), (A.stripP, 16), (A.stageP, A.stage.toNat), (A.keepP, 2 ^ D.k * 1024)],
    WordAt d q.1 8 q.2
  vecs : ∀ q ∈ [(A.occV, A.occB, D.occ.size), (A.nzV, A.nzB, D.nz.length)], Mapped d q.1 24 ∧ WordAt d (q.1 + 8#64) 8 q.2.1.toNat ∧ WordAt d (q.1 + 16#64) 8 q.2.2
  occ : BytesAt d A.occB (D.occ.toList.map fun b ↦ if b then 1 else 0)
  nz : BytesAt d A.nzB (nzBytes D)
  ntt : NttAt d A.ntt A.ev A.tb D.dim
  tab : TabAt d ".LCPI688_6" tab32
  lanes : TabAt d ".LCPI688_0" lanes
  consts : ∀ c ∈ consts, BytesAt d (addrOf c.1) (wordBytes c.2)

/-- **The places**: no range wraps around. -/
structure FillPlace [Kraken.Labels] (A : FillAt) (D : FillData) : Prop where
  env : NoWrap A.env 80
  words : ∀ a ∈ [A.winP, A.lwP, A.ldP, A.rowsP, A.stripP, A.stageP, A.keepP], NoWrap a 8
  vecs : ∀ a ∈ [A.occV, A.nzV], NoWrap a 24
  ntt : NoWrap A.ntt nttBytes
  occ : NoWrap A.occB D.occ.size
  nz : NoWrap A.nzB (32 * D.nz.length)
  consts : ∀ c ∈ consts, NoWrap (addrOf c.1) 8
  stage : A.stage.toNat + 24 * 2 ^ D.dim < 2 ^ 64

/-- **The job's invariant**: the data, `stage` data memory, apart from all that a claim reads. -/
structure FillInv [Kraken.Labels] (A : FillAt) (D : FillData) (d : DataMem) : Prop where
  fit : D.Fit
  place : FillPlace A D
  src : FillSrc A D d
  stage : Mapped d A.stage (24 * 2 ^ D.dim)
  apart : ∀ p, InRange A.stage (24 * 2 ^ D.dim) p → ¬ fillRd A D p

/-- **The bytes of claim `c`**: the strips of its occupied windows. -/
def fillW (A : FillAt) (D : FillData) (c : Claim) (p : BitVec 64) : Prop :=
  (p - A.stage).toNat < 24 * 2 ^ D.dim ∧ (c.start ≤ D.winOf ((p - A.stage).toNat / 24) ∧ D.winOf ((p - A.stage).toNat / 24) < c.stop) ∧
    D.occ.getD (D.winOf ((p - A.stage).toNat / 24)) false = true

instance (A : FillAt) (D : FillData) (c : Claim) (p : BitVec 64) : Decidable (fillW A D c p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **A claim's effect**: the new elements of its occupied windows. -/
def fillEff (A : FillAt) (D : FillData) (c : Claim) (d : DataMem) : DataMem :=
  writeBytes d A.stage (fun x ↦ if fillW A D c (A.stage + BitVec.ofNat 64 x) then (D.new (x / 24)).toBytes.getD (x % 24) 0 else
    (d.get? (A.stage + BitVec.ofNat 64 x)).getD 0) (24 * 2 ^ D.dim)

/-- The job's bytes. -/
def fillBytes [Kraken.Labels] (A : FillAt) (D : FillData) (p : BitVec 64) : Prop := fillRd A D p ∨ InRange A.stage (24 * 2 ^ D.dim) p

/-- The closure, which is the job's entry. -/
def fillLabel : Label := "_RNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_exts_0B5_"

/-- The words `xs` from `v`. -/
def NatsAt (d : DataMem) (v : BitVec 64) (xs : List Nat) : Prop := ∀ i < xs.length, WordAt d (v + BitVec.ofNat 64 (8 * i)) 8 (xs.getD i 0)

/-- **`ipnsort<usize>` inside a claim**, on `Q` bytes of stack: from its entry with `21` or more words at RDI and their number in RSI, it returns with them sorted.
It reads the words, its stack and `memcpy`'s GOT slot, writes the words and its stack, and has no other end. -/
def SortUsizeIn [Host] (rt : Runtime) (Q : Nat) : Prop :=
  ∀ (m : MachineData) (xs : List Nat) (Rd Wr : BitVec 64 → Prop), 21 ≤ xs.length → (reg m .rsi).toNat = xs.length → NatsAt m.dmem (reg m .rdi) xs →
    (reg m .rdi).toNat + 8 * xs.length < 2 ^ 63 → StackOk m Q → CallRule m → WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat →
    NoWrap (gotAddr "memcpy") 8 → (∀ q, scratchRet m Q q → ¬ InRange (reg m .rdi) (8 * xs.length) q ∧ ¬ InRange (gotAddr "memcpy") 8 q) →
    (∀ q, InRange (reg m .rdi) (8 * xs.length) q → ¬ InRange (gotAddr "memcpy") 8 q) →
    (∀ q, InRange (reg m .rdi) (8 * xs.length) q ∨ scratchRet m Q q → Rd q ∧ Wr q) → (∀ q, InRange (gotAddr "memcpy") 8 q → Rd q) →
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (RetOf (fun m m' ↦ Saved m m' ∧ m'.df = false ∧ Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (fun q ↦ InRange (reg m .rdi) (8 * xs.length) q ∨ scratch m Q q) ∧
      ∃ ys : List Nat, ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧ NatsAt m'.dmem (reg m .rdi) ys) m)
      ⟨m, Kraken.label! ProverAsm.Contract.Sort.ipnsortUsizeLabel⟩

/-- **To prove: the closure meets the contract**, on `1136` bytes of stack and its callees': the C library's, and the sort's `Q`.
It calls the allocator twice, and four times for each occupied window. Its only stops are its refused allocations (`hstop`). -/
def FillStripsRun [Host] : Prop :=
  ∀ k, Placed TransposeForwardNttSparseExtClosure1.code k →
    ∀ (rt : Runtime) (S Q T : Nat) (tbs : Nat → BitVec 64) (ids : Prop) (vt cell : BitVec 64) (A : FillAt) (D : FillData) (stop : MachineState → Prop),
      SortUsizeIn rt Q → 1136 + rt.budget ≤ S → 1136 + Q ≤ S →
      (∀ st, ClaimNull [.c "malloc" (Host.addrOf (k + 26)) VecExit, .c "malloc" (Host.addrOf (k + 302)) VecExit,
        .c "malloc" (Host.addrOf (k + 342)) VecExit] st → stop st) →
      ClaimRunAlloc rt S T tbs ids ⟨A.env, vt, D.wins, Kraken.label! fillLabel⟩ cell
        (fun d ↦ FillInv A D d ∧ ∀ l ∈ ["malloc", "free", "memcpy"], WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
        (fun q ↦ fillBytes A D q ∨ HeapGot q) (fillEff A D) (fillW A D) (RdGot fun _ ↦ fillRd A D) (fun c ↦ 2 + 4 * (c.stop - c.start)) stop

end

end ProverX64V3Clmul.Whir.FillStrips
