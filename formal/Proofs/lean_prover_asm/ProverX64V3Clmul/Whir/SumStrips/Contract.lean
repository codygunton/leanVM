module

public import ProverX64V3Clmul.Whir.InducePacked.Contract
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure3
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure3Closure0
public import ProverAsm.Model.Whir.Induce.Sparse
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.ClaimEnds

/-!
# The sparse transposed transform's second pass: the job

`parallel::for_each_chunk(window / strip, …)`, the second of `transpose_forward_ntt_sparse_ext` (`crates/prover/pcs/src/whir_induce.rs`). Task `c` takes
column strip `c` of each replica from `stage`, runs the replica's planned butterflies over its rows, adds the replicas, and writes the sum's rows to `kept`.
Its two buffers are allocated at the claim's entry and freed before its return.

- `SumAt`, `SumData`: where the closure finds its data, and the data. `SumData.Fit`: the sizes. `SumSrc`: what memory holds. `SumInv`: the job's invariant.
- `SumData.new`: the new elements, by the model's `pass2Task`. `sumW`, `sumEff`: a claim's bytes of `kept`, and its effect.
- `SumStripsRun`: what is to prove, the shape of a claim that allocates (`ClaimRunAlloc`).

The window is `2^10` elements and the strip `2^4`: `log_keep ≥ 10` wherever the prover runs this pass.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.InducePacked
open ProverAsm.Model.Whir.Induce (pass2Task)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- Where the closure finds its data. `env` holds ten addresses: those of the number of rows, of the strip's size, of the vectors `occupied` and `stage`, of
`n_keep`, `k`, of the closure `layers` (`lay`), of the number of replicas, of the address of `kept` and of the window's size. `lay` holds the addresses of its
own `k` (`kl`) and of the vectors `plan` and `ends`. `occB`, `stageB`, `planB`, `endsB` and `kept` are the buffers. -/
structure SumAt where
  env : BitVec 64
  rowsP : BitVec 64
  stripP : BitVec 64
  occV : BitVec 64
  stageV : BitVec 64
  keepP : BitVec 64
  kP : BitVec 64
  lay : BitVec 64
  repP : BitVec 64
  keptP : BitVec 64
  winP : BitVec 64
  kl : BitVec 64
  planV : BitVec 64
  endsV : BitVec 64
  occB : BitVec 64
  stageB : BitVec 64
  planB : BitVec 64
  endsB : BitVec 64
  kept : BitVec 64

/-- **The data**: `2^k` rows, `2^R` replicas, the windows that hold a nonzero, pass 1's output, and for each replica and each of its `k` steps the blocks with
their twiddles. -/
structure SumData where
  k : Nat
  R : Nat
  occ : Array Bool
  stage : Array E
  plans : List (List (List (Nat × K)))

namespace SumData
variable (D : SumData)

abbrev rows : Nat := 2 ^ D.k
/-- `n_keep`. -/
abbrev keep : Nat := 2 ^ D.k * 1024
/-- The steps of all replicas, in order. -/
abbrev steps : List (List (Nat × K)) := D.plans.flatten
/-- The first entry of step `i` in `plan`. -/
def first (i : Nat) : Nat := ((D.steps.take i).map List.length).sum

/-- **The data's sizes.** -/
structure Fit : Prop where
  occ : D.occ.size = 2 ^ D.R * 2 ^ D.k
  stage : D.stage.size = 2 ^ D.R * (2 ^ D.k * 1024)
  plans : D.plans.length = 2 ^ D.R ∧ ∀ p ∈ D.plans, p.length = D.k
  blocks : ∀ rep < 2 ^ D.R, ∀ j < D.k, ∀ bt ∈ (D.plans.getD rep []).getD j [], bt.1 < 2 ^ (D.k - (j + 1))

/-- The place in `stage` of element `e` of strip `c` of window `w`. -/
def at' (w c e : Nat) : Nat := w / 2 ^ D.k * (2 ^ D.k * 1024) + (c * 2 ^ D.k + w % 2 ^ D.k) * 16 + e

/-- The sum of the replicas' strips `c`, row by row. -/
def sum (c : Nat) : Array E :=
  (pass2Task D.occ D.stage D.plans D.k (2 ^ D.k) (2 ^ D.k * 1024) 16 1024 (2 ^ D.R)
    ((Array.replicate (2 ^ D.k * 16) 0, Array.replicate (2 ^ D.k * 16) 0), #[]) c).1.1

/-- The strip of element `u` of `kept`. -/
abbrev strip (u : Nat) : Nat := u % 1024 / 16

/-- **The new element `u` of `kept`.** -/
def new (u : Nat) : E := (D.sum (strip u)).getD (u / 1024 * 16 + u % 16) 0

end SumData

/-- The table for two lanes of `128` bits, and the constants of the code's test for overlap. -/
def tab32 : List UInt8 := shuffle ++ shuffle
def over0 : List UInt8 := [8, 8, 8, 16].flatMap wordBytes
def over1 : List UInt8 := [8, 16, 8, 16].flatMap wordBytes
def over2 : List UInt8 := wordBytes 0x8000000000000000

/-- The bytes of `plan`: a block, then its twiddle. -/
def planBytes (D : SumData) : List UInt8 := D.steps.flatten.flatMap fun bt ↦ wordBytes bt.1.toUInt64 ++ bt.2.toBytes

/-- **The bytes that a claim reads**, besides `kept`'s and the GOT's. -/
def sumRd [Kraken.Labels] (A : SumAt) (D : SumData) (p : BitVec 64) : Prop :=
  InRange A.env 80 p ∨ (∃ a ∈ [A.rowsP, A.stripP, A.keepP, A.kP, A.repP, A.keptP, A.winP, A.kl], InRange a 8 p) ∨
    (∃ a ∈ [A.occV, A.stageV, A.lay, A.planV, A.endsV], InRange a 24 p) ∨
    InRange A.occB D.occ.size p ∨ InRange A.stageB (24 * D.stage.size) p ∨ InRange A.planB (16 * D.steps.flatten.length) p ∨
    InRange A.endsB (8 * (D.steps.length + 1)) p ∨
    InRange (addrOf ".LCPI695_0") 32 p ∨ InRange (addrOf ".LCPI689_0") 32 p ∨ InRange (addrOf ".LCPI689_1") 32 p ∨ InRange (addrOf ".LCPI689_2") 8 p

/-- **What memory holds there.** A strip of `stage` is known where its window holds a nonzero; the rest is data memory of any content. -/
structure SumSrc [Kraken.Labels] (A : SumAt) (D : SumData) (d : DataMem) : Prop where
  env : ∀ i v, [A.rowsP, A.stripP, A.occV, A.stageV, A.keepP, A.kP, A.lay, A.repP, A.keptP, A.winP][i]? = some v →
    WordAt d (A.env + BitVec.ofNat 64 (8 * i)) 8 v.toNat
  nums : ∀ q ∈ [(A.rowsP, 2 ^ D.k), (A.stripP, 16), (A.keepP, 2 ^ D.k * 1024), (A.kP, D.k), (A.repP, 2 ^ D.R), (A.keptP, A.kept.toNat), (A.winP, 1024),
    (A.kl, D.k)], WordAt d q.1 8 q.2
  vecs : ∀ q ∈ [(A.occV, A.occB, D.occ.size), (A.stageV, A.stageB, D.stage.size), (A.planV, A.planB, D.steps.flatten.length),
    (A.endsV, A.endsB, D.steps.length + 1)], Mapped d q.1 24 ∧ WordAt d (q.1 + 8#64) 8 q.2.1.toNat ∧ WordAt d (q.1 + 16#64) 8 q.2.2
  lay : WordAt d A.lay 8 A.kl.toNat ∧ WordAt d (A.lay + 8#64) 8 A.planV.toNat ∧ WordAt d (A.lay + 16#64) 8 A.endsV.toNat
  occ : BytesAt d A.occB (D.occ.toList.map fun b ↦ if b then 1 else 0)
  stageMap : Mapped d A.stageB (24 * D.stage.size)
  stage : ∀ w < D.occ.size, D.occ.getD w false = true → ∀ c < 64, ∀ e < 16,
    BytesAt d (A.stageB + BitVec.ofNat 64 (24 * D.at' w c e)) (D.stage.getD (D.at' w c e) 0).toBytes
  plan : BytesAt d A.planB (planBytes D)
  ends : ∀ i ≤ D.steps.length, WordAt d (A.endsB + BitVec.ofNat 64 (8 * i)) 8 (D.first i)
  tab : TabAt d ".LCPI695_0" tab32
  over : BytesAt d (addrOf ".LCPI689_0") over0 ∧ BytesAt d (addrOf ".LCPI689_1") over1 ∧ BytesAt d (addrOf ".LCPI689_2") over2

/-- **The places**: no range wraps around. -/
structure SumPlace [Kraken.Labels] (A : SumAt) (D : SumData) : Prop where
  env : NoWrap A.env 80
  words : ∀ a ∈ [A.rowsP, A.stripP, A.keepP, A.kP, A.repP, A.keptP, A.winP, A.kl], NoWrap a 8
  vecs : ∀ a ∈ [A.occV, A.stageV, A.lay, A.planV, A.endsV], NoWrap a 24
  occ : NoWrap A.occB D.occ.size
  stage : NoWrap A.stageB (24 * D.stage.size)
  plan : NoWrap A.planB (16 * D.steps.flatten.length)
  ends : NoWrap A.endsB (8 * (D.steps.length + 1))
  over : NoWrap (addrOf ".LCPI689_0") 32 ∧ NoWrap (addrOf ".LCPI689_1") 32 ∧ NoWrap (addrOf ".LCPI689_2") 8
  kept : A.kept.toNat + 24 * D.keep < 2 ^ 64

/-- **The job's invariant**: the data, `kept` data memory, apart from all that a claim reads. -/
structure SumInv [Kraken.Labels] (A : SumAt) (D : SumData) (d : DataMem) : Prop where
  fit : D.Fit
  place : SumPlace A D
  src : SumSrc A D d
  kept : Mapped d A.kept (24 * D.keep)
  apart : ∀ p, InRange A.kept (24 * D.keep) p → ¬ sumRd A D p

/-- **The bytes of claim `c`**: the strips `c.start` to `c.stop` of `kept`, in all rows. -/
def sumW (A : SumAt) (D : SumData) (c : Claim) (p : BitVec 64) : Prop :=
  (p - A.kept).toNat < 24 * D.keep ∧ c.start ≤ SumData.strip ((p - A.kept).toNat / 24) ∧ SumData.strip ((p - A.kept).toNat / 24) < c.stop

instance (A : SumAt) (D : SumData) (c : Claim) (p : BitVec 64) : Decidable (sumW A D c p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **A claim's effect**: the new elements of its strips. -/
def sumEff (A : SumAt) (D : SumData) (c : Claim) (d : DataMem) : DataMem :=
  writeBytes d A.kept (fun x ↦ if sumW A D c (A.kept + BitVec.ofNat 64 x) then (D.new (x / 24)).toBytes.getD (x % 24) 0 else
    (d.get? (A.kept + BitVec.ofNat 64 x)).getD 0) (24 * D.keep)

/-- The job's bytes. -/
def sumBytes [Kraken.Labels] (A : SumAt) (D : SumData) (p : BitVec 64) : Prop := sumRd A D p ∨ InRange A.kept (24 * D.keep) p

/-- The closure, which is the job's entry. -/
def sumLabel : Label := "_RNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_exts1_0B5_"

/-- **To prove: the closure meets the contract**, on `992` bytes of stack and the C library's, with four calls of the allocator:
`run_replica` calls `memcpy` from `992` bytes below the claim's entry.
Its only stops are its two refused allocations (`hstop`). Its two functions are placed at `k` and `kr`, and the GOT holds the C library's addresses. -/
def SumStripsRun [Host] : Prop :=
  ∀ k kr, Placed TransposeForwardNttSparseExtClosure3.code k → Placed Closure3Closure0.code kr →
    ∀ (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (ids : Prop) (vt cell : BitVec 64) (A : SumAt) (D : SumData) (stop : MachineState → Prop),
      992 + rt.budget ≤ S →
      (∀ st, ClaimNull [.c "malloc" (Host.addrOf (k + 28)) VecExit, .c "malloc" (Host.addrOf (k + 116)) VecExit] st → stop st) →
      ClaimRunAlloc rt S T tbs ids ⟨A.env, vt, 64, Kraken.label! sumLabel⟩ cell
        (fun d ↦ SumInv A D d ∧ ∀ l ∈ ["malloc", "free", "memcpy"], WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
        (fun q ↦ sumBytes A D q ∨ HeapGot q) (sumEff A D) (sumW A D) (RdGot fun _ ↦ sumRd A D) (fun _ ↦ 4) stop

end

end ProverX64V3Clmul.Whir.SumStrips
