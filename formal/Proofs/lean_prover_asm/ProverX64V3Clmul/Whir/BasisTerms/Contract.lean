module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure02
public import ProverAsm.Model.Whir.StackOpen.LiftEq
public import ProverAsm.Contract.Whir.Layout

/-!
# `Terms::lift`'s blocks: the job

`filled_vec(1 << lane_vars, |b| chunks_mut(b, block, …))` in `Terms::lift` (`crates/prover/pcs/src/stack_open/basis.rs`): block `h` of the buffer, `1024` elements, is the
sum of the patterns' tables, each times its weight on the block, then of the rings' values on the part of the block that their windows hold.

- `RingJ`: a ring as the job finds it: the two factor tables of `eq`, the weights, the window.
- `elemAt`: a new element. `basisTermsJob`: the job as an instance of the family's contract (`Chunks.ChunkJob`). `RingJ.Shape`: what the code needs of a ring. Each window is whole
  blocks: so no scalar tail of `RingFold::add_chunk` runs.
- `objs` and `blks`: all the memory that the closure reads, as words at an address and as bytes at an address.
- `BasisTermsRun`: the trampoline meets the contract (proved in `Run.lean`). `basisTerms_ok`, `basisTerms_mapped`: what the family asks of the job's data.
- `datOf`: the data that `Terms::lift` gives the job. That the new elements are those of `Terms.lift`, and that this data has the shape: `Lift.lean`.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (RingWeight)
open ProverAsm.Contract.Whir (planar8 lookupTables)

@[expose] public section

/-- A ring: `eq`'s factor tables `lo` and `hi`, the `192` weights, and the window `[off, off + len)` of the lane block. -/
structure RingJ where
  lo : List E
  hi : List E
  w : Array E
  off : Nat
  len : Nat
  deriving Inhabited

/-- The ring's value at the element `j` of the lane block. -/
def RingJ.val (r : RingJ) (j : Nat) : E :=
  if r.off ≤ j ∧ j < r.off + r.len then
    (⟨r.w, []⟩ : RingWeight).apply (r.lo.getD ((j - r.off) % r.lo.length) 0 * r.hi.getD ((j - r.off) / r.lo.length) 0) else 0

/-- **What the code needs of a ring**: a window of whole blocks inside the lane block, and factor tables that tile it. -/
structure RingJ.Shape (r : RingJ) (n : Nat) : Prop where
  off : 1024 ∣ r.off
  len : 1024 ∣ r.len
  fits : r.off + r.len ≤ n
  tile : r.lo.length * r.hi.length = r.len
  lo32 : 32 ∣ r.lo.length
  lo0 : 0 < r.lo.length
  block : r.lo.length ∣ 1024 ∨ 1024 ∣ r.lo.length
  w : r.w.size = 192

/-- The data of the job: the patterns' tables of `1024` entries, the patterns' weights on every block, the rings. -/
structure Dat where
  tabs : List (Array E)
  gs : List E
  rings : List RingJ

/-- The sum over the first `i` patterns at entry `x` of block `h`. -/
def Dat.pat (D : Dat) (h x i : Nat) : E := ((List.range i).map fun p ↦ D.gs.getD (D.tabs.length * h + p) 0 * (D.tabs.getD p #[]).getD x 0).sum

/-- The sum over the first `i` rings at element `j`. -/
def Dat.ring (D : Dat) (j i : Nat) : E := ((D.rings.take i).map fun r ↦ r.val j).sum

/-- **A new element.** -/
def Dat.elemAt (D : Dat) (j : Nat) : E := D.pat (j / 1024) (j % 1024) D.tabs.length + D.ring j D.rings.length

/-- Where the closure finds its data: `cl` holds `u`; at `u` the addresses of the `Terms`, of the vector of weights, of the patterns' number, of the vector of rings and of the
block's length; then the buffers and the tables that these hold. -/
structure BasisTermsAt extends ChunkEnv where
  u : BitVec 64
  tp : BitVec 64
  gsv : BitVec 64
  npp : BitVec 64
  rv : BitVec 64
  blp : BitVec 64
  pp : BitVec 64
  gb : BitVec 64
  rb : BitVec 64
  tb : Nat → BitVec 64
  lp : Nat → BitVec 64
  hp : Nat → BitVec 64
  t0 : Nat → BitVec 64
  t1 : Nat → BitVec 64

/-- The words of ring `i`'s entry that the code reads. -/
def ringObjs (A : BasisTermsAt) (r : RingJ) (i : Nat) : List (BitVec 64 × List Nat) :=
  [(A.rb + BitVec.ofNat 64 (176 * i + 8), [(A.lp i).toNat, r.lo.length]), (A.rb + BitVec.ofNat 64 (176 * i + 32), [(A.hp i).toNat, r.hi.length]),
    (A.rb + BitVec.ofNat 64 (176 * i + 56), [(A.t0 i).toNat, 16]), (A.rb + BitVec.ofNat 64 (176 * i + 112), [(A.t1 i).toNat, 8]),
    (A.rb + BitVec.ofNat 64 (176 * i + 160), [r.off, r.len])]

/-- **The words that the closure reads**: addresses, and the words from each on. -/
def objs [Kraken.Labels] (A : BasisTermsAt) (D : Dat) : List (BitVec 64 × List Nat) :=
  [(A.cl, [A.u.toNat]), (A.u, [A.tp.toNat, A.gsv.toNat, A.npp.toNat, A.rv.toNat, A.blp.toNat]), (A.tp + BitVec.ofNat 64 56, [A.pp.toNat, D.tabs.length]),
    (A.gsv + BitVec.ofNat 64 8, [A.gb.toNat, D.gs.length]), (A.npp, [D.tabs.length]), (A.rv + BitVec.ofNat 64 8, [A.rb.toNat, D.rings.length]), (A.blp, [1024]),
    (gotAddr "memset", [(Kraken.label! "memset").toBitVec.toNat])] ++
  (List.range D.tabs.length).map (fun i ↦ (A.pp + BitVec.ofNat 64 (120 * i + 56), [(A.tb i).toNat, 128])) ++
  (List.range D.rings.length).flatMap fun i ↦ ringObjs A (D.rings.getD i default) i

/-- The tables of ring `i`. -/
def ringBlks (A : BasisTermsAt) (r : RingJ) (i : Nat) : List (BitVec 64 × List UInt8) :=
  [(A.lp i, r.lo.flatMap E.toBytes), (A.hp i, r.hi.flatMap E.toBytes), (A.t0 i, (lookupTables (r.w.extract 0 128)).flatMap E.toBytes),
    (A.t1 i, (lookupTables (r.w.extract 128 192)).flatMap E.toBytes)]

/-- **The bytes that the closure reads besides.** -/
def blks [Kraken.Labels] (A : BasisTermsAt) (D : Dat) : List (BitVec 64 × List UInt8) :=
  [(addrOf ".LCPI668_0", shuffle ++ shuffle), (A.gb, D.gs.flatMap E.toBytes)] ++ (List.range D.tabs.length).map (fun i ↦ (A.tb i, planar8 (D.tabs.getD i #[]))) ++
  (List.range D.rings.length).flatMap fun i ↦ ringBlks A (D.rings.getD i default) i

/-- **What the code needs of the data**, for `nB` blocks; the rings' entries are one array (`few`). -/
structure Shape (D : Dat) (nB : Nat) : Prop where
  few : 176 * D.rings.length < 2 ^ 64
  tabs : ∀ i < D.tabs.length, (D.tabs.getD i #[]).size = 1024
  gs : D.gs.length = nB * D.tabs.length
  rings : ∀ r ∈ D.rings, r.Shape (1024 * nB)

/-- **The job**: `nB` blocks of `1024` elements. -/
def basisTermsJob [Kraken.Labels] (A : BasisTermsAt) (D : Dat) (nB : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := 1024
  n := 1024 * nB
  Rd p := (∃ o ∈ objs A D, InRange o.1 (8 * o.2.length) p) ∨ ∃ b ∈ blks A D, InRange b.1 b.2.length p
  Src d := (∀ o ∈ objs A D, NoWrap o.1 (8 * o.2.length) ∧ ∀ i < o.2.length, WordAt d (o.1 + BitVec.ofNat 64 (8 * i)) 8 (o.2.getD i 0)) ∧
    (∀ b ∈ blks A D, NoWrap b.1 b.2.length ∧ BytesAt d b.1 b.2) ∧ (addrOf ".LCPI668_0").toNat % 32 = 0 ∧ (∀ i < D.tabs.length, (A.tb i).toNat % 32 = 0) ∧ Shape D nB
  new _ j i := (D.elemAt j).toBytes.getD i 0

/-- The trampoline. -/
def basisTermsLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB3B_5Terms4lifts0_00E0E0E0B3F_"

/-- The trampoline's own stack: six pushes, `6056` bytes of locals, and the return address of its calls. -/
def frame : Nat := 6112

/-- **The trampoline meets the contract** on `frame` bytes of stack besides the runtime's, and no claim stops. -/
def BasisTermsRun [Host] : Prop :=
  ∀ k, Placed BasisTermsClosure02.code k → ∀ rt S T vt cell A D nB Stp, frame + rt.budget ≤ S →
    (basisTermsJob A D nB).ChunksRun rt S T vt cell (Kraken.label! basisTermsLabel) Stp

/-- Ring `r` of the model's terms, for the row `a`. -/
def ringJ (T : ProverAsm.Model.Whir.StackOpen.Terms) (a : Array E) (nlo : Nat → Nat) (r : ProverAsm.Model.Whir.StackOpen.Ring) : RingJ :=
  let v := min r.point.length T.laneVars
  let p := r.point.take v
  ⟨(LeanVM.Prover.eqTable (p.take (nlo v))).toList, (LeanVM.Prover.eqTable (p.drop (nlo v))).toList, a.extract r.first (r.first + 192), r.xOffset, 2 ^ v⟩

/-- **The data that `Terms::lift` gives the job** for the terms `T` and the row `a`, `nlo v` of a window's `v` variables in the low factor. -/
def datOf (T : ProverAsm.Model.Whir.StackOpen.Terms) (a : Array E) (nlo : Nat → Nat) : Dat where
  tabs := T.patterns.map (·.low)
  gs := (T.patternWeights a).toList
  rings := T.rings.map (ringJ T a nlo)

end

public section

variable [Kraken.Labels] {A : BasisTermsAt} {D : Dat} {nB : Nat}

theorem basisTerms_ok (A : BasisTermsAt) (D : Dat) (nB : Nat) : (basisTermsJob A D nB).Ok where
  size := show 0 < 24 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun o ho ↦ ⟨(h1 o ho).1, fun i hi ↦ ?_⟩, fun b hb ↦ ⟨(h2 b hb).1, ?_⟩, h3⟩
    · exact word_agree (fun p hp ↦ hr p (.inl ⟨o, ho, hp⟩)) (h1 o ho).1 _ (by omega) ((h1 o ho).2 i hi)
    · have hN := (h2 b hb).1
      refine fun i hi ↦ ?_
      unfold NoWrap at hN
      rw [hr _ (.inr ⟨b, hb, by rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact hi⟩)]
      exact (h2 b hb).2 i hi

/-- **What a claim reads is mapped.** -/
theorem basisTerms_mapped (d : DataMem) (h : (basisTermsJob A D nB).ChunkInv d) (q : BitVec 64) (hq : (basisTermsJob A D nB).Reads q) : (d.get? q).isSome := by
  rcases hq with hq | ⟨o, ho, hq⟩ | ⟨b, hb, hq⟩
  · exact chain_mapped h hq
  · obtain ⟨hN, hw⟩ := h.src.1 o ho
    have hq' : (q - o.1).toNat < 8 * o.2.length := hq
    refine mapped_word (hw ((q - o.1).toNat / 8) (by omega)) ?_
    unfold NoWrap at hN
    rw [InRange, show q - (o.1 + BitVec.ofNat 64 (8 * ((q - o.1).toNat / 8))) = (q - o.1) - BitVec.ofNat 64 (8 * ((q - o.1).toNat / 8)) by bv_omega, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega
  · exact mapped_bytes (h.src.2.1 b hb).2 hq

#guard_axioms basisTerms_ok
#guard_axioms basisTerms_mapped

end

end ProverX64V3Clmul.Whir.BasisTerms
