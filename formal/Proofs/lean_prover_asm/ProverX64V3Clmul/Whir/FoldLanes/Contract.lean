module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure0
public import ProverAsm.Model.Whir.Induce.LanesEquiv
public import ProverAsm.Model.Whir.StackOpen.LiftEq

/-!
# `fold_lanes`: the job

`filled_vec(lane_block, |out| chunks_mut(out, 8 * CHUNK, …))` in `fold_lanes` (`crates/prover/pcs/src/whir_lanes.rs`): element `j` of the buffer is the sum
over the lanes of the lane's weight times its word `j`.

- `foldLanesJob`: the job as an instance of the family's contract (`Chunks.ChunkJob`). `FoldLanesRun`: what is to prove.
- `foldLanes_ok`, `foldLanes_mapped`: what the family asks of the job's data.
- `foldLanes_new`: for the lanes of a stack the new elements are the model's `foldLanes`.
-/

namespace ProverX64V3Clmul.Whir.FoldLanes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Statement.Commit (KsAt)

@[expose] public section

/-- Where the closure finds its data: `cl` holds `u`, `u` the address `lv` of the vector of lanes, whose buffer is at `lp`. An entry of it is `40` bytes: the
lane's weight, then the address `sp i` of its words and their number in eights. -/
structure FoldLanesAt extends ChunkEnv where
  u : BitVec 64
  lv : BitVec 64
  lp : BitVec 64
  sp : Nat → BitVec 64

/-- The lane of an entry; its weight. -/
def laneOf (es : List (E × List K)) (i : Nat) : List K := (es.getD i (0, [])).2
def wtOf (es : List (E × List K)) (i : Nat) : E := (es.getD i (0, [])).1

/-- The sum over the first `i` lanes, at word `j`. -/
def sumE (es : List (E × List K)) (i j : Nat) : E := ((es.take i).map fun e ↦ e.1 * ofK (e.2.getD j 0)).sum

/-- **The job**: `n` elements in chunks of `512`. Its data: whole eights of elements, each lane at least as long and of whole eights. The code clears its
accumulators by `memset`, which it calls through its GOT slot. -/
def foldLanesJob [Kraken.Labels] (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := 512
  n := n
  Rd p := InRange A.cl 8 p ∨ InRange A.u 8 p ∨ InRange (A.lv + 8#64) 16 p ∨ InRange A.lp (40 * es.length) p ∨
    (∃ i < es.length, InRange (A.sp i) (8 * (laneOf es i).length) p) ∨ InRange (addrOf ".LCPI669_0") 32 p ∨ InRange (gotAddr "memset") 8 p
  Src d := (WordAt d A.cl 8 A.u.toNat ∧ WordAt d A.u 8 A.lv.toNat ∧ WordAt d (A.lv + 8#64) 8 A.lp.toNat ∧ WordAt d (A.lv + 8#64 + 8#64) 8 es.length ∧
      TabAt d ".LCPI669_0" (shuffle ++ shuffle) ∧ WordAt d (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat) ∧
    (∀ i < es.length, BytesAt d (A.lp + BitVec.ofNat 64 (40 * i)) (wtOf es i).toBytes ∧
      WordAt d (A.lp + BitVec.ofNat 64 (40 * i + 24)) 8 (A.sp i).toNat ∧ WordAt d (A.lp + BitVec.ofNat 64 (40 * i + 32)) 8 ((laneOf es i).length / 8) ∧
      KsAt d (A.sp i) (laneOf es i)) ∧
    (NoWrap A.cl 8 ∧ NoWrap A.u 8 ∧ NoWrap (A.lv + 8#64) 16 ∧ NoWrap A.lp (40 * es.length) ∧ NoWrap (gotAddr "memset") 8) ∧
    8 ∣ n ∧ ∀ i < es.length, 8 ∣ (laneOf es i).length ∧ n ≤ (laneOf es i).length
  new _ j i := (sumE es es.length j).toBytes.getD i 0

/-- The trampoline. -/
def foldLanesLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10whir_lanes10fold_laness_00E0E0E0B3A_"

/-- The trampoline's own stack: six pushes, at most `24` bytes to align, `24672` of locals, and the return address of its call. -/
def frame : Nat := 24752

/-- **To prove: the trampoline meets the contract** on `frame` bytes of stack besides the runtime's, and no claim stops. -/
def FoldLanesRun [Host] : Prop :=
  ∀ k, Placed Closure1Closure0Closure0.code k → ∀ rt S T vt cell A es n Stp, frame + rt.budget ≤ S →
    (foldLanesJob A es n).ChunksRun rt S T vt cell (Kraken.label! foldLanesLabel) Stp

end

public section

theorem sumE_zero (es : List (E × List K)) (j : Nat) : sumE es 0 j = 0 := rfl

theorem sumE_succ (es : List (E × List K)) (j : Nat) {i : Nat} (hi : i < es.length) :
    sumE es (i + 1) j = sumE es i j + wtOf es i * ofK ((laneOf es i).getD j 0) := by
  rw [sumE, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append, wtOf, laneOf, List.getD_eq_getElem _ _ hi]
  simp [sumE]

/-- A part of a range that does not wrap around does not either. -/
theorem noWrap_sub {b : BitVec 64} {N o n : Nat} (hN : NoWrap b N) (h : o + n ≤ N) : NoWrap (b + BitVec.ofNat 64 o) n := by
  unfold NoWrap at hN ⊢
  have := Nat.mod_le (b.toNat + o) (2 ^ 64)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  omega

theorem ks_length (xs : List K) : (xs.flatMap K.toBytes).length = 8 * xs.length := by
  simp [List.length_flatMap, length_kBytes, Nat.mul_comm]

theorem ks_agree {d d' : DataMem} {a : BitVec 64} {xs : List K} (hr : ∀ p, InRange a (8 * xs.length) p → d'.get? p = d.get? p) (h : KsAt d a xs) :
    KsAt d' a xs := by
  have hN := h.1
  simp only [NoWrap] at hN
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hl := ks_length xs
  rw [hr _ (by rw [InRange, toNat_add_ofNat_sub a (by omega)]; omega)]; exact h.2 i hi

theorem foldLanes_ok [Kraken.Labels] (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) : (foldLanesJob A es n).Ok where
  size := show 0 < 24 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨⟨h1, h2, h3, h4, t, hg⟩, he, ⟨n1, n2, n3, n4, n5⟩, hs⟩ := h
    have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
    have R2 := fun p (hp : InRange A.u 8 p) ↦ hr p (.inr (.inl hp))
    have R3 := fun p (hp : InRange (A.lv + 8#64) 16 p) ↦ hr p (.inr (.inr (.inl hp)))
    have R4 := fun p (hp : InRange A.lp (40 * es.length) p) ↦ hr p (.inr (.inr (.inr (.inl hp))))
    have R5 := fun p (hp : InRange (gotAddr "memset") 8 p) ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr hp))))))
    refine ⟨⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree0 R3 n3 (by decide) h3, word_agree R3 n3 8 (by decide) h4,
      ⟨bytes_agree (N := 32) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))) (by decide) t.1, t.2⟩, word_agree0 R5 n5 (by decide) hg⟩,
      fun i hi ↦ ?_, ⟨n1, n2, n3, n4, n5⟩, hs⟩
    obtain ⟨p1, p2, p3, p4⟩ := he i hi
    refine ⟨fun o ho ↦ ?_, word_agree R4 n4 _ (by omega) p2, word_agree R4 n4 _ (by omega) p3,
      ks_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inl ⟨i, hi, hp⟩)))))) p4⟩
    have ho' : o < 24 := ho
    simp only [NoWrap] at n4
    rw [R4 _ (by rw [add_ofNat_add, InRange, toNat_add_ofNat_sub _ (by omega)]; omega)]
    exact p1 o ho

/-- **What a claim reads is mapped.** -/
theorem foldLanes_mapped [Kraken.Labels] {A : FoldLanesAt} {es : List (E × List K)} {n : Nat} (d : DataMem) (h : (foldLanesJob A es n).ChunkInv d)
    (q : BitVec 64) (hq : (foldLanesJob A es n).Reads q) : (d.get? q).isSome := by
  obtain ⟨⟨h1, h2, h3, h4, t, hg⟩, he, ⟨-, -, -, n4, -⟩, -⟩ := h.src
  unfold NoWrap at n4
  rcases hq with hq | hq | hq | hq | hq | ⟨i, hi, hq⟩ | hq | hq
  · exact chain_mapped h hq
  · exact mapped_word h1 hq
  · exact mapped_word h2 hq
  · exact mapped_words (n := 1) h3 ⟨⟨_, h4⟩, trivial⟩ hq
  · have hq' : (q - A.lp).toNat < 40 * es.length := hq
    obtain ⟨p1, p2, p3, -⟩ := he ((q - A.lp).toNat / 40) (by omega)
    generalize hx : (q - A.lp).toNat / 40 = x at p1 p2 p3
    have e0 : ∀ o, o < 40 → (BitVec.ofNat 64 (40 * x + o)).toNat = 40 * x + o := fun o ho ↦ toNat_ofNat_of (by omega)
    have := e0 0 (by decide)
    have := e0 24 (by decide)
    have := e0 32 (by decide)
    rcases (by omega : (q - A.lp).toNat < 40 * x + 24 ∨ (40 * x + 24 ≤ (q - A.lp).toNat ∧ (q - A.lp).toNat < 40 * x + 32) ∨
      (40 * x + 32 ≤ (q - A.lp).toNat ∧ (q - A.lp).toNat < 40 * x + 40)) with h | h | h
    · exact mapped_bytes p1 (by show (q - (A.lp + BitVec.ofNat 64 (40 * x + 0))).toNat < 24; bv_omega)
    · exact mapped_word p2 (by rw [InRange]; bv_omega)
    · exact mapped_word p3 (by rw [InRange]; bv_omega)
  · exact mapped_bytes (he i hi).2.2.2.2 (by rw [ks_length]; exact hq)
  · exact mapped_bytes t.1 hq
  · exact mapped_word hg hq

/-- **For the lanes of a stack**, a weight for each, the new elements are the model's. -/
theorem foldLanes_new [Kraken.Labels] (A : FoldLanesAt) (stack : Array K) (n : Nat) (wts : Array E) (d : DataMem) {j : Nat} (hj : j < n) (i : Nat) :
    (foldLanesJob A ((List.range (min (stack.size / n) wts.size)).map fun l ↦ (wts.getD l 0, (List.range n).map fun x ↦ stack.getD (l * n + x) 0)) n).new d j i =
      ((ProverAsm.Model.Whir.Induce.foldLanes stack n wts).getD j 0).toBytes.getD i 0 := by
  have h : ∀ L : List Nat, ((L.map fun l ↦ (wts.getD l 0, (List.range n).map fun x ↦ stack.getD (l * n + x) 0)).map fun e : E × List K ↦ e.1 * ofK (e.2.getD j 0)).sum =
      (L.map fun l ↦ wts.getD l 0 * ofK (stack.getD (l * n + j) 0)).sum := fun L ↦ by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun l _ ↦ by simp [List.getD_eq_getElem?_getD, hj])
  show ((sumE _ _ j).toBytes.getD i 0) = _
  rw [(ProverAsm.Model.Whir.Induce.foldLanes_spec stack n wts).2 j hj, sumE, List.take_length, h, ProverAsm.Model.Whir.StackOpen.list_sum_range]

end

end ProverX64V3Clmul.Whir.FoldLanes
