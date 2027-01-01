module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure02
public import ProverAsm.Model.Whir.Induce.Dense

/-!
# `induce_basis`' packed weights: the job

`filled_vec(groups << k, |packed| chunks_mut(packed, groups, …))` in `induce_basis` (`crates/prover/pcs/src/whir_induce.rs`): element `j` of the buffer is a
`Weights8`, the eight weights of the queries `8 (j mod groups) + q`, each times its entry of the high tensor at `j / groups`, zero past the last query.

- `inducePackedJob`: the job as an instance of the family's contract (`Chunks.ChunkJob`). `InducePackedRun`: what is to prove.
- `inducePacked_ok`, `inducePacked_mapped`: what the family asks of the job's data.
- `inducePacked_new`: the new elements are the model's `packWeights`.
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Model.Whir.Induce (scaledWeight packWeights)

@[expose] public section

/-- Where the closure finds its data: `cl` holds `u`; at `u` the address `wp` and the number of the weights, then the addresses of the vector `high`
(`hv`), of the words `log_msg_cols` (`mp`) and `lo` (`lp`); `hp` is `high`'s buffer. -/
structure InducePackedAt extends ChunkEnv where
  u : BitVec 64
  wp : BitVec 64
  hv : BitVec 64
  mp : BitVec 64
  lp : BitVec 64
  hp : BitVec 64

/-- The `192` bytes of a `Weights8` (`ProverAsm.Contract.Whir.pairs8`): the limbs `c0, c1` of the even weights, those of the odd ones, then the pairs of
third limbs. -/
def packBytes (e : Nat → E) : List UInt8 :=
  ((List.range 4).flatMap fun j ↦ (e (2 * j)).c0.toBytes ++ (e (2 * j)).c1.toBytes) ++
    ((List.range 4).flatMap fun j ↦ (e (2 * j + 1)).c0.toBytes ++ (e (2 * j + 1)).c1.toBytes) ++
    ((List.range 4).flatMap fun j ↦ (e (2 * j)).c2.toBytes ++ (e (2 * j + 1)).c2.toBytes)

/-- **The job**: `groups · 2^(m - lo)` packs, `groups = ⌈queries / 8⌉` in a chunk. Its data: at least one weight, one entry of `high` for each weight
and each chunk, `lo ≤ m < 64`, and the buffer aligned to `16` bytes, as `Weights8` is. -/
def inducePackedJob [Kraken.Labels] (A : InducePackedAt) (weights : List E) (high : Array K) (m lo : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 192
  w := (weights.length + 7) / 8
  n := (weights.length + 7) / 8 * 2 ^ (m - lo)
  Rd p := InRange A.cl 8 p ∨ InRange A.u 40 p ∨ InRange A.hv 24 p ∨ InRange A.mp 8 p ∨ InRange A.lp 8 p ∨ InRange A.wp (24 * weights.length) p ∨
    InRange A.hp (8 * high.size) p ∨ InRange (addrOf ".LCPI686_0") 16 p
  Src d := (WordAt d A.cl 8 A.u.toNat ∧ WordAt d A.u 8 A.wp.toNat ∧ WordAt d (A.u + 8#64) 8 weights.length ∧ WordAt d (A.u + 16#64) 8 A.hv.toNat ∧
      WordAt d (A.u + 24#64) 8 A.mp.toNat ∧ WordAt d (A.u + 32#64) 8 A.lp.toNat ∧ (∃ cap, WordAt d A.hv 8 cap) ∧ WordAt d (A.hv + 8#64) 8 A.hp.toNat ∧
      WordAt d (A.hv + 16#64) 8 high.size ∧ WordAt d A.mp 8 m ∧ WordAt d A.lp 8 lo ∧ EsAt d A.wp weights ∧ KsAt d A.hp high.toList ∧
      TabAt d ".LCPI686_0" shuffle) ∧
    (NoWrap A.cl 8 ∧ NoWrap A.u 40 ∧ NoWrap A.hv 24 ∧ NoWrap A.mp 8 ∧ NoWrap A.lp 8) ∧
    0 < weights.length ∧ high.size = weights.length * 2 ^ (m - lo) ∧ lo ≤ m ∧ m < 64 ∧ A.base.toNat % 16 = 0
  new _ j i := (packBytes fun q ↦ scaledWeight weights high (m - lo) (8 * (j % ((weights.length + 7) / 8)) + q)
    (j / ((weights.length + 7) / 8))).getD i 0

/-- The trampoline. -/
def inducePackedLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x38Weights8EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce12induce_basis00E0E0E0B3E_"

/-- **To prove: the trampoline meets the contract** on `120` bytes of stack (six pushes and `72`), and no claim stops. -/
def InducePackedRun [Host] : Prop :=
  ∀ k, Placed Closure0Closure0Closure02.code k → ∀ rt S T vt cell A weights high m lo Stp, 120 ≤ S →
    (inducePackedJob A weights high m lo).ChunksRun rt S T vt cell (Kraken.label! inducePackedLabel) Stp

end

public section

/-! ## The data -/

theorem ks_length (xs : List K) : (xs.flatMap K.toBytes).length = 8 * xs.length := by
  simp [List.length_flatMap, length_kBytes, Nat.mul_comm]

theorem ks_agree {d d' : DataMem} {a : BitVec 64} {xs : List K} (hr : ∀ p, InRange a (8 * xs.length) p → d'.get? p = d.get? p) (h : KsAt d a xs) :
    KsAt d' a xs := by
  have hN := h.1
  simp only [NoWrap] at hN
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hl := ks_length xs
  rw [hr _ (by rw [InRange, toNat_add_ofNat_sub a (by omega)]; omega)]; exact h.2 i hi

theorem inducePacked_ok [Kraken.Labels] (A : InducePackedAt) (weights : List E) (high : Array K) (m lo : Nat) : (inducePackedJob A weights high m lo).Ok where
  size := show 0 < 192 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, ⟨cap, h7⟩, h8, h9, h10, h11, h12, h13, t⟩, ⟨n1, n2, n3, n4, n5⟩, hc⟩ := h
    have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
    have R2 := fun p (hp : InRange A.u 40 p) ↦ hr p (.inr (.inl hp))
    have R3 := fun p (hp : InRange A.hv 24 p) ↦ hr p (.inr (.inr (.inl hp)))
    have R4 := fun p (hp : InRange A.mp 8 p) ↦ hr p (.inr (.inr (.inr (.inl hp))))
    have R5 := fun p (hp : InRange A.lp 8 p) ↦ hr p (.inr (.inr (.inr (.inr (.inl hp)))))
    exact ⟨⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree R2 n2 8 (by decide) h3, word_agree R2 n2 16 (by decide) h4,
      word_agree R2 n2 24 (by decide) h5, word_agree R2 n2 32 (by decide) h6, ⟨cap, word_agree0 R3 n3 (by decide) h7⟩, word_agree R3 n3 8 (by decide) h8,
      word_agree R3 n3 16 (by decide) h9, word_agree0 R4 n4 (by decide) h10, word_agree0 R5 n5 (by decide) h11,
      es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))) h12,
      ks_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))) h13,
      ⟨bytes_agree (N := 16) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))) (by decide) t.1, t.2⟩⟩, ⟨n1, n2, n3, n4, n5⟩, hc⟩

/-- **What a claim reads is mapped.** -/
theorem inducePacked_mapped [Kraken.Labels] {A : InducePackedAt} {weights : List E} {high : Array K} {m lo : Nat} (d : DataMem)
    (h : (inducePackedJob A weights high m lo).ChunkInv d) (q : BitVec 64) (hq : (inducePackedJob A weights high m lo).Reads q) : (d.get? q).isSome := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, ⟨cap, h7⟩, h8, h9, h10, h11, h12, h13, t⟩, -⟩ := h.src
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq
  · exact chain_mapped h hq
  · exact mapped_word h1 hq
  · exact mapped_words (n := 4) h2 ⟨⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, trivial⟩ hq
  · exact mapped_words (n := 2) h7 ⟨⟨_, h8⟩, ⟨_, h9⟩, trivial⟩ hq
  · exact mapped_word h10 hq
  · exact mapped_word h11 hq
  · exact mapped_bytes h12.2 (by rw [es_length]; exact hq)
  · exact mapped_bytes h13.2 (by rw [ks_length]; exact hq)
  · exact mapped_bytes t.1 hq

/-- **The new elements are the model's packs.** -/
theorem inducePacked_new [Kraken.Labels] (A : InducePackedAt) (weights : List E) (high : Array K) (m lo : Nat) (d : DataMem) {j : Nat}
    (hj : j < (inducePackedJob A weights high m lo).n) (i : Nat) :
    (inducePackedJob A weights high m lo).new d j i =
      (packBytes fun q ↦ ((packWeights weights high (m - lo) ((weights.length + 7) / 8)).getD j (Vector.replicate 8 0)).toList.getD q 0).getD i 0 := by
  have hj : j < ((weights.length + 7) / 8) <<< (m - lo) := by rw [Nat.shiftLeft_eq]; exact hj
  have he : ∀ q < 8, ((packWeights weights high (m - lo) ((weights.length + 7) / 8)).getD j (Vector.replicate 8 0)).toList.getD q 0 =
      scaledWeight weights high (m - lo) (8 * (j % ((weights.length + 7) / 8)) + q) (j / ((weights.length + 7) / 8)) := fun q hq ↦ by
    simp [packWeights, Array.getD_eq_getD_getElem?, hj, hq]
  simp only [inducePackedJob, packBytes, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil]
  simp only [he _ (show 2 * 0 < 8 by decide), he _ (show 2 * 1 < 8 by decide), he _ (show 2 * 2 < 8 by decide), he _ (show 2 * 3 < 8 by decide),
    he _ (show 2 * 0 + 1 < 8 by decide), he _ (show 2 * 1 + 1 < 8 by decide), he _ (show 2 * 2 + 1 < 8 by decide), he _ (show 2 * 3 + 1 < 8 by decide)]

/-! ## The bytes of a pack -/

/-- The weight and the limb at word `s` of a `Weights8`. -/
theorem packBytes_get (e : Nat → E) {s o : Nat} (hs : s < 24) (ho : o < 8) :
    (packBytes e).getD (8 * s + o) 0 = byteOf (limb (e (if s < 8 then s / 2 * 2 else if s < 16 then s / 2 * 2 - 7 else s - 16))
      (if s < 16 then s % 2 else 2)) o := by
  have h : packBytes e = (List.range 24).flatMap fun s ↦ (K.ofLane (UInt64.ofBitVec (limb (e (if s < 8 then s / 2 * 2 else if s < 16 then s / 2 * 2 - 7 else s - 16))
      (if s < 16 then s % 2 else 2)))).toBytes := by
    simp only [packBytes, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
    rfl
  rw [h, flat_get _ 8 (fun _ ↦ length_kBytes _) _ s hs o ho, kBytes_get _ ho]

end

end ProverX64V3Clmul.Whir.InducePacked
