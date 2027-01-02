module

public import ProverX64V3Clmul.Whir.InduceBasis.Dot
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure02

/-!
# `induce_basis`' outputs: the job

`filled_vec(1 << log_msg_cols, |basis| chunks_mut(basis, 1 << lo, …))` in `induce_basis` (`crates/prover/pcs/src/whir_induce.rs`): output `j` is the mixed
dot of row `j / 2^lo` of `packed` with row `j mod 2^lo` of `low`.

- `induceBasisJob`: the job as an instance of the family's contract (`Chunks.ChunkJob`). `InduceBasisRun`: what is to prove.
- `induceBasis_ok`, `induceBasis_mapped`: what the family asks of the job's data.
- `induceBasis_new`: from the model's `packed` and `low` the new elements are the model's `induceBasis`.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.InducePacked
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Model.Whir.Induce (Weights8 dotBase)

@[expose] public section

/-- Where the closure finds its data: `cl` holds `u`; at `u` the addresses of the vector `low` (`lv`), of the padded number of queries (`pp`), of the
vector `packed` (`qv`) and of the number of groups (`gp`); `lp` and `qp` are the two vectors' buffers. -/
structure InduceBasisAt extends ChunkEnv where
  u : BitVec 64
  lv : BitVec 64
  pp : BitVec 64
  qv : BitVec 64
  gp : BitVec 64
  lp : BitVec 64
  qp : BitVec 64

/-- **The job**: `2^m` outputs, `2^lo` in a chunk. Its data: at least one group; `low` has a row of `8 · groups` words for each output of a chunk, and
`packed` a row of `groups` packs for each chunk; `lo ≤ m`. -/
def induceBasisJob [Kraken.Labels] (A : InduceBasisAt) (packed : Array Weights8) (low : Array K) (groups m lo : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := 2 ^ lo
  n := 2 ^ m
  Rd p := InRange A.cl 8 p ∨ InRange A.u 32 p ∨ InRange A.lv 24 p ∨ InRange A.pp 8 p ∨ InRange A.qv 24 p ∨ InRange A.gp 8 p ∨
    InRange A.lp (8 * low.size) p ∨ InRange A.qp (192 * packed.size) p ∨ InRange (addrOf ".LCPI687_0") 16 p
  Src d := (WordAt d A.cl 8 A.u.toNat ∧ WordAt d A.u 8 A.lv.toNat ∧ WordAt d (A.u + 8#64) 8 A.pp.toNat ∧ WordAt d (A.u + 16#64) 8 A.qv.toNat ∧
      WordAt d (A.u + 24#64) 8 A.gp.toNat ∧ (∃ cap, WordAt d A.lv 8 cap) ∧ WordAt d (A.lv + 8#64) 8 A.lp.toNat ∧ WordAt d (A.lv + 16#64) 8 low.size ∧
      WordAt d A.pp 8 (8 * groups) ∧ (∃ cap, WordAt d A.qv 8 cap) ∧ WordAt d (A.qv + 8#64) 8 A.qp.toNat ∧ WordAt d (A.qv + 16#64) 8 packed.size ∧
      WordAt d A.gp 8 groups ∧ KsAt d A.lp low.toList ∧ PacksAt d A.qp packed ∧ TabAt d ".LCPI687_0" shuffle) ∧
    (NoWrap A.cl 8 ∧ NoWrap A.u 32 ∧ NoWrap A.lv 24 ∧ NoWrap A.pp 8 ∧ NoWrap A.qv 24 ∧ NoWrap A.gp 8) ∧
    0 < groups ∧ low.size = 8 * groups * 2 ^ lo ∧ packed.size = groups * 2 ^ (m - lo) ∧ lo ≤ m
  new _ j i := (dotBase (packed.extract (j / 2 ^ lo * groups) (j / 2 ^ lo * groups + groups))
    (low.extract (j % 2 ^ lo * (8 * groups)) (j % 2 ^ lo * (8 * groups) + 8 * groups))).toBytes.getD i 0

/-- The trampoline. -/
def induceBasisLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce12induce_basiss_00E0E0E0B3A_"

/-- **To prove: the trampoline meets the contract** on `72` bytes of stack (six pushes and `24`), and no claim stops. -/
def InduceBasisRun [Host] : Prop :=
  ∀ k, Placed Closure1Closure0Closure02.code k → ∀ rt S T vt cell A packed low groups m lo Stp, 72 ≤ S →
    (induceBasisJob A packed low groups m lo).ChunksRun rt S T vt cell (Kraken.label! induceBasisLabel) Stp

end

public section

/-! ## The data -/

theorem packs_agree {d d' : DataMem} {a : BitVec 64} {w : Array Weights8} (hr : ∀ p, InRange a (192 * w.size) p → d'.get? p = d.get? p)
    (h : PacksAt d a w) : PacksAt d' a w := by
  have hN := h.1
  simp only [NoWrap] at hN
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hl := packs_length w
  rw [hr _ (by rw [InRange, toNat_add_ofNat_sub a (by omega)]; omega)]; exact h.2 i hi

theorem induceBasis_ok [Kraken.Labels] (A : InduceBasisAt) (packed : Array Weights8) (low : Array K) (groups m lo : Nat) :
    (induceBasisJob A packed low groups m lo).Ok where
  size := show 0 < 24 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨⟨h1, h2, h3, h4, h5, ⟨cap, h6⟩, h7, h8, h9, ⟨cap', h10⟩, h11, h12, h13, h14, h15, t⟩, ⟨n1, n2, n3, n4, n5, n6⟩, hc⟩ := h
    have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
    have R2 := fun p (hp : InRange A.u 32 p) ↦ hr p (.inr (.inl hp))
    have R3 := fun p (hp : InRange A.lv 24 p) ↦ hr p (.inr (.inr (.inl hp)))
    have R4 := fun p (hp : InRange A.pp 8 p) ↦ hr p (.inr (.inr (.inr (.inl hp))))
    have R5 := fun p (hp : InRange A.qv 24 p) ↦ hr p (.inr (.inr (.inr (.inr (.inl hp)))))
    have R6 := fun p (hp : InRange A.gp 8 p) ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
    exact ⟨⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree R2 n2 8 (by decide) h3, word_agree R2 n2 16 (by decide) h4,
      word_agree R2 n2 24 (by decide) h5, ⟨cap, word_agree0 R3 n3 (by decide) h6⟩, word_agree R3 n3 8 (by decide) h7, word_agree R3 n3 16 (by decide) h8,
      word_agree0 R4 n4 (by decide) h9, ⟨cap', word_agree0 R5 n5 (by decide) h10⟩, word_agree R5 n5 8 (by decide) h11, word_agree R5 n5 16 (by decide) h12,
      word_agree0 R6 n6 (by decide) h13, ks_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))) h14,
      packs_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))) h15,
      ⟨bytes_agree (N := 16) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))) (by decide) t.1, t.2⟩⟩,
      ⟨n1, n2, n3, n4, n5, n6⟩, hc⟩

/-- **What a claim reads is mapped.** -/
theorem induceBasis_mapped [Kraken.Labels] {A : InduceBasisAt} {packed : Array Weights8} {low : Array K} {groups m lo : Nat} (d : DataMem)
    (h : (induceBasisJob A packed low groups m lo).ChunkInv d) (q : BitVec 64) (hq : (induceBasisJob A packed low groups m lo).Reads q) :
    (d.get? q).isSome := by
  obtain ⟨⟨h1, h2, h3, h4, h5, ⟨cap, h6⟩, h7, h8, h9, ⟨cap', h10⟩, h11, h12, h13, h14, h15, t⟩, -⟩ := h.src
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · exact chain_mapped h hq
  · exact mapped_word h1 hq
  · exact mapped_words (n := 3) h2 ⟨⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, trivial⟩ hq
  · exact mapped_words (n := 2) h6 ⟨⟨_, h7⟩, ⟨_, h8⟩, trivial⟩ hq
  · exact mapped_word h9 hq
  · exact mapped_words (n := 2) h10 ⟨⟨_, h11⟩, ⟨_, h12⟩, trivial⟩ hq
  · exact mapped_word h13 hq
  · exact mapped_bytes h14.2 (by rw [ks_length]; exact hq)
  · exact mapped_bytes h15.2 (by rw [packs_length]; exact hq)
  · exact mapped_bytes t.1 hq

/-- **The new elements are the model's outputs**, from the model's two tables. -/
theorem induceBasis_new [Kraken.Labels] (A : InduceBasisAt) (m : Nat) (sksVks : Array K) (queries : List Nat) (weights : List E) (d : DataMem) {j : Nat}
    (hj : j < 2 ^ m) (i : Nat) :
    let st := ProverAsm.Model.Whir.Induce.lowHigh m sksVks queries ((queries.length + 7) / 8 * 8)
    (induceBasisJob A (ProverAsm.Model.Whir.Induce.packWeights weights st.2 (m - m / 2) ((queries.length + 7) / 8)) st.1 ((queries.length + 7) / 8) m
      (m / 2)).new d j i = ((ProverAsm.Model.Whir.Induce.induceBasis m sksVks queries weights).getD j 0).toBytes.getD i 0 := by
  intro st
  have h : (ProverAsm.Model.Whir.Induce.induceBasis m sksVks queries weights).getD j 0 =
      dotBase ((ProverAsm.Model.Whir.Induce.packWeights weights st.2 (m - m / 2) ((queries.length + 7) / 8 * 8 / 8)).extract
        (j / 2 ^ (m / 2) * ((queries.length + 7) / 8 * 8 / 8)) (j / 2 ^ (m / 2) * ((queries.length + 7) / 8 * 8 / 8) + (queries.length + 7) / 8 * 8 / 8))
        (st.1.extract (j % 2 ^ (m / 2) * ((queries.length + 7) / 8 * 8)) (j % 2 ^ (m / 2) * ((queries.length + 7) / 8 * 8) + (queries.length + 7) / 8 * 8)) := by
    simp only [ProverAsm.Model.Whir.Induce.induceBasis, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj, dite_true, Option.getD_some]
    rfl
  rw [h, Nat.mul_div_cancel _ (by decide), Nat.mul_comm ((queries.length + 7) / 8) 8]
  rfl

end

end ProverX64V3Clmul.Whir.InduceBasis
