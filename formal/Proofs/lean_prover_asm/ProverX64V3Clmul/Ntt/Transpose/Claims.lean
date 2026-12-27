module

public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: what its claims write

A claim of the job's dispatch is a range of tiles. These are the facts on its bytes that `LocalJob`
(`ProverAsm.Runtime.LocalJob`) asks of a job, and they are arithmetic: no code is run.

- `TCapture.ClaimW`: the output's bytes that a claim writes, its tiles'.
- `TCapture.ClaimR`: the bytes that every claim reads and none writes: the message, the `tls_index` of
  `SCRATCH`, the closure's words and captures.
- `TCapture.claim_apart` (`LocalJob.apart`): a claim writes no byte that a claim on another range writes, nor
  one that any claim reads.
- `TCapture.ClaimQ`: what a claim leaves: no heap block, and its tiles in the output. `ClaimQ.frame`
  (`LocalJob.frame`): it depends on the claim's own bytes only.
- `TCapture.claims_done`: the claims of a tiling leave every tile of the output.

`TlmSpec` is not a `LocalJob`. It is a contract from the entry to the return, for the thread of worker `0`. A
`LocalJob` asks for the closure's code in segments that end at its calls into the C library, with each access in the
claim's bytes, for each worker.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- Every task of a tiling is in one of its claims. -/
theorem _root_.ProverAsm.Runtime.Tiles.cover {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) :
    ∀ i, c ≤ i → i < n → ∃ k ∈ cs, k.start ≤ i ∧ i < k.stop := by
  induction cs generalizing c with
  | nil =>
    intro i h1 h2
    have h' : n ≤ c := h
    omega
  | cons k ks ih =>
    intro i h1 h2
    obtain ⟨hs, -, -, -, ht⟩ := h
    by_cases hi : i < k.stop
    · exact ⟨k, List.mem_cons_self, by omega, hi⟩
    · obtain ⟨k', hk, h3⟩ := ih ht i (by omega) h2
      exact ⟨k', List.mem_cons_of_mem _ hk, h3⟩

namespace TCapture

variable {t : TCapture}

/-- **What claim `c` writes in the output**: the bytes of its tiles. -/
def ClaimW (t : TCapture) (c : Claim) (p : BitVec 64) : Prop :=
  ∃ i, c.start ≤ i ∧ i < c.stop ∧ InRange (t.outAddr i 0) (8 * t.chunk) p

/-- **What every claim reads and none writes**, the job's environment at `a`: the message, the `tls_index` of
`SCRATCH`, the closure's words and captures. -/
def ClaimR [Kraken.Labels] (t : TCapture) (a p : BitVec 64) : Prop :=
  ∃ r ∈ (tlmRegions t a).tail, InRange r.1 r.2 p

/-- **What claim `c` leaves**: no heap block kept, and its tiles in the output, made from the message in `d0`. -/
def ClaimQ (t : TCapture) (d0 : DataMem) (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  bs = [] ∧ ∀ i, c.start ≤ i → i < c.stop → ∀ j < t.chunk, BytesAt d (t.outAddr i j) (t.tileBytes d0 i j)

/-- A word of a tile is 8 bytes. -/
theorem length_tileBytes {d : DataMem} {i j : Nat} : (t.tileBytes d i j).length = 8 := by
  unfold tileBytes
  split
  · simp
  · simp [bytesOf]

/-! ## The tiles in the output -/

/-- A tile of the job ends in the output. -/
theorem tile_le_out (hg : t.Geometry) {i : Nat} (hi : i < t.tiles) : (i + 1) * t.chunk ≤ t.outLen := by
  obtain ⟨-, -, hm, hc, ho, -⟩ := hg
  have h1 : t.rows / t.tileRows * t.tileRows = t.rows := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
  have h2 : i + 1 ≤ t.rows / t.tileRows := hi
  have h3 : (i + 1) * t.tileRows ≤ t.rows := Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.le_of_eq h1)
  rw [hc, ho, ← Nat.mul_assoc, Nat.mul_comm t.rowWords]
  exact Nat.mul_le_mul_right _ h3

/-- **A byte of tile `i`, by its offset in the output.** -/
theorem tile_iff (hg : t.Geometry) (hnw : NoWrap t.out (8 * t.outLen)) {i : Nat} (hi : i < t.tiles) {p : BitVec 64} :
    InRange (t.outAddr i 0) (8 * t.chunk) p ↔
      i * (8 * t.chunk) ≤ (p - t.out).toNat ∧ (p - t.out).toNat < (i + 1) * (8 * t.chunk) := by
  have hle := Nat.mul_le_mul_left 8 (tile_le_out hg hi)
  have hnw' : t.out.toNat + 8 * t.outLen ≤ 2 ^ 64 := hnw
  have e0 : 8 * (i * t.chunk + 0) = i * (8 * t.chunk) := by rw [Nat.add_zero, Nat.mul_left_comm]
  have e1 : 8 * ((i + 1) * t.chunk) = i * (8 * t.chunk) + 8 * t.chunk := by
    rw [Nat.mul_left_comm, Nat.add_mul, Nat.one_mul]
  have e2 : (i + 1) * (8 * t.chunk) = i * (8 * t.chunk) + 8 * t.chunk := by rw [Nat.add_mul, Nat.one_mul]
  unfold InRange outAddr
  rw [e0, e2]
  rw [e1] at hle
  obtain ⟨J, hJ⟩ : ∃ J, J = i * (8 * t.chunk) := ⟨_, rfl⟩
  rw [← hJ] at hle ⊢
  have h1 := p.isLt
  have h2 := t.out.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A tile of the job is in the output. -/
theorem tile_out (hg : t.Geometry) (hnw : NoWrap t.out (8 * t.outLen)) {i : Nat} (hi : i < t.tiles) {p : BitVec 64}
    (hp : InRange (t.outAddr i 0) (8 * t.chunk) p) : InRange t.out (8 * t.outLen) p := by
  have h1 := ((tile_iff hg hnw hi).mp hp).2
  have h2 := Nat.mul_le_mul_left 8 (tile_le_out hg hi)
  rw [Nat.mul_left_comm] at h2
  exact Nat.lt_of_lt_of_le h1 h2

/-- **Two tiles have no byte in common.** -/
theorem tile_ne (hg : t.Geometry) (hnw : NoWrap t.out (8 * t.outLen)) {i j : Nat} (hi : i < t.tiles)
    (hj : j < t.tiles) (hij : i < j) {p : BitVec 64} (h1 : InRange (t.outAddr i 0) (8 * t.chunk) p)
    (h2 : InRange (t.outAddr j 0) (8 * t.chunk) p) : False := by
  have a1 := ((tile_iff hg hnw hi).mp h1).2
  have a2 := ((tile_iff hg hnw hj).mp h2).1
  have a3 : (i + 1) * (8 * t.chunk) ≤ j * (8 * t.chunk) := Nat.mul_le_mul_right _ hij
  omega

/-- Word `j` of a tile is in it. -/
theorem word_tile {i j : Nat} (hj : j < t.chunk) {k : Nat} (hk : k < 8) :
    InRange (t.outAddr i 0) (8 * t.chunk) (t.outAddr i j + BitVec.ofNat 64 k) := by
  have e : t.outAddr i j + BitVec.ofNat 64 k = t.outAddr i 0 + BitVec.ofNat 64 (8 * j + k) := by
    unfold outAddr
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 8 * (i * t.chunk + j) + k = 8 * (i * t.chunk + 0) + (8 * j + k) by omega]
  rw [e]
  exact ProverAsm.Runtime.inRange_add (by omega)

/-! ## The claims -/

section
variable {T : Nat} {c c' : Claim} {p : BitVec 64}

/-- A claim writes in the output. -/
theorem claim_out (hg : t.Geometry) (hnw : NoWrap t.out (8 * t.outLen)) (hc : ClaimOf T t.tiles c)
    (hp : t.ClaimW c p) : InRange t.out (8 * t.outLen) p := by
  obtain ⟨i, -, h2, h⟩ := hp
  exact tile_out hg hnw (Nat.lt_of_lt_of_le h2 hc.2.1) h

/-- **Claims on ranges apart write no byte in common.** -/
theorem claim_disjoint (hg : t.Geometry) (hnw : NoWrap t.out (8 * t.outLen)) (hc : ClaimOf T t.tiles c)
    (hc' : ClaimOf T t.tiles c') (ha : RangesApart c c') (hp : t.ClaimW c p) : ¬ t.ClaimW c' p := by
  rintro ⟨j, k1, k2, h'⟩
  obtain ⟨i, h1, h2, h⟩ := hp
  have hi : i < t.tiles := Nat.lt_of_lt_of_le h2 hc.2.1
  have hj : j < t.tiles := Nat.lt_of_lt_of_le k2 hc'.2.1
  rcases ha with ha | ha
  · exact tile_ne hg hnw hi hj (by omega) h h'
  · exact tile_ne hg hnw hj hi (by omega) h' h

/-- **A claim writes no byte that a claim reads**: the output is apart from the other regions (`TlmPre`'s clauses). -/
theorem claim_reads [Kraken.Labels] {a : BitVec 64} (hg : t.Geometry) (hnw : ∀ r ∈ tlmRegions t a, NoWrap r.1 r.2)
    (hap : ∀ r ∈ (tlmRegions t a).tail, Apart t.out (8 * t.outLen) r.1 r.2) (hc : ClaimOf T t.tiles c)
    (hp : t.ClaimW c p) : ¬ t.ClaimR a p := by
  rintro ⟨r, hr, h⟩
  have h0 : NoWrap t.out (8 * t.outLen) := hnw (t.out, 8 * t.outLen) List.mem_cons_self
  exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' h0 (hnw r (List.mem_of_mem_tail hr)) (hap r hr)
    (claim_out hg h0 hc hp) h

/-- **The claims share nothing that one of them writes** (`LocalJob.apart`). -/
theorem claim_apart [Kraken.Labels] {a : BitVec 64} (hg : t.Geometry) (hnw : ∀ r ∈ tlmRegions t a, NoWrap r.1 r.2)
    (hap : ∀ r ∈ (tlmRegions t a).tail, Apart t.out (8 * t.outLen) r.1 r.2) (hc : ClaimOf T t.tiles c)
    (hc' : ClaimOf T t.tiles c') (ha : RangesApart c c') (hp : t.ClaimW c p) :
    ¬ t.ClaimW c' p ∧ ¬ t.ClaimR a p :=
  ⟨claim_disjoint hg (hnw (t.out, 8 * t.outLen) List.mem_cons_self) hc hc' ha hp, claim_reads hg hnw hap hc hp⟩

end

/-- **What a claim leaves depends on its own bytes only** (`LocalJob.frame`). -/
theorem ClaimQ.frame {d0 d d' : DataMem} {c : Claim} {bs : List (BitVec 64 × Nat)} (h : t.ClaimQ d0 c bs d)
    (hd : ∀ q, t.ClaimW c q → d'.get? q = d.get? q) : t.ClaimQ d0 c bs d' :=
  ⟨h.1, fun i h1 h2 j hj k hk => by
    have hk8 : k < 8 := by rwa [length_tileBytes] at hk
    exact (hd (t.outAddr i j + BitVec.ofNat 64 k) ⟨i, h1, h2, word_tile hj hk8⟩).trans (h.2 i h1 h2 j hj k hk)⟩

/-- **The claims of a tiling leave every tile of the output.** -/
theorem claims_done {T : Nat} {cs : List Claim} {gs : Claim → List (BitVec 64 × Nat)} {d0 d : DataMem}
    (hcs : Tiles T 0 t.tiles cs) (h : ∀ c ∈ cs, t.ClaimQ d0 c (gs c) d) :
    ∀ i < t.tiles, ∀ j < t.chunk, BytesAt d (t.outAddr i j) (t.tileBytes d0 i j) := fun i hi j hj => by
  obtain ⟨c, hc, h1, h2⟩ := hcs.cover i (Nat.zero_le i) hi
  exact (h c hc).2 i h1 h2 j hj

end TCapture

end

#guard_axioms TCapture.claim_apart
#guard_axioms TCapture.ClaimQ.frame
#guard_axioms TCapture.claims_done

end ProverX64V3Clmul.Ntt.Transpose
