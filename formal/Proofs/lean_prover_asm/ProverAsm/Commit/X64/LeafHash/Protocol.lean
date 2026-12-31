module

public import ProverAsm.Commit.X64.Absorb.ABuilder
public import ProverAsm.Model.Keccak.Contract
public import ProverAsm.Model.Merkle.Leaf
import ProverAsm.Heavy

/-!
# The two paths of `LeafHasher::hash` give the protocol's leaf digests

`LeafHasher::new(row_bytes, data_bytes, leaf_bytes)` (`crates/prover/pcs/src/merkle.rs`) absorbs the leaf's whole blocks of
leading zeros once (`zero_prefix_state`) and hashes from there each row's image: the row itself (`Direct`), or the row's last
bytes zero-extended or cut in a staging tile (`Staged`). The protocol's leaf of a row is `zeros(leaf_bytes - row_bytes) ‖ row`
(`leafOf`), and its digest the Keccak-256 of that leaf (`protocolDigests`).

- **`leafDigests_new`**: the hasher that `new` makes hashes `n` rows to the protocol's digests, `Direct` or `Staged`, when only
  each row's last `data_bytes` bytes may be nonzero (`RowsPadded`). A `Staged` hasher whose image is shorter than the row cuts
  the row's first bytes: that is the leading row padding the staged path omits, and these bytes are zeros by `RowsPadded`.
- **`leafDigests_same`**: two hashers of one leaf size, each with its rows, give the same digests where the two rows of each leaf
  make the same protocol leaf; one may be `Direct` and the other `Staged` (the example below).
- **`leaf_hash_protocol`**: `LeafHasher::hash`'s contract on the hasher that `new` makes (`LeafHasherAt` of
  `Contract.Commit.Merkle`, what `MerkleBuilder::new` leaves in the builder) writes the protocol's digests.

**Open at the caller**: `leaf_hash_protocol` asks at the call, besides `LeafHashPre`, the builder's hasher in memory and
`RowsPadded` of the rows' bytes. No theorem here shows them at a real call of `LeafHasher::hash`.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Keccak
open ProverAsm.Model.Keccak.Sponge (zeroPrefixState zeroPrefixState_eq)

@[expose] public section

/-- **The protocol's leaf of a row**: `zeros(leafBytes - rowBytes) ‖ row`. -/
def leafOf (rowBytes leafBytes : Nat) (row : List UInt8) : List UInt8 := List.replicate (leafBytes - rowBytes) 0 ++ row

/-- **The protocol's digests of `n` rows of `rowBytes`**: the 32 bytes of the Keccak-256 of each row's leaf, in order. -/
def protocolDigests (rowBytes leafBytes : Nat) (rows : List UInt8) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i ↦ digestBytes (keccak256 (leafOf rowBytes leafBytes (chunk rows rowBytes i)))

/-- **Only the last `dataBytes` bytes of each of the `n` rows may be nonzero**: the row's first `rowBytes - dataBytes`
bytes, its padding, are zeros. -/
def RowsPadded (rowBytes dataBytes : Nat) (rows : List UInt8) (n : Nat) : Prop :=
  ∀ i < n, (chunk rows rowBytes i).take (rowBytes - dataBytes) = List.replicate (rowBytes - dataBytes) 0

end

public section

/-- Row `i < n` of `n` rows of `rowBytes` has `rowBytes` bytes. -/
theorem length_row {rows : List UInt8} {rowBytes n i : Nat} (hlen : rows.length = n * rowBytes) (hi : i < n) :
    (chunk rows rowBytes i).length = rowBytes := by
  have h : i * rowBytes + rowBytes ≤ n * rowBytes := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  simp only [chunk, List.length_take, List.length_drop, hlen]
  omega

/-- **One row's digest, as `LeafHasher::hash` writes it**, is the model hasher's: `Staged` when the image is not the row. -/
theorem spongeFrom_leafImage (h : ProverAsm.Model.Merkle.LeafHasher) (row : List UInt8) :
    spongeFrom (zeroPrefixState h.zeroBlocks) (leafImage (decide (h.image ≠ h.rowBytes)) h.rowBytes h.image row) =
      h.hash keccakF1600 row := by
  rw [zeroPrefixState_eq]
  unfold ProverAsm.Model.Merkle.LeafHasher.hash ProverAsm.Model.Merkle.LeafHasher.imageOf leafImage
  by_cases hs : h.image = h.rowBytes
  · rw [ite_eq_left hs, decide_eq_false (fun h' ↦ h' hs)]
    rfl
  · rw [ite_eq_right hs, decide_eq_true hs]
    rfl

/-- **The hasher that `LeafHasher::new` makes hashes the rows to the protocol's digests**, on its `Direct` path and on its
`Staged` one alike: the zero prefix's state with the row's image is the Keccak-256 of the whole leaf. -/
theorem leafDigests_new {rowBytes dataBytes leafBytes n : Nat} {rows : List UInt8} (hd : dataBytes ≤ rowBytes)
    (hr : rowBytes ≤ leafBytes) (hlen : rows.length = n * rowBytes) (hpad : RowsPadded rowBytes dataBytes rows n) :
    leafDigests (decide ((ProverAsm.Model.Merkle.LeafHasher.new rowBytes dataBytes leafBytes).image ≠ rowBytes)) rowBytes
        (ProverAsm.Model.Merkle.LeafHasher.new rowBytes dataBytes leafBytes).image
        (zeroPrefixState (ProverAsm.Model.Merkle.LeafHasher.new rowBytes dataBytes leafBytes).zeroBlocks) rows n =
      protocolDigests rowBytes leafBytes rows n := by
  unfold leafDigests protocolDigests
  refine List.flatMap_congr fun i hi ↦ congrArg digestBytes ?_
  have hi' : i < n := List.mem_range.1 hi
  have e := spongeFrom_leafImage (ProverAsm.Model.Merkle.LeafHasher.new rowBytes dataBytes leafBytes) (chunk rows rowBytes i)
  refine e.trans ?_
  rw [ProverAsm.Model.Merkle.leafHash_eq keccakF1600 rowBytes dataBytes leafBytes hd hr _ (length_row hlen hi') (hpad i hi')]
  rfl

/-- **Two hashers of one leaf size give the same digests** where the two rows of each leaf make the same protocol leaf.
`LeafHasher::new` chooses `Direct` or `Staged` from the shape, so the two may take different paths. -/
theorem leafDigests_same {r1 d1 r2 d2 leafBytes n : Nat} {rows1 rows2 : List UInt8}
    (hd1 : d1 ≤ r1) (hr1 : r1 ≤ leafBytes) (hl1 : rows1.length = n * r1) (hp1 : RowsPadded r1 d1 rows1 n)
    (hd2 : d2 ≤ r2) (hr2 : r2 ≤ leafBytes) (hl2 : rows2.length = n * r2) (hp2 : RowsPadded r2 d2 rows2 n)
    (hleaf : ∀ i < n, leafOf r1 leafBytes (chunk rows1 r1 i) = leafOf r2 leafBytes (chunk rows2 r2 i)) :
    leafDigests (decide ((ProverAsm.Model.Merkle.LeafHasher.new r1 d1 leafBytes).image ≠ r1)) r1
        (ProverAsm.Model.Merkle.LeafHasher.new r1 d1 leafBytes).image
        (zeroPrefixState (ProverAsm.Model.Merkle.LeafHasher.new r1 d1 leafBytes).zeroBlocks) rows1 n =
      leafDigests (decide ((ProverAsm.Model.Merkle.LeafHasher.new r2 d2 leafBytes).image ≠ r2)) r2
        (ProverAsm.Model.Merkle.LeafHasher.new r2 d2 leafBytes).image
        (zeroPrefixState (ProverAsm.Model.Merkle.LeafHasher.new r2 d2 leafBytes).zeroBlocks) rows2 n := by
  rw [leafDigests_new hd1 hr1 hl1 hp1, leafDigests_new hd2 hr2 hl2 hp2]
  unfold protocolDigests
  exact List.flatMap_congr fun i hi ↦ by rw [hleaf i (List.mem_range.1 hi)]

/-- **A leaf of 16 bytes, both ways**: rows of 16 bytes, their first 8 zero, are hashed `Direct`; rows of 8 bytes `Staged`,
each in a 16-byte image. One leaf, whose two rows make the same protocol leaf: the premises of `leafDigests_same` hold
together, and the two paths give one digest. -/
example :
    (ProverAsm.Model.Merkle.LeafHasher.new 16 8 16).image = 16 ∧ (ProverAsm.Model.Merkle.LeafHasher.new 8 8 16).image ≠ 8 ∧
    leafDigests (decide ((ProverAsm.Model.Merkle.LeafHasher.new 16 8 16).image ≠ 16)) 16
        (ProverAsm.Model.Merkle.LeafHasher.new 16 8 16).image
        (zeroPrefixState (ProverAsm.Model.Merkle.LeafHasher.new 16 8 16).zeroBlocks) (List.replicate 8 0 ++ List.replicate 8 7) 1 =
      leafDigests (decide ((ProverAsm.Model.Merkle.LeafHasher.new 8 8 16).image ≠ 8)) 8
        (ProverAsm.Model.Merkle.LeafHasher.new 8 8 16).image
        (zeroPrefixState (ProverAsm.Model.Merkle.LeafHasher.new 8 8 16).zeroBlocks) (List.replicate 8 7) 1 :=
  ⟨by decide, by decide, leafDigests_same (by decide) (by decide) (by decide) (fun i hi ↦ by obtain rfl : i = 0 := (by omega); decide)
    (by decide) (by decide) (by decide) (fun i hi ↦ by obtain rfl : i = 0 := (by omega); decide)
    (fun i hi ↦ by obtain rfl : i = 0 := (by omega); decide)⟩

/-- **`LeafHasher::hash`'s contract on the hasher that `new` makes writes the protocol's digests.** At the call: `LeafHashPre`,
the hasher at RDI that `LeafHasher::new(rowBytes, dataBytes, leafBytes)` makes (`LeafHasherAt` of `Contract.Commit.Merkle`,
its state the zero prefix's), `rowBytes` per row, and the rows' padding zero (`RowsPadded`). At the return: the protocol's
digests at RCX, and `LeafHashPost`'s frame. -/
theorem leaf_hash_protocol [Host] {rt : ProverAsm.Runtime.Runtime} {S rowBytes dataBytes leafBytes : Nat} (hs : LeafHashSpec rt S) (hd : dataBytes ≤ rowBytes)
    (hr : rowBytes ≤ leafBytes) :
    Spec (Kraken.label! leafHashSym)
      (fun m ↦ LeafHashPre rt S m ∧
        ProverAsm.Contract.Commit.Merkle.LeafHasherAt m.dmem (reg m .rdi)
          (ProverAsm.Model.Merkle.LeafHasher.new rowBytes dataBytes leafBytes) ∧
        (reg m .rdx).toNat = (reg m .r8).toNat * rowBytes ∧
        RowsPadded rowBytes dataBytes (bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) (reg m .r8).toNat)
      (fun m m' ↦ BytesAt m'.dmem (reg m .rcx)
          (protocolDigests rowBytes leafBytes (bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) (reg m .r8).toNat) ∧
        FrameDf (leafHashStack S) (InRange (reg m .rcx) (32 * (reg m .r8).toNat)) m m') := fun m ⟨hp, hl, hlen, hpad⟩ ↦
  (hs m hp).mono fun _ ⟨h1, h2, hpost, hf⟩ ↦ by
    obtain ⟨hs1, hst⟩ := ProverAsm.Commit.X64.Absorb.leafHasherAt_stmt hl
    have hb := hpost _ _ _ hs1
    have e : (ProverAsm.Model.Merkle.LeafHasher.new rowBytes dataBytes leafBytes).rowBytes = rowBytes := rfl
    rw [e] at hb hst
    rw [hst, ProverAsm.Commit.X64.Absorb.lanesOf_stateBytes, ← zeroPrefixState_eq] at hb
    refine ⟨h1, h2, ?_, hf⟩
    rwa [leafDigests_new hd hr (by rw [ProverAsm.Commit.X64.length_bytesOf', hlen]) hpad] at hb

end

#guard_axioms leafDigests_new
#guard_axioms leafDigests_same
#guard_axioms leaf_hash_protocol

end ProverAsm.Commit.X64.LeafHash
