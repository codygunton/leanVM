module

public import ProverX64V3Clmul.BitFold.Call

/-!
# `BitFold::new`, x86v3clmul: what the cuts carry

- `RtNow c σ' blocks d`: the runtime at `σ'` in `d`, its memory heapish, the function's live blocks
  `blocks` before the caller's, each handed out from the entry;
- `TabsAt c T j d`: tables `0` to `j - 1` in the tables' block `T`, as `bitFoldNew` has them;
- `NibsAt c N e d`: nibble entries `0` to `e - 1` in the nibble block `N`;
- `Rows c`: `n_chunks` is one of `chunkCounts`, eight weights to a byte.

A leaf or a call writes some bytes `R` (`SameOutside`); if none of them is the runtime's or a GOT
slot's (`ByteSafe`), `RtNow` holds after it (`RtNow.keep`), and bytes outside `R` keep their values
(`bytesAt_keep`). The frame, the result and the live blocks are such bytes (`safe_frame`,
`safe_out`, `safe_live`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off UsizeAt)
open LeanVM.Parameters

@[expose] public section

/-- A row is `n_chunks` bytes, one of `chunkCounts`, eight weights each. -/
def Rows (c : Call) : Prop := c.len = 8 * c.nc ∧ c.nc ∈ chunkCounts

/-- The runtime at `σ'` in `d`: its state, its memory heapish, the function's live blocks `blocks`
before the caller's, each handed out from the entry. -/
structure RtNow [Kraken.Labels] (c : Call) (σ' : RtState) (blocks : List (BitVec 64 × Nat))
    (d : MachineData) : Prop where
  at' : RtAt c.rt σ' d.dmem
  own : ∀ p, σ'.own p → Heapish c p
  threads : SameThreads c.σ σ'
  live : σ'.live = blocks ++ c.σ.live
  handed : ∀ b ∈ blocks, Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b.1 b.2

/-- Tables `0` to `j - 1` in the tables' block `T`, as `bitFoldNew` has them. -/
def TabsAt (c : Call) (T : BitVec 64) (j : Nat) (d : DataMem) : Prop :=
  ∀ j' < j, ∀ v < 259, BytesAt d (off T (tableBytes * j' + 24 * v)) (E.toBytes (c.bf.tables j' v))

/-- Nibble entries `0` to `e - 1` in the nibble block `N`, as `bitFoldNew` has them. -/
def NibsAt (c : Call) (N : BitVec 64) (e : Nat) (d : DataMem) : Prop :=
  ∀ e' < e, ∀ h < 2, ∀ i < 32, d.get? (off N (entryBytes * e' + 32 * h + i)) = some (c.bf.nibbles e' h i)

end

public section

/-! ## Keeping bytes -/

theorem bytesAt_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hR : ∀ i < bs.length, ¬R (a + BitVec.ofNat 64 i)) : BytesAt d' a bs := fun i hi =>
  (hs _ (hR i hi)).trans (h i hi)

variable [Kraken.Labels]

/-- **The runtime after writes it allows**: none of the bytes written is the runtime's or a GOT
slot's. -/
theorem RtNow.keep {c : Call} {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (h : RtNow c σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ByteSafe σ' a) : RtNow c σ' bl d' := by
  obtain ⟨⟨hinv, ⟨hla1, hla2, hla3⟩, ⟨hg1, hg2⟩⟩, hown, hth, hlive, hhand⟩ := h
  refine ⟨⟨c.rt.inv_frame σ' _ _ hinv fun p hp => hs p fun hr => (hR p hr).1 hp,
    ⟨hla1, hla2, fun b hb => ⟨mapped_kept hk (hla3 b hb).1, (hla3 b hb).2⟩⟩,
    ⟨fun l hl => ⟨⟨mapped_kept hk (hg1 l hl).1.1, ?_⟩, (hg1 l hl).2⟩, hg2⟩⟩, hown, hth, hlive,
    fun b hb => ⟨mapped_kept hk (hhand b hb).1, (hhand b hb).2⟩⟩
  rw [← (hg1 l hl).1.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [hs _ fun hr => (hR _ hr).2 ⟨l, hl, i, by simpa using hi, rfl⟩]

omit [Kraken.Labels] in
/-- A byte of a clean region is none of the runtime's while its memory is heapish. -/
theorem not_own_clean {c : Call} {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) {i : Nat} (hi : i < n) :
    ¬σ'.own (b + BitVec.ofNat 64 i) := fun h => by
  rcases hown _ h with h | h
  · exact hc.2.2 i hi (.inl h)
  · have := hc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- The frame's bytes are safe. -/
theorem safe_frame {c : Call} (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p)
    {i : Nat} (hi : i < frameSize + 8) : ByteSafe σ' (c.base + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.frame_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  have hnw := (he.got.1 l hl).2.1
  unfold NoWrap at hnw
  refine he.gotOff l hl j hj ?_
  rw [← he']
  unfold scratchRet
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), h4]
  omega

/-- The result's bytes are safe. -/
theorem safe_out {c : Call} (he : Entry c) {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p)
    {i : Nat} (hi : i < outBytes) : ByteSafe σ' (c.out + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.out_clean hi, fun ⟨l, hl, j, hj, he'⟩ => ?_⟩
  refine he.outGot l hl j hj ?_
  rw [← he']
  exact inRange_of_lt _ hi

end

end ProverX64V3Clmul.BitFold
