module

public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverAsm.Contract.Commit.Merkle

/-!
# Checks of the Merkle builder at a stop

The builder's ghosts are read off its 328 bytes (`bviewOf`): the model's state `st` (its leaf count, cut, leaf hasher, the
batch width the row gives, its nodes, its counters), the nodes' buffer `np`, the counters' boxes `up` and `ups`, the
flags `fp`. Each written-or-not node from the cut up is chosen written, with the digest its slot holds (`nodeAt`).

- `builderAtB` (`builderAt_of`): `BuilderAt d p lanes v.st v.np v.up v.ups v.fp`.
- `leafOkB` (`leafOk_of`): `LeafOk st.leaves`. `nodesBoundB` (`nodesBound_of`): `NodesBound st`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Merkle (LeafHasher Builder flatStart zeroPrefix)
open ProverAsm.Contract.Commit.Merkle (BuilderAt LeafHasherAt LeafOk NodesBound stateBytes unitCount builderRegions)
open ProverAsm.Statement.Commit (UsizeAt VecAt off)

@[expose] public section

/-- The 4 words at `a`, a digest. -/
def digestAt (s : Stop) (a : BitVec 64) : Digest256 := Vector.ofFn fun i : Fin 4 ↦ wordOf s a i

/-- The 25 words at `a`, a Keccak state. -/
def keccakStateAt (s : Stop) (a : BitVec 64) : KeccakState := Vector.ofFn fun i : Fin 25 ↦ wordOf s a i

/-- The number of zero blocks whose prefix state is `st`, if at most `64`. -/
def zeroBlocksOf (st : KeccakState) : Nat := ((List.range 65).find? fun n ↦ zeroPrefix keccakF1600 n == st).getD 0

/-- The `LeafHasher` at `p`: its tag at `0` (`Direct` `0`, `Staged` `1`), `row_bytes` at `8`, `Staged`'s image at `16`, the
zero-prefix state at `16` or `24`. -/
def leafOf (s : Stop) (p : BitVec 64) : LeafHasher :=
  let rb := wordVal s (off p 8) 8
  if wordVal s p 8 = 0 then ⟨rb, rb, zeroBlocksOf (keccakStateAt s (off p 16))⟩
  else ⟨rb, wordVal s (off p 16) 8, zeroBlocksOf (keccakStateAt s (off p 24))⟩

/-- The slot of node `i` of level `j` in the nodes' buffer `np` of a tree of `N` leaves cut at `cut`. -/
def nodeSlot (np : BitVec 64) (N cut j i : Nat) : BitVec 64 := off np (32 * (flatStart N j - flatStart N cut + i))

/-- **The builder's ghosts at a stop.** -/
structure BView where
  st : Builder
  np : BitVec 64
  up : BitVec 64
  ups : List (BitVec 64)
  fp : Option (BitVec 64 × Nat)

/-- The counters' boxes the check reads at most: a tree's levels. -/
def upsBound : Nat := 64

/-- **The builder's ghosts as its 328 bytes at `p` hold them**, `lanes` the batch width: every node from the cut up
written, with its slot's digest. -/
def bviewOf (s : Stop) (p : BitVec 64) (lanes : Nat) : BView :=
  let N := wordVal s (off p 256) 8
  let cut := wordVal s (off p 264) 8
  let np := BitVec.ofNat 64 (wordVal s (off p 232) 8)
  let up := BitVec.ofNat 64 (wordVal s (off p 272) 8)
  let ups := (List.range (min (wordVal s (off p 280) 8) upsBound)).map fun j ↦
    BitVec.ofNat 64 (wordVal s (off up (16 * j)) 8)
  let nodes (j i : Nat) : Option Digest256 :=
    if cut ≤ j ∧ j ≤ Nat.log2 N ∧ i < N >>> j then some (digestAt s (nodeSlot np N cut j i)) else none
  let units (j u : Nat) : Nat := wordVal s (off (ups.getD j 0) (8 * u)) 8
  let fp := if wordVal s (off p 304) 4 = 0 then
      some (BitVec.ofNat 64 (wordVal s (off p 288) 8), wordVal s (off p 296) 8) else none
  ⟨⟨N, cut, leafOf s p, lanes, nodes, units⟩, np, up, ups, fp⟩

/-- `LeafHasherAt d p h` at the stop. -/
def leafHasherAtB (s : Stop) (p : BitVec 64) (h : LeafHasher) : Bool :=
  let state := stateBytes (zeroPrefix keccakF1600 h.zeroBlocks)
  usizeAtB s (off p 8) h.rowBytes &&
    if h.image = h.rowBytes then usizeAtB s p 0 && bytesB s (off p 16) state
    else usizeAtB s p 1 && usizeAtB s (off p 16) h.image && bytesB s (off p 24) state

/-- **`BuilderAt d p lanes st np up ups fp`** at the stop, for the ghosts `v`. -/
def builderAtB (s : Stop) (p : BitVec 64) (lanes : Nat) (v : BView) : Bool :=
  let st := v.st
  let N := st.numLeaves
  let len := (2 * N) >>> st.cut - 1
  decide (st.lanes = lanes) && decide (N = 2 ^ Nat.log2 N) && decide (Nat.log2 N ≤ 62) &&
    decide (st.cut ≤ Nat.log2 N) && leafHasherAtB s p st.leaves &&
    vecAtB s (off p 224) v.np len && usizeAtB s (off p 248) v.np.toNat && usizeAtB s (off p 256) N &&
    usizeAtB s (off p 264) st.cut && usizeAtB s (off p 312) N && usizeAtB s (off p 320) st.cut &&
    noWrapB v.np (32 * len) && mappedAtB s v.np (32 * len) &&
    (List.range (Nat.log2 N + 1)).all (fun j ↦ (List.range (st.width j)).all fun i ↦
      match st.nodes j i with
      | some d => bytesB s (nodeSlot v.np N st.cut j i) (digestBytes d)
      | none => true) &&
    usizeAtB s (off p 272) v.up.toNat && usizeAtB s (off p 280) v.ups.length &&
    decide (v.ups.length = Nat.log2 N + 1) &&
    (List.range v.ups.length).all (fun j ↦
      usizeAtB s (off v.up (16 * j)) (v.ups.getD j 0).toNat && usizeAtB s (off v.up (16 * j + 8)) (unitCount st j) &&
        (List.range (unitCount st j)).all fun u ↦ usizeAtB s (off (v.ups.getD j 0) (8 * u)) (st.units j u)) &&
    match v.fp with
    | none => wordAtB s (off p 304) 4 3
    | some (f, n) => wordAtB s (off p 304) 4 0 && usizeAtB s (off p 288) f.toNat && usizeAtB s (off p 296) n &&
        mappedAtB s f n

/-- The builder's buffers that are not empty are live blocks of the stop's `σ`. -/
def builderLiveB (R : Rec) (s : Stop) (p : BitVec 64) (v : BView) : Bool :=
  (builderRegions p v.np v.up v.ups v.fp v.st).tail.all fun r ↦ !decide (0 < r.2) || decide (r ∈ (s.σ R).live)

/-- `LeafOk h`. -/
def leafOkB (h : LeafHasher) : Bool :=
  decide (0 < h.rowBytes ∧ 0 < h.image ∧
    (h.image ≠ h.rowBytes → h.image ≤ ProverAsm.Statement.Keccak.stageTileBytes ∧
      ProverAsm.Statement.Keccak.stageTileBytes * h.rowBytes < 2 ^ 64))

/-- `NodesBound st`. -/
def nodesBoundB (st : Builder) : Bool := decide (32 * ((2 * st.numLeaves) >>> st.cut - 1) < 2 ^ 63)

end

public section

theorem leafHasherAt_of {s : Stop} {p : BitVec 64} {h : LeafHasher} (hc : leafHasherAtB s p h = true) :
    LeafHasherAt s.data.dmem p h := by
  unfold leafHasherAtB at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  refine ⟨usizeAt_of h1, ?_⟩
  split at h2
  · rename_i he; simp only [he, ↓reduceIte]; simp only [Bool.and_eq_true] at h2; exact ⟨usizeAt_of h2.1, bytes_of h2.2⟩
  · rename_i he; simp only [he, ↓reduceIte]; simp only [Bool.and_eq_true] at h2
    exact ⟨usizeAt_of h2.1.1, usizeAt_of h2.1.2, bytes_of h2.2⟩

theorem getElem_eq_getD {l : List (BitVec 64)} {j : Nat} (h : j < l.length) : l[j] = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **`builderAtB` gives `BuilderAt`.** -/
theorem builderAt_of {s : Stop} {p : BitVec 64} {lanes : Nat} {v : BView} (h : builderAtB s p lanes v = true) :
    BuilderAt s.data.dmem p lanes v.st v.np v.up v.ups v.fp := by
  unfold builderAtB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hN⟩, hk⟩, hc⟩, hlh⟩, hv⟩, hnp⟩, hN1⟩, hc1⟩, hN2⟩, hc2⟩, hw⟩, hm⟩, hnodes⟩, hup⟩,
    hlen⟩, hlen'⟩, hups⟩, hfp⟩ := h
  refine ⟨hl, ⟨_, hN, hk⟩, hc, leafHasherAt_of hlh, vecAt_of hv, usizeAt_of hnp, usizeAt_of hN1, usizeAt_of hc1,
    usizeAt_of hN2, usizeAt_of hc2, noWrap_of hw, mappedAt_of hm, ?_, usizeAt_of hup, usizeAt_of hlen, hlen', ?_, ?_⟩
  · intro j i d _ hj hi hd
    have := hnodes j (by omega) i hi
    rw [hd] at this
    exact bytes_of this
  · intro j hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hups j hj
    rw [getElem_eq_getD hj]
    exact ⟨usizeAt_of h1, usizeAt_of h2, fun u hu ↦ usizeAt_of (h3 u hu)⟩
  · revert hfp
    cases v.fp with
    | none => exact wordAt_of
    | some fn =>
      obtain ⟨f, n⟩ := fn
      intro hfp
      simp only [Bool.and_eq_true] at hfp
      exact ⟨wordAt_of hfp.1.1.1, usizeAt_of hfp.1.1.2, usizeAt_of hfp.1.2, mappedAt_of hfp.2⟩

theorem builderLive_of {R : Rec} {s : Stop} {p : BitVec 64} {v : BView} (h : builderLiveB R s p v = true) :
    ∀ r ∈ (builderRegions p v.np v.up v.ups v.fp v.st).tail, 0 < r.2 → r ∈ (s.σ R).live := by
  intro r hr hp
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  exact this.resolve_left (not_not.mpr hp)

theorem leafOk_of {h : LeafHasher} (hc : leafOkB h = true) : LeafOk h := by
  unfold LeafOk; exact of_decide_eq_true hc

theorem nodesBound_of {st : Builder} (hc : nodesBoundB st = true) : NodesBound st := by
  unfold NodesBound; exact of_decide_eq_true hc

end

end ProverX64V3Clmul.Runtime.RealRun
