module

public import ProverX64V3Clmul.Runtime.RealRun.SpecFast
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverAsm.Contract.Commit.Merkle
public import ProverX64V3Clmul.Runtime.RealRun.Alloc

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
open ProverAsm.Contract.Commit.Merkle (BuilderAt LeafHasherAt LeafOk NodesBound FlagsAt stateBytes unitCount builderRegions)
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

/-- The counters of level `j`, `ups` the levels' boxes and `N` the leaf count: unit `u`'s count, `0` beyond the level's
units. -/
def unitsOf (s : Stop) (ups : List (BitVec 64)) (N j u : Nat) : Nat :=
  if j < ups.length ∧ u < (N >>> j + ProverAsm.Model.Merkle.unitNodes - 1) / ProverAsm.Model.Merkle.unitNodes then
    wordVal s (off (ups.getD j 0) (8 * u)) 8
  else 0

/-- The levels' counter boxes of the builder at `p`. -/
def upsOf (s : Stop) (p : BitVec 64) : List (BitVec 64) :=
  (List.range (min (wordVal s (off p 280) 8) upsBound)).map fun j ↦
    BitVec.ofNat 64 (wordVal s (off (BitVec.ofNat 64 (wordVal s (off p 272) 8)) (16 * j)) 8)

/-- The builder's leaf count, cut and nodes' buffer. -/
def numLeavesOf (s : Stop) (p : BitVec 64) : Nat := wordVal s (off p 256) 8

def cutOf (s : Stop) (p : BitVec 64) : Nat := wordVal s (off p 264) 8

def npOf (s : Stop) (p : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s (off p 232) 8)

/-- Every node from the cut up written, with its slot's digest. -/
def nodesOf (s : Stop) (p : BitVec 64) (j i : Nat) : Option Digest256 :=
  let N := numLeavesOf s p; let cut := cutOf s p
  if cut ≤ j ∧ j ≤ Nat.log2 N ∧ i < N >>> j then some (digestAt s (nodeSlot (npOf s p) N cut j i)) else none

/-- The flags' buffer and count once initialized (the `Once` word `0`). -/
def fpOf (s : Stop) (p : BitVec 64) : Option (BitVec 64 × Nat) :=
  if wordVal s (off p 304) 4 = 0 then some (BitVec.ofNat 64 (wordVal s (off p 288) 8), wordVal s (off p 296) 8) else none

/-- The model's state the builder at `p` holds. -/
def stOf (s : Stop) (p : BitVec 64) (lanes : Nat) : Builder :=
  ⟨numLeavesOf s p, cutOf s p, leafOf s p, lanes, nodesOf s p, unitsOf s (upsOf s p) (numLeavesOf s p)⟩

/-- **The builder's ghosts as its 328 bytes at `p` hold them**, `lanes` the batch width. -/
def bviewOf (s : Stop) (p : BitVec 64) (lanes : Nat) : BView :=
  ⟨stOf s p lanes, npOf s p, BitVec.ofNat 64 (wordVal s (off p 272) 8), upsOf s p, fpOf s p⟩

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

/-- **`OnceErrnoOk S m w`** at the stop: the GOT slot of `__errno_location` mapped, not wrapping, off the `S` bytes of
scratch stack, apart from the `Once` word at `w`. -/
def onceErrnoOkB [Kraken.Labels] (s : Stop) (S : Nat) (w : BitVec 64) : Bool :=
  let g := gotAddr "__errno_location"
  mappedAtB s g 8 && stackB s S && offStackRangeB s S g 8 && apartB w 4 g 8

/-- **`ClaimOnceVtableAt d`** at the stop: the vtable's `call_mut` slot holds the closure. -/
def claimOnceVtableAtB [Kraken.Labels] (s : Stop) : Bool :=
  let vt := ProverAsm.Runtime.addrOf ProverAsm.Statement.Commit.X64.claimOnceVtableLabel
  wordAtB s (vt + BitVec.ofNat 64 ProverAsm.Statement.Commit.X64.vtableCallMut) 8
      (Kraken.label! ProverAsm.Statement.Commit.X64.claimOnceClosureLabel).toBitVec.toNat &&
    noWrapB vt (ProverAsm.Statement.Commit.X64.vtableCallMut + 8)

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

/-- **`Builder.Stage N lanes fuel level n done st`**, the model's definition step by step, its unbounded quantifiers
bounded: `done` is false from `G` on, and every count of `st` is `0` from `U` on (`stage_of`). A unit of no group
(`r = 0`) fails the check. -/
def stageB (N lanes : Nat) (st : Builder) (U : Nat) : Nat → Nat → Nat → (Nat → Bool) → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, level, n, done, G =>
    if n = N >>> level then
      !done 0 || (List.range (Nat.log2 n + 1)).all fun d ↦ (List.range (n / 2 ^ d)).all fun i ↦
        (st.nodes (level + d) i).isSome
    else
      let ch := Builder.climbHeight lanes n
      let r := Builder.unitAt N lanes level n / Builder.arrive lanes n
      (List.range G).all (fun g ↦ !done g || (List.range (ch + 1)).all fun d ↦
        (List.range ((g + 1) * n / 2 ^ d - g * n / 2 ^ d)).all fun t ↦ (st.nodes (level + d) (g * n / 2 ^ d + t)).isSome) &&
      decide (0 < r) &&
      (List.range (max U (G / r + 1))).all (fun u ↦
        st.units (level + ch) u == Builder.arrive lanes n * Builder.unitCount r done u) &&
      stageB N lanes st U fuel (level + ch) (Builder.unitAt N lanes level n) (Builder.unitDone r done) (G / r + 1)

/-- The blocks the flags at `fp` mark done: flag `g` the byte `1`. -/
def doneOf (s : Stop) (fp : Option (BitVec 64 × Nat)) (g : Nat) : Bool :=
  match fp with
  | none => false
  | some (f, n) => decide (g < n) && wordVal s (off f g) 1 == 1

/-- The flags' bytes for `done`. -/
def flagBytes (n : Nat) (done : Nat → Bool) : List UInt8 := (List.range n).map fun g ↦ if done g then 1 else 0

/-- **`FlagsAt d st fp (doneOf s fp)`** at the stop, for the builder's ghosts `v` (`flagsAt_of`, of `bviewOf`'s). -/
def flagsAtB (s : Stop) (v : BView) : Bool :=
  let st := v.st
  let N := st.numLeaves
  decide (st.cut ≤ 8) &&
    match v.fp with
    | none => (List.range v.ups.length).all fun j ↦
        (List.range ((N >>> j + ProverAsm.Model.Merkle.unitNodes - 1) / ProverAsm.Model.Merkle.unitNodes)).all fun u ↦
          st.units j u == 0
    | some (f, n) =>
      let b := Nat.log2 N - Nat.log2 n
      decide (n * 2 ^ b = N) && decide (st.cut ≤ b) && bytesB s f (flagBytes n (doneOf s v.fp)) &&
        stageB N st.lanes st (N + 1) 64 st.cut (2 ^ (b - st.cut)) (doneOf s v.fp) n

/-- **`Builder.CompleteOk π fuel st level first n`**, the model's definition step by step. -/
def completeOkB (π : KeccakState → KeccakState) : Nat → Builder → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, st, level, first, n =>
    (List.range n).all (fun t ↦ (st.nodes level (first + t)).isSome) &&
    if n = st.width level then true
    else
      let height := Nat.log2 (max (n / st.lanes) 1)
      let st := st.climb π level first n height
      let level := level + height
      let first := first >>> height
      let n := n >>> height
      let unit := min ProverAsm.Model.Merkle.unitNodes (st.width level)
      let count := st.units level (first / unit) + n
      let st := { st with units := fun l u ↦ if l = level ∧ u = first / unit then count else st.units l u }
      decide (count < 2 ^ 64) && (!decide (count = unit) || completeOkB π fuel st level (first - first % unit) unit)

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

theorem completeOk_of {π : KeccakState → KeccakState} :
    ∀ {fuel : Nat} {st : Builder} {level first n : Nat}, completeOkB π fuel st level first n = true →
      Builder.CompleteOk π fuel st level first n
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, st, level, first, n, h => by
    unfold completeOkB at h
    unfold Builder.CompleteOk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨hw, hr⟩ := h
    refine ⟨fun i hi hi' ↦ ?_, ?_⟩
    · have := hw (i - first) (by omega)
      rwa [show first + (i - first) = i by omega] at this
    · split
      · trivial
      · rename_i hn
        simp only [hn, ↓reduceIte] at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hr
        exact ⟨hr.1, fun he ↦ completeOk_of (hr.2.resolve_left (not_not.mpr he))⟩

theorem le_mul_of_div {r G u : Nat} (hr : 0 < r) (hu : G / r + 1 ≤ u) : G ≤ u * r := by
  have h1 := Nat.lt_mul_div_succ G hr
  have h2 := Nat.mul_le_mul_left r hu
  rw [Nat.mul_comm r u] at h2
  omega

theorem unitCount_zero {r G u : Nat} {done : Nat → Bool} (hr : 0 < r) (hG : ∀ g, G ≤ g → done g = false)
    (hu : G / r + 1 ≤ u) : Builder.unitCount r done u = 0 := by
  unfold Builder.unitCount
  rw [List.countP_eq_zero]
  intro t _
  rw [hG _ (by have := le_mul_of_div hr hu; omega)]
  exact Bool.false_ne_true

theorem stage_of {N lanes : Nat} {st : Builder} {U : Nat} (hU : ∀ j u, U ≤ u → st.units j u = 0) :
    ∀ {fuel level n : Nat} {done : Nat → Bool} {G : Nat}, (∀ g, G ≤ g → done g = false) →
      stageB N lanes st U fuel level n done G = true → Builder.Stage N lanes fuel level n done st
  | 0, _, _, _, _, _, h => absurd h Bool.false_ne_true
  | fuel + 1, level, n, done, G, hG, h => by
    unfold stageB at h
    unfold Builder.Stage
    split
    · rename_i hn
      rw [ite_eq_left hn] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
      intro h0 d hd i hi
      exact (h.resolve_left (by rw [h0]; decide)) d (by omega) i hi
    · rename_i hn
      simp only [hn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨hw, hr⟩, hu⟩, hs⟩ := h
      refine ⟨fun g hg d hd i hi hi' ↦ ?_, fun u ↦ ?_, stage_of hU (fun u hu' ↦ ?_) hs⟩
      · have hgG : g < G := by
          by_contra hc; rw [hG g (by omega)] at hg; exact Bool.false_ne_true hg
        have := ((hw g hgG).resolve_left (by rw [hg]; decide)) d (by omega) (i - g * n / 2 ^ d) (by omega)
        rwa [show g * n / 2 ^ d + (i - g * n / 2 ^ d) = i by omega] at this
      · by_cases hlt : u < max U (G / (Builder.unitAt N lanes level n / Builder.arrive lanes n) + 1)
        · exact hu u hlt
        · rw [hU _ u (by omega), unitCount_zero hr hG (by omega), Nat.mul_zero]
      · have := Builder.unitDone_false (r := Builder.unitAt N lanes level n / Builder.arrive lanes n) (done := done)
          (g := u * (Builder.unitAt N lanes level n / Builder.arrive lanes n)) hr
          (hG _ (le_mul_of_div hr (by omega)))
        rwa [Nat.mul_div_cancel _ hr] at this

theorem bview_units (s : Stop) (p : BitVec 64) (lanes : Nat) :
    (bviewOf s p lanes).st.units = unitsOf s (bviewOf s p lanes).ups (bviewOf s p lanes).st.numLeaves := by
  simp only [bviewOf, stOf]

theorem unitsOf_zero (s : Stop) (ups : List (BitVec 64)) (N : Nat) :
    ∀ j u, N + 1 ≤ u → unitsOf s ups N j u = 0 := by
  intro j u hu
  unfold unitsOf
  split
  · rename_i hc
    have h1 : N >>> j ≤ N := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    simp only [ProverAsm.Model.Merkle.unitNodes, Nat.reducePow] at hc
    omega
  · rfl

theorem flagByte_of {s : Stop} {f : BitVec 64} {n : Nat} {done : Nat → Bool} (h : bytesB s f (flagBytes n done) = true)
    {g : Nat} (hg : g < n) : s.data.dmem.get? (off f g) = some (if done g then 1 else 0) := by
  have := bytes_of h g (by simp [flagBytes]; exact hg)
  simpa [flagBytes] using this

theorem doneOf_ge {s : Stop} {f : BitVec 64} {n g : Nat} (hg : n ≤ g) : doneOf s (some (f, n)) g = false := by
  simp [doneOf]; omega

/-- **`flagsAtB` gives `FlagsAt`**, for ghosts whose counts are `0` beyond each level's units. -/
theorem flagsAtV_of {s : Stop} {v : BView} (hU : ∀ j u, v.st.numLeaves + 1 ≤ u → v.st.units j u = 0)
    (hz : ∀ j u, ¬ (j < v.ups.length ∧ u < (v.st.numLeaves >>> j + ProverAsm.Model.Merkle.unitNodes - 1) /
      ProverAsm.Model.Merkle.unitNodes) → v.st.units j u = 0)
    (h : flagsAtB s v = true) : FlagsAt s.data.dmem v.st v.fp (doneOf s v.fp) := by
  unfold flagsAtB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, hm⟩ := h
  refine ⟨hc, ?_⟩
  revert hm
  cases v.fp with
  | none =>
    intro hm
    refine ⟨fun _ ↦ rfl, fun j u ↦ ?_⟩
    by_cases hj : j < v.ups.length ∧ u < (v.st.numLeaves >>> j + ProverAsm.Model.Merkle.unitNodes - 1) /
        ProverAsm.Model.Merkle.unitNodes
    · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hm j (List.mem_range.mpr hj.1)) u
        (List.mem_range.mpr hj.2))
    · exact hz j u hj
  | some fn =>
    obtain ⟨f, n⟩ := fn
    intro hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨hb, hcut⟩, hfl⟩, hst⟩ := hm
    exact ⟨_, hb, hcut, fun g hg ↦ flagByte_of hfl hg, fun g hg ↦ doneOf_ge hg,
      stage_of hU (fun g hg ↦ doneOf_ge hg) hst⟩

/-- **`flagsAtB` gives `FlagsAt`**, of the builder's ghosts and the blocks its flags mark done. -/
theorem flagsAt_of {s : Stop} {p : BitVec 64} {lanes : Nat} (h : flagsAtB s (bviewOf s p lanes) = true) :
    FlagsAt s.data.dmem (bviewOf s p lanes).st (bviewOf s p lanes).fp (doneOf s (bviewOf s p lanes).fp) :=
  flagsAtV_of (fun j u hu ↦ by rw [bview_units]; exact unitsOf_zero s _ _ j u hu)
    (fun j u hj ↦ by rw [bview_units]; unfold unitsOf; exact ite_eq_right hj) h

theorem onceErrnoOk_of [Host] {s : Stop} {S : Nat} {w : BitVec 64} (h : onceErrnoOkB s S w = true) :
    ProverAsm.Contract.Commit.Merkle.OnceErrnoOk S s.data w := by
  simp only [onceErrnoOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hm, hs⟩, ho⟩, ha⟩ := h
  have ho' := offStackRange_of ho
  exact ⟨⟨mappedAt_of hm, ho'.1, fun i hi ↦
    ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (stack_of hs) ho' (inRange_add (by omega) hi)⟩, apart_of ha⟩

theorem claimOnceVtableAt_of [Host] {s : Stop} (h : claimOnceVtableAtB s = true) :
    ProverAsm.Statement.Commit.X64.ClaimOnceVtableAt s.data.dmem := by
  simp only [claimOnceVtableAtB, Bool.and_eq_true] at h
  exact ⟨wordAt_of h.1, noWrap_of h.2⟩

theorem leafOk_of {h : LeafHasher} (hc : leafOkB h = true) : LeafOk h := by
  unfold LeafOk; exact of_decide_eq_true hc

theorem nodesBound_of {st : Builder} (hc : nodesBoundB st = true) : NodesBound st := by
  unfold NodesBound; exact of_decide_eq_true hc

end

end ProverX64V3Clmul.Runtime.RealRun
