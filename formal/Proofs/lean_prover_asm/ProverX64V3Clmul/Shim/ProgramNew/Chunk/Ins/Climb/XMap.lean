module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.NodesAt

/-!
# A node's bytes as a map of an earlier memory's

`XMap g d0 d a b f`: byte `t` of the node at `b` in `d` is what `f t` says (`Src`): byte `s` of the
node at `a` in `d0`, or a byte of a ghost's or a literal's value (a store). A `memmove` or `memcpy`
within or between nodes composes the map (`cpF`), stores add values (`stF`); the windows
`FNode.At.ins` and the split's lemmas read follow (`XMap.win`).

- `cpF`, `stF`, `dropF`: the map after a copy, stores, writes.
- `splitRF m`: the new node's map from the split one's at the middle `m`.
- `FNode.At.splitL`, `FNode.At.splitR`: the split's halves in memory.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-- Where a node's byte comes from: byte `s` of the source node in the earlier memory (`old`),
byte `k` of ghost `j` (`vr`), byte `k` of the literal `c` (`lt`). -/
inductive Src
  | old (s : Nat)
  | vr (j k : Nat)
  | lt (c k : Nat)
  deriving DecidableEq

/-- The ghosts a map reads: those below `96` (a level's own ghosts lie above). -/
def gLow (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 96 then g j else 0

/-- The ghosts a level's facts read: those below `101` (its children's lie above). -/
def gQ (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 101 then g j else 0

/-- The byte a source gives, the ghosts `g`, the earlier memory `d0`, the source node at `a`. -/
def Src.get (g : Nat → BitVec 64) (d0 : DataMem) (a : BitVec 64) : Src → Option UInt8
  | .old s => d0.get? (a + BitVec.ofNat 64 s)
  | .vr j k => some (Sym.byteOf (gLow g j) k)
  | .lt c k => some (Sym.byteOf (BitVec.ofNat 64 c) k)

/-- Byte `t < 464` at `b` in `d` is what `f t` says (`none`: no claim). -/
def XMap (g : Nat → BitVec 64) (d0 d : DataMem) (a b : BitVec 64) (f : Nat → Option Src) : Prop :=
  ∀ t < 464, ∀ s, f t = some s → d.get? (b + BitVec.ofNat 64 t) = s.get g d0 a

/-- The identity map. -/
def idF (t : Nat) : Option Src := some (.old t)

/-- The map after a copy of `len` bytes from `os` of the node whose map is `fs` to `od`. -/
def cpF (f fs : Nat → Option Src) (od os len : Nat) (t : Nat) : Option Src :=
  if od ≤ t ∧ t < od + len then fs (os + (t - od)) else f t

/-- The source of a stored value's byte `k`: a ghost's, a literal's. -/
def symSrc : Sym → Nat → Option Src
  | .var j, k => some (.vr j k)
  | .lit c, k => some (.lt c k)
  | _, _ => none

/-- The map after stores `ws` (offset, value, bytes), the first covering a byte winning. -/
def stF (f : Nat → Option Src) : List (Nat × Sym × Nat) → Nat → Option Src
  | [], t => f t
  | (o, v, n) :: ws, t => if o ≤ t ∧ t < o + n then symSrc v (t - o) else stF f ws t

/-- The map after writes to the ranges `rs` with no claim. -/
def dropF (f : Nat → Option Src) (rs : List (Nat × Nat)) (t : Nat) : Option Src :=
  if rs.any (fun q ↦ decide (q.1 ≤ t ∧ t < q.2)) then none else f t

section
variable {g : Nat → BitVec 64} {d0 d1 d2 : DataMem} {a b : BitVec 64} {f : Nat → Option Src}

theorem XMap.refl (g : Nat → BitVec 64) (a : BitVec 64) : XMap g d0 d0 a a idF := by
  intro t _ s h
  cases h; rfl

theorem XMap.congr {f' : Nat → Option Src} (h : XMap g d0 d1 a b f)
    (hf : ∀ t < 464, f' t = f t) : XMap g d0 d1 a b f' := fun t ht s hs =>
  h t ht s ((hf t ht).symm.trans hs)

/-- Fewer claims. -/
theorem XMap.drop (h : XMap g d0 d1 a b f) (rs : List (Nat × Nat)) :
    XMap g d0 d1 a b (dropF f rs) := by
  intro t ht s hs
  unfold dropF at hs
  split at hs
  · cases hs
  · exact h t ht s hs

/-- **A copy into the node at `b`**: `len` bytes from `os` of the node at `b'` (map `fs`) to `od`, the
node's other bytes kept. -/
theorem XMap.copy (h : XMap g d0 d1 a b f) {b' : BitVec 64} {fs : Nat → Option Src}
    (hs : XMap g d0 d1 a b' fs) {od os len : Nat} (hos : os + len ≤ 464)
    (hc : ∀ t < len, d2.get? (b + BitVec.ofNat 64 (od + t)) = d1.get? (b' + BitVec.ofNat 64 (os + t)))
    (hk : ∀ t < 464, ¬(od ≤ t ∧ t < od + len) →
      d2.get? (b + BitVec.ofNat 64 t) = d1.get? (b + BitVec.ofNat 64 t)) :
    XMap g d0 d2 a b (cpF f fs od os len) := by
  intro t ht s h'
  unfold cpF at h'
  split at h'
  · rename_i hin
    have := hc (t - od) (by omega)
    rw [show od + (t - od) = t by omega] at this
    rw [this]
    exact hs _ (by omega) s h'
  · rename_i hin
    rw [hk t ht hin]
    exact h t ht s h'

/-- The node's bytes kept. -/
theorem XMap.keep (h : XMap g d0 d1 a b f)
    (hk : ∀ t < 464, d2.get? (b + BitVec.ofNat 64 t) = d1.get? (b + BitVec.ofNat 64 t)) :
    XMap g d0 d2 a b f := fun t ht s hs => (hk t ht).trans (h t ht s hs)

/-- A window the map gives: `n` bytes at `o2` of `b` in `d` are those at `o1` of `a` in `d0`. -/
theorem XMap.win (h : XMap g d0 d1 a b f) {o1 o2 n : Nat} (hn : o2 + n ≤ 464)
    (hf : ∀ t < n, f (o2 + t) = some (.old (o1 + t))) :
    ∀ t < n, d1.get? (b + BitVec.ofNat 64 (o2 + t)) = d0.get? (a + BitVec.ofNat 64 (o1 + t)) :=
  fun t ht => h _ (by omega) _ (hf t ht)

/-- A ghost's `usize` the map gives. -/
theorem XMap.usize_vr (h : XMap g d0 d1 a b f) {o j : Nat} (hj : j < 96) (ho : o + 8 ≤ 464)
    (hf : ∀ t < 8, f (o + t) = some (.vr j t)) : UsizeAt d1 (off b o) (g j).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun t ht => by
    simp only [off]
    rw [Repr.addr_add, h _ (by omega) _ (hf t ht)]
    simp only [Src.get, gLow, hj, ↓reduceIte]

/-- The map reads the ghosts below `96` only. -/
theorem XMap.ghosts {g' : Nat → BitVec 64} (h : XMap g d0 d1 a b f) (hg : ∀ j < 96, g' j = g j) :
    XMap g' d0 d1 a b f := by
  intro t ht s hs
  rw [h t ht s hs]
  cases s with
  | old s => rfl
  | lt c k => rfl
  | vr j k =>
    simp only [Src.get, gLow]
    split
    · rename_i hj; rw [hg j hj]
    · rfl

/-- A literal 2-byte word the map gives. -/
theorem XMap.word_lt (h : XMap g d0 d1 a b f) {o c : Nat} (ho : o + 2 ≤ 464) (hc : c < 2 ^ 16)
    (hf : ∀ t < 2, f (o + t) = some (.lt c t)) : WordAt d1 (off b o) 2 c :=
  wordAt_of_digits (by omega) fun t ht => by
    simp only [off]
    rw [Repr.addr_add, h _ (by omega) _ (hf t ht)]
    show some (Sym.byteOf (BitVec.ofNat 64 c) t) = _
    rw [ProverAsm.Bus.X64.byteOf_ofNat (by omega)]

/-- A literal `usize` the map gives. -/
theorem XMap.usize_lt (h : XMap g d0 d1 a b f) {o c : Nat} (ho : o + 8 ≤ 464) (hc : c < 2 ^ 64)
    (hf : ∀ t < 8, f (o + t) = some (.lt c t)) : UsizeAt d1 (off b o) c := by
  have := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d1) (a := off b o) (x := BitVec.ofNat 64 c)
    fun t ht => by
      simp only [off]
      rw [Repr.addr_add, h _ (by omega) _ (hf t ht)]
      rfl
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this

end

/-! ## The split's halves -/

/-- The new node's map: keys, values and edges past the middle `m` of the split node's. -/
def splitRF (m : Nat) (t : Nat) : Option Src :=
  if 8 ≤ t ∧ t < 8 + 8 * (10 - m) then some (.old (t + 8 * (m + 1)))
  else if 96 ≤ t ∧ t < 96 + 24 * (10 - m) then some (.old (t + 24 * (m + 1)))
  else if 368 ≤ t ∧ t < 368 + 8 * (11 - m) then some (.old (t + 8 * (m + 1)))
  else none

/-- A `usize` the map moves. -/
theorem usize_xmap {g : Nat → BitVec 64} {d0 d : DataMem} {a b : BitVec 64}
    {f : Nat → Option Src} (h : XMap g d0 d a b f)
    {o1 o2 v : Nat} (ho : o2 + 8 ≤ 464) (hf : ∀ t < 8, f (o2 + t) = some (.old (o1 + t)))
    (hu : UsizeAt d0 (off a o1) v) : UsizeAt d (off b o2) v := by
  have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hu
  have := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d) (a := off b o2) (x := BitVec.ofNat 64 v)
    fun t ht => by
      simp only [off]
      rw [Repr.addr_add, h.win ho hf t ht, ← Repr.addr_add]
      exact hb t ht
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1] at this

/-- **The split's right half in memory**: its `parent` `0`, its length, its keys, values and edges
the split node's past the middle (`splitRF`). -/
theorem FNode.At.splitR {g : Nat → BitVec 64} {d0 d : DataMem} {P : FNode} (h : P.At d0) (hh : 0 < P.h)
    (h11 : P.vals.length = 11) {m : Nat} (hm : m < 11) {N : BitVec 64}
    (hmap : XMap g d0 d P.a N (splitRF m)) (hp : UsizeAt d N 0)
    (hlen : WordAt d (off N 362) 2 (10 - m)) : (Ins.splitR P m N).At d := by
  obtain ⟨-, -, -, -, hvals, -, hint⟩ := h
  obtain ⟨hel, hed⟩ := hint hh
  have hvl : (P.vals.drop (m + 1)).length = 10 - m := by rw [List.length_drop]; omega
  have hsz : P.vals.length + 1 = 12 := by omega
  refine ⟨by show (P.vals.drop (m + 1)).length ≤ 11; omega,
    by show WordAt d _ 2 (P.vals.drop (m + 1)).length; rw [hvl]; exact hlen,
    by show UsizeAt d N (0 : BitVec 64).toNat; exact hp, fun h0 => absurd rfl h0, fun j hj => ?_,
    fun h0 => absurd h0 (by show ¬P.h = 0; omega), fun _ => ⟨?_, fun j hj => ?_⟩⟩
  · change j < (P.vals.drop (m + 1)).length at hj
    have hj' : j < 10 - m := by rw [hvl] at hj; exact hj
    have e : (Ins.splitR P m N).vals[j]'hj = P.vals[m + 1 + j]'(by omega) := List.getElem_drop ..
    rw [e]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals (m + 1 + j) (by omega)
    have hk : ∀ o, o < 24 → ∀ t < 8, t + o < 24 →
        splitRF m (96 + 24 * j + o + t) = some (.old (96 + 24 * (m + 1 + j) + o + t)) := by
      intro o _ t _ _
      unfold splitRF
      split_ifs <;> (try simp only [Option.some.injEq, Src.old.injEq]) <;> omega
    refine ⟨usize_xmap hmap (by omega) (fun t ht => ?_) a1, ?_, ?_, ?_, a5, a6⟩
    · unfold splitRF
      split_ifs <;> (try simp only [Option.some.injEq, Src.old.injEq]) <;> omega
    · exact usize_xmap hmap (by omega) (fun t ht => by
        have := hk 0 (by omega) t ht (by omega); simpa using this) a2
    · exact usize_xmap hmap (by omega) (fun t ht => by
        have := hk 8 (by omega) t ht (by omega)
        rwa [show 96 + 24 * j + 8 + t = 104 + 24 * j + t by omega,
          show 96 + 24 * (m + 1 + j) + 8 + t = 104 + 24 * (m + 1 + j) + t by omega] at this) a3
    · exact usize_xmap hmap (by omega) (fun t ht => by
        have := hk 16 (by omega) t ht (by omega)
        rwa [show 96 + 24 * j + 16 + t = 112 + 24 * j + t by omega,
          show 96 + 24 * (m + 1 + j) + 16 + t = 112 + 24 * (m + 1 + j) + t by omega] at this) a4
  · show (P.edges.drop (m + 1)).length = (P.vals.drop (m + 1)).length + 1
    rw [List.length_drop, hvl, hel]; omega
  · change j < (P.edges.drop (m + 1)).length at hj
    have hj' : j < 11 - m := by rw [List.length_drop, hel] at hj; omega
    have e : (Ins.splitR P m N).edges[j]'hj = P.edges[m + 1 + j]'(by omega) := List.getElem_drop ..
    rw [e]
    exact usize_xmap hmap (by omega) (fun t ht => by
      unfold splitRF
      split_ifs <;> (try simp only [Option.some.injEq, Src.old.injEq]) <;> omega) (hed (m + 1 + j) (by omega))

/-- **The split's left half in memory**: the split node's bytes, its length `m`. -/
theorem FNode.At.splitL {d0 d : DataMem} {P : FNode} (h : P.At d0) {m : Nat}
    (hm : m < P.vals.length)
    (hk : ∀ t < P.size, (t < 362 ∨ 364 ≤ t) →
      d.get? (P.a + BitVec.ofNat 64 t) = d0.get? (P.a + BitVec.ofNat 64 t))
    (hlen : WordAt d (off P.a 362) 2 m) : (Ins.splitL P m).At d := by
  have hsz := P.size_ge
  obtain ⟨h11, -, hpar, hpi, hvals, h0, hint⟩ := h
  have hvl : (P.vals.take m).length = m := by rw [List.length_take]; omega
  refine ⟨by show (P.vals.take m).length ≤ 11; omega,
    by show WordAt d _ 2 (P.vals.take m).length; rw [hvl]; exact hlen,
    (by
      show UsizeAt d P.a P.p.toNat
      have hpar' : UsizeAt d0 (off P.a 0) P.p.toNat := by simpa [off] using hpar
      have := usize_win hpar' fun t _ h2 => hk t (by omega) (by omega)
      simpa [off] using this),
    fun hp => word_win (hpi hp) fun t h1 h2 => hk t (by omega) (by omega), fun j hj => ?_,
    fun hz => by show P.edges.take (m + 1) = []; rw [h0 hz]; rfl, fun hh => ?_⟩
  · have hj' : j < m := by
      have : j < (P.vals.take m).length := hj
      omega
    have e : (Ins.splitL P m).vals[j]'hj = P.vals[j]'(by omega) := List.getElem_take ..
    rw [e]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals j (by omega)
    exact ⟨usize_win a1 fun t h1 h2 => hk t (by omega) (by omega),
      usize_win a2 fun t h1 h2 => hk t (by omega) (by omega),
      usize_win a3 fun t h1 h2 => hk t (by omega) (by omega),
      usize_win a4 fun t h1 h2 => hk t (by omega) (by omega), a5, a6⟩
  · have hh' : 0 < P.h := hh
    obtain ⟨hel, hed⟩ := hint hh'
    have hs : P.size = 464 := by
      unfold FNode.size; simp only [show P.h ≠ 0 by omega, ↓reduceIte]
    have hel' : (P.edges.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
    refine ⟨by show (P.edges.take (m + 1)).length = (P.vals.take m).length + 1; rw [hel', hvl],
      fun j hj => ?_⟩
    have hj' : j < m + 1 := by
      have : j < (P.edges.take (m + 1)).length := hj
      omega
    have e : (Ins.splitL P m).edges[j]'hj = P.edges[j]'(by omega) := List.getElem_take ..
    rw [e]
    exact usize_win (hed j (by omega)) fun t h1 h2 => hk t (by omega) (by omega)

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
