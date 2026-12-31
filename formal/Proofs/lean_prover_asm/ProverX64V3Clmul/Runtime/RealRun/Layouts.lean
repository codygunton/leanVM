module

public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# Checks of the commitment's data layouts at a stop

Each check with the lemma that its `true` gives the premise; a ghost that the premise quantifies is read off the
memory (`ksOf`, the `Vec`'s capacity and buffer) and printed by the row:

- `usizeAtB` (`usizeAt_of`): `UsizeAt`.
- `ksAtB` (`ksAt_of`): `KsAt d a (ksOf s a n)`, the `n` words from `a` as they are.
- `vecAtB` (`vecAt_of`): `VecAt`, the capacity read at `a`.
- `vecKAtB` (`vecKAt_of`): `VecKAt`.
- `nttAtB` (`nttAt_of`): `NttAt d p ev tb dim` with `ev` and `tb` the buffers' addresses at `p + 8` and `p + 32`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit (UsizeAt KsAt VecAt VecKAt NttAt off nttEvals nttTables)

@[expose] public section

/-- `UsizeAt` at the stop. -/
def usizeAtB (s : Stop) (a : BitVec 64) (n : Nat) : Bool := decide (n < 2 ^ 64) && bytesB s a (wordBytes n.toUInt64)

/-- The `n` words from `a` at the stop. -/
def ksOf (s : Stop) (a : BitVec 64) (n : Nat) : List K :=
  (List.range n).map fun i ↦ K.ofLane (UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (8 * i)) 8))

/-- `KsAt` at the stop, of the words `xs`. -/
def ksAtB (s : Stop) (a : BitVec 64) (xs : List K) : Bool := noWrapB a (8 * xs.length) && bytesB s a (xs.flatMap K.toBytes)

/-- The `Vec`'s buffer address at `a`. -/
def vecPtr (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s (a + 8#64) 8)

/-- `VecAt d a ptr len` at the stop, the capacity the word at `a`. -/
def vecAtB (s : Stop) (a ptr : BitVec 64) (len : Nat) : Bool :=
  let cap := wordVal s a 8
  usizeAtB s a cap && usizeAtB s (off a 8) ptr.toNat && usizeAtB s (off a 16) len && decide (len ≤ cap) &&
    decide (cap < 2 ^ 63) && decide (ptr ≠ 0) && decide (ptr.toNat % 8 = 0)

/-- `VecKAt` at the stop. -/
def vecKAtB (s : Stop) (a ptr : BitVec 64) (xs : List K) : Bool := vecAtB s a ptr xs.length && ksAtB s ptr xs

/-- `NttAt` at the stop, the buffers read at `p + 8` and `p + 32`. -/
def nttAtB (s : Stop) (p : BitVec 64) (dim : Nat) : Bool :=
  vecKAtB s p (vecPtr s p) (nttEvals dim) && vecAtB s (off p 24) (vecPtr s (off p 24)) dim &&
    ksAtB s (vecPtr s (off p 24)) (nttTables dim)

end

public section

theorem usizeAt_of {s : Stop} {a : BitVec 64} {n : Nat} (h : usizeAtB s a n = true) : UsizeAt s.data.dmem a n := by
  simp only [usizeAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, bytes_of h.2⟩

theorem ksAt_of {s : Stop} {a : BitVec 64} {xs : List K} (h : ksAtB s a xs = true) : KsAt s.data.dmem a xs := by
  simp only [ksAtB, Bool.and_eq_true] at h
  exact ⟨noWrap_of h.1, bytes_of h.2⟩

theorem vecAt_of {s : Stop} {a ptr : BitVec 64} {len : Nat} (h : vecAtB s a ptr len = true) :
    VecAt s.data.dmem a ptr len := by
  simp only [vecAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨_, usizeAt_of h1, usizeAt_of h2, usizeAt_of h3, h4, h5, h6, h7⟩

theorem vecKAt_of {s : Stop} {a ptr : BitVec 64} {xs : List K} (h : vecKAtB s a ptr xs = true) :
    VecKAt s.data.dmem a ptr xs := by
  simp only [vecKAtB, Bool.and_eq_true] at h
  exact ⟨vecAt_of h.1, ksAt_of h.2⟩

theorem nttAt_of {s : Stop} {p : BitVec 64} {dim : Nat} (h : nttAtB s p dim = true) :
    NttAt s.data.dmem p (vecPtr s p) (vecPtr s (off p 24)) dim := by
  simp only [nttAtB, Bool.and_eq_true] at h
  exact ⟨vecKAt_of h.1.1, vecAt_of h.1.2, ksAt_of h.2⟩

end

end ProverX64V3Clmul.Runtime.RealRun
