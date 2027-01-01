module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.L0
public import Bridge.ProverAsm.Statement.Whir.X64

/-!
# Wave 3, C10: the opening's data layouts read off a record

The ghosts of the C10 statements that are data in memory are read off it: a `Vec`'s buffer and length at its address, a claim's point,
offset and value, the `RingSwitchOpen`'s claim, point and slices, the `ProverState`'s sponge, proof and openings (`psOf`), a
`WhirConfig`'s levels. Each check then asks what the statement asks of these values at the stop:

- `vecEAtR` (`vecEAtR_of`): `VecEAt d a ptr xs`, `ptr` and `xs` as the `Vec` at `a` holds them.
- `stackClaimAtR` (`stackClaimAtR_of`): `StackClaimAt d a ptr c`, the claim as the memory holds it; `stackClaimsAtR` for `n` of them.
- `ringOpenAtR`: `RingOpenAt d a b offset point sHat`, its buffers, offset, point and slices read at `a`.
- `whirPsB`: the `ProverState` at `ps` as `Whir.ProverStateAt` says, its blocks live (`StateBuffers`): `proverStateAtB` and the
  headers' bounds that `TranscriptTier.ProverStateAt` does not ask (capacities below `2^63`, buffers nonzero, the openings' aligned).
- `configAtR`, `levelsOf`: `WhirConfigAt d a b levels`, the levels read at `a`.
- `windowB`: the draft's `Window μ offset vars`.

What no check here reads: a claim's `ClaimDesc` (a column claim's layout), the layout (`Verifier.Layout`), a codeword or a tree's
digests (`CodewordAt`, `CutTreeAt`), which need the encoder and the Merkle tree evaluated on the committed word.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit (off tableBytes)
open ProverAsm.Statement.TranscriptTier (proofOff openingsOff)

@[expose] public section

/-- The longest `Vec` a check reads. -/
def lenCap : Nat := 2 ^ 24

/-- The length word of the `Vec` at `a`. -/
def vLen (s : Stop) (a : BitVec 64) : Nat := wordVal s (a + 16#64) 8

/-- The word at `a + o`. -/
def wAt (s : Stop) (a : BitVec 64) (o : Nat) : Nat := wordVal s (off a o) 8

/-- The word at `a + o`, as an address. -/
def pAt (s : Stop) (a : BitVec 64) (o : Nat) : BitVec 64 := BitVec.ofNat 64 (wAt s a o)

/-- The address `rsp + o`. -/
def rspAt (s : Stop) (o : Nat) : BitVec 64 := s.reg .rsp + BitVec.ofNat 64 o

/-- **`VecEAt d a ptr xs`** at the stop, `ptr` and `xs` as the `Vec` at `a` holds them. -/
def vecEAtR (s : Stop) (a : BitVec 64) : Bool :=
  let p := vecPtr s a; let n := vLen s a
  decide (n ≤ lenCap) && vecAtB s a p n && noWrapB p (24 * n) && esAtB s p (esOf s p n)

/-- **`VecKAt d a ptr xs`** at the stop, `ptr` and `xs` as the `Vec` at `a` holds them. -/
def vecKAtR (s : Stop) (a : BitVec 64) : Bool :=
  let n := vLen s a
  decide (n ≤ lenCap) && vecKAtB s a (vecPtr s a) (ksOf s (vecPtr s a) n)

/-- `EsAt d a xs` of the `n` scalars from `a`. -/
def esAtR (s : Stop) (a : BitVec 64) (n : Nat) : Bool := decide (n ≤ lenCap) && noWrapB a (24 * n) && esAtB s a (esOf s a n)

/-- `UsizesAt d a ns` of the `n` words from `a`. -/
def usizesAtR (s : Stop) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n ≤ lenCap) && noWrapB a (8 * n) && (List.range n).all fun i ↦ mappedAtB s (a + BitVec.ofNat 64 (8 * i)) 8

/-- The `n` words from `a`. -/
def usizesOf (s : Stop) (a : BitVec 64) (n : Nat) : List Nat := (List.range n).map fun i ↦ wAt s a (8 * i)

/-- The claim's value at `a + 32`. -/
def claimValue (s : Stop) (a : BitVec 64) : E := (esOf s (off a 32) 1).headD 0

/-- **`StackClaimAt d a ptr c`** at the stop, `ptr` and `c` read at `a`: the point's `Vec`, the offset at `24`, the value at `32`. -/
def stackClaimAtR (s : Stop) (a : BitVec 64) : Bool :=
  vecEAtR s a && usizeAtB s (off a 24) (wAt s a 24) && esAtB s (off a 32) [claimValue s a]

/-- The `i`-th `StackClaim` from `a`. -/
def claimAddr (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (56 * i)

/-- **`StackClaimsAt d a ptrs cs`** of the `n` claims from `a`, as the memory holds them. -/
def stackClaimsAtR (s : Stop) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n ≤ LeanVM.Protocol.Verifier.maxStackedClaims) && noWrapB a (56 * n) && (List.range n).all fun i ↦ stackClaimAtR s (claimAddr a i)

/-- The draft's `Window μ offset vars`: `vars ≤ μ`, `2^vars ∣ offset`, `offset + 2^vars ≤ 2^μ`. -/
def windowB (μ o v : Nat) : Bool := decide (μ ≤ 64) && decide (v ≤ μ) && decide (o % 2 ^ v = 0) && decide (o + 2 ^ v ≤ 2 ^ μ)

/-- Each of the `n` claims from `a` in a window of a stack of `2^μ` cells: its offset and its point's length. -/
def claimsWindowB (s : Stop) (a : BitVec 64) (n μ : Nat) : Bool :=
  (List.range n).all fun i ↦ let c := claimAddr a i; windowB μ (wAt s c 24) (vLen s c)

/-- The claims' offsets and point lengths, for a failure's text. -/
def claimsText (s : Stop) (a : BitVec 64) (n : Nat) : String :=
  toString ((List.range (min n 8)).map fun i ↦ let c := claimAddr a i; (wAt s c 24, vLen s c))

/-- **`RingOpenAt d a b offset point sHat`** at the stop, all read at `a`: the claims' `Vec` of one claim, the offset at `24`, the
claim's point and slices. -/
def ringOpenAtR (s : Stop) (a : BitVec 64) : Bool :=
  let c := vecPtr s a
  vecAtB s a c 1 && mappedAtB s (a + 24#64) 8 && vecEAtR s c && vecEAtR s (c + 24#64)

/-- The ring claim's offset, point length and slices' length at `a`. -/
def ringIndex (s : Stop) (a : BitVec 64) : Nat := wAt s a 24
def ringPointLen (s : Stop) (a : BitVec 64) : Nat := vLen s (vecPtr s a)
def ringSlicesLen (s : Stop) (a : BitVec 64) : Nat := vLen s (vecPtr s a + 24#64)

def ringText (s : Stop) (a : BitVec 64) : String :=
  s!"ring {a.toNat}: offset {ringIndex s a}, point length {ringPointLen s a}, slices {ringSlicesLen s a}"

/-- The ring switch's regions (`RingLoc.args`) of the `RingSwitchOpen` at `a` and the `ProverState` at `ps`. -/
def ringArgs (s : Stop) (ps a : BitVec 64) : List (BitVec 64 × Nat) :=
  let c := vecPtr s a
  [(ps, 288), (a, 32), (c, 48), (vecPtr s c, 24 * vLen s c), (vecPtr s (c + 24#64), 24 * vLen s (c + 24#64))]

/-! ## `ProverState` -/

/-- A `Vec`'s capacity below `2^63` and its buffer nonzero. -/
def hdrOkB (s : Stop) (a : BitVec 64) : Bool := let h := hdrOf s a; decide (h.cap.toNat < 2 ^ 63) && decide (h.ptr ≠ 0)

/-- **The `ProverState` at `ps`**, `Whir.ProverStateAt` of the ghosts `psOf` reads, its blocks live (`StateBuffers`). -/
def whirPsB (R : Rec) (s : Stop) (ps : BitVec 64) : Bool :=
  let oa := ps + BitVec.ofNat 64 openingsOff; let o := hdrOf s oa; let n := lenOf s oa
  proverStateAtB R s ps && hdrOkB s (ps + BitVec.ofNat 64 proofOff) && hdrOkB s oa && decide (o.ptr.toNat % 8 = 0) &&
    noWrapB o.ptr (24 * n) && (List.range n).all fun i ↦ hdrOkB s (slotAddr o.ptr i)

/-- The `ProverState`'s blocks (`PsBufs.blocks`). -/
def psBlocks (s : Stop) (ps : BitVec 64) : List (BitVec 64 × Nat) := ((psOf s ps).map (·.heap.blocks)).getD []

def psText (_R : Rec) (s : Stop) (ps : BitVec 64) : String :=
  s!"ProverState at {ps.toNat}: fsAtB {fsAtB s ps}, proof length {lenOf s (ps + BitVec.ofNat 64 proofOff)}, openings {lenOf s (ps + BitVec.ofNat 64 openingsOff)}"

/-- The premise `key` that the `ProverState` at `ps s` is as `Whir.ProverStateAt` says (with `StateBuffers`' live blocks). -/
def psPremise (key stop : String) (ps : Stop → BitVec 64) (whr : String) : Premise :=
  { name := key, stops := [stop], check := fun c ↦ c.at stop fun s ↦
      (verdictOf (whirPsB c.rcd s (ps s)) (psText c.rcd s (ps s)), s!"ps := {whr}; sponge, proof, openings, bufs: psOf") }

/-! ## `WhirConfig` -/

/-- The levels of the `WhirConfig` at `a`: the rate exponents' `Vec`, the folds' `Vec`, the query counts at the pointer at `48`, their
count at `56`. -/
def levelsOf (s : Stop) (a : BitVec 64) : List Whir.Level :=
  let n := min (wAt s a 56) lenCap
  let rates := usizesOf s (vecPtr s a) n; let folds := usizesOf s (vecPtr s (a + 24#64)) n; let qs := usizesOf s (pAt s a 48) n
  (List.range n).map fun i ↦ ⟨folds.getD i 0, rates.getD i 0, qs.getD i 0⟩

/-- **`WhirConfigAt d a b (levelsOf s a)`**, the buffers read at `a`. -/
def configAtR (s : Stop) (a : BitVec 64) : Bool :=
  let n := wAt s a 56; let q := pAt s a 48
  decide (n ≤ lenCap) && decide (vLen s a = n) && decide (vLen s (a + 24#64) = n) &&
    vecAtB s a (vecPtr s a) n && usizesAtR s (vecPtr s a) n &&
    vecAtB s (a + 24#64) (vecPtr s (a + 24#64)) n && usizesAtR s (vecPtr s (a + 24#64)) n &&
    mappedAtB s (a + 48#64) 16 && decide (q ≠ 0) && decide (q.toNat % 8 = 0) && usizesAtR s q n

/-- The buffers of the `WhirConfig` at `a` (`ConfigBufs.regions`). -/
def configRegions (s : Stop) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  let n := wAt s a 56; [(vecPtr s a, 8 * n), (vecPtr s (a + 24#64), 8 * n), (pAt s a 48, 8 * n)]

/-! ## `ProverData` -/

/-- The packet's `log_d` and rate (`PacketG`): `N` at `p + 8`, `ρ` at `p + 24`. -/
def dataN (s : Stop) (p : BitVec 64) : Nat := wAt s p 8
def dataRho (s : Stop) (p : BitVec 64) : Nat := wAt s p 24

/-- The heap blocks of the stack at `stackVec` and the `ProverData` at `data` (`OpenArgs.taken`). -/
def openTaken (s : Stop) (stackVec data : BitVec 64) : List (BitVec 64 × Nat) :=
  ([(vecPtr s stackVec, 8 * wAt s stackVec 0), (vecPtr s (data + 72#64), 8 * wAt s data 72),
    (vecPtr s (data + 96#64), tableBytes * wAt s data 96), (vecPtr s (data + 120#64), 32 * wAt s data 120)] ++
    (if wAt s data 0 = 2 then [] else [(pAt s data 56, 8 * wAt s data 48)])).filter fun b ↦ 0 < b.2

/-- The stack's lanes: `len / 2^(μ - 6)`. -/
def lanesOf (len μ : Nat) : Nat := len / 2 ^ (μ - 6)

/-- A premise whose ghosts the row chooses so that it holds: `text` says how. -/
def chosen (key text : String) : Premise := { name := key, stops := [], check := fun _ ↦ (.holds, text) }

/-- `Window μ (ring's offset) (ring's point length)` of the `RingSwitchOpen` at `a`, by its three parts. -/
def ringWindowK (stop pre : String) (ring : Stop → BitVec 64) (mu : Stop → Nat) : List Premise :=
  let v := fun s ↦ s!"μ {mu s}, {ringText s (ring s)}"
  [atStop stop s!"{pre}Window.le" (fun s ↦ decide (ringPointLen s (ring s) ≤ mu s)) v,
   atStop stop s!"{pre}Window.dvd" (fun s ↦ decide (ringPointLen s (ring s) ≤ 64) && decide (ringIndex s (ring s) % 2 ^ ringPointLen s (ring s) = 0)) v,
   atStop stop s!"{pre}Window.le#2" (fun s ↦ decide (mu s ≤ 64) && decide (ringPointLen s (ring s) ≤ 64) &&
     decide (ringIndex s (ring s) + 2 ^ ringPointLen s (ring s) ≤ 2 ^ mu s)) v]

end

/-! ## The lemmas -/

public section

open ProverAsm.Statement.Whir (VecEAt EsAt StackClaimAt RingOpenAt RingBufs StackPoint)

theorem vecEAtR_of {s : Stop} {a : BitVec 64} (h : vecEAtR s a = true) :
    VecEAt s.data.dmem a (vecPtr s a) (esOf s (vecPtr s a) (vLen s a)) := by
  simp only [vecEAtR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hv⟩, hw⟩, hb⟩ := h
  have hl : (esOf s (vecPtr s a) (vLen s a)).length = vLen s a := by simp [esOf]
  refine ⟨?_, ?_, esAt_of hb⟩
  · rw [hl]; exact vecAt_of hv
  · rw [hl]; exact noWrap_of hw

theorem stackClaimAtR_of {s : Stop} {a : BitVec 64} (h : stackClaimAtR s a = true) :
    ∃ c : StackPoint, StackClaimAt s.data.dmem a (vecPtr s a) c := by
  simp only [stackClaimAtR, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hm⟩, he⟩ := h
  refine ⟨⟨wAt s a 24, esOf s (vecPtr s a) (vLen s a), claimValue s a⟩, vecEAtR_of hv, usizeAt_of hm, ?_⟩
  simpa using esAt_of he

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
