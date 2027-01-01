module

public import ProverX64V3Clmul.Runtime.RealRun.ProveAt
public import ProverAsm.Model.KeccakGkr.Witness.Equiv
public import ProverAsm.Model.KeccakGkr.Open.Commit

/-!
# The witness that `Witness::layer` reads (C9.05)

`e` is the entry of `from_committed`, `s` the entry of `layer`. The ghosts:

- `col`: the R9 words at R8 of `e`. `instances`: RCX of `e`. `shape`: the witness's words at `s`.
- `inputs` (`layInputs`): `512` states for each written block, lane `l` of state `x` the word `l · n + x` of the column. So the column holds the inputs, and there is none past the written blocks, once the column is
  long enough (`colFitsB`).
- `R` (`layRd`): the witness's 88 bytes, its one extent, that extent's words, and the padding's.

`witnessWordsB`: the words of the extent and of the padding are those of the model's `fromCommitted`. The model's closures are too slow to run; `fromCommitted_layer` says what each bit of a word is, so the check runs the
Keccak rounds on the 512 states of a block and compares the block's 12800 words of each of the 25 rounds with the memory. The lemmas are in `LayerAtOf.lean`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Witness

@[expose] public section

/-! ## A block's words -/

/-- Bit `b < n` is bit 0 of `f b`. -/
def packU (f : Nat → UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => packU f n ||| ((f n &&& 1) <<< UInt64.ofNat n)

/-- Word `8 j + w` of the sliced states `img`: bit `b` is bit `j` of state `64 w + b`. -/
def sliceWord (img : Array KeccakState) (j w : Nat) : UInt64 := packU (fun b ↦ Keccak.lane (img.getD (64 * w + b) zeroState) (j / 64) >>> UInt64.ofNat (j % 64)) 64

/-- The 8 bytes of `g` from `o` are the word `x`. -/
def wordIsB (g : Region) (o : Nat) (x : UInt64) : Bool := allBelow (fun t ↦ g.get (o + t) == (x >>> UInt64.ofNat (8 * t)).toUInt8) 8

/-- The 12800 words of `g` from `o` are the states `img`, sliced. -/
def slicedB (g : Region) (o : Nat) (img : Array KeccakState) : Bool := allBelow (fun j ↦ allBelow (fun w ↦ wordIsB g (o + 8 * (8 * j + w)) (sliceWord img j w)) 8) 1600

/-- `f r` of the states after `r` rounds, for the `n` rounds from `r` on; `cur`: the states after `r` rounds. -/
def eachRoundB (f : Nat → Array KeccakState → Bool) : Nat → Nat → Array KeccakState → Bool
  | _, 0, _ => true
  | r, n + 1, cur => f r cur && eachRoundB f (r + 1) n (cur.map fun a ↦ Keccak.round a (keccakRC.getD r 0))

/-- The 25 rounds' words of the block `g` of an extent of `blocks` blocks at the offset `o`: round 0 the input states, round `r` the state that χ gets. -/
def blockWordsB (rg : Region) (o blocks g : Nat) (base : Array KeccakState) : Bool :=
  slicedB rg (o + 8 * (g * 12800)) base && eachRoundB (fun r cur ↦ slicedB rg (o + 8 * (((r + 1) * blocks + g) * 12800)) (cur.map Keccak.linear)) 0 24 base

/-! ## The ghosts -/

def layShape (s : Stop) : Shape := ⟨at8 s (s.reg .rdi) 64, at8 s (s.reg .rdi) 72⟩
def layInstances (e : Stop) : Nat := (e.reg .rcx).toNat
def layWritten (e : Stop) : Nat := (layInstances e + 511) / 512
def layCol (e : Stop) : Array K := (ksOf e (e.reg .r8) (e.reg .r9).toNat).toArray

/-- State `x` of the column. -/
def layState (e : Stop) (n x : Nat) : KeccakState := Vector.ofFn fun l : Fin 25 ↦ UInt64.ofNat (wordVal e (e.reg .r8 + BitVec.ofNat 64 (8 * (l * n + x))) 8)

def layInputs (e s : Stop) : Array KeccakState := Array.ofFn (n := layWritten e * 512) fun x ↦ layState e (layShape s).n x

/-- The witness's extent and its padding. -/
def layExt (s : Stop) : BitVec 64 := extentPtr s (s.reg .rdi) 0
def layPad (s : Stop) : BitVec 64 := s.reg .rdi + BitVec.ofNat 64 24

def layRd (e s : Stop) : List (BitVec 64 × Nat) :=
  [(s.reg .rdi, 88)] ++ vecBytes s 40 (s.reg .rdi) ++ vecBytes s 8 (layExt s) ++ if layWritten e < (layShape s).nBlocks then vecBytes s 8 (layPad s) else []

/-! ## The checks -/

/-- The column has the 25 input slots, and they have the written blocks. -/
def colFitsB (e s : Stop) : Bool := decide (25 * (layShape s).n ≤ (e.reg .r9).toNat ∧ layWritten e * 512 ≤ (layShape s).n)

/-- The words of an extent at `a` of `blocks` blocks, the `k`-th of them from the states `base k`. -/
def extentWordsB (s : Stop) (a : BitVec 64) (blocks : Nat) (base : Nat → Array KeccakState) : Bool :=
  let p := bufAt s a
  fits s.dataRegions && match wholeOf s.dataRegions p.toNat (8 * (320000 * blocks)) with
    | some rg => allBelow (fun g ↦ blockWordsB rg (p.toNat - rg.base) blocks g (base g)) blocks
    | none => blocks == 0

/-- An extent's three fields at `a`, its words' `Vec` of all its words. -/
def extentIsB (s : Stop) (rd : List (BitVec 64 × Nat)) (a : BitVec 64) (first blocks : Nat) : Bool :=
  vecRB s rd 8 a && decide (lenAt s a = 320000 * blocks) && wordRB s rd (a + BitVec.ofNat 64 24) && decide (at8 s a 24 = first) && wordRB s rd (a + BitVec.ofNat 64 32) && decide (at8 s a 32 = blocks)

/-- The premises by their names in the row. -/
def layerParts (e s : Stop) : Parts :=
  let rd := layRd e s; let w := s.reg .rdi; let W := layWritten e; let sh := layShape s; let n := sh.n
  [("nLog_ge", fun _ ↦ decide (9 ≤ sh.nLog)), ("depth_pos", fun _ ↦ decide (0 < sh.depth)), ("depth_dvd", fun _ ↦ decide (sh.depth ∣ 24)), ("col", fun _ ↦ colFitsB e s), ("round", fun _ ↦ decide ((s.reg .rsi).toNat ≤ 24)),
    ("block", fun _ ↦ decide ((s.reg .rdx).toNat < sh.nBlocks)), ("StackOk", fun _ ↦ stackB s 16), ("df", fun _ ↦ dfB s),
    ("extents", fun _ ↦ vecRB s rd 40 w && decide (lenAt s w = 1) && extentIsB s rd (layExt s) 0 W && extentWordsB s (layExt s) W fun g ↦ Array.ofFn (n := 512) fun i ↦ layState e n (g * 512 + i)),
    ("padding", fun _ ↦ if W < sh.nBlocks then extentIsB s rd (layPad s) W 1 && extentWordsB s (layPad s) 1 fun _ ↦ Array.replicate 512 zeroState
      else wordRB s rd (layPad s) && decide (at8 s w 24 = ProverAsm.Statement.vecNoneTag)),
    ("written", fun _ ↦ wordRB s rd (w + BitVec.ofNat 64 80) && decide (at8 s w 80 = W)), ("shape", fun _ ↦ wordRB s rd (w + BitVec.ofNat 64 64) && wordRB s rd (w + BitVec.ofNat 64 72)),
    ("NoWrap", fun _ ↦ noWrapB w 88), ("object", fun _ ↦ mappedAtB s w 88), ("R mapped", fun _ ↦ rd.all fun r ↦ mappedAtB s r.1 r.2), ("R off the stack", fun _ ↦ offStackB s 16 rd)]

/-- **The premise `p`** at the stops `e` (the entry of `from_committed`) and `id` (the entry of `layer`). -/
def layerPremise (key e id p : String) : Premise :=
  { name := key, stops := [e, id], check := fun c ↦ c.at e fun e ↦ c.at id fun s ↦
      let t := s!"S = 16; shape ({(layShape s).nLog}, {(layShape s).depth}), instances = {layInstances e}; col: the {(e.reg .r9).toNat} words at {e.reg .r8} at the entry of from_committed; inputs: its {layWritten e * 512} states; \
        R: {(layRd e s).length} regions; round = {(s.reg .rsi).toNat}, g = {(s.reg .rdx).toNat}"
      (verdictOf (((layerParts e s).lookup p).any (· ())) s!"rdi {s.reg .rdi}, written {at8 s (s.reg .rdi) 80}, {lenAt s (s.reg .rdi)} extents; {t}", t) }

end

end ProverX64V3Clmul.Runtime.RealRun
