module

public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract

/-!
# `FoldGroupPre` at the entry of `fold_group::<N>`

All ghosts are read from the record at the stop:

- `ws` (`foldWs`): the `8 N` weights are entries of the nibble tables: weight `8 j + t` is the subset sum of `{t}`, whose byte `o` is entry `24 j + o`, table `t / 4`, place `2 ^ (t % 4)`. The check then compares every
  byte of the tables with the model's `bitFoldNew ws`, so weights read wrongly fail.
- `cs`: the RDX words at RSI. `n`: RCX. `slots`, `start`, `out`: the registers and stack words that `FoldArgs N` names.
- `S` and `Sm`: the statement has one pair for the four instances: `Sm` = 2048 bytes for `memset`, `S = frame 64 + Sm`.

`foldParts`: `FoldGroupPre` by its clauses; the lemma is `foldGroupPre_of` (`FoldGroupAtOf.lean`). `foldSlotsB`: each slot's 64 words inside `cs` (`foldSlots_of`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.FoldGroup LeanVM.Parameters

@[expose] public section

/-- `Sm`, `memset`'s stack, and `S`, the stack of the four instances. -/
def foldSm : Nat := 2048
def foldS : Nat := frame 64 + foldSm

def foldWord (s : Stop) (a : BitVec 64) (o : Nat) : Nat := wordVal s (a + BitVec.ofNat 64 o) 8

def foldNib (s : Stop) : BitVec 64 := BitVec.ofNat 64 (foldWord s (s.reg .rdi) 32)

/-- Limb `k` of the weight `8 j + t`. -/
def foldLimb (s : Stop) (j t k : Nat) : K :=
  K.ofLane ((List.range 8).foldl (fun acc o ↦ acc ||| UInt64.ofNat (wordVal s (foldNib s + BitVec.ofNat 64 (64 * (24 * j + 8 * k + o) + 32 * (t / 4) + 2 ^ (t % 4))) 1) <<< UInt64.ofNat (8 * o)) 0)

def foldWs (s : Stop) (N : Nat) : List E := (List.range (8 * N)).map fun i ↦ ⟨foldLimb s (i / 8) (i % 8) 0, foldLimb s (i / 8) (i % 8) 1, foldLimb s (i / 8) (i % 8) 2⟩

def foldCs (s : Stop) : List K := ksOf s (s.reg .rsi) (s.reg .rdx).toNat

def foldSlots (s : Stop) (N : Nat) : List Nat := if N = 8 then [(s.reg .r8).toNat] else (List.range (N / 8)).map fun i ↦ foldWord s (s.reg .r8) (8 * i)

def foldStart (s : Stop) (N : Nat) : Nat := if N = 64 then foldWord s (s.reg .rsp) 8 else (s.reg .r9).toNat

def foldOut (s : Stop) (N : Nat) : BitVec 64 := BitVec.ofNat 64 (foldWord s (s.reg .rsp) (if N = 64 then 16 else 8))

/-- Every byte of the nibble tables is the model's. -/
def nibblesB (s : Stop) (N : Nat) (nib : BitVec 64) (ws : Array E) : Bool :=
  let m := ProverAsm.Mle.bitFoldNew ws
  fits s.dataRegions && allBelow (fun e ↦ allBelow (fun h ↦ allBelow (fun i ↦ byteAt s.dataRegions (nib + BitVec.ofNat 64 (64 * e + 32 * h + i)).toNat == some (m.nibbles e h i)) 32) 2) (24 * N)

section
variable [Kraken.Labels]

def foldData (s : Stop) (N : Nat) : List (BitVec 64 × Nat) :=
  [(s.reg .rdi + 32#64, 24), (foldNib s, 64 * (24 * N)), (s.reg .rsi, 8 * (s.reg .rdx).toNat), (addrOf (maskLabel N), 1), (gotAddr "memset", 8)]

/-- `ArgsFp`: the stack arguments, and the slots' array for `N ≥ 16`. -/
def foldArgR (s : Stop) (N : Nat) : List (BitVec 64 × Nat) := (s.reg .rsp + 8#64, 16) :: if N = 8 then [] else [(s.reg .r8, 8 * (N / 8))]

/-- **`FoldGroupPre N S`** by its clauses. -/
def foldParts (N S : Nat) (s : Stop) : Parts :=
  let f := s.reg .rdi; let out := foldOut s N; let data := foldData s N; let args := foldArgR s N; let ws := foldWs s N
  [("N", fun _ ↦ chunkCounts.contains N), ("StackOk", fun _ ↦ stackB s S), ("CallRule", fun _ ↦ callRuleB s),
    ("the BitFold's words", fun _ ↦ mappedAtB s f 56 && decide (foldWord s f 40 = 24 * N) && decide (foldWord s f 48 = N) && noWrapB f 56 && noWrapB (foldNib s) (64 * (24 * N))),
    ("the nibble tables are bitFoldNew ws", fun _ ↦ nibblesB s N (foldNib s) ws.toArray), ("KsAt", fun _ ↦ mappedAtB s (s.reg .rsi) (8 * (s.reg .rdx).toNat) && noWrapB (s.reg .rsi) (8 * (s.reg .rdx).toNat)),
    ("FoldArgs", fun _ ↦ decide ((s.reg .rsp).toNat + 24 ≤ 2 ^ 64) && mappedAtB s (s.reg .rsp + 8#64) 16 && (decide (N = 8) || mappedAtB s (s.reg .r8) (8 * (N / 8)) && noWrapB (s.reg .r8) (8 * (N / 8))) &&
      decide (N = 64 → (s.reg .r9).toNat = 8)),
    ("slots", fun _ ↦ (foldSlots s N).all fun x ↦ decide (x * (s.reg .rcx).toNat + foldStart s N < 2 ^ 64)), ("mask", fun _ ↦ wordAtB s (addrOf (maskLabel N)) 1 15),
    ("memset's slot", fun _ ↦ wordAtB s (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat && noWrapB (gotAddr "memset") 8),
    ("out", fun _ ↦ mappedAtB s out outBytes && noWrapB out outBytes && apartB out outBytes (s.reg .rsp) 8), ("the bytes read", fun _ ↦ offStackB s S (data ++ args) && regionsApartB (data ++ args) [(out, outBytes)]),
    ("the arguments off the data", fun _ ↦ regionsApartB args data), ("out off the stack", fun _ ↦ offStackB s S [(out, outBytes)])]

end

/-- Each slot's 64 words from `start` are inside `committed`. -/
def foldSlotsB (s : Stop) (N : Nat) : Bool := (foldSlots s N).all fun x ↦ decide (x * (s.reg .rcx).toNat + foldStart s N + 64 ≤ (s.reg .rdx).toNat)

def foldSlotsPremise (key id : String) (N : Nat) : Premise :=
  atStop id key (foldSlotsB · N) (fun s ↦ s!"slots {foldSlots s N}, n {(s.reg .rcx).toNat}, start {foldStart s N}, words {(s.reg .rdx).toNat}") "slots, n, start, cs as in FoldGroupPre"

/-- `FoldGroupPre N foldS` at the stop `id`. -/
def foldPremise (key id : String) (N : Nat) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let bad := (foldParts N foldS s).filter fun p ↦ !p.2 ()
      (verdictOf bad.isEmpty s!"fail: {bad.map (·.1)}; rsp {s.reg .rsp}, rdi {s.reg .rdi}, rsi {s.reg .rsi}, out {foldOut s N}",
        s!"S = {foldS}, Sm = {foldSm}; ws: {8 * N} weights from the nibble tables at {foldNib s}; cs: the {(s.reg .rdx).toNat} words at {s.reg .rsi}; n = {(s.reg .rcx).toNat}, slots = {foldSlots s N}, start = {foldStart s N}") }

end

end ProverX64V3Clmul.Runtime.RealRun
