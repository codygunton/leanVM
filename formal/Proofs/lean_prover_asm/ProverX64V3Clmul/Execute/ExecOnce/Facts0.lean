module

public import ProverX64V3Clmul.Execute.ExecOnce.Call0
public import ProverX64V3Clmul.Pool.Basic

/-!
# `execute_once` (x86-64): what part P0's cuts carry

The heap part of every cut is `heap c`: the bytes an allocator may hand out (`Fr.Heapish`). Each
cut's facts, with `i` the stream tested (ghost 23) and `j` the earlier one (ghost 26, `48 j`):

- `Pe` at the entry: the entry's state;
- `PI` at `headI`: `main_frame` below `MAX_CELLS`, `1 ≤ i < n`, R15 `48 i`, entry `i`'s base, no name below `i`
  given twice; the runtime as at the entry;
- `PJ` at `headJ`: and `j < i`, entry `j`'s base, `i`'s name's length (ghost 28), no name below `j` equal to `i`'s;
- `PC` at `cmp`: and `j`'s name as long as `i`'s, `bcmp`'s result (ghost 29) zero exactly when the
  names are equal;
- `POk` at `ok`: both tests passed (part P1's start);
- `PF` after `format_inner`: some name given twice, the message a new `String` at frame offset
  `1504`, its block live;
- `PE` at `errNew`: the fault, its tag at frame offset `1496` (ghost 29): `OutOfMemory` (`6`) when
  `main_frame ≥ MAX_CELLS`, or `Witness` (`5`) with the message, when a name is given twice;
- `PR` at `errRet`: the error `ExecError::new` wrote one word into the result.

`P0Err c e`: the error part P0 returns, the model's (`Execute.executeOnce`'s first two tests).
`ErrOut c e d bl`: the result holds the error `e` (`-2`, then `ExecError::new`'s error at `pc` with
`e`'s fault tag, a `Witness` fault's message), owning the blocks `bl`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt NewStringAt faultTag)
open ProverAsm.Model.Execute (ExecError Fault WitnessFault maxCells)

@[expose] public section

/-- Entry `i`'s name, `""` past the end. -/
abbrev Call.nm (c : Call) (i : Nat) : String := c.names.getD i ""

/-- Every cut's heap part: the bytes an allocator may hand out. -/
def heap (c : Call) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop := c.fr.Heapish a

/-- At the entry: the entry's state. -/
def Pe (c : Call) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

section
variable [Kraken.Labels]

/-- At `headI`: stream `i` (ghost 23). -/
structure PI (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : c.fr.RtNow c.σ [] d
  mf : c.mf < maxCells
  ge : 1 ≤ (g 23).toNat
  lt : (g 23).toNat < c.n
  g24 : g 24 = BitVec.ofNat 64 (48 * (g 23).toNat)
  g25 : g 25 = c.entryAt (g 23).toNat
  none : c.NoTwiceBelow (g 23).toNat
  g30 : g 30 = BitVec.ofNat 64 c.mf

/-- At `headJ`: stream `j` (ghost 26, `48 j`) against `i`. -/
structure PJ (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop extends PI c g d where
  j48 : (g 26).toNat % 48 = 0
  jlt : (g 26).toNat < 48 * (g 23).toNat
  g27 : g 27 = c.entryAt ((g 26).toNat / 48)
  g28 : g 28 = BitVec.ofNat 64 (c.nm (g 23).toNat).utf8ByteSize
  below : ∀ j < (g 26).toNat / 48, c.nm j ≠ c.nm (g 23).toNat

/-- After `bcmp`: `j`'s name as long as `i`'s, EAX (ghost 29) zero exactly when they are equal. -/
structure PC (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop extends PJ c g d where
  len : (c.nm ((g 26).toNat / 48)).utf8ByteSize = (c.nm (g 23).toNat).utf8ByteSize
  cmp : (g 29).setWidth 32 = 0 ↔ c.nm ((g 26).toNat / 48) = c.nm (g 23).toNat

/-- At `ok` (`.LBB475_11`): `main_frame` below `MAX_CELLS`, no name given twice; the runtime as at
the entry; ghost 30 is `main_frame`. Part P1's start. -/
structure POk (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : c.fr.RtNow c.σ [] d
  mf : c.mf < maxCells
  none : ¬ c.GivenTwice
  g30 : g 30 = BitVec.ofNat 64 c.mf

/-- After `format_inner`: a name given twice, the message a new `String` at frame offset `1504`. -/
structure PF (c : Call) (_ : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  mf : c.mf < maxCells
  twice : c.GivenTwice
  rt : ∃ σ' eb, c.fr.RtNow σ' eb d ∧ NewStringAt d.dmem (c.fr.base + 1504#64) eb

/-- At `errNew`: the fault's tag (ghost 29) and, for `Witness`, its message. -/
structure PE (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : ∃ σ' eb, c.fr.RtNow σ' eb d ∧
    ((g 29 = 6#64 ∧ maxCells ≤ c.mf ∧ eb = []) ∨
      (g 29 = 5#64 ∧ c.mf < maxCells ∧ c.GivenTwice ∧ NewStringAt d.dmem (c.fr.base + 1504#64) eb))

/-- The error part P0 returns, the model's first two tests (`Execute.executeOnce`). -/
def P0Err (c : Call) (e : ExecError) : Prop :=
  (e = ⟨0, .outOfMemory⟩ ∧ maxCells ≤ c.mf) ∨
    (e = ⟨0, .witness .givenTwice⟩ ∧ c.mf < maxCells ∧ c.GivenTwice)

/-- The `u32` tag's bytes of the fault `e`. -/
def tagBytes (f : Fault) (i : Nat) : Option UInt8 := some (Sym.byteOf (BitVec.ofNat 64 (faultTag f)) i)

/-- **The error at `a`** (`ExecError::new`'s, one word into the result): made at `e.pc` from fault
bytes whose tag is `e.fault`'s; a `Witness` fault's message at `32`; its blocks `bl`. -/
def ErrAtRes (a : BitVec 64) (e : ExecError) (d : DataMem) (bl : List Region) : Prop :=
  ∃ el f, NewErrAt d a f e.pc el ∧ (∀ i < 4, f i = tagBytes e.fault i) ∧
    match e.fault with
    | .witness _ => ∃ sb, NewStringAt d (a + 32#64) sb ∧ bl = el ++ sb
    | _ => bl = el

/-- **The result holds the error `e`**: the niche `-2`, then the error (`ErrAtRes`). -/
def ErrOut (c : Call) (e : ExecError) (d : DataMem) (bl : List Region) : Prop :=
  WordAt d c.res 8 (2 ^ 64 - 2) ∧ ErrAtRes (c.res + 8#64) e d bl

/-- At `errRet`: the error written one word into the result. -/
structure PR (c : Call) (_ : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  rt : ∃ σ' bl e, c.fr.RtNow σ' bl d ∧ P0Err c e ∧ ErrAtRes (c.res + 8#64) e d.dmem bl

/-- **At the return** (`ret`): the runtime at some `σ'` with the function's blocks `bl`, the result
as `Res` says of data memory. -/
structure PRet (Res : DataMem → List Region → Prop) (c : Call) (_ : Nat → BitVec 64)
    (d : MachineData) : Prop where
  df : d.df = false
  rt : ∃ σ' bl, c.fr.RtNow σ' bl d ∧ Res d.dmem bl

end

end

end ProverX64V3Clmul.Execute.ExecOnce
