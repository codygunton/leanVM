module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Tree
public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# `Program::new`'s collect, sort and push: the phases' facts

The phase from `coll` (a block's map built) to the next `chunk` or `fin` is cut twice more:

- `srt` (`.LBB188_309`): the map collected, its nodes freed: the `Vec<(K, Vec<u16>)>` of `L`
  entries `es` (`ElemsAt`) at ghost `73`, `L` (ghost `77`) its capacity and length;
- `psh` (`.LBB188_310`): the `Vec` sorted (a permutation of `es`), its words at `256(%rsp)`.

The blocks' loop's facts (`BlkG`, the words left `67` and the block's end `72`) hold throughout
(`PhaseG`), the function holding besides the map's blocks, then the entries' buffers and the
`Vec`'s.

Three steps (`CollectStep`, `SortStep`, `PushStep`) give W5's `CollStep` (`Main.lean`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The `Vec`'s entries -/

/-- An entry of the `Vec<(K, Vec<u16>)>` at `e`: the key at `0`, its `Vec<u16>`'s capacity,
buffer and length at `8`, `16`, `24`; the length within the capacity, below `2^63`. -/
def ElemAt (d : DataMem) (e : BitVec 64) (v : Nat × Nat × Nat × Nat) : Prop :=
  UsizeAt d e v.1 ∧ UsizeAt d (off e 8) v.2.1 ∧ UsizeAt d (off e 16) v.2.2.1 ∧
    UsizeAt d (off e 24) v.2.2.2 ∧ v.2.2.2 ≤ v.2.1 ∧ v.2.1 < 2 ^ 63

/-- The entries `es` from `buf`, 32 bytes each. -/
def ElemsAt (d : DataMem) (buf : Nat) (es : List (Nat × Nat × Nat × Nat)) : Prop :=
  ∀ i (h : i < es.length), ElemAt d (elemAddr buf 32 i) es[i]

/-! ## The phases -/

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The blocks' loop at block `cj`**, the function holding `extra` besides: `BlkG`; ghost `67`
the words left after the block, `72` its end's address. -/
def PhaseG (cj : Nat) (extra : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkG rt r cj extra g d ∧ cj < nBlk r.prog.length ∧
    g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * (cj + 1)) ∧
    g 72 = g 31 + BitVec.ofNat 64 (8 * min (16 * r.prog.length) (2 ^ 14 * (cj + 1)))

/-- **The `Vec` of entries** at ghost `73`, `L = es.length` (ghost `77`) of them: the function holds
their buffers and the `Vec`'s; the buffer data memory, not wrapping, `L ≤ 2^14`. -/
def VecG (cj : Nat) (es : List (Nat × Nat × Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PhaseG rt r cj (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat) g d ∧
    ElemsAt d.dmem (g 73).toNat es ∧ g 77 = BitVec.ofNat 64 es.length ∧ es.length ≤ 2 ^ 14 ∧
    Mapped d.dmem (g 73) (32 * es.length) ∧ NoWrap (g 73) (32 * es.length)

/-- **At `srt`**: the map collected into the `Vec`, its nodes freed. -/
def PSrt (cj : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ es, VecG rt r cj es g d

/-- **At `psh`**: the `Vec` sorted. -/
def PPsh (cj : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ es, VecG rt r cj es g d

end

/-! ## The cuts -/

/-- **The map collected** (`.LBB188_309`): the `Vec`'s capacity, buffer and length at
`312(%rsp)`, R13 the words left. -/
def srt : Cut2 :=
  mk label_309Offset [(.r13, .var 67)]
    (cwx ++ [slotW 48 (.var 67), slotW 312 (.var 77), slotW 320 (.var 73), slotW 328 (.var 77)])
    (bounds := [alignFactAt 0 (slot 256) 16]) (ret := label_321Offset + 3)

/-- **The `Vec` sorted** (`.LBB188_310`): its capacity, buffer and length at `256(%rsp)`, R13 the
words left. -/
def psh : Cut2 :=
  mk label_310Offset [(.r13, .var 67)]
    (cwx ++ [slotW 256 (.var 77), slotW 264 (.var 73), slotW 272 (.var 77)])
    (bounds := [alignFactAt 0 (slot 256) 16, alignFactAt 0 (slot 336) 16])

/-- `psh` knowing `24(%rsp)` (ghost `104`), the next block's map's height that `chunk` carries. -/
def pshK : Cut2 := { psh with words := psh.words ++ [slotW 24 (.var 104)] }

/-- The outer slot of `bytecode.blocks` at R13 + 8 RCX, RCX three times its length (ghost `66`). -/
def pushS : Sym :=
  .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .add .W64 (.var 66) (.bin .mul .W64 (.var 66) (.lit 2)))
    (.lit 8))

/-- `pu` without XMM0. -/
def pu0 : Cut2 :=
  mk (label_310Offset + 8) [(.r13, .var 67), (.rsi, .var 66), (.rdx, .var 65), (.rax, .var 77),
    (.rcx, .bin .add .W64 (.var 66) (.bin .mul .W64 (.var 66) (.lit 2)))]
    (cwx ++ [slotW 256 (.var 77), slotW 264 (.var 73), slotW 272 (.var 77), slotW 352 (.var 77),
      slotW 336 (.var 77), slotW 344 (.var 73), slotW 24 (.var 104)])
    (extra := [(90, 24)]) (born := [11]) (aliases := [(pushS, 11, 0)])

/-- **The push's store**: `bytecode.blocks`' slot `cj` (region `11`, 24 bytes, base ghost `90`). -/
def pu : Cut2 := { pu0 with vregs := [(.mm0, [.var 77, .var 73])] }

/-! ## The steps -/

section
variable [Host] (rt : Runtime) (S : Nat)

/-- **The collect**: the `Vec` allocated, the map's entries moved into it, its nodes freed. -/
def CollectStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj, r.Reach S coll (PColl rt r cj) fun st ↦ AtAllocFailure st ∨
    r.In S srt (PSrt rt r cj) st

/-- **The sort** by the entries' lengths: insertion below 21, `driftsort_main` from 21. -/
def SortStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj, r.Reach S srt (PSrt rt r cj) fun st ↦ AtAllocFailure st ∨
    r.In S psh (PPsh rt r cj) st

/-- **The push** onto `bytecode.blocks`, to the next block or `fin`. -/
def PushStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj, r.Reach S psh (PPsh rt r cj) fun st ↦
    r.In S chunk (PChunk rt r (cj + 1)) st ∨ r.In S fin (PFin rt r) st

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
