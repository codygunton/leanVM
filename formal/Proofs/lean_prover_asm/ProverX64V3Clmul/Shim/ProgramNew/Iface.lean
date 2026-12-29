module

public import ProverX64V3Clmul.Shim.ProgramNew.Cuts
public import ProverAsm.Bus.X64.Kit

/-!
# `Program::new`'s interface: the phases' invariants and the steps they owe

The proof of `ProgramNewSpec` is cut at the phases' boundary cuts (`Cuts.lean`, and `coll` here).
At each, `At2` holds with the outer memory `Out` (the runtime's memory at the entry and the stack
below the frame), the heap part `Hp` (the runtime's memory at the entry and what was not data
memory then, where the blocks the function allocates lie) and the cut's facts below. A *step* says
that from one boundary cut the machine reaches the next ones or a stop entry; `Main.lean` assembles
the steps into `program_new_spec`.

The run (`Run`): the code placed at `k`, the entry state `m0` with the runtime at `σ0`, the compiled
program's 128 bytes `cbs` holding `prog` and `hints`, its blocks `cbl` (`ProgramNewPre`). `n` is
`prog.length`.

What every cut past the entry carries (`RtIn`): the direction flag clear; the runtime at some `σ`
(`Bus.X64.RtAt`), `TABLES` (`GPowTablesAt`), every block live at the entry still live, the blocks
live now and not then among the function's `nb` or `TABLES`' buffers, `nb` handed out since the
entry (`Owned`).

| cut | facts | the phase's state |
|---|---|---|
| `arm j` | `PArm pc j` | instruction `pc` of tag `j`; those before it encoded; the stacked words those before it give (`stackedUpTo`) |
| `valid0` | `PValid0` | every instruction encoded; the stacked words `stackedOf prog` |
| `err87` | `PErr87` | an instruction `encode` rejects |
| `err` | `PErr` | `programNewE prog` an error; the stacked buffer (capacity ghost `36`, buffer `31`) |
| `iv` | `PIv` | `programNewE prog = .ok (stackedOf prog)` |
| `chunk` | `PChunk cj` | `cj` blocks pushed (`BlocksShape`), the IV in the frame |
| `coll` | `PColl cj` | block `cj`'s tree built (`TreeAt`) |
| `fin` | `PFin` | every block pushed |

The steps (each a `Prop`, proved by its owner with its callees' contracts as hypotheses):
`EntryStep` (P0), `EncStep` (W1), `ValidStep` (W2), `IvStep` and `FinStep` (W3), `ChunkStep`
(W4), `CollStep` (W5), `ErrStep` and `Err87Step` (P9).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverAsm.Model.Shim (encode stackWrites stackBytecode busBits kOf)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The model, an instruction at a time -/

/-- `isa::Op`'s discriminant: the arm of `.LJTI188_0` the encode loop takes. -/
def opTag : Op → Nat
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- The instructions' tuples, as `encode` gives them (empty where it fails). -/
def tuplesOf (ops : List Op) : List (List Nat) := ops.map fun op ↦ (encode op).getD []

/-- The stacked words of `n` instructions after the first `pc` are stored: `stackWrites`' first
`12 pc` writes into `n << BUS_BITS` zeros. -/
def stackedUpTo (n pc : Nat) (tuples : List (List Nat)) : Array Nat :=
  ((stackWrites n tuples).take (12 * pc)).foldl (fun a w ↦ a.setIfInBounds w.1 w.2)
    (Array.replicate (n <<< busBits) 0)

/-- The stacked bytecode of `prog`'s tuples. -/
def stackedOf (prog : List Op) : Array Nat := stackBytecode (tuplesOf prog)

/-- The blocks of `n` instructions' stacked words: `⌈16 n / 2^14⌉`. -/
def nBlk (n : Nat) : Nat := (16 * n + 2 ^ 14 - 1) / 2 ^ 14

/-- The IV's 32 bytes: Keccak-256 of the version tag and the stacked words. -/
def ivBytes (prog : List Op) : List UInt8 :=
  LeanVM.Protocol.KeccakHash.digestBytes
    (LeanVM.Protocol.Verifier.fiatShamirIv ((stackedOf prog).map kOf).toList)

theorem stackWrites_length (n : Nat) (ts : List (List Nat)) :
    (stackWrites n ts).length = 12 * n := by
  simp only [stackWrites, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- Before the first instruction, the stacked words are zeros. -/
theorem stackedUpTo_zero (n : Nat) (ts : List (List Nat)) :
    stackedUpTo n 0 ts = Array.replicate (n <<< busBits) 0 := by
  simp [stackedUpTo]

/-- After the last instruction, the stacked words are the stacked bytecode. -/
theorem stackedUpTo_all (prog : List Op) :
    stackedUpTo prog.length prog.length (tuplesOf prog) = stackedOf prog := by
  have hl : (tuplesOf prog).length = prog.length := List.length_map _
  rw [stackedUpTo, List.take_of_length_le (by rw [stackWrites_length]), stackedOf, stackBytecode, hl]

/-! ## Memory -/

/-- The words `ws` at `ptr`, each 8 bytes of data memory, as `VecBody`'s elements. -/
def WordsAt (d : DataMem) (ptr : Nat) (ws : List Nat) : Prop :=
  ∀ j (h : j < ws.length), Mapped d (elemAddr ptr 8 j) 8 ∧ u64At d (elemAddr ptr 8 j) 0 = ws[j]

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory
then, where the blocks the function allocates lie. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a ↦ σ0.own a ∨ Unm m0 a

/-- The blocks live at `σ` and not at `σ0` were handed out since the entry: each byte the
runtime's then or not data memory (so off the stack and the function's frame). -/
def NewFrom (σ0 : RtState) (m0 : MachineData) (σ : RtState) : Prop :=
  ∀ b ∈ σ.live, b ∉ σ0.live → ∀ i < b.2,
    σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)

/-- `TABLES`' buffers in `d` are its buffers at the entry or blocks not live then: a block live at
the entry (the compiled program's, say) never becomes one. Where `Tb` holds, `TABLES` is built: it has buffers
(`built_of_tabFrom`). Its 56 bytes are the entry's, or it was not built then and is now (`TabSince`). -/
def TabFrom [Kraken.Labels] (Tb : Prop) (σ0 : RtState) (m0 : MachineData) (d : DataMem) : Prop :=
  (Tb → gPowBlocks d ≠ []) ∧ (∀ b ∈ gPowBlocks d, b ∈ gPowBlocks m0.dmem ∨ b ∉ σ0.live) ∧ TabSince m0.dmem d

/-- **The runtime along the function**, the function holding the blocks `nb`: the direction flag
clear; the runtime at `σ`; `TABLES`; every block live at the entry live; the blocks live now and
not then among `nb` or `TABLES`' buffers, all handed out since the entry (`NewFrom`); `nb` handed
out since the entry, none of them `TABLES`' buffers; `TABLES`' buffers its buffers at the entry or
new, and `TABLES` built where `Tb` holds (`TabFrom`); the hole as at the entry (`HoleKept`). -/
def RtIn [Kraken.Labels] (Tb : Prop) (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (nb : List HeapBlock)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ, ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d ∧ GPowTablesAt σ d.dmem ∧
    KeepsLive σ0 σ ∧ NewLiveIn σ0 σ d.dmem nb ∧ Owned σ0 m0 σ nb ∧ NewFrom σ0 m0 σ ∧
    (∀ b ∈ nb, b ∉ gPowBlocks d.dmem) ∧ TabFrom Tb σ0 m0 d.dmem ∧ HoleKept m0 d

/-! ## `bytecode.blocks`' trees -/

/-- A node of the `BTreeMap<u64, Vec<u16>>` that a block of the stacked words becomes: its address,
its entries (the key, its `Vec<u16>`'s capacity, buffer and length) and its children. -/
inductive PNode where
  | mk (addr : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode)

/-- The node's address. -/
def PNode.addr : PNode → BitVec 64
  | .mk a _ _ => a

/-- The subtree's entries. -/
def PNode.count : PNode → Nat
  | .mk _ vals edges => vals.length + (edges.attach.map fun ⟨c, _⟩ ↦ c.count).sum

/-- The subtree's blocks: each node (368 bytes a leaf, 464 an internal node), each entry's
`Vec<u16>`'s buffer. -/
def PNode.blocks : PNode → List HeapBlock
  | .mk a vals edges => (a, if edges.isEmpty then 368 else 464) ::
      (vals.flatMap fun v ↦ vecBlock 2 v.2.1 v.2.2.1) ++
      (edges.attach.map fun ⟨c, _⟩ ↦ c.blocks).flatten

/-- **The subtree's shape** at height `h`, its parent `par` (none at the root), as `Program::new`'s
nodes lay it out: `parent` at `0` (`0` at the root), the keys at `8`, the values at `96` (24 bytes
each), `parent_idx` at `360`, `len` at `362`, the edges at `368`; at most eleven entries, each
`Vec<u16>` within its capacity, below `2^63`; a leaf at height `0`, otherwise one more child than
entries, each at its edge, at height `h - 1`. -/
def PShape (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) : PNode → Prop
  | .mk a vals edges =>
    vals.length ≤ 11 ∧ WordAt d (off a 362) 2 vals.length ∧
    (match par with
      | none => UsizeAt d a 0
      | some (p, j) => UsizeAt d a p.toNat ∧ WordAt d (off a 360) 2 j) ∧
    (∀ i (hi : i < vals.length), UsizeAt d (off a (8 + 8 * i)) vals[i].1 ∧
      UsizeAt d (off a (96 + 24 * i)) vals[i].2.1 ∧
      UsizeAt d (off a (104 + 24 * i)) vals[i].2.2.1 ∧
      UsizeAt d (off a (112 + 24 * i)) vals[i].2.2.2 ∧
      vals[i].2.2.2 ≤ vals[i].2.1 ∧ vals[i].2.1 < 2 ^ 63) ∧
    (h = 0 → edges = []) ∧
    (0 < h → edges.length = vals.length + 1 ∧
      ∀ j (hj : j < edges.length), UsizeAt d (off a (368 + 8 * j)) edges[j].addr.toNat ∧
        PShape d (h - 1) (some (a, j)) edges[j])
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hj)
  simp only [PNode.mk.sizeOf_spec]
  omega

/-- **The map** of root `root`, height `height` and length `len`: empty (`root` `0`), or the tree
`t` of that shape. -/
def TreeAt (d : DataMem) (root height len : Nat) : Option PNode → Prop
  | none => root = 0 ∧ len = 0
  | some t => root = t.addr.toNat ∧ root ≠ 0 ∧ t.count = len ∧ PShape d height none t

/-- The map's blocks. -/
def treeBlocks : Option PNode → List HeapBlock
  | none => []
  | some t => t.blocks

/-! ## The run -/

/-- **A run of `Program::new`**: the code at `k`, the entry state `m0`, the runtime `σ0`, the
compiled program's bytes `cbs`, instructions `prog`, hints `hints` and blocks `cbl`. -/
structure Run where
  k : Nat
  σ0 : RtState
  cbs : List UInt8
  prog : List Op
  hints : List (Nat × List RHint)
  cbl : List HeapBlock
  m0 : MachineData

namespace Run

section
variable [Host] (rt : Runtime) (S : Nat) (r : Run)

/-- The code placed and the entry's precondition. -/
def Ok : Prop := Placed code r.k ∧ ProgramNewPre rt S r.σ0 r.cbs r.prog r.hints r.cbl r.m0

/-- At cut `c` with the facts `P` and the ghosts `g`. -/
abbrev At (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 r.k r.m0 fsz (Out r.σ0 S r.m0) (Hp r.σ0 r.m0) c P g st (rtRel r.σ0.own)

/-- At cut `c` with the facts `P`, for some ghosts. -/
def In (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, r.At S c P g st

/-- From cut `c` with the facts `P`, the machine inevitably reaches `R`. -/
def Reach (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (R : MachineState → Prop) :
    Prop :=
  ∀ g st, r.At S c P g st → Eventually (step1 Host.exe) R st

/-- **The end**: `ProgramNewSpec`'s return, or a stop entry. -/
def Done (st : MachineState) : Prop :=
  (st.pc = retOf r.m0 ∧ rspOf st.data = rspOf r.m0 + 8#64 ∧
    ProgramNewPost rt S r.σ0 r.cbs r.prog r.cbl r.m0 st.data) ∨ AtAllocFailure st

end

end Run

/-! ## The boundary cuts' facts -/

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- The encode loop's ghosts: `n` (30) positive, below `2^57`; the stacked buffer (31) 8-byte
aligned (`calloc`'s); `prog`'s buffer (33); the stacked buffer's capacity (36) `16 n`; the
multiples of `n` (40 to 55, `encMult`), ghost 48 the stacked buffer plus `24 n`. -/
def EncG (g : Nat → BitVec 64) : Prop :=
  0 < r.prog.length ∧ r.prog.length < 2 ^ 57 ∧ (g 31).toNat % 8 = 0 ∧
    g 30 = BitVec.ofNat 64 r.prog.length ∧
    g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8) ∧ g 36 = BitVec.ofNat 64 (16 * r.prog.length) ∧
    (∀ i (h : i < encMult.length), i ≠ 8 →
      g (40 + i) = BitVec.ofNat 64 (encMult[i] * r.prog.length)) ∧
    g 48 = g 31 + BitVec.ofNat 64 (24 * r.prog.length)

/-- **At `arm j`, instruction `pc`**: `j` its tag; those before it encoded; ghosts `32` `pc`, `34`
`48 (n - pc)`, `35` its address; the stacked buffer (`128 n` bytes) the function's, holding the
words of the instructions before it; past the first instruction `TABLES` is built. -/
def PArm (pc j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ h : pc < r.prog.length, opTag r.prog[pc] = j ∧ (∀ op ∈ r.prog.take pc, (encode op).isSome) ∧
    g 32 = BitVec.ofNat 64 pc ∧ g 34 = BitVec.ofNat 64 (48 * (r.prog.length - pc)) ∧
    g 35 = g 33 + BitVec.ofNat 64 (48 * pc) ∧ EncG r g ∧
    RtIn (0 < pc) rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d ∧
    WordsAt d.dmem (g 31).toNat (stackedUpTo r.prog.length pc (tuplesOf (r.prog.take pc))).toList

/-- **At `valid0`**: every instruction encoded, the stacked buffer holding `stackedOf prog`. -/
def PValid0 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ op ∈ r.prog, (encode op).isSome) ∧ EncG r g ∧
    RtIn True rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d ∧
    WordsAt d.dmem (g 31).toNat (stackedOf r.prog).toList

/-- **At `err87`**: an instruction `encode` rejects (a `KECCAK`'s flags). -/
def PErr87 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ op ∈ r.prog, encode op = none) ∧ EncG r g ∧ RtIn False rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d

/-- **At `err`**: `Program::new` fails; the stacked buffer (capacity ghost `36`, buffer `31`; no
block for capacity `0`) the function's. -/
def PErr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ e, programNewE r.prog = .error e) ∧ RtIn False rt r.σ0 r.m0 (vecBlock 8 (g 36).toNat (g 31).toNat) d

/-- **At `iv`**: the check passed; the stacked buffer holding `stackedOf prog`. -/
def PIv (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  programNewE r.prog = .ok (stackedOf r.prog) ∧ EncG r g ∧
    RtIn True rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d ∧
    WordsAt d.dmem (g 31).toNat (stackedOf r.prog).toList

/-- The blocks' loop after `cj` blocks, the function holding `extra` besides: ghost `40` and the
stacked capacity (36) `16 n`; `bytecode.blocks`' capacity (64) `nBlk n`, buffer (65), length (66)
`cj`, its shape; the IV's words (60 to 63); the stacked words, their buffer (31) 8-byte aligned;
the function's blocks the stacked buffer, `bytecode.blocks`' and `extra`. -/
def BlkG (cj : Nat) (extra : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  programNewE r.prog = .ok (stackedOf r.prog) ∧ 0 < r.prog.length ∧ r.prog.length < 2 ^ 57 ∧
    (g 31).toNat % 8 = 0 ∧
    g 40 = BitVec.ofNat 64 (16 * r.prog.length) ∧ g 36 = BitVec.ofNat 64 (16 * r.prog.length) ∧
    g 64 = BitVec.ofNat 64 (nBlk r.prog.length) ∧ g 66 = BitVec.ofNat 64 cj ∧
    (∀ j < 4, g (60 + j) = BitVec.ofNat 64 (bsWord (ivBytes r.prog) (8 * j) 8)) ∧
    WordsAt d.dmem (g 31).toNat (stackedOf r.prog).toList ∧
    BlocksShape d.dmem (nBlk r.prog.length) (g 65).toNat cj ∧
    RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ extra) d

/-- **At `chunk`, block `cj`**: `cj` blocks pushed, one more to go; ghost `67` the words left, `68`
the block's first word's address. -/
def PChunk (cj : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkG rt r cj [] g d ∧ cj < nBlk r.prog.length ∧
    g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * cj) ∧
    g 68 = g 31 + BitVec.ofNat 64 (8 * (2 ^ 14 * cj))

/-- **At `coll`, block `cj`**: its map built (`TreeAt`; root ghost `69`, height `70`, length `71`,
at most `2^14`, one entry per word of the block at most), the function holding its blocks besides;
ghost `67` the words left after it, `72` its end's address. -/
def PColl (cj : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t : Option PNode, BlkG rt r cj (treeBlocks t) g d ∧ cj < nBlk r.prog.length ∧
    g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * (cj + 1)) ∧
    g 72 = g 31 + BitVec.ofNat 64 (8 * min (16 * r.prog.length) (2 ^ 14 * (cj + 1))) ∧
    TreeAt d.dmem (g 69).toNat (g 70).toNat (g 71).toNat t ∧ (g 71).toNat ≤ 2 ^ 14

/-- **At `fin`**: every block pushed. -/
def PFin (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkG rt r (nBlk r.prog.length) [] g d

end

/-- **A block's map built** (`.LBB188_227`, W4's end and W5's start): RBX the root (ghost `69`),
`24(%rsp)` the height (`70`, `chunkW`'s), `32(%rsp)` the length (`71`); R13 the words left after
the block (`67`), `144(%rsp)` its end (`72`; RBP equals it by the loop's exit test and is dead). -/
def coll : Cut2 :=
  mk label_227Offset [(.rbx, .var 69), (.r13, .var 67)]
    (chunkW ++ [slotW 32 (.var 71), slotW 144 (.var 72)])

/-! ## The steps -/

section
variable [Host] (rt : Runtime) (S : Nat)

/-- **P0**: from the entry to the first instruction's arm, or to `err` (no instruction). -/
def EntryStep : Prop :=
  ∀ r : Run, r.Ok rt S → Eventually (step1 Host.exe)
    (fun st ↦ AtAllocFailure st ∨ (∃ j, r.In S (arm j) (PArm rt r 0 j) st) ∨ r.In S err (PErr rt r) st)
    ⟨r.m0, Host.addrOf r.k⟩

/-- **W1**: an instruction encoded and stored, to the next one's arm, `valid0` or `err87`. -/
def EncStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ pc j, r.Reach S (arm j) (PArm rt r pc j) fun st ↦ AtAllocFailure st ∨
    (∃ j', r.In S (arm j') (PArm rt r (pc + 1) j') st) ∨ r.In S valid0 (PValid0 rt r) st ∨
    r.In S err87 (PErr87 rt r) st

/-- **W2**: the check, to `iv` or `err`. -/
def ValidStep : Prop :=
  ∀ r : Run, r.Ok rt S → r.Reach S valid0 (PValid0 rt r) fun st ↦ AtAllocFailure st ∨
    r.In S iv (PIv rt r) st ∨ r.In S err (PErr rt r) st

/-- **W3, the IV**: to the first block. -/
def IvStep : Prop :=
  ∀ r : Run, r.Ok rt S → r.Reach S iv (PIv rt r) fun st ↦ AtAllocFailure st ∨
    r.In S chunk (PChunk rt r 0) st

/-- **W4**: block `cj`'s map built. -/
def ChunkStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj, r.Reach S chunk (PChunk rt r cj) fun st ↦ AtAllocFailure st ∨
    r.In S coll (PColl rt r cj) st

/-- **W5**: block `cj`'s map collected, sorted and pushed, to the next block or `fin`. -/
def CollStep : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj, r.Reach S coll (PColl rt r cj) fun st ↦ AtAllocFailure st ∨
    r.In S chunk (PChunk rt r (cj + 1)) st ∨ r.In S fin (PFin rt r) st

/-- **W3, the result**: to the return. -/
def FinStep : Prop :=
  ∀ r : Run, r.Ok rt S → r.Reach S fin (PFin rt r) (r.Done rt S)

/-- **P9, `err`**: the compiled program dropped, the stacked buffer freed, to the return. -/
def ErrStep : Prop :=
  ∀ r : Run, r.Ok rt S → r.Reach S err (PErr rt r) (r.Done rt S)

/-- **P9, `err87`**: the stacked buffer freed, the compiled program dropped, to the return. -/
def Err87Step : Prop :=
  ∀ r : Run, r.Ok rt S → r.Reach S err87 (PErr87 rt r) (r.Done rt S)

end

end

end ProverX64V3Clmul.Shim.ProgramNew
