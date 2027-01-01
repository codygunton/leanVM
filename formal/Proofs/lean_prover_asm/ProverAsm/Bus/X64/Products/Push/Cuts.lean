module

public import ProverAsm.Bus.X64.Products.Cuts
public import ProverAsm.Bus.X64.Products.Kit.Walk
public import NativeRustcProverX64.Transcript.Proof.ObserveExec

/-!
# An inlined `ps.add_scalar(x)` of `prove_products_with`: its templates (x86-64)

The code has eight copies of `ps.add_scalar(x)`: for the two roots, and for the six nodes of a step of one level. Each has the same five places; a `Place` has their directives and where the limbs of `x` are.

| template | place | state |
|---|---|---|
| `atCnt` | the count's load | no challenge waits; a register has the `ProverState`'s address |
| `atDup` | the return of `duplex`, which the code calls where four scalars wait | |
| `atLane c` | the lanes' store, with `c < 4` scalars that wait | RDI is `c` |
| `atRes` | the return of `do_reserve_and_handle`, which the code calls where the proof has no room for 24 bytes | |
| `atHead` | the 24 bytes' store | RSI is the proof's length |

Region 0 is the frame from 8 bytes below RSP, region 1 the `ProverState`, region 2 the 24 bytes after the proof's. The ghosts of a place's limbs and registers are from 20 on.
-/

namespace ProverAsm.Bus.X64.Products.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open NativeRustcProverX64.Transcript.Observe (stored)
open ProverAsm.Bus.X64.Products.Kit (fw hasWord)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

@[expose] public section

/-- The frame's offset `o` is a multiple of `n`. -/
abbrev al (o n : Nat) : Sym × Nat := alignFactAt 0 (o + 8) n

/-- **A copy of `ps.add_scalar(x)`**: the directives of its places and of the one after it; the registers that have the `ProverState`'s address at the count's load (`src`) and after `duplex` (`dup`); the three limbs; the
words of the frame that it reads (`ws`); the registers that it keeps (`keep`); whether the frame has the address of the proof's `Vec` before (`has`, at 592); the aligned places (`bounds`); the ranges of the frame that the copy writes itself (`wr`). -/
structure Place where
  cnt : Nat
  dupRet : Nat
  lane : Nat
  resRet : Nat
  head : Nat
  next : Nat
  src : Reg64
  dup : Reg64
  limb : List Sym
  ws : List (Nat × Sym)
  keep : List (Reg64 × Sym)
  has : Bool
  bounds : List (Sym × Nat) := []
  wr : List (Nat × Nat) := []

namespace Place

variable (p : Place)

/-- The words that each template has. -/
def words : List Write := fw 64 (.ptr 1 0) :: p.ws.map fun w ↦ fw w.1 w.2

/-- The address of the proof's `Vec`, where the frame has it before the place. -/
def word592 : List Write := if p.has then [fw 592 (.ptr 1 240)] else []

/-- The count's load. -/
def atCnt : Cut2 where
  i := p.cnt
  rs := [(17, 3080), (18, 288)]
  regs := (.rsp, .ptr 0 8) :: (p.src, .ptr 1 0) :: p.keep
  words := p.words
  bounds := p.bounds

/-- The return of `duplex`. -/
def atDup : Cut2 where
  i := p.dupRet
  rs := [(17, 3080), (18, 288)]
  regs := (.rsp, .ptr 0 8) :: (p.dup, .ptr 1 0) :: p.keep.filter (·.1 ≠ p.dup)
  words := p.words
  bounds := p.bounds

/-- The lanes' store. -/
def atLane (c : Nat) : Cut2 where
  i := p.lane
  rs := [(17, 3080), (18, 288)]
  regs := (.rsp, .ptr 0 8) :: (.rdi, .lit c) :: p.keep
  words := p.words ++ p.word592
  bounds := p.bounds

/-- The return of `do_reserve_and_handle`. -/
def atRes : Cut2 where
  i := p.resRet
  rs := [(17, 3080), (18, 288)]
  regs := (.rsp, .ptr 0 8) :: p.keep
  words := p.words
  bounds := p.bounds

/-- The 24 bytes' store. Ghosts 30 and 31: the proof's buffer and its length. -/
def atHead : Cut2 where
  i := p.head
  rs := [(17, 3080), (18, 288), (19, 24)]
  regs := (.rsp, .ptr 0 8) :: (.rsi, .var 31) :: p.keep
  words := p.words ++ [⟨1, 0, 8, .lit 0⟩, ⟨1, 248, 8, .var 30⟩]
  aliases := [(.bin .add .W64 (.var 30) (.var 31), 2, 0)]
  bounds := p.bounds

/-- The targets of its jumps. -/
def cuts : List Nat := [p.lane, p.head, p.next]

end Place

/-- `2^59`, which R13 has. -/
abbrev c59 : Sym := .lit (2 ^ 59)

/-- The copy for the node `2 t + s` of a step of one level: the left node of tree `t`, or the right one. Ghosts: 20 to 22 limbs that are in the frame; 26 to 29 RBX, R12, R14, R15. -/
def node : Nat → Place
  | 0 => ⟨1564, 1572, 1574, 1996, 1592, 1605, .rdx, .r13, [.var 20, .var 21, .var 22], [(96, .var 20), (160, .var 21), (224, .var 22)], nodeKeep, true, [], []⟩
  | 1 => ⟨1605, 1613, 1615, 2004, 1631, 1642, .rcx, .r13, [.var 26, .var 28, .var 22], [(48, .var 22)], nodeKeep, true, [], []⟩
  | 2 => ⟨1642, 1650, 1652, 2012, 1670, 1683, .rcx, .r13, [.var 20, .var 21, .var 22], [(1440, .var 20), (56, .var 21), (40, .var 22)], nodeKeep, true, [], []⟩
  | 3 => ⟨1683, 1691, 1693, 2020, 1710, 1722, .rcx, .r13, [.var 20, .var 29, .var 22], [(336, .var 20), (464, .var 22)], nodeKeep, true, [], []⟩
  | 4 => ⟨1722, 1730, 1732, 2028, 1748, 1759, .rcx, .r13, [.var 20, .var 21, .var 22], [(384, .var 20), (392, .var 21), (304, .var 22)], nodeKeep, true, [al 384 16], []⟩
  | _ => ⟨1759, 1767, 1769, 2036, 1785, 1794, .rcx, .r13, [.var 20, .var 21, .var 22], [(352, .var 20), (360, .var 21), (512, .var 22)], nodeKeep, true, [al 352 16], []⟩
where nodeKeep : List (Reg64 × Sym) := [(.rbx, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 29), (.r13, c59)]

/-- The copy for a root: the first tree's, then the third's. -/
def root : Nat → Place
  | 0 => ⟨1272, 1280, 1281, 8841, 1298, 1308, .rax, .r12, [.var 20, .var 21, .var 22], [], [(.rbx, .var 20), (.r14, .var 21), (.r15, .var 22), (.r13, c59)], false, [], [(592, 600)]⟩
  | _ => ⟨1311, 1319, 1320, 8849, 1335, 1344, .rcx, .r12, [.var 20, .var 21, .var 22], [], [(.r15, .var 20), (.rbx, .var 21), (.r14, .var 22), (.r13, c59)], true, [], [(1184, 1192)]⟩

/-! ## The checks

Each check runs the code from a template and looks at the leaves: where they stop, on which condition, the registers, and the ranges that the walk writes. -/

/-- The state has these registers. -/
def argOk (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun r ↦ S.reg r.1 == some r.2

/-- The state has the lanes of the scalar, its tag and the next count, for `c` scalars that wait (`Observe.stored`). -/
def storedOk (S : SState) (x : List Sym) (c : Nat) : Bool :=
  (List.range 240).all fun j ↦ findWrite 1 j S.mem == stored (.bin .add .W64 (.load 1 232 8) (.lit 1)) (x.getD 0 (.lit 0)) (x.getD 1 (.lit 0)) (x.getD 2 (.lit 0)) c j

/-- The proof's length, as the code adds. -/
def lenSyms : List Sym := [.bin .add .W64 (.lit 24) (.var 31), .bin .add .W64 (.var 31) (.lit 24)]

/-- Four scalars wait. -/
def fullCond : SBool := .not (.cmp .eq .W64 (.load 1 232 8) (.lit 4))

/-- The proof's `Vec` has no room for 24 bytes. -/
def roomCond : SBool :=
  let free : Sym := .bin .sub .W64 (.load 1 240 8) (.load 1 256 8)
  .or (.cmp .ult .W64 free (.lit 23)) (.cmp .eq .W64 free (.lit 23))

/-- A ghost of the place or a literal. -/
def plain : Sym → Bool
  | .lit _ => true
  | .var i => Nat.ble 20 i && Nat.blt i 30
  | _ => false

namespace Place

variable (p : Place)

/-- The registers that the code after `duplex` has to have. -/
def keepDup : List (Reg64 × Sym) := p.keep.filter (·.1 ≠ p.dup)

/-- The ranges of `wr` in region 0. -/
def lims : List (Nat × Nat × Nat) := p.wr.map fun r ↦ (0, r.1 + 8, r.2 + 8)

/-- The place names only its own ghosts; the registers that it keeps are saved by a callee; the words of the frame that it reads are off the address of the proof's `Vec` and off the result of `duplex`. -/
def shapeOk : Bool :=
  Nat.beq p.limb.length 3 && p.limb.all plain && p.ws.all (fun w ↦ plain w.2 && Nat.ble (w.1 + 8) 3072 && Kit.clear [(592, 600), (672, 696), (64, 72)] w.1) && p.keep.all (fun r ↦ plain r.2 && calleeSaved r.1) &&
    calleeSaved p.dup && p.wr.all fun r ↦ Nat.ble r.1 r.2 && Nat.ble r.2 3072 && Kit.clear [(64, 72)] r.1 (r.2 - r.1) && p.ws.all fun w ↦ Nat.ble (w.1 + 8) r.1 || Nat.ble r.2 w.1

/-- **From the count's load**: to the lanes' store, or to `duplex` where four scalars wait. -/
def cntOk : Bool := match run code jumpTargets p.cuts p.cnt p.atCnt.S with
  | some [a, b] =>
    a.stop == .at p.lane && a.conds == [(fullCond, true)] && writesWithin a.S [] && argOk a.S ((.rsp, .ptr 0 8) :: (.rdi, .load 1 232 8) :: p.keep) &&
    b.stop == .call ProverAsm.Statement.TranscriptTier.duplexSym p.dupRet && b.conds == [(fullCond, false)] && writesWithin b.S [(0, 0, 8)] &&
      argOk b.S ((.rsp, .ptr 0 0) :: (.rdi, .ptr 0 680) :: (.rsi, .ptr 1 0) :: (p.dup, .ptr 1 0) :: p.keepDup)
  | _ => false

/-- **From the return of `duplex`**: to the lanes' store. -/
def dupOk : Bool := match run code jumpTargets p.cuts p.dupRet p.atDup.S with
  | some [a] => a.stop == .at p.lane && a.conds == [] && writesWithin a.S [] && argOk a.S ((.rsp, .ptr 0 8) :: (.rdi, .load 1 232 8) :: p.keep)
  | _ => false

/-- **From the lanes' store**, with `c` scalars that wait: to the 24 bytes' store, or to `do_reserve_and_handle` where the proof has no room. -/
def laneOk (c : Nat) : Bool := match run code jumpTargets p.cuts p.lane (p.atLane c).S with
  | some [a, b] =>
    a.stop == .call ProverAsm.Statement.TranscriptTier.reserveSym p.resRet && a.conds == [(roomCond, true)] && writesWithin a.S ((0, 0, 8) :: (1, 0, 240) :: p.lims) && hasWord (p.atLane c) a.S 0 600 (.ptr 1 240) && storedOk a.S p.limb c &&
      argOk a.S ((.rsp, .ptr 0 0) :: (.rdi, .ptr 1 240) :: (.rsi, .load 1 256 8) :: (.rdx, .lit 24) :: p.keep) &&
    b.stop == .at p.head && b.conds == [(roomCond, false)] && writesWithin b.S ((1, 0, 240) :: p.lims) && hasWord (p.atLane c) b.S 0 600 (.ptr 1 240) && storedOk b.S p.limb c && argOk b.S ((.rsp, .ptr 0 8) :: (.rsi, .load 1 256 8) :: p.keep)
  | _ => false

/-- **From the return of `do_reserve_and_handle`**: to the 24 bytes' store. -/
def resOk : Bool := match run code jumpTargets p.cuts p.resRet p.atRes.S with
  | some [a] => a.stop == .at p.head && a.conds == [] && writesWithin a.S [] && argOk a.S ((.rsp, .ptr 0 8) :: (.rsi, .load 1 256 8) :: p.keep)
  | _ => false

/-- **From the 24 bytes' store** to the place's end. -/
def headOk : Bool := match run code jumpTargets p.cuts p.head p.atHead.S with
  | some [a] => a.stop == .at p.next && a.conds == [] && writesWithin a.S ((1, 256, 264) :: (2, 0, 24) :: p.lims) && argOk a.S ((.rsp, .ptr 0 8) :: p.keep) &&
      (lenSyms.any fun v ↦ hasWord p.atHead a.S 1 256 v) && (List.range 3).all fun i ↦ hasWord p.atHead a.S 2 (8 * i) (p.limb.getD i (.lit 0))
  | _ => false

/-- **The code of the place is a copy of `ps.add_scalar(x)`.** -/
def ok : Bool := p.shapeOk && p.cntOk && p.dupOk && (List.range 4).all p.laneOk && p.resOk && p.headOk

end Place

end

end ProverAsm.Bus.X64.Products.Push
