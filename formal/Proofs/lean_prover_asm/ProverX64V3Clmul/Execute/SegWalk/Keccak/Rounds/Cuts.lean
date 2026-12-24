module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Keccak.X64.Norm
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the rounds: the cuts

`keccak_f` of the lanes at `848(%rsp)`, inlined (directives 5769 to 6260):

- the prologue (5769 to 5835) loads the lanes, spills most of them to the frame and computes the
  column parities, stores the counter `8` at `48(%rsp)`;
- the loop `.LBB520_915` (5836 to 6216) runs two rounds an iteration: the first (to 6027) reads
  the lanes where `headL` says and the parities from `headP`, and leaves its output where `midL`
  says, its output's parities in `midP`; the second (to 6216) leaves its output where `headL`
  says, its parities in `headP`, and adds `16` to the counter, back to the head unless it is `200`;
- the epilogue (6217 to 6259) copies the lanes back to `848(%rsp)`.

The round constants are read through the counter: `-8(%rax,%rcx)` and `(%rax,%rcx)`, RAX the
counter and RCX the table (`rcLabel`). At the head and the middle cut, region 1 is iteration `j`'s
pair of round constants (ghost 18, `RC[2 j]` and `RC[2 j + 1]`), the counter plus the table
(`rcIdx`) its offset `8`.

Every cut's region 0 is the frame from `R - 8` (ghost 17, `Input.frameR`). A lane or a parity in a
register is a ghost (`Loc.r`), one in the frame a load from region 0 (`Loc.s`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Keccak.X64

@[expose] public section

/-- Where a lane or a parity is: register `r` (ghost `j` at a cut), or the frame word at `o(%rsp)`
(region 0's `o + 8`). -/
inductive Loc where
  | r (r : Reg64) (j : Nat)
  | s (o : Nat)
  deriving DecidableEq

/-- A location's value at a cut, as an atom: its ghost, or its load from region 0. -/
def Loc.atom : Loc → Sym
  | .r _ j => .var j
  | .s o => .load 0 (o + 8) 8

/-- Where the lanes are at the loop's head (and at its back edge). -/
def headL : Vector Loc 25 :=
  #v[.r .rbx 20, .s 472, .s 96, .s 504, .s 144, .s 24, .s 800, .s 792, .s 32, .s 184, .r .rdi 30,
    .s 512, .r .r12 32, .s 784, .s 160, .s 112, .r .r9 36, .s 1056, .r .r11 38, .s 840, .s 1048,
    .s 1064, .r .rbp 42, .s 832, .r .rcx 44]

/-- Where the column parities are at the loop's head. -/
def headP : Vector Loc 5 := #v[.r .rdx 50, .r .rax 51, .r .rsi 52, .r .r14 53, .r .r10 54]

/-- Where the lanes are after the first round of an iteration (6027). -/
def midL : Vector Loc 25 :=
  #v[.r .rsi 20, .s 1128, .s 1512, .s 800, .s 1528, .s 1520, .s 504, .s 1496, .s 1504, .s 184,
    .s 792, .s 840, .r .r12 32, .s 784, .s 1048, .s 832, .s 24, .s 1056, .r .r9 38, .s 512,
    .r .r8 40, .r .rbx 41, .r .rdx 42, .r .r11 43, .r .rdi 44]

/-- Where the first round's output's parities are (6027). -/
def midP : Vector Loc 5 := #v[.r .rax 50, .r .r10 51, .r .r13 52, .r .rcx 53, .r .r14 54]

/-- The frame words that hold a copy of a lane in a register at 6027: `1864` lane 0 (RSI),
`1064` lane 21 (RBX), `32` lane 22 (RDX), `112` lane 23 (R11), with the register and its ghost. -/
def midDup : List (Nat × Reg64 × Nat) :=
  [(1864, .rsi, 20), (1064, .rbx, 41), (32, .rdx, 42), (112, .r11, 43)]

/-- Where the lanes are at the rounds' entry and end: `848(%rsp)`, a word each. -/
def lanesL : Vector Loc 25 := Vector.ofFn fun i ↦ .s (848 + 8 * i.val)

/-- The registers of the locations as a cut's: each its ghost. -/
def regsOf (L : List Loc) : List (Reg64 × Sym) :=
  L.filterMap fun
    | .r r j => some (r, .var j)
    | .s _ => none

/-- The register of the first location of `Ls` with ghost `j`. -/
def regOf (Ls : List Loc) (j : Nat) : Option Reg64 :=
  Ls.findSome? fun
    | .r r j' => if j' = j then some r else none
    | .s _ => none

/-- A cut's ghosts: the frame's base `R - 8` (17), the round constants' pair `rcb` (18), and each
register location's ghost, the register's value at `d`. -/
def gLoc (L : List Loc) (R rcb : BitVec 64) (d : MachineData) (j : Nat) : BitVec 64 :=
  if j = 17 then R - 8#64 else if j = 18 then rcb else ((regOf L j).map d.regs.get64).getD 0

/-- A frame location's word lies in the frame. -/
def Loc.inFr : Loc → Bool
  | .s o => decide (o + 16 ≤ 2808)
  | .r _ _ => true

/-- The counter plus the round constants' table: the address of iteration `j`'s second round
constant, region 1's `8`. -/
def rcIdx : Sym := .bin .add .W64 (.load 0 56 8) (.label ProverAsm.Statement.Keccak.rcLabel)

/-- The frame from `R - 8` (ghost 17). -/
def frameR : Nat × Nat := (17, 2808)

/-- **The rounds' entry** (5769): RSP `R`. -/
def cP : Cut2 where
  i := 5769
  rs := [frameR]
  regs := [(.rsp, .ptr 0 8)]
  words := []

/-- The locations of the loop's head. -/
def headLocs : List Loc := headL.toList ++ headP.toList

/-- **The loop's head** (5836): the lanes and the parities, the round constants' pair. -/
def cH : Cut2 where
  i := 5836
  rs := [frameR, (18, 16)]
  regs := (.rsp, .ptr 0 8) :: regsOf headLocs
  words := []
  aliases := [(rcIdx, 1, 8)]
  ro := [1]

/-- The locations after the first round. -/
def midLocs : List Loc := midL.toList ++ midP.toList

/-- **After the first round** (6027): the lanes, the parities, the copies `midDup`, the round
constants' pair. -/
def cM : Cut2 where
  i := 6027
  rs := [frameR, (18, 16)]
  regs := (.rsp, .ptr 0 8) :: regsOf midLocs
  words := midDup.map fun p ↦ ⟨0, p.1 + 8, 8, .var p.2.2⟩
  aliases := [(rcIdx, 1, 8)]
  ro := [1]

/-- The loop's back edge, `jne .LBB520_915` (6216). -/
def jt : List (Nat × Nat) := [(6216, 5836)]

/-- The counter after an iteration, `16 + 48(%rsp)`. -/
def ctrS : Sym := .bin .add .W64 (.lit 16) (.load 0 56 8)

/-- The back edge's test: the counter after the iteration not `200`. -/
def backC : SBool := .not (.cmp .eq .W64 ctrS (.lit 200))

/-- The first round's writes (region 0, from `R - 8`): frame words inside `fwOffs`, off `fp` at
`64`, the counter at `48`, the lanes at `848`, the flags' words and `out`. -/
def limA : List (Nat × Nat × Nat) :=
  [(0, 32, 48), (0, 104, 128), (0, 152, 160), (0, 168, 176), (0, 192, 472),
    (0, 480, 488), (0, 512, 528), (0, 792, 816), (0, 840, 856), (0, 1056, 1080), (0, 1136, 1144),
    (0, 1376, 1392), (0, 1504, 1744), (0, 1864, 1912)]

/-- The writes with the counter's: the prologue's and the second round's. -/
def limL : List (Nat × Nat × Nat) := limA ++ [(0, 56, 64)]

/-- The last iteration's writes: also the lanes at `848`. -/
def limX : List (Nat × Nat × Nat) := limL ++ [(0, 856, 1056)]

/-! ## The leaves' checks -/

/-- The 8 bytes of the frame word at `o(%rsp)` all of the write `e`. -/
def slotIs (S : SState) (o : Nat) (e : Sym) : Bool :=
  (List.range 8).all fun t ↦ findWrite 0 (o + 8 + t) S.mem == some (e, t)

/-- The value of the newest write at the frame word `o(%rsp)`. -/
def slotSym (S : SState) (o : Nat) : Sym := ((findWrite 0 (o + 8) S.mem).map Prod.fst).getD (.lit 0)

/-- What a leaf holds at a location: a register's value, or the value a write stored whole in the
frame word. -/
def locOut (S : SState) : Loc → Option Sym
  | .r r _ => S.reg r
  | .s o => if slotIs S o (slotSym S o) then some (slotSym S o) else none

/-- The value has the normal form `n`. -/
def nfIs (v : Option Sym) (n : NF) : Bool :=
  match v with
  | some e => NF.beq (toNF e) n
  | none => false

/-- The locations' atoms in the normal form. -/
def atomsOf {n : Nat} (L : Vector Loc n) : Vector NF n := L.map fun l ↦ .atom l.atom

/-- The round constant at region 1's `o`, in the normal form. -/
def rcNF (o : Nat) : NF := .atom (.load 1 o 8)

/-- **A round in the normal form** from the lanes at `L` and the parities at `P`, the round
constant at region 1's `o`. -/
def roundNF (o : Nat) (L : Vector Loc 25) (P : Vector Loc 5) : Vector NF 25 :=
  (ProverAsm.Model.Keccak.round (nfOps (rcNF o)) 5 (atomsOf L) (atomsOf L) (atomsOf P) 0).1

/-- The parities of lanes in the normal form. -/
def paritiesNF (a : Vector NF 25) : Vector NF 5 := ProverAsm.Model.Keccak.parities (nfOps .zero) a

/-- **A leaf holds the lanes `a` at `L` and their parities at `P`.** -/
def holdsNF (S : SState) (L : Vector Loc 25) (P : Vector Loc 5) (a : Vector NF 25) : Bool :=
  (List.finRange 25).all (fun i ↦ nfIs (locOut S L[i]) a[i]) &&
    (List.finRange 5).all fun x ↦ nfIs (locOut S P[x]) (paritiesNF a)[x]


end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds
