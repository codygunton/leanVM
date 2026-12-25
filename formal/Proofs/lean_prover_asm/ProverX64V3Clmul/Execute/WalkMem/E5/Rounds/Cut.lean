module

public import Elf.X64.Sym.Cfg.At
public import ProverAsm.Keccak.X64.Layout
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData

/-!
# `walk::<Mem>`'s `KECCAK` handler: the inlined `keccak_f`'s cuts (x86-64)

`primitives::hash::keccak_f(&mut lanes)` (`execute.rs:1437`) is inlined into `walk::<Mem>` as the
loop `.LBB484_700` (directive 4303), two rounds a turn, the turn's second round from directive
4492; the round constants are `.Lanon.94652743c5a109e45c8ff487e7f2c5e1.142` (`Keccak.rcLabel`),
read at the turn's counter (`112(%rsp)`, `8 + 16 k` in turn `k`) less 8, then at it. The lanes go
in from the frame's slots `752 + 8 i` (directive 4237, after their push on `keccak_steps`) and come
back to them (directive 4718, after the loop).

The cuts (`Sym.Cfg`), as `ProverAsm.Keccak.X64.Scalar`'s for the standalone `keccak_f`: region 0
the walk's frame from `R - 8` (2696 bytes, a slot `o` at `o + 8`; RSP `R` is `.ptr 0 8`), region 1
the round constants (ghost 18, at their label). At the loop's head (`head k`) and the second
round's start (`mid k`) lane `i` is ghost `20 + i` (`headLoc`, `midLoc`) and column parity `x`
ghost `45 + x` (`headPar`, `midPar`); the counter is a literal. `pre` (4237) has the lanes in the
slots, `post` (4718) has them back there.

`Fact a j`: the lanes are `keccakF1600`'s first `j` rounds of `a`, the parities theirs. The writes:
the frame's ranges `lim0`, none of the loop's locals.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Keccak.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-! ## The cuts -/

/-- Where a lane is at a cut: a register or 8 bytes of the frame (region 0's offset). -/
inductive SLoc where
  | reg (r : Reg64)
  | slot (off : Nat)
  deriving DecidableEq

/-- Where the lanes are at the loop's head. -/
def headLoc : List (SLoc × Nat) :=
  [(.reg .rbx, 0), (.slot 456, 1), (.slot 136, 2), (.slot 1248, 3), (.slot 752, 4),
    (.slot 432, 5), (.slot 1256, 6), (.slot 1016, 7), (.slot 104, 8), (.slot 1008, 9),
    (.reg .rsi, 10), (.slot 1024, 11), (.reg .r12, 12), (.slot 440, 13), (.slot 976, 14),
    (.slot 728, 15), (.reg .rdi, 16), (.slot 1320, 17), (.reg .r9, 18), (.slot 1296, 19),
    (.slot 1312, 20), (.slot 1472, 21), (.reg .r11, 22), (.slot 1288, 23), (.reg .rbp, 24)]

/-- The registers of the column parities at the loop's head, column `x` the `x`th. -/
def headPar : List Reg64 := [.r14, .rax, .r15, .rcx, .r8]

/-- Where the lanes are at the second round's start (lanes 0 and 21 in two places). -/
def midLoc : List (SLoc × Nat) :=
  [(.reg .rdi, 0), (.slot 2144, 0), (.slot 1864, 1), (.slot 1872, 2), (.slot 1256, 3),
    (.slot 1888, 4), (.slot 1880, 5), (.slot 1248, 6), (.slot 1848, 7), (.slot 1856, 8),
    (.slot 1008, 9), (.slot 1016, 10), (.slot 1296, 11), (.reg .r12, 12), (.slot 440, 13),
    (.slot 1312, 14), (.slot 1288, 15), (.slot 432, 16), (.slot 1320, 17), (.reg .r14, 18),
    (.slot 1024, 19), (.reg .r9, 20), (.reg .rbx, 21), (.slot 1400, 21), (.reg .rsi, 22),
    (.reg .r15, 23), (.reg .rcx, 24)]

/-- The registers of the column parities at the second round's start. -/
def midPar : List Reg64 := [.rax, .r10, .r8, .rdx, .rbp]

/-- Where the lanes are before and after the loop: the slots `752 + 8 i`. -/
def slotLoc : List (SLoc × Nat) := (List.range 25).map fun i ↦ (.slot (760 + 8 * i), i)

/-- The regions: the frame from `R - 8`, the round constants. -/
def cutRs : List (Nat × Nat) := [(17, 2696), (18, 192)]

/-- The round constants' label is region 1's base. -/
def rcAlias : List (Sym × Nat × Int) := [(.label ProverAsm.Statement.Keccak.rcLabel, 1, 0)]

/-- The counter's slot (`112(%rsp)`). -/
def ctrOff : Nat := 120

/-- A cut at directive `i`: RSP `R`, the lanes at `L`, the parities in `P`, the counter `ctr`. -/
def mkCut (i : Nat) (L : List (SLoc × Nat)) (P : List Reg64) (ctr : Option Nat) : Cut where
  i := i
  rs := cutRs
  regs := (.rsp, .ptr 0 8) :: (L.filterMap fun p ↦ match p.1 with
      | .reg r => some (r, .var (20 + p.2))
      | .slot _ => none) ++ P.zipIdx.map fun p ↦ (p.1, .var (45 + p.2))
  words := (ctr.map fun c ↦ [⟨0, ctrOff, 8, .lit c⟩]).getD [] ++
    L.filterMap fun p ↦ match p.1 with
      | .slot o => some ⟨0, o, 8, .var (20 + p.2)⟩
      | .reg _ => none
  aliases := rcAlias

/-- The loop's head in turn `k`. -/
def head (k : Nat) : Cut := mkCut 4303 headLoc headPar (some (8 + 16 * k))

/-- The second round's start in turn `k`. -/
def mid (k : Nat) : Cut := mkCut 4492 midLoc midPar (some (8 + 16 * k))

/-- Before the loop: the lanes in their slots. -/
def pre : Cut := mkCut 4237 slotLoc [] none

/-- After the loop: the lanes back in their slots. -/
def post : Cut := mkCut 4718 slotLoc [] none

/-- The cut after `j` rounds. -/
def node (j : Nat) : Cut := if j % 2 = 0 then head (j / 2) else mid (j / 2)

/-- Where the walks stop. -/
def cuts : List Nat := [4303, 4492, 4718]

/-- The frame's bytes the loop writes (region 0's ranges): its spills, the counter, the lanes'
slots. None is a local of the walk's loop (`Bridge.localRanges false`). -/
def lim0 : List (Nat × Nat × Nat) :=
  [(0, 104, 112), (0, 120, 144), (0, 432, 448), (0, 456, 464), (0, 728, 736), (0, 752, 960),
    (0, 976, 984), (0, 1008, 1032), (0, 1248, 1264), (0, 1288, 1304), (0, 1312, 1328),
    (0, 1400, 1408), (0, 1472, 1480), (0, 1840, 1896), (0, 2144, 2152)]

/-- A location's value in a leaf. -/
def locSym (S : SState) : SLoc → Sym
  | .reg r => (S.reg r).getD (.lit 0)
  | .slot o => loadSym (S.mem ++ S.known) 0 o 8

/-- The substitution to a cut whose lanes are at `L` and parities in `P`: each ghost the leaf's
value at its (first) location. -/
def sigmaOf (S : SState) (L : List (SLoc × Nat)) (P : List Reg64) : List (Nat × Sym) :=
  ((List.range 25).map fun j ↦
      (20 + j, locSym S (((L.find? (·.2 == j)).map (·.1)).getD (.reg .rax)))) ++
    P.zipIdx.map fun p ↦ (45 + p.2, locSym S (.reg p.1))

/-! ## The checks -/

/-- The lanes at a cut, in the normal form. -/
def lanesNF : Vector NF 25 := Vector.ofFn fun i ↦ .atom (.var (20 + i.val))

/-- The parities at a cut, in the normal form. -/
def parNF : Vector NF 5 := Vector.ofFn fun x ↦ .atom (.var (45 + x.val))

/-- The model's round from a cut, the round constant at offset `o` of region 1. -/
def modelR (o : Nat) : Vector NF 25 × Vector NF 5 :=
  round (nfOps (.atom (.load 1 o 8))) 5 lanesNF lanesNF parNF 0

/-- The substitution's lanes are the model's round, its parities those of the round's output. -/
def NfOk (σ : List (Nat × Sym)) (o : Nat) : Prop :=
  (∀ i (h : i < 25), NF.beq (toNF (sv σ (20 + i))) (modelR o).1[i] = true) ∧
    ∀ x (h : x < 5), NF.beq (toNF (sv σ (45 + x))) (parities (nfOps .zero) (modelR o).1)[x] = true

instance (σ : List (Nat × Sym)) (o : Nat) : Decidable (NfOk σ o) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **An edge between rounds**: the leaf `S` of a walk from `A` is at `B` under `σ`, which keeps
ghost 18, and is a round further, the round constant at offset `o`. -/
def EdgeChk (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (o : Nat) : Prop :=
  edgeOk σ A B 2 S lim0 = true ∧ σ.lookup 18 = none ∧ NfOk σ o

instance (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (o : Nat) :
    Decidable (EdgeChk σ A B S o) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The loop's entry**: the leaf from `pre` is at `head 0` under `σ`, which keeps ghost 18 and
the lanes, and gives each parity the lanes'. -/
def EntryChk (σ : List (Nat × Sym)) (S : SState) : Prop :=
  edgeOk σ pre (head 0) 2 S lim0 = true ∧ σ.lookup 18 = none ∧
    (∀ i (h : i < 25), sv σ (20 + i) = .var (20 + i)) ∧
    ∀ x (h : x < 5), NF.beq (toNF (sv σ (45 + x))) (parities (nfOps .zero) lanesNF)[x] = true

instance (σ : List (Nat × Sym)) (S : SState) : Decidable (EntryChk σ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **The loop's exit**: the last walk's leaf is at `post` under `σ`, which keeps ghost 18, each
lane the model's last round. -/
def ExitChk (σ : List (Nat × Sym)) (S : SState) : Prop :=
  edgeOk σ (mid 11) post 2 S lim0 = true ∧ σ.lookup 18 = none ∧
    ∀ i (h : i < 25), NF.beq (toNF (sv σ (20 + i))) (modelR 184).1[i] = true

instance (σ : List (Nat × Sym)) (S : SState) : Decidable (ExitChk σ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## The invariant -/

/-- The lanes at a cut, from its ghosts. -/
def lanesG (g : Nat → BitVec 64) : KeccakState :=
  Vector.ofFn fun i ↦ UInt64.ofBitVec (g (20 + i.val))

/-- The parities at a cut, from its ghosts. -/
def parG (g : Nat → BitVec 64) : Vector UInt64 5 :=
  Vector.ofFn fun x ↦ UInt64.ofBitVec (g (45 + x.val))

/-- The first `j` rounds of Keccak-f[1600]. -/
def afterRounds (a : KeccakState) (j : Nat) : KeccakState := (keccakRC.take j).foldl roundLanes a

/-- What the loop may write: the frame's ranges `lim0`, from its base ghost 17. -/
def Xr (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  ∃ q ∈ lim0, (g 17).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (g 17).toNat + q.2.2

/-- **The invariant after `j` rounds** of `a`: ghost 18 the round constants' label, the lanes the
first `j` rounds of `a`, the parities theirs, the direction flag `df`. -/
def Fact [Kraken.Labels] (a : KeccakState) (df : Bool) (j : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  j < 24 ∧ g 18 = (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec ∧ lanesG g = afterRounds a j ∧
    parG g = parities u64Ops (lanesG g) ∧ d.df = df

/-- Before the loop: ghost 18 the round constants' label, the lanes `a`, the direction flag
`df`. -/
def PreFact [Kraken.Labels] (a : KeccakState) (df : Bool) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  g 18 = (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec ∧ lanesG g = a ∧ d.df = df

/-- After the loop: the lanes Keccak-f[1600] of `a`, the direction flag `df`. -/
def PostFact (a : KeccakState) (df : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  lanesG g = keccakF1600 a ∧ d.df = df

end

end ProverX64V3Clmul.Execute.WalkMem.E5.Rounds
