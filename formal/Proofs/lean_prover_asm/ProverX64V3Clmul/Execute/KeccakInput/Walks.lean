module

public import ProverAsm.Runtime.X64.Fmt.Kit
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
public import ProverX64V3Clmul.Execute.KeccakInput.Model
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
public meta import ProverAsm.Runtime.X64.Fmt.Kit

/-!
# `isa::keccak::keccak_input` (x86-64): the cuts, the walks and their checks

`keccak_input(out, flags, &reads)` (RDI, ESI, RDX), ingested as `ProverX64V3Clmul.Execute.KeccakKeccakInput`. Region 0
is the frame, the 424 bytes below the entry's RSP (six pushes, 376 bytes of locals) and the return address; region 1 the
result (216 bytes); region 2 the reads (272 bytes, read only).

Two walks: from the entry to every return but one, and to the cut `copyC` at directive `176`, where the frame holds the
state with the two values in place (bytes `176` to `375`); from there the copy to the result. The loop over the 40
bytes of the values' place is unrolled, so the first walk has 50 leaves. A leaf is not named in the proof: `leafOk`
is a check that each passes, and `Spec.lean` derives the contract from the check.

- `src`: the byte of region `r` that a byte of a symbolic value copies, in the layout `odd`;
- `ZK`, `zc`: what a branch's condition says of the reads (a byte, a word, a word's high half or two words are zero);
- `valZ`, `flatZ`: what the model asks to be zero, with `val` and without.
-/

namespace ProverX64V3Clmul.Execute.KeccakInput

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakKeccakInput
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The frame below the entry's RSP. -/
abbrev fsz : Nat := 424

/-- The entry. -/
def entry : Cut2 := Cut2.entry fsz [(Reg64.rdi.idx, 216), (Reg64.rdx.idx, 272)] [] [] 0 [2]

/-- The state is in the frame, the values in place. -/
def copyC : Cut2 where
  i := 176
  rs := [(17, 432), (Reg64.rdi.idx, 216), (Reg64.rdx.idx, 272)]
  regs := [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0)]
  words := [⟨0, 424, 8, .var 16⟩, ⟨0, 416, 8, .var Reg64.rbp.idx⟩, ⟨0, 408, 8, .var Reg64.r15.idx⟩,
    ⟨0, 400, 8, .var Reg64.r14.idx⟩, ⟨0, 392, 8, .var Reg64.r13.idx⟩, ⟨0, 384, 8, .var Reg64.r12.idx⟩,
    ⟨0, 376, 8, .var Reg64.rbx.idx⟩]
  dirty := [(0, 0, fsz)]
  ro := [2]

/-- The code's test of `in_odd`: bit `0` of the flags. -/
def oddB : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.var 4) (.lit 1)) (.lit 0))

/-- The code's test of `val`: bit `16` of the flags. -/
def valB : SBool :=
  .not (.cmp .eq .W32 (.bin .and .W32 (.un (.bytes 0 4) .W64 (.var 4)) (.lit 65536)) (.lit 0))

/-! ## Where a byte comes from -/

/-- A loaded byte. -/
def srcL (r : Nat) : Sym → Nat → Option Nat
  | .load r' o n, t => if r' = r ∧ t < n ∧ n ≤ 8 then some (o + t) else none
  | _, _ => none

/-- A byte of one of two loads, by the layout. -/
def srcI (r : Nat) (odd : Bool) : Sym → Nat → Option Nat
  | .ite c a b, t => if c == oddB then (if odd then srcL r a t else srcL r b t) else none
  | s, t => srcL r s t

/-- A byte of a part of a value. -/
def srcU (f : Sym → Nat → Option Nat) : Sym → Nat → Option Nat
  | .un (.bytes s n) _ a, t => if t < n ∧ n ≤ 8 then f a (s + t) else none
  | .un .trunc w a, t => if 8 * (t + 1) ≤ w.bits then f a t else none
  | .un (.zext w') w a, t => if 8 * (t + 1) ≤ w'.bits ∧ 8 * (t + 1) ≤ w.bits then f a t else none
  | s, t => f s t

/-- **The byte of region `r` that byte `t` of a value is**, in the layout `odd`. -/
def src (r : Nat) (odd : Bool) : Sym → Nat → Option Nat := srcU (srcU (srcI r odd))

/-- Byte `j` of region `r` after the writes `ws` is byte `o` of region `s` before. -/
def bOk (s : Nat) (odd : Bool) (ws : List Write) (r j o : Nat) : Bool :=
  match findWrite r j ws with
  | some (v, t) => src s odd v t == some o
  | none => false

/-- `bOk` in both layouts. -/
def bOk2 (s : Nat) (ws : List Write) (r j o : Nat) : Bool := bOk s false ws r j o && bOk s true ws r j o

/-- The word at `j` of region 1 is the literal `c`. -/
def litOk (ws : List Write) (j c : Nat) : Bool := (List.range 8).all fun i ↦ findWrite 1 (j + i) ws == some (.lit c, i)

/-! ## What the conditions say -/

/-- A claim that part of the reads is zero: the byte `o`, the word `i`, its high half, two words. -/
inductive ZK
  | byte (o : Nat)
  | word (i : Nat)
  | hi (i : Nat)
  | two (i j : Nat)
  deriving DecidableEq

/-- The reads' byte `o`. -/
def rdB (reads : List (K × K)) (o : Nat) : UInt8 := byteOf (rd reads (o / 8)).toBitVec (o % 8)

/-- The claim, of the reads. -/
def ZK.Holds (reads : List (K × K)) : ZK → Prop
  | .byte o => rdB reads o = 0
  | .word i => rd reads i = 0
  | .hi i => rd reads i >>> 32 = 0
  | .two i j => rd reads i = 0 ∧ rd reads j = 0

/-- The reads' word that a value is. -/
def wi : Sym → Option Nat
  | .load r o n => if r = 2 ∧ n = 8 ∧ o % 8 = 0 ∧ o < 272 then some (o / 8) else none
  | _ => none

/-- `v = 0` as a claim, `v` of 64 bits. -/
def zcW : Sym → Option ZK
  | .bin op w a b =>
    if op = .shr ∧ w = .W64 ∧ b = .lit 32 then (wi a).map .hi
    else if op = .or ∧ w = .W64 then (wi a).bind fun i ↦ (wi b).map fun j ↦ .two i j
    else none
  | v => (wi v).map .word

/-- A comparison with zero as a claim. -/
def zcS (odd : Bool) : SBool → Option ZK
  | .cmp op w v z =>
    if op = .eq ∧ z = .lit 0 then
      if w = .W8 then (src 2 odd v 0).bind fun o ↦ if o < 272 then some (.byte o) else none
      else if w = .W64 then zcW v
      else none
    else none
  | _ => none

/-- **What a branch says of the reads**: a claim, and whether it holds. -/
def zc (odd : Bool) (c : SBool × Bool) : Option (ZK × Bool) :=
  match c.1 with
  | .not b => (zcS odd b).map fun z ↦ (z, !c.2)
  | b => (zcS odd b).map fun z ↦ (z, c.2)

/-- What the model asks to be zero with `val`: the values' place in the state, and the slots past the values. -/
def valZ : List ZK := (List.range 40).map (fun b ↦ .byte (42 + b)) ++ [.hi 28, .word 29, .hi 32, .word 33]

/-- What the model asks to be zero without `val`: the slots. -/
def flatZ : List ZK := [.two 26 27, .two 28 29, .two 30 31, .two 32 33]

/-- A branch that says a claim of `Z` fails. -/
def fails (odd : Bool) (cs : List (SBool × Bool)) (Z : List ZK) : Bool :=
  cs.any fun c ↦ match zc odd c with
    | some (z, false) => Z.contains z
    | _ => false

/-- The branches say every claim of `Z`. -/
def allZ (odd : Bool) (cs : List (SBool × Bool)) (Z : List ZK) : Bool :=
  Z.all fun z ↦ cs.any fun c ↦ zc odd c == some (z, true)

/-! ## The leaves -/

/-- What a leaf may write. -/
def lims : List (Nat × Nat × Nat) := [(0, 0, fsz), (1, 0, 216)]

/-- The byte of the reads that byte `b` of the input with the values is (`spliceB`). -/
def spO (b : Nat) : Nat :=
  if 42 ≤ b ∧ b < 62 then 8 * 26 + (b - 42)
  else if 62 ≤ b ∧ b < 82 then 8 * 30 + (b - 62)
  else 8 * lnIx false (b / 8) + b % 8

/-- The error's cell. -/
def errAt (ws : List Write) : Nat :=
  match findWrite 1 8 ws with
  | some (.lit c, _) => c
  | _ => 17

/-- A leaf that returns the error: the tag, the cell, and a claim of the model's that fails. -/
def errOk (lf : Leaf) : Bool :=
  litOk lf.S.mem 0 1 && decide (errAt lf.S.mem < 17) && litOk lf.S.mem 8 (errAt lf.S.mem) &&
    ((lf.conds.contains (valB, true) && fails false lf.conds valZ) ||
      (lf.conds.contains (valB, false) && fails false lf.conds flatZ && fails true lf.conds flatZ))

/-- A leaf that returns the input without values, in the layout `odd`. -/
def flatAt (odd : Bool) (lf : Leaf) : Bool :=
  allZ odd lf.conds flatZ &&
    ((List.range 25).all fun l ↦ (List.range 8).all fun t ↦
      bOk 2 odd lf.S.mem 1 (8 + 8 * l + t) (8 * lnIx odd l + t)) &&
    (List.range 8).all fun t ↦ bOk 2 odd lf.S.mem 1 (208 + t) (8 * (if odd then 0 else 17) + t)

/-- A leaf that returns the input without values. -/
def flatOk (lf : Leaf) : Bool :=
  lf.conds.contains (valB, false) && litOk lf.S.mem 0 0 && flatAt false lf && flatAt true lf

/-- The leaf at the cut: the model's checks pass, and the frame holds the input and the fill. -/
def cutOk (lf : Leaf) : Bool :=
  edgeOk2 [] entry copyC copyC.rs.length lf.S [(0, 0, fsz)] && writesWithin lf.S [(0, 0, fsz)] &&
    lf.conds.contains (valB, true) && allZ false lf.conds valZ &&
    ((List.range 200).all fun b ↦ bOk 2 false lf.S.mem 0 (176 + b) (spO b)) &&
    (List.range 8).all fun t ↦ bOk 2 false lf.S.mem 0 (32 + t) (8 * 17 + t)

/-- **A leaf of the entry's walk.** -/
def leafOk (lf : Leaf) : Bool :=
  match lf.stop with
  | .ret a => a == .var 16 && exitOk fsz entry.toCut lf.S (.var 16) lims && (errOk lf || flatOk lf)
  | .at i => i == 176 && cutOk lf
  | _ => false

/-- **The leaf of the copy.** -/
def copyOk (lf : Leaf) : Bool :=
  match lf.stop with
  | .ret a => a == .var 16 && exitOk fsz copyC.toCut lf.S (.var 16) lims && litOk lf.S.mem 0 0 &&
      ((List.range 200).all fun b ↦ bOk2 0 lf.S.mem 1 (8 + b) (176 + b)) &&
      (List.range 8).all fun t ↦ bOk2 0 lf.S.mem 1 (208 + t) (32 + t)
  | _ => false

/-- Every leaf of a walk passes a check. -/
def chk (p : Leaf → Bool) : Option (List Leaf) → Bool
  | some lv => lv.all p
  | none => false

end

sym_walk wEntry := run code (jumpTable code) [176] 0 entry.S
sym_walk wCopy := run code (jumpTable code) [] 176 copyC.S

public section

theorem entry_chk : chk leafOk (run code (jumpTable code) [176] 0 entry.S) = true := by
  rw [wEntry]
  decide +kernel

theorem copy_chk : chk copyOk (run code (jumpTable code) [] 176 copyC.S) = true := by
  rw [wCopy]
  decide +kernel

end

end ProverX64V3Clmul.Execute.KeccakInput
