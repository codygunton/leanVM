module

public import ProverAsm.Bus.X64.LeafFns.Contract
public import ProverAsm.Bus.X64.LeafFns.Kit
public import ProverAsm.Bus.X64.LeafFns.Mul
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafAccumulateForm
public meta import ProverAsm.Bus.X64.LeafFns.Kit
public meta import ProverAsm.Bus.X64.LeafFns.Mul
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafAccumulateForm
import ProverAsm.Heavy

/-!
# `leaf::accumulate_form`: its cuts

The regions: the frame of 80 bytes, the form at RCX, `w` at RSI, the coordinate at RDI, the jump table and the nibble table, the last four read only; from 6 on an open element: a coefficient, or the
place of the new product. The entry (0) jumps on the coordinate's tag to its arm. `Col` (155) and `Scaled` (67) add to a coefficient, `Prod` (109) appends a product (146), after a call of `grow_one` when the
list is full, `Sum` (50) loops over its coordinates (57), a recursive call each, which returns to 63. The function returns from 168. The arm of the other tags (184) and the failed bounds checks (189, 193) panic.
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LeafFns.Mul
open ProverX64V3Clmul.Bus.LeafAccumulateForm

set_option Elab.async false

@[expose] public section

def jtL : Label := ".LJTI386_0"
def nibL : Label := ".LCPI386_0"
def labs : List (Label × Nat) := [(jtL, 28), (nibL, 16)]

/-- The bytes of a coordinate that the code reads, by its tag. -/
def sz : Nat → Nat
  | 0 | 1 | 5 => 16
  | 2 => 24
  | 4 => 8
  | _ => 32

/-- The nibble table's words. -/
def nibW : List Write := [⟨5, 0, 8, .lit tab0⟩, ⟨5, 8, 8, .lit tab1⟩]

def rest (t : Nat) : List (Nat × Nat) := [(Reg64.rcx.idx, 72), (Reg64.rsi.idx, 24), (Reg64.rdi.idx, sz t)]

def bd : List (Sym × Nat) := [alignFactAt 5 0 16, alignFactAt 0 8 16, alignFactAt 0 24 16]

/-- The entry, for a coordinate of tag `t`. -/
def e0 (t : Nat) : Cut2 := Cut2.entry 80 (rest t) labs nibW 0 [2, 3, 4, 5] bd

/-- The offsets of the form's words. -/
def fo : List Nat := [0, 8, 16, 24, 32, 40, 48, 56, 64]

/-- It, the tag and the form known. -/
def e1 (t : Nat) : Cut2 := { e0 t with words := (e0 t).words ++ [⟨3, 0, 8, .lit t⟩] ++ ldW 1 fo }

/-- The pushed registers. -/
def wsS : List Write := [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var Reg64.r15.idx⟩, ⟨0, 64, 8, .var Reg64.r14.idx⟩, ⟨0, 56, 8, .var Reg64.r13.idx⟩,
  ⟨0, 48, 8, .var Reg64.r12.idx⟩, ⟨0, 40, 8, .var Reg64.rbx.idx⟩]

/-- The form: the coefficients' header (ghosts 60, 61, 62), the products' (30, 40, 33), the constant (53 to 55). -/
def wsH : List Write := [⟨1, 0, 8, .var 60⟩, ⟨1, 8, 8, .var 61⟩, ⟨1, 16, 8, .var 62⟩, ⟨1, 24, 8, .var 30⟩, ⟨1, 32, 8, .var 40⟩, ⟨1, 40, 8, .var 33⟩,
  ⟨1, 48, 8, .var 53⟩, ⟨1, 56, 8, .var 54⟩, ⟨1, 64, 8, .var 55⟩]

/-- A cut with the open elements `op`. -/
def mk (t i ret : Nat) (op : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := (e0 t).rs ++ op
  regs := (.rsp, .ptr 0 8) :: (.rbp, .var Reg64.rbp.idx) :: regs
  words := wsS ++ wsH ++ nibW ++ ws
  labels := (e0 t).labels
  ro := [2, 3, 4, 5]
  bounds := bd
  dirty := [(0, 0, 80), (1, 0, 72)]
  ret := ret
  born := (List.range op.length).map (6 + ·)

/-- The registers of an arm and of the loop: `w`, `base`, the form. -/
def rsA : List (Reg64 × Sym) := [(.r14, .ptr 2 0), (.r15, .var Reg64.rdx.idx), (.rbx, .ptr 1 0)]

/-- The arms' directives, by tag. -/
def armI : Nat → Nat
  | 0 => 15
  | 1 => 155
  | 2 => 67
  | 3 => 109
  | 6 => 50
  | _ => 184

def rsR : List (Reg64 × Sym) := rsA ++ [(.rdi, .ptr 3 0), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx)]

/-- Where the arm's call returns. -/
def armR : Nat → Nat
  | 3 => 181
  | _ => 0

def arm (t : Nat) : Cut2 := mk t (armI t) (armR t) [] rsR []

/-- A coefficient's index, and its place. -/
def ix : Sym := .bin .sub .W64 (.load 3 8 8) (.var Reg64.rdx.idx)
def ix3 : Sym := .bin .add .W64 ix (.bin .mul .W64 ix (.lit 2))
def pl : Sym := .bin .add .W64 (.var 61) (.bin .mul .W64 ix3 (.lit 8))

/-- The arms of `Col` and `Scaled`, the coefficient open (ghost 42). -/
def armO (t : Nat) : Cut2 := mk t (armI t) 0 [(42, 24)] rsR []
def armA (t : Nat) : Cut2 := { armO t with aliases := [(pl, 6, 0)] }

def done (t : Nat) : Cut2 := mk t 168 0 [] [] []

/-- The loop's head: the bytes left are ghost 20, the coordinate is ghost 21. -/
def head : Cut2 := mk 6 57 63 [] (rsA ++ [(.r12, .var 20), (.rdi, .var 21)]) []
def next : Cut2 := mk 6 63 0 [] (rsA ++ [(.r12, .var 20), (.r13, .var 21)]) []

def rsP : List (Reg64 × Sym) := [(.rbx, .ptr 1 0), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx)]

/-- After `grow_one`: the new product's words: ghosts 50, 51 and 56 to 58. -/
def grown : Cut2 := mk 3 181 0 [] (rsP ++ [(.r15, .var 33), (.r14, .var 58)]) [⟨0, 8, 8, .var 56⟩, ⟨0, 16, 8, .var 57⟩, ⟨0, 24, 8, .var 50⟩, ⟨0, 32, 8, .var 51⟩]

/-- The append, and with its place open. -/
def app : Cut2 := { mk 3 146 0 [] (rsP ++ [(.r15, .var 33), (.r14, .var 58)]) [] with vregs := [(.mm5, [.var 50, .var 51]), (.mm2, [.var 56, .var 57])] }
def appO : Cut2 := { mk 3 146 0 [(42, 40)] (rsP ++ [(.r15, .var 33), (.r14, .var 58)]) [] with vregs := [(.mm5, [.var 50, .var 51]), (.mm2, [.var 56, .var 57])] }
def l5 : Sym := .bin .add .W64 (.var 33) (.bin .mul .W64 (.var 33) (.lit 4))
def ple : Sym := .bin .add .W64 (.var 40) (.bin .mul .W64 l5 (.lit 8))
def appA : Cut2 := { appO with aliases := [(ple, 6, 0)] }

def cuts : List Nat := [15, 155, 67, 109, 50, 184, 168, 57, 63, 146, 181, 189, 193]
abbrev J := jumpTable code

sym_walk wE0 := run code J cuts (e1 0).i (e1 0).S
sym_walk wE1 := run code J cuts (e1 1).i (e1 1).S
sym_walk wE2 := run code J cuts (e1 2).i (e1 2).S
sym_walk wE3 := run code J cuts (e1 3).i (e1 3).S
sym_walk wE6 := run code J cuts (e1 6).i (e1 6).S
sym_walk w0 := run code J cuts (arm 0).i (arm 0).S
sym_walk w1 := run code J cuts (armA 1).i (armA 1).S
sym_walk w2 := run code J cuts (armA 2).i (armA 2).S
sym_walk w3 := run code J cuts (arm 3).i (arm 3).S
sym_walk w6 := run code J cuts (arm 6).i (arm 6).S
sym_walk wG := run code J cuts grown.i grown.S
sym_walk wP := run code J cuts appA.i appA.S
sym_walk wH := run code J cuts head.i head.S
sym_walk wN := run code J cuts next.i next.S
sym_walk wD0 := run code J [] (done 0).i (done 0).S
sym_walk wD1 := run code J [] (done 1).i (done 1).S
sym_walk wD2 := run code J [] (done 2).i (done 2).S
sym_walk wD3 := run code J [] (done 3).i (done 3).S
sym_walk wD6 := run code J [] (done 6).i (done 6).S

/-! ## The checks -/

/-- An edge that writes `lim`. -/
def eg (A B : Cut2) (σs : List (Nat × Sym)) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σs A B 6 S lim && edgeCk 80 6 [1] A B σs 6 lim

/-- The words `vs` at the offset `o` of the region `r` after a leaf. -/
def el (A : Cut2) (S : SState) (r o : Nat) (vs : List Sym) : Bool :=
  (vs.mapIdx fun j v ↦ (⟨r, o + 8 * j, 8, v⟩ : Write)).all (wordOk [] [] A.toCut A.toCut S)

/-- The form's ghosts. -/
def fg : List Sym := [.var 60, .var 61, .var 62, .var 30, .var 40, .var 33, .var 53, .var 54, .var 55]

/-- The form's words, from the entry's memory. -/
def σE : List (Nat × Sym) := [(60, .load 1 0 8), (61, .load 1 8 8), (62, .load 1 16 8), (30, .load 1 24 8), (40, .load 1 32 8), (33, .load 1 40 8),
  (53, .load 1 48 8), (54, .load 1 56 8), (55, .load 1 64 8)]

/-- `w`'s limbs. -/
def wS (l : Nat) : Sym := .load 2 (8 * l) 8

/-- The constant plus `w` times the `Const`'s value. -/
def σK : List (Nat × Sym) := (List.range 3).map fun l ↦ (53 + l, mulLk wS (.load 3 8 8) (fun l ↦ .var (53 + l)) l)

/-- The coefficient opens. -/
def σO : List (Nat × Sym) := [(42, pl)]

/-- The coefficient's new limbs. -/
def c1 (l : Nat) : Sym := .bin .xor .W64 (.load 6 (8 * l) 8) (.load 2 (8 * l) 8)
def c2 (l : Nat) : Sym := mulLk wS (.load 3 16 8) (fun l ↦ .load 6 (8 * l) 8) l
def lm3 (o : Nat) (cs : Nat → Sym) : List (Nat × Sym) := (List.range 3).map fun l ↦ (o + 8 * l, cs l)

/-- The new product. -/
def iy : Sym := .bin .sub .W64 (.load 3 16 8) (.var Reg64.rdx.idx)
def σP : List (Nat × Sym) := [(50, ix), (51, iy)] ++ (List.range 3).map fun l ↦ (56 + l, mulL wS (.load 3 24 8) l)
def σA : List (Nat × Sym) := [(42, ple)]
def σI : List (Nat × Sym) := [(33, .bin .add .W64 (.var 33) (.lit 1))]
def pw : List (Nat × Sym) := [(0, .var 50), (8, .var 51), (16, .var 56), (24, .var 57), (32, .var 58)]

/-- The loop. -/
def σB : List (Nat × Sym) := [(20, .bin .shl .W64 (.load 3 24 8) (.lit 5)), (21, .load 3 16 8)]
def σC : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 32))]
def dec : Sym := .bin .add .W64 (.lit 18446744073709551584) (.var 20)
def σN : List (Nat × Sym) := [(20, dec)]
def resA : List (Nat × Nat × Nat) := [(1, 0, 60), (1, 8, 61), (1, 16, 62), (1, 24, 30), (1, 32, 40), (1, 40, 33), (1, 48, 53), (1, 56, 54), (1, 64, 55)]
def clA : List (Nat × Nat × Nat) := [(1, 0, 72)]
def resG : List (Nat × Nat × Nat) := [(1, 24, 30), (1, 32, 40)]
def clG : List (Nat × Nat × Nat) := [(1, 24, 40)]

/-- The check of the return. -/
def ckR (t : Nat) (Sy : SState) : Bool := retCk 80 6 [1] (done t) Sy [] && el (done t) Sy 1 0 fg

theorem ckJ : (eg (e1 0) (arm 0) σE wE0.S0 [(0, 0, 80)] && eg (e1 1) (arm 1) σE wE1.S0 [(0, 0, 80)] && eg (e1 2) (arm 2) σE wE2.S0 [(0, 0, 80)] &&
    eg (e1 3) (arm 3) σE wE3.S0 [(0, 0, 80)] && eg (e1 6) (arm 6) σE wE6.S0 [(0, 0, 80)]) = true := by decide +kernel
theorem ckD : (ckR 0 wD0.S0 && ckR 1 wD1.S0 && ckR 2 wD2.S0 && ckR 3 wD3.S0 && ckR 6 wD6.S0) = true := by decide +kernel
theorem ckK : eg (arm 0) (done 0) σK w0.S0 [(1, 48, 72)] = true := by decide +kernel
theorem ckO : (eg (arm 1) (armO 1) σO (arm 1).S [] && eg (arm 2) (armO 2) σO (arm 2).S []) = true := by decide +kernel
theorem ckC : (eg (armA 1) (done 1) [] w1.S1 [(6, 0, 24)] && wr w1.S1 6 (lm3 0 c1) && eg (armA 2) (done 2) [] w2.S1 [(6, 0, 24)] && wr w2.S1 6 (lm3 0 c2)) = true := by
  decide +kernel
theorem ckP : (eg (arm 3) app σP w3.S1 [] && eg grown app [] wG.S0 [] && eg app appO σA app.S []) = true := by decide +kernel
theorem ckQ : (eg appA (done 3) σI wP.S0 [(6, 0, 40), (1, 40, 48)] && wr wP.S0 6 pw) = true := by decide +kernel
theorem okG : callOk2 σP [] resG (arm 3) grown 6 w3.S0 [(0, 0, 80)] clG [] = true := by decide +kernel
theorem ckG : callCk 80 6 [1] (arm 3) grown σP [] resG w3.S0 [(0, 0, 80)] clG = true := by decide +kernel
theorem rgG : w3.S0.reg .rdi = some (.ptr 1 24) ∧ el (arm 3) w3.S0 1 0 fg = true := by decide +kernel
theorem ck6 : (eg (arm 6) (done 6) [] w6.S0 [] && eg (arm 6) head σB w6.S1 [] && eg next head σN wN.S0 [] && eg next (done 6) [] wN.S0 []) = true := by decide +kernel
theorem okH : callOk2 σC [] resA head next 6 wH.S0 [(0, 0, 80)] clA [] = true := by decide +kernel
theorem ckH : callCk 80 6 [1] head next σC [] resA wH.S0 [(0, 0, 80)] clA = true := by decide +kernel
theorem rgH : (wH.S0.reg .rdi = some (.var 21) ∧ wH.S0.reg .rsi = some (.ptr 2 0) ∧ wH.S0.reg .rdx = some (.var 3) ∧ wH.S0.reg .rcx = some (.ptr 1 0)) ∧
    el head wH.S0 1 0 fg = true := by decide +kernel

end

end ProverAsm.Bus.X64.LeafFns.Form
