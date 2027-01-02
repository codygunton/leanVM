module

public import ProverAsm.Bus.X64.LeafFns.Contract
public import ProverAsm.Bus.X64.LeafFns.Kit
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafAddTerm
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import ProverAsm.Bus.X64.LeafFns.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafAddTerm
import ProverAsm.Heavy

/-!
# `leaf::add_term`: its cuts and their checks

The regions: the frame of 32 bytes, the `Vec`'s header at RDI, the term at RSI (read only); then the element that the code
reads or writes, when it is open, and the last one. The loops find the term's source, one loop for each kind of source.
-/

namespace ProverAsm.Bus.X64.LeafFns.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

def e0 : Cut2 := startC 32 [(.rdi, 24), (.rsi, 48)] [] 0 [2]

/-- The entry, the term's tag `t` known. -/
def e1 (t : Nat) : Cut2 := { e0 with words := e0.words ++ [⟨2, 0, 8, .lit t⟩] ++ ldW 1 [0, 8, 16] ++ ldW 2 [8, 16, 24, 32, 40] }

/-- The list's header and the term: ghosts 30, 40, 33 and 50 to 55. -/
def wsH : List Write := [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 40⟩, ⟨1, 16, 8, .var 33⟩, ⟨2, 0, 8, .var 50⟩,
  ⟨2, 8, 8, .var 51⟩, ⟨2, 16, 8, .var 52⟩, ⟨2, 24, 8, .var 53⟩, ⟨2, 32, 8, .var 54⟩, ⟨2, 40, 8, .var 55⟩]

def mk (i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := e0.rs ++ rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13)] ++ regs
  words := e0.words ++ [⟨0, 24, 8, .var 15⟩, ⟨0, 16, 8, .var 14⟩, ⟨0, 8, 8, .var 1⟩] ++ ws
  labels := e0.labels
  ro := e0.ro
  born := (List.range rs.length).map (3 + ·)
  dirty := [(0, 0, 32), (1, 0, 24)] ++ rs.mapIdx fun j r ↦ (3 + j, 0, r.2)
  ret := ret

def rsP : List (Reg64 × Sym) := [(.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 40), (.r14, .var 33)]

def rsC : List (Reg64 × Sym) := rsP ++ [(.rdx, .var 53), (.rcx, .var 54), (.r8, .var 55), (.r10, .var 44)]

/-- The scans' heads, by the term's tag: ghost 41 is the element's offset, 43 the list's bytes, 44 its index. -/
def head (rs : List (Nat × Nat)) : Nat → Cut2
  | 0 => mk 80 0 rs (rsC ++ [(.r9, .var 43), (.rbx, .var 41), (.r11, .var 51)]) wsH
  | 1 => mk 62 0 rs (rsC ++ [(.r9, .var 43), (.r15, .var 41), (.r11, .var 51), (.rbx, .var 52)]) wsH
  | _ => mk 25 0 rs (rsC ++ [(.r9, .var 43), (.r11, .var 41)]) wsH

/-- A head, no element open. -/
abbrev hc (T : Nat) : Cut2 := head [] T

/-- It, its element open: ghost 42. -/
abbrev hd (T : Nat) : Cut2 := head [(42, 48)] T

def alH : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 40) (.var 41), 3, 0), (.bin .add .W64 (.var 41) (.var 40), 3, 0)]

/-- It, the element's tag `t` known. -/
def hk (T t : Nat) : Cut2 := { hd T with words := (hd T).words ++ [⟨3, 0, 8, .lit t⟩], aliases := alH }

/-- The append. -/
def c32 : Cut2 := mk 32 111 [] rsP wsH

/-- The offset of the element whose index is `x`. -/
def ofs (x : Sym) : Sym := .bin .shl .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 4)

/-- The place of the element whose index is `x`, in the region `r`. -/
def alE (x : Sym) (r : Nat) : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 40) (ofs x), r, 0), (.bin .add .W64 (ofs x) (.var 40), r, 0)]

/-- The element found: its index is ghost 44. -/
def c85 : Cut2 := mk 85 0 [] rsC wsH
def d85 : Cut2 := mk 85 0 [(42, 48)] rsC wsH
def a85 : Cut2 := { d85 with words := d85.words ++ ldW 3 [0, 8, 16], aliases := alE (.var 44) 3 }

/-- The list has room: ghost 42 is the new element. -/
def c35 : Cut2 := mk 35 0 [] rsP wsH
def d35 : Cut2 := mk 35 0 [(42, 48)] rsP wsH
def a35 : Cut2 := { d35 with aliases := alE (.var 33) 3 }

/-- After the growth: ghosts 30 and 40 are its results. -/
def c111 : Cut2 := mk 111 0 [] [(.rbx, .ptr 1 0), (.r15, .ptr 2 0), (.r14, .var 33)] wsH

/-- The list's length less one. -/
def pred : Sym := .bin .sub .W64 (.var 33) (.lit 1)

/-- The sum is zero: the last element (ghost 47) goes to the one found. -/
def rs98 : List (Reg64 × Sym) := rsP.filter (·.1 != .rsi) ++ [(.rsi, ofs (.var 44))]
def c98 : Cut2 := mk 98 0 [] rs98 wsH
def d98 : Cut2 := mk 98 0 [(42, 48), (47, 48)] rs98 wsH
def a98 : Cut2 := { d98 with words := d98.words ++ ldW 4 [0, 8, 16, 24, 32, 40], aliases := alE (.var 44) 3 ++ alE pred 4 }
/-- It is itself the last. -/
def l98 : Cut2 := mk 98 0 [(42, 48)] rs98 wsH
def b98 : Cut2 := { l98 with aliases := alE (.var 44) 3 ++ alE pred 3 }

abbrev J := jumpTable code
def cuts : List Nat := [80, 62, 25, 32, 85, 35, 98]

sym_walk wE0 := run code J cuts (e1 0).i (e1 0).S
sym_walk wE1 := run code J cuts (e1 1).i (e1 1).S
sym_walk wE2 := run code J cuts (e1 2).i (e1 2).S
sym_walk w00 := run code J cuts (hk 0 0).i (hk 0 0).S
sym_walk w01 := run code J cuts (hk 0 1).i (hk 0 1).S
sym_walk w02 := run code J cuts (hk 0 2).i (hk 0 2).S
sym_walk w10 := run code J cuts (hk 1 0).i (hk 1 0).S
sym_walk w11 := run code J cuts (hk 1 1).i (hk 1 1).S
sym_walk w12 := run code J cuts (hk 1 2).i (hk 1 2).S
sym_walk w20 := run code J cuts (hk 2 0).i (hk 2 0).S
sym_walk w21 := run code J cuts (hk 2 1).i (hk 2 1).S
sym_walk w22 := run code J cuts (hk 2 2).i (hk 2 2).S
sym_walk w85 := run code J cuts a85.i a85.S
sym_walk w98 := run code J [] a98.i a98.S
sym_walk v98 := run code J [] b98.i b98.S
sym_walk w32 := run code J cuts c32.i c32.S
sym_walk w111 := run code J cuts c111.i c111.S
sym_walk w35 := run code J [] a35.i a35.S

/-! ## The checks -/

/-- An edge that writes `lim`. -/
def eg (A B : Cut2) (σs : List (Nat × Sym)) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σs A B 3 S lim && edgeCk 32 3 [1] A B σs 3 lim

/-- The header and the term, from the entry's memory. -/
def σ32 (t : Nat) : List (Nat × Sym) := [(30, .load 1 0 8), (40, .load 1 8 8), (33, .load 1 16 8), (50, .lit t),
  (51, .load 2 8 8), (52, .load 2 16 8), (53, .load 2 24 8), (54, .load 2 32 8), (55, .load 2 40 8)]

/-- The list's bytes. -/
def nb : Sym := .bin .add .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 4))
  (.bin .mul .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 4)) (.lit 2))

def σ0 (t : Nat) : List (Nat × Sym) := σ32 t ++ [(41, .lit 0), (43, nb), (44, .lit 0)]

theorem ckE : (eg (e1 0) c32 (σ32 0) wE0.S0 [(0, 0, 32)] && eg (e1 0) (hc 0) (σ0 0) wE0.S1 [(0, 0, 32)] &&
    eg (e1 1) c32 (σ32 1) wE1.S0 [(0, 0, 32)] && eg (e1 1) (hc 1) (σ0 1) wE1.S1 [(0, 0, 32)] &&
    eg (e1 2) c32 (σ32 2) wE2.S0 [(0, 0, 32)] && eg (e1 2) (hc 2) (σ0 2) wE2.S1 [(0, 0, 32)]) = true := by
  decide +kernel

/-- An element opens. -/
def σO : List (Nat × Sym) := [(42, .bin .add .W64 (.var 40) (.var 41))]

theorem ckO : (eg (hc 0) (hd 0) σO (hc 0).S [] && eg (hc 1) (hd 1) σO (hc 1).S [] && eg (hc 2) (hd 2) σO (hc 2).S []) =
    true := by decide +kernel

/-- The next element. -/
def σN : List (Nat × Sym) := [(41, .bin .add .W64 (.lit 48) (.var 41)), (44, .bin .add .W64 (.var 44) (.lit 1))]

/-- From an open element to the list's end and to the next element. -/
def nx (T t : Nat) (Se Sn : SState) : Bool := eg (hk T t) c32 [] Se [] && eg (hk T t) (hc T) σN Sn []

theorem ckN : (nx 0 0 w00.S0 w00.S0 && nx 0 1 w01.S0 w01.S0 && nx 0 2 w02.S0 w02.S0 && nx 1 0 w10.S0 w10.S0 &&
    nx 1 1 w11.S0 w11.S0 && nx 1 2 w12.S0 w12.S0 && nx 2 0 w20.S0 w20.S0 && nx 2 1 w21.S0 w21.S0 &&
    eg (hk 0 0) c85 [] w00.S1 [] && eg (hk 1 1) c85 [] w11.S1 [] && eg (hk 2 2) c85 [] w22.S0 []) = true := by
  decide +kernel

/-- An open element's words after a leaf. -/
def el (A : Cut2) (S : SState) (r : Nat) (vs : List Sym) : Bool :=
  (vs.mapIdx fun j v ↦ (⟨r, 8 * j, 8, v⟩ : Write)).all (wordOk [] [] A.toCut A.toCut S)

/-- The sum's limb `k`. -/
def xs (k : Nat) : Sym := if k = 1 then .bin .xor .W64 (.var 54) (.load 3 32 8) else
  if k = 0 then .bin .xor .W64 (.var 53) (.load 3 24 8) else .bin .xor .W64 (.load 3 40 8) (.var 55)

/-- The element found opens; it and the last one. -/
def σ1e : List (Nat × Sym) := [(42, .bin .add .W64 (.var 40) (ofs (.var 44)))]
def σ2e : List (Nat × Sym) := [(42, .bin .add .W64 (.var 40) (ofs (.var 44))), (47, .bin .add .W64 (.var 40) (ofs pred))]

theorem ck85 : (eg c85 d85 σ1e c85.S [] &&
    retCk 32 3 [1] a85 w85.S0 [(3, 24, 48)] && eg a85 c98 [] w85.S1 [(3, 24, 48)] &&
    wr w85.S0 3 [(24, xs 0), (32, xs 1), (40, xs 2)] &&
    el a85 w85.S0 1 [.var 30, .var 40, .var 33]) = true := by decide +kernel

/-- An element's words, loaded. -/
def ld (r : Nat) : List (Nat × Sym) := (List.range 6).map fun j ↦ (8 * j, .load r (8 * j) 8)

theorem ck98 : (eg c98 d98 σ2e c98.S [] &&
    retCk 32 3 [1] a98 w98.S0 [(3, 0, 48), (1, 16, 24)] && wr w98.S0 3 (ld 4) &&
    el a98 w98.S0 1 [.var 30, .var 40, pred] &&
    eg c98 l98 σ1e c98.S [] &&
    retCk 32 3 [1] b98 v98.S0 [(3, 0, 48), (1, 16, 24)] && el b98 v98.S0 1 [.var 30, .var 40, pred]) = true := by
  decide +kernel

/-- The new element opens. -/
def σ3e : List (Nat × Sym) := [(42, .bin .add .W64 (.var 40) (ofs (.var 33)))]

theorem ck35 : (eg c35 d35 σ3e c35.S [] &&
    retCk 32 3 [1] a35 w35.S0 [(3, 0, 48), (1, 16, 24)] &&
    el a35 w35.S0 3 [.var 50, .var 51, .var 52, .var 53, .var 54, .var 55] &&
    el a35 w35.S0 1 [.var 30, .var 40, .bin .add .W64 (.var 33) (.lit 1)] &&
    eg c32 c35 [] w32.S1 [] && eg c111 c35 [] w111.S0 []) = true := by decide +kernel

theorem ok32 : callOk2 [] [] [(1, 0, 30), (1, 8, 40)] c32 c111 c111.rs.length w32.S0 [(0, 0, 32)] [(1, 0, 16)] [] = true := by
  decide +kernel
theorem ck32 : callCk 32 3 [1] c32 c111 [] [] [(1, 0, 30), (1, 8, 40)] w32.S0 [(0, 0, 32)] [(1, 0, 16)] = true := by
  decide +kernel
theorem rg32 : w32.S0.reg .rdi = some (.ptr 1 0) := by decide +kernel

end

end ProverAsm.Bus.X64.LeafFns.Add
