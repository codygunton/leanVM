module

public import ProverAsm.Commit.X64.Rows.RebFreeCuts

/-!
# `additive_ntt_f64::rows`, tag 2: the cuts of the tail (2161 to 2190)

After the last dispatch the code frees the parts, writes the result, and frees the places, the rows built and the
sub-blocks. The ghosts: 24 the places, 38 the output's words, 40 its address, 41 the parts, 54 the flag of an empty
vector of parts, 55 the number of positions, 57 the address of `free`'s GOT slot, 70 the sub-blocks, 71 the rows
built, 72 the number of their words.
-/

namespace ProverAsm.Commit.X64.Rows.Tag2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the tail, each with its target. -/
def jtT : List (Nat × Nat) := [(2162, 2166), (2174, 2178), (2180, 2184), (2186, 2190)]

def cutsT : List Nat := [2166, 2178, 2184, 2190]

/-- The frame's words that the tail reads. -/
def endW : List Write :=
  [⟨0, 32, 8, .var 41⟩, ⟨0, 72, 8, .var 38⟩, ⟨0, 80, 8, .var 40⟩, ⟨0, 264, 8, .var 72⟩, ⟨0, 272, 8, .var 71⟩,
    ⟨0, 344, 8, .ptr 1 0⟩]

/-- The result. -/
def resW : List Write := [⟨1, 0, 8, .var 38⟩, ⟨1, 8, 8, .var 40⟩, ⟨1, 16, 8, .var 38⟩]

/-- A cut of the tail. -/
def mt (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (dirty : List (Nat × Nat × Nat)) (al : List (Sym × Nat × Int)) :
    Cut2 where
  i := i
  rs := rs1 ++ [(57, 8)]
  regs := [(.rsp, .ptr 0 8)] ++ regs
  words := pushW ++ endW ++ ⟨7, 0, 8, .label "free"⟩ :: words
  dirty := dirty
  labels := labs ++ [(gotLabel "free", 7)]
  ro := [2, 3, 4, 5, 6, 7]
  aliases := al
  ret := ret

def arg6 : Sym × Nat × Int := (.ptr 0 616, 6, 0)

def t0 : Cut2 := mt 2161 2166 [(.rbx, .var 54), (.rbp, .var 55), (.r13, .var 24), (.r15, .var 70)] [] [(0, 0, 608)] [arg6]
def t1 : Cut2 := mt 2166 2178 [(.rbp, .var 55), (.r13, .var 24), (.r15, .var 70)] [] [(0, 0, 608)] []
def t2 : Cut2 := mt 2178 2184 [(.rbp, .var 55), (.r15, .var 70)] resW [(0, 0, 608), (1, 0, 24)] []
def t3 : Cut2 := mt 2184 2190 [(.rbp, .var 55), (.r15, .var 70)] resW [(0, 0, 608), (1, 0, 24)] []
def t4 : Cut2 := mt 2190 0 [] resW [(0, 0, 608), (1, 0, 24)] []

end

end ProverAsm.Commit.X64.Rows.Tag2
