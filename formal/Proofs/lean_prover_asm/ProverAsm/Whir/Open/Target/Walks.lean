module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The ring claim is finished: the walks (x86-64)

From directive 1627 to 2271. The code draws the batching challenge, by a call of `duplex` or from a grind's challenge; it makes the powers; it moves the one state of the ring switch through the frame into a
block of 4656 bytes, where the coordinate weights go times the first power; it frees the state, drops the span, sums the claims into the target, and gives the block's last 24 bytes back with `realloc`.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) :=
  [(1635, 1641), (1640, 1644), (1655, 3897), (1673, 1972), (1681, 4468), (1690, 1707), (1705, 1712), (1721, 1727), (1753, 1760), (1759, 1793), (1766, 1773), (1772, 1768), (1775, 1782), (1781,
    1777), (1784, 1755), (1790, 1786), (1791, 1755), (1832, 1798), (1890, 1842), (1956, 1688), (1967, 1978), (1968, 1993), (1971, 4490), (1977, 1993), (1981, 1987), (1986, 1993), (1989, 1983),
    (1992, 1983), (1995, 1998), (2015, 2022), (2017, 2026), (2021, 2046), (2025, 2051), (2043, 2035), (2045, 2051), (2057, 2126), (2123, 2067), (2132, 4461), (2141, 2218), (2149, 2166), (2162,
    2154), (2164, 2171), (2165, 2218), (2170, 2218), (2217, 2174), (2238, 2255), (2242, 2248), (2247, 2255), (2250, 2244), (2254, 2244), (2263, 2270), (2269, 3903)]

/-- The stops. -/
def cuts : List Nat := [1644, 1755, 1760, 1768, 1773, 1777, 1782, 1786, 1793, 1798, 1833, 1842, 1891, 2051, 2067, 2126, 2271, 3897, 3903, 4468]

/-- A template: region 1 is the GOT slot of `l`, at ghost 18. -/
def tmplG (i : Nat) (l : Label) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (ret : Nat := 0) (ro : List Nat := [1]) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := (17, 18088) :: (18, 8) :: rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := ⟨1, 0, 8, .label l⟩ :: words
  labels := [(gotLabel l, 1)]
  bounds := bounds
  ro := ro
  ret := ret

/-- The frame's place at the code offset `o` is a multiple of 16. -/
def al (o : Nat) : Sym × Nat := alignFactAt 0 (o + 8) 16

/-- **1627**: the coordinate weights go to 13400. -/
def t1 : Cut2 := tmplG 1627 "memcpy" [] [] [] 1631

/-- **1631**: the challenge. Region 2 is the sponge's first 32 bytes: a grind's tag and its challenge. -/
def t2 : Cut2 := tmplG 1631 "memcpy" [] [fw 280 (.ptr 2 0), ⟨2, 0, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩, ⟨2, 16, 8, .var 22⟩, ⟨2, 24, 8, .var 23⟩] [(19, 32)] 1644 [1] [al 5248]

/-- **1644**: the powers. -/
def t3 : Cut2 := tmplG 1644 "memcpy" [] [fw 16 (.var 19), fw 88 (.var 20)] [] 1650

/-- **1650**: a block for the one claim. 20: the powers' number, 21 their buffer, 22 to 24 the states' `Vec`. -/
def t4 : Cut2 := tmplG 1650 "malloc" [] [fw 360 (.var 20), fw 216 (.lit 1), fw 352 (.var 21), fw 232 (.var 22), fw 240 (.var 23), fw 248 (.lit 1)] [] 1679

/-- **1679**: the block in RAX; the state, region 2, moves into the frame. -/
def t5 : Cut2 := tmplG 1679 "memcpy" [(.rax, .var 20), (.r12, .lit 1), (.r13, .lit 4656), (.r14, .ptr 2 0)] [fw 88 (.ptr 2 1560), fw 96 (.var 21), ⟨2, 0, 8, .var 22⟩, ⟨2, 8, 8, .var 23⟩] [(19, 1560)] 1703 [1, 2]

/-- **1703**: once more. -/
def t6 : Cut2 := tmplG 1703 "memcpy" [(.r12, .var 19), (.r13, .ptr 0 5256), (.rbp, .label "memcpy"), (.rbx, .var 20)] [] [] 1716

/-- **1716**: the first power, region 2, and the state go to 10280. -/
def t7 : Cut2 := tmplG 1716 "memcpy" [(.rbp, .label "memcpy"), (.rbx, .ptr 2 0), (.r14, .var 23)] [fw 96 (.ptr 2 0), fw 64 (.lit 3), fw 24 (.lit 0), ⟨2, 0, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩, ⟨2, 16, 8, .var 22⟩] [(19, 24)] 1739 [1, 2] [al 5248]

/-- **1739**: the transposed slices start at zero. -/
def t8 : Cut2 := tmplG 1739 "memset" [] [fw 192 (.var 19), fw 56 (.var 20), fw 11840 (.var 21), fw 11848 (.var 22), fw 11856 (.var 23)] [] 1750 [1] [al 192]

/-- **1891**: the finished weights go behind the point, at 5272. What the loops computed is not read by name. -/
def t14 : Cut2 := { tmplG 1891 "memcpy" [(.rbp, .label "memcpy"), (.rax, .var 19)] [] [] 1936 [1] [al 192] with
  vregs := [(.mm0, [.var 20, .var 21]), (.mm1, [.var 22, .var 23]), (.mm2, [.var 24, .var 25]), (.mm8, [.var 26, .var 27]), (.mm10, [.var 28, .var 29])] }

/-- **1936**: the point's `Vec` joins it, and all goes into the block. -/
def t15 : Cut2 := tmplG 1936 "memcpy" [(.rbp, .label "memcpy"), (.rbx, .var 19)] [fw 10280 (.var 20), fw 10288 (.var 21), fw 10296 (.var 22), fw 24 (.lit 0), fw 104 (.var 23)] [] 1948 [1] [al 5248]

/-- **1948**: the target goes to the block's end, region 2; the loop ends, and the state's buffer is freed. -/
def t16 : Cut2 := tmplG 1948 "free" [(.rbp, .ptr 2 0), (.rbx, .var 20), (.r12, .lit 1), (.r14, .var 21), (.r13, .lit 0)]
  [fw 192 (.var 22), fw 200 (.var 23), fw 32 (.var 24), fw 152 (.lit 1), fw 88 (.var 21), fw 40 (.lit 4656), fw 48 (.var 25), fw 80 (.var 26)] [(19, 4656)] 1998 [1] [al 192]

/-- **1998**: the span is dropped. -/
def t17 : Cut2 := tmplG 1998 "free" [(.r12, .lit 1)] [fw 136 (.var 19), fw 104 (.var 20), fw 472 (.var 21), fw 440 (.var 22), fw 448 (.var 23), fw 456 (.var 24), fw 464 (.var 25), fw 16 (.var 26)] [] 2013

/-- **2013**: the one claim's part of the target, from the block's end, region 2. -/
def t18 : Cut2 := tmplG 2013 "free" [(.r12, .lit 1)] [fw 128 (.var 20), fw 104 (.ptr 2 0), fw 18064 (.var 21), fw 168 (.var 21), fw 96 (.var 22), fw 64 (.lit 3)] [(19, 4656)] 0 [1, 2]

/-- **2126**: the target is stored, and the one element moves to where it is. Region 2 is the configuration, 3 its folds. -/
def t20 : Cut2 := { tmplG 2126 "memmove" [(.r14, .var 20), (.rax, .var 21), (.r12, .lit 1), (.r13, .lit 4656)] [fw 336 (.ptr 2 0), fw 104 (.var 22), ⟨2, 32, 8, .ptr 3 0⟩, ⟨2, 40, 8, .var 23⟩, ⟨3, 0, 8, .lit 6⟩]
  [(19, 64), (24, 8)] 2159 [1, 2, 3] [al 288] with vregs := [(.mm0, [.var 25, .var 26])] }

/-- **2159**: the block's last 24 bytes go back. Region 2 is the table of the empty vectors' words. -/
def t21 : Cut2 := { tmplG 2159 "realloc" [(.rbp, .ptr 2 0), (.rbx, .ptr 2 4656), (.r14, .lit 1), (.r15, .ptr 2 4656), (.r13, .lit 0)] [fw 136 (.lit 1), fw 104 (.ptr 2 0)] [] 2267 [1, 2, 3] [alignFactAt 3 0 32] with
  rs := [(17, 18072), (18, 8), (19, 4656), (20, 32)]
  labels := [(gotLabel "realloc", 1), (".LCPI648_2", 3)] }

/-- **2267**: the new block in RAX. -/
def t22 : Cut2 := tmplG 2267 "realloc" [(.rax, .var 19), (.rbx, .lit 4632)] [fw 16 (.var 20)]

sym_walk w1 := run code jt cuts t1.i t1.S
sym_walk w2 := run code jt cuts t2.i t2.S
sym_walk w3 := run code jt cuts t3.i t3.S
sym_walk w4 := run code jt cuts t4.i t4.S
sym_walk w5 := run code jt cuts t5.i t5.S
sym_walk w6 := run code jt cuts t6.i t6.S
sym_walk w7 := run code jt cuts t7.i t7.S
sym_walk w8 := run code jt cuts t8.i t8.S
sym_walk w14 := run code jt cuts t14.i t14.S
sym_walk w15 := run code jt cuts t15.i t15.S
sym_walk w16 := run code jt (1998 :: cuts) t16.i t16.S
sym_walk w17 := run code jt cuts t17.i t17.S
sym_walk w18 := run code jt cuts t18.i t18.S
sym_walk w20 := run code jt (4461 :: cuts) t20.i t20.S
sym_walk w21 := run code jt cuts t21.i t21.S
sym_walk w22 := run code jt cuts t22.i t22.S

end

end ProverAsm.Whir.Open.Target
