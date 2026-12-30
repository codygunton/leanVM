module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `Witness::columns` inlined into `cpu::prove_execution`: the cuts

From directive 4599 to 4831, after the allocation of the result. The code writes one slice of 16 bytes for each of the
210 columns:

- the loop at 4625: a slice of the stack at the column's placement, a slot of `q_keccak`, or the empty slice;
- 4661 to 4748: the 36 output words of `KECCAK` go to the columns from 116;
- 4748 to 4831: the 27 input words go to the columns from 152.

The two copies have constant lengths, so one walk runs each of them to its end. The count of a copy goes through
`bzhi` with a register of which the code sets the low byte only. So each copy has a second cut, where the proof knows
the count. Region 0 is the frame, 2888 bytes from
RSP.
-/

namespace ProverAsm.Layout.X64.Columns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The fragment's jumps (`jumpTable code` restricted). -/
def jt : List (Nat × Nat) :=
  [(4600, 7886), (4613, 4625), (4624, 4661), (4627, 4640), (4630, 4614), (4634, 6835), (4638, 4658), (4639, 6817),
    (4642, 4647), (4645, 4628), (4646, 4649), (4654, 6830), (4657, 6814), (4660, 4617), (4668, 4748), (4682, 4725),
    (4692, 4701), (4697, 4701), (4700, 4725), (4724, 4712), (4740, 7537), (4747, 4737), (4751, 4831), (4765, 4808),
    (4775, 4784), (4780, 4784), (4783, 4808), (4807, 4795), (4823, 7537), (4830, 4820)]

/-- The cuts' directives, and the starts of the panics that the walks can name. -/
def cuts : List Nat := [4625, 4661, 4685, 4748, 4768, 4831, 6814, 6817, 6830, 6835, 7537, 7886]

/-- A register as its own ghost. -/
def own (r : Reg64) : Reg64 × Sym := (r, .var r.idx)

/-- **The start**, after the allocation of the result: region 1 is the placements, region 2 the result. The two words
are the stack's address and length. -/
def cS : Cut2 where
  i := 4599
  rs := [(18, 2888), (19, 5040), (20, 3360)]
  regs := [(.rsp, .ptr 0 0), (.rax, .ptr 2 0), (.r14, .ptr 1 0), own .r12, own .r15]
  words := [⟨0, 1832, 8, .var 21⟩, ⟨0, 1840, 8, .var 22⟩]
  ro := [1]

/-- **One column.** Region 1 is the column's placement (its three words the ghosts 21 to 23), region 2 its slice. RBP is
the column, R9 and R11 the stack's address and length, RBX the length of a slot, R12 its logarithm, R15 the index of
`q_keccak`. -/
def cR : Cut2 where
  i := 4625
  rs := [(18, 2888), (19, 24), (20, 16)]
  regs := [(.rsp, .ptr 0 0), (.r14, .ptr 1 16), (.r10, .ptr 2 8), (.r8, .lit 1)] ++
    [Reg64.rax, .rcx, .rbx, .rbp, .r9, .r11, .r12, .r13, .r15].map own
  words := [⟨0, 144, 8, .lit 210⟩, ⟨1, 0, 8, .var 21⟩, ⟨1, 8, 8, .var 22⟩, ⟨1, 16, 8, .var 23⟩]
  ro := [1]

/-- **The output words.** Region 1 is the headers of their 36 `Vec`s, region 2 the result. -/
def cO : Cut2 where
  i := 4661
  rs := [(18, 2888), (19, 864), (20, 3360)]
  regs := [(.rsp, .ptr 0 0)]
  words := [⟨0, 144, 8, .lit 210⟩, ⟨0, 120, 8, .ptr 2 0⟩, ⟨0, 224, 8, .var 21⟩, ⟨0, 1856, 8, .ptr 1 0⟩,
    ⟨0, 1864, 8, .lit 36⟩]
  ro := [1]

/-- The output words, after the test of their count: the code compares the two blocks' addresses next. -/
def cO2 : Cut2 where
  i := 4685
  rs := [(18, 2888), (19, 864), (20, 3360)]
  regs := [(.rsp, .ptr 0 0), (.r12, .ptr 2 0), (.r14, .var 21), (.r15, .ptr 0 1264), (.rbx, .lit 2305843009213693951),
    (.rax, .ptr 1 0), (.rcx, .lit 108), (.rsi, .ptr 1 0), (.r8, .lit 2305843009213693987), (.r9, .lit 35),
    (.r10, .lit 94), (.rdx, .lit 35), (.rdi, .ptr 2 1856)]
  words := [⟨0, 144, 8, .lit 210⟩]
  ro := [1]

/-- **The input words.** Region 1 is the headers of their 27 `Vec`s, region 2 the result. -/
def cI : Cut2 where
  i := 4748
  rs := [(18, 2888), (19, 648), (20, 3360)]
  regs := [(.rsp, .ptr 0 0), (.r12, .ptr 2 0), (.r14, .var 21), (.r15, .ptr 0 1264), (.rbx, .lit 2305843009213693951)]
  words := [⟨0, 144, 8, .lit 210⟩, ⟨0, 1880, 8, .ptr 1 0⟩, ⟨0, 1888, 8, .lit 27⟩]
  ro := [1]

/-- The input words, after the test of their count. -/
def cI2 : Cut2 where
  i := 4768
  rs := [(18, 2888), (19, 648), (20, 3360)]
  regs := [(.rsp, .ptr 0 0), (.r12, .ptr 2 0), (.r14, .var 21), (.r15, .ptr 0 1264), (.rbx, .lit 2305843009213693951),
    (.rax, .ptr 1 0), (.rcx, .lit 81), (.rsi, .ptr 1 0), (.r8, .lit 2305843009213693978), (.r9, .lit 26),
    (.r10, .lit 58), (.rdx, .lit 26), (.rdi, .ptr 2 2432)]
  words := [⟨0, 144, 8, .lit 210⟩]
  ro := [1]

end

end ProverAsm.Layout.X64.Columns
