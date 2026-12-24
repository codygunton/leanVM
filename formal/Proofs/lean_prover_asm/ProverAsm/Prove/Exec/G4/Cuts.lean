module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Prove.Exec.G0.Cuts
public meta import ProverAsm.Prove.Exec.G0.Cuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `Committed`, `bus_wiring` and `w.columns()` in `cpu::prove_execution` (B2.7, piece G4): the cuts

From the OOD fragment's stop (directive 3748, assembly line 104083) to the call of `leaf::prove_balance` (4853, line
105208). On the way, the inlined code of:

- the claim's point `Vec<F192>` of three (`malloc(48)` twice: at `1264(%rsp)` and `1712(%rsp)`; a failed
  allocation calls `handle_alloc_error`, `handle_error`);
- `bus_wiring` (3783 to 4352): `verifier::layout::tables()` into `480(%rsp)`; for each `Table` (104 bytes, the
  loop `.LBB325_577`, 3801) its flushes' owners appended to the two owners' `Vec`s at `1264` and `1712`
  (`do_reserve_and_handle` when short, then 16-entry, 4-entry and 1-entry fill loops), its pull flushes counted
  by name (`bcmp` against a 3-byte name, the loop `.LBB325_618`/`.LBB325_620`) and as many owners appended to the
  third `Vec` at `320`; the flushes' names freed (`.LBB325_650`), `drop_glue::<Flushes>`; then
  `drop_glue::<[Table]>`, the tables' buffer freed; the three owners' `Vec`s concatenated (`malloc`, three
  `memcpy`s, `do_reserve_and_handle` when short) and freed;
- the owners as `[Vec<Option<(usize, usize)>>; 3]` (4352 to 4555): three loops over the concatenation, each
  entry's slot `s ≥ 2` mapped through the table `.Lanon.…222` (the span starts `6, 21, 36, 44, 59, 73`, a
  `panic_bounds_check` past it), each into a `__rust_alloc`ed buffer;
- the spans (`malloc(96)`, the constants `.LCPI325_5` to `.LCPI325_7`);
- `w.columns()` (4566 to 4831): `malloc(16 n)` for the `n` columns' slices (`n` the layout's entries at
  `1976(%rsp)`, at least `6` else `panic_bounds_check`; the entry `5`'s flag else `expect_failed`), each column
  a window of `w.q` (the loop `.LBB325_733`, `slice_index_fail` past it), then the words' and the inputs' columns
  (`.LBB325_749`/`.LBB325_751`, `.LBB325_759`/`.LBB325_761`; `panic_bounds_check` past `116` and `152`);
- the arguments of `prove_balance` (4831 to 4853).

Regions: `0` the frame (2952 bytes from ghost `17`, slot `o(%rsp)` at offset `o + 8`, as `G0`); `1` to `4` the GOT
slots of `free`, `malloc`, `memcpy`, `bcmp`; `5` to `7` the spans' constants `.LCPI325_5` to `.LCPI325_7`; `8`
`.Lanon.…222`; `9` the program (`224(%rsp)`); `10` the layout's entries (`1976(%rsp)`, the first six, 144 bytes). A cut's own regions follow: a callee's result (`malloc`'s, ghosts `90`, `91`) and the heap bytes a
loop reads or writes at its cursor (ghosts `92`, `93`, `alias` the cursor's register(s) minus the window's
offset), born.

Ghosts: `60` to `74` a register's value at a cut (RAX, RBX, RCX, RDX, RSI, RDI, RBP, R8 to R15), `100` to `107`
YMM0's and YMM1's lanes. A cut does not pin them: at each edge they are the leaf's own values (the edge's `σ`);
what they are is the next stage's.
-/

namespace ProverAsm.Prove.Exec.G4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Prove.Exec (frameSize)
open ProverAsm.Prove.Exec.G0 (keepWords)

@[expose] public section

/-- The jumps G4's walks take (`jumpTable code` restricted to the piece's directives and the cold blocks it
reaches). -/
def jt : List (Nat × Nat) :=
  [(3757, 7235), (3770, 7858), (3798, 4218), (3805, 4223), (3822, 3831), (3824, 3924), (3826, 3844), (3830, 3906),
    (3843, 3827), (3846, 3849), (3848, 3883), (3878, 3867), (3880, 3921), (3882, 3906), (3903, 3898), (3905, 3921),
    (3919, 3914), (3930, 3940), (3932, 4033), (3935, 3953), (3939, 4016), (3952, 3936), (3955, 3958), (3957, 3992),
    (3987, 3976), (3989, 4031), (3991, 4016), (4012, 4007), (4015, 4033), (4029, 4024), (4038, 4088), (4047, 4064),
    (4063, 4069), (4066, 4049), (4068, 4058), (4074, 4115), (4079, 4200), (4083, 4129), (4087, 4184), (4096, 4100),
    (4102, 4106), (4113, 3801), (4114, 4221), (4128, 4084), (4131, 4134), (4133, 4162), (4157, 4146), (4159, 4198),
    (4161, 4184), (4180, 4175), (4183, 4200), (4196, 4191), (4205, 4211), (4210, 4093), (4213, 4207), (4217, 4207),
    (4220, 4223), (4231, 4234), (4258, 4263), (4267, 4278), (4273, 4281), (4277, 4260), (4287, 7377), (4290, 4299),
    (4306, 7388), (4308, 4317), (4322, 7400), (4324, 4333), (4338, 4341), (4343, 4346), (4349, 4352), (4360, 4376),
    (4365, 4381), (4373, 4384), (4375, 4506), (4380, 4419), (4388, 4401), (4400, 4417), (4403, 4414), (4406, 4389),
    (4409, 7606), (4413, 4391), (4416, 4419), (4426, 4443), (4433, 4447), (4440, 4450), (4442, 4506), (4446, 4485),
    (4453, 4465), (4464, 4482), (4467, 4478), (4470, 4454), (4473, 7610), (4477, 4456), (4481, 4485), (4490, 4511),
    (4497, 4516), (4504, 4519), (4515, 4549), (4522, 4534), (4533, 4547), (4536, 4549), (4539, 4523), (4542, 7614),
    (4546, 4525), (4563, 4566), (4571, 7874), (4588, 7879), (4591, 7409), (4600, 7886), (4613, 4625), (4624, 4661),
    (4627, 4640), (4630, 4614), (4634, 6835), (4638, 4658), (4639, 6817), (4642, 4647), (4645, 4628), (4646, 4649),
    (4654, 6830), (4657, 6814), (4660, 4617), (4668, 4748), (4682, 4725), (4692, 4701), (4697, 4701), (4700, 4725),
    (4724, 4712), (4740, 7537), (4747, 4737), (4751, 4831), (4765, 4808), (4775, 4784), (4780, 4784), (4783, 4808),
    (4807, 4795), (4823, 7537), (4830, 4820), (6816, 6839), (6821, 6839), (6834, 6839), (7387, 4291), (7399, 4309),
    (7408, 4325), (7609, 7617), (7613, 7617)]

/-- The GOT slots G4 calls through. -/
def syms : List Label := ["free", "malloc", "memcpy", "bcmp"]

/-- `.Lanon.…222`, the span starts. -/
def startsL : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222"

/-- The label regions. -/
def labs : List (Label × Nat) :=
  [(gotLabel "free", 1), (gotLabel "malloc", 2), (gotLabel "memcpy", 3), (gotLabel "bcmp", 4), (".LCPI325_5", 5),
    (".LCPI325_6", 6), (".LCPI325_7", 7), (startsL, 8)]

/-- The constants' words: the spans `(6, 15), (21, 15), (36, 8), (44, 15), (59, 14), (73, 137)` in `.LCPI325_5` to
`.LCPI325_7`, the starts in `.Lanon.…222`. -/
def constW : List Write :=
  ([6, 15, 21, 15].mapIdx fun i v => ⟨5, 8 * i, 8, .lit v⟩) ++ ([36, 8, 44, 15].mapIdx fun i v => ⟨6, 8 * i, 8, .lit v⟩) ++
    ([59, 14, 73, 137].mapIdx fun i v => ⟨7, 8 * i, 8, .lit v⟩) ++
    ([6, 21, 36, 44, 59, 73].mapIdx fun i v => ⟨8, 8 * i, 8, .lit v⟩)

/-- The frame, the label regions, the program, the layout's first six entries. -/
def rsFix : List (Nat × Nat) :=
  [(17, frameSize + 8), (18, 8), (19, 8), (20, 8), (21, 8), (22, 32), (23, 32), (24, 32), (25, 48), (26, 216),
    (27, 144)]

/-- The words every cut keeps: the pushes, the GOT slots, the constants, the program at `224(%rsp)`, the layout's
entries at `1976(%rsp)`. -/
def words0 : List Write :=
  keepWords ++ gotWords 0 syms ++ constW ++ [⟨0, 232, 8, .ptr 9 0⟩, ⟨0, 1984, 8, .ptr 10 0⟩]

/-- A cut of G4: `rsFix` and `rs`, RSP and `regs`, `words0`; the label regions and the program read-only, the
entries too. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (ret : Nat := 0) (rs : List (Nat × Nat) := [])
    (born : List Nat := []) (ro : List Nat := []) (dirty : List (Nat × Nat × Nat) := [])
    (aliases : List (Sym × Nat × Int) := []) (vregs : List (RegMm × List Sym) := []) : Cut2 where
  i := i
  ret := ret
  rs := rsFix ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := words0
  dirty := [(0, 0, 2944)] ++ dirty
  born := born
  labels := labs
  ro := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ ro
  bounds := [alignFact 5 32, alignFact 6 32, alignFact 7 32]
  aliases := aliases

/-- A leaf's register `r` (`0` if unknown): an edge's ghost for a cut's register. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- Lane `i` of a leaf's vector register `m`. -/
def lane (S : SState) (m : RegMm) (i : Nat) : Sym := ((S.vreg m).getD []).getD i (.lit 0)

/-- Directive 3748. -/
def c3748 : Cut2 := mk 3748 [(.rbp, .var 66)] (ret := 3756) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3756. -/
def c3756 : Cut2 := mk 3756 [(.rax, .ptr 11 0), (.rbx, .var 61), (.rbp, .var 66)] (ret := 3769) (rs := [(90, 48)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 48)])
  (aliases := []) (vregs := [])

/-- Directive 3769. -/
def c3769 : Cut2 := mk 3769 [(.rax, .ptr 12 0), (.rbx, .var 61), (.r13, .ptr 11 0)] (ret := 3784) (rs := [(90, 48), (91, 48)])
  (born := [11, 12]) (ro := []) (dirty := [(11, 0, 48), (12, 0, 48)])
  (aliases := []) (vregs := [])

/-- Directive 3784. -/
def c3784 : Cut2 := mk 3784 [(.rbx, .var 61), (.r13, .var 72)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3801. -/
def c3801 : Cut2 := mk 3801 [(.rax, .var 60), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73)] (ret := 3839) (rs := [(92, 104)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 60, 11, 0)]) (vregs := [])

/-- Directive 3827. -/
def c3827 : Cut2 := mk 3827 [(.rbx, .var 61), (.rbp, .var 66), (.r10, .var 69), (.r13, .var 72)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3839. -/
def c3839 : Cut2 := mk 3839 [(.rbx, .var 61), (.r14, .var 73)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3844. -/
def c3844 : Cut2 := mk 3844 [(.rbx, .var 61), (.rbp, .var 66), (.r10, .var 69), (.r13, .var 72)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3867. -/
def c3867 : Cut2 := mk 3867 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.rbp, .var 66), (.r8, .var 67), (.r10, .var 69), (.r13, .var 72)] (ret := 0) (rs := [(92, 256)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 256)])
  (aliases := [(.bin .add .W64 (.var 65) (.var 67), 11, 192)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 3898. -/
def c3898 : Cut2 := mk 3898 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r10, .var 69), (.r13, .var 72)] (ret := 0) (rs := [(92, 64)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 64)])
  (aliases := [(.var 63, 11, 0)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 3914. -/
def c3914 : Cut2 := mk 3914 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r10, .var 69), (.r13, .var 72)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 16)])
  (aliases := [(.var 63, 11, 0)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 3924. -/
def c3924 : Cut2 := mk 3924 [(.rbp, .var 66), (.r10, .var 69), (.r13, .var 72), (.r14, .var 73)] (ret := 3948) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3936. -/
def c3936 : Cut2 := mk 3936 [(.rax, .var 60), (.rbx, .var 61), (.rbp, .var 66), (.r10, .var 69), (.r13, .var 72), (.r14, .var 73)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3948. -/
def c3948 : Cut2 := mk 3948 [(.rbx, .var 61), (.rbp, .var 66), (.r13, .var 72), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 3976. -/
def c3976 : Cut2 := mk 3976 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.rbp, .var 66), (.r8, .var 67), (.r9, .var 68), (.r10, .var 69), (.r13, .var 72), (.r14, .var 73)] (ret := 0) (rs := [(92, 256)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 256)])
  (aliases := [(.bin .add .W64 (.var 67) (.var 68), 11, 192)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 4007. -/
def c4007 : Cut2 := mk 4007 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.rbp, .var 66), (.r8, .var 67), (.r10, .var 69), (.r13, .var 72)] (ret := 0) (rs := [(92, 64)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 64)])
  (aliases := [(.var 64, 11, 0)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 4024. -/
def c4024 : Cut2 := mk 4024 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rbp, .var 66), (.r10, .var 69), (.r13, .var 72)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 16)])
  (aliases := [(.var 60, 11, 0)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 4049. -/
def c4049 : Cut2 := mk 4049 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 4055) (rs := [(92, 24)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 66, 11, 16)]) (vregs := [])

/-- Directive 4055. -/
def c4055 : Cut2 := mk 4055 [(.rax, .var 60), (.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4058. -/
def c4058 : Cut2 := mk 4058 [(.rbx, .var 61), (.rcx, .var 62), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 4121) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4064. -/
def c4064 : Cut2 := mk 4064 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 66, 11, 16)]) (vregs := [])

/-- Directive 4084. -/
def c4084 : Cut2 := mk 4084 [(.rax, .var 60), (.rbx, .var 61), (.rsi, .var 64), (.rbp, .var 66), (.r13, .var 72), (.r14, .label "free"), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 4093. -/
def c4093 : Cut2 := mk 4093 [(.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .label "free")] (ret := 4100) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4100. -/
def c4100 : Cut2 := mk 4100 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .label "free")] (ret := 4106) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4106. -/
def c4106 : Cut2 := mk 4106 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72)] (ret := 4110) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4110. -/
def c4110 : Cut2 := mk 4110 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4121. -/
def c4121 : Cut2 := mk 4121 [(.rbx, .var 61), (.r12, .var 71), (.r13, .var 72), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4146. -/
def c4146 : Cut2 := mk 4146 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.rbp, .var 66), (.r8, .var 67), (.r9, .var 68), (.r13, .var 72), (.r14, .label "free"), (.r15, .var 74)] (ret := 0) (rs := [(92, 256)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 256)])
  (aliases := [(.var 67, 11, 192)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103]), (.mm1, [.var 104, .var 105, .var 106, .var 107])])

/-- Directive 4175. -/
def c4175 : Cut2 := mk 4175 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rdi, .var 65), (.rbp, .var 66), (.r8, .var 67), (.r9, .var 68), (.r13, .var 72), (.r14, .label "free"), (.r15, .var 74)] (ret := 0) (rs := [(92, 64)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 64)])
  (aliases := [(.var 65, 11, 0)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103]), (.mm1, [.var 104, .var 105, .var 106, .var 107])])

/-- Directive 4191. -/
def c4191 : Cut2 := mk 4191 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rbp, .var 66), (.r13, .var 72), (.r14, .label "free"), (.r15, .var 74)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 16)])
  (aliases := [(.var 60, 11, 0)]) (vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103])])

/-- Directive 4207. -/
def c4207 : Cut2 := mk 4207 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .label "free"), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4211. -/
def c4211 : Cut2 := mk 4211 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .label "free"), (.r15, .var 74)] (ret := 4217) (rs := [(92, 24)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 61, 11, 8)]) (vregs := [])

/-- Directive 4217. -/
def c4217 : Cut2 := mk 4217 [(.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .label "free"), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4221. -/
def c4221 : Cut2 := mk 4221 [(.rbp, .var 66), (.r12, .var 71), (.r14, .var 73)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4223. -/
def c4223 : Cut2 := mk 4223 [(.rdi, .var 65), (.rbp, .var 66), (.r12, .var 71), (.r14, .var 73)] (ret := 4230) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4230. -/
def c4230 : Cut2 := mk 4230 [(.rbp, .var 66), (.r12, .var 71), (.r14, .var 73)] (ret := 4234) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4234. -/
def c4234 : Cut2 := mk 4234 [(.rbp, .var 66), (.r14, .var 73)] (ret := 4271) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4271. -/
def c4271 : Cut2 := mk 4271 [(.rax, .var 60), (.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4281. -/
def c4281 : Cut2 := mk 4281 [(.rbx, .var 61), (.rbp, .var 66), (.r13, .var 72), (.r15, .var 74)] (ret := 7383) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4291. -/
def c4291 : Cut2 := mk 4291 [(.rbx, .var 61), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 4299) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4299. -/
def c4299 : Cut2 := mk 4299 [(.rbx, .var 61), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 7395) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4309. -/
def c4309 : Cut2 := mk 4309 [(.rbx, .var 61), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 4317) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4317. -/
def c4317 : Cut2 := mk 4317 [(.rbx, .var 61), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 7406) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4325. -/
def c4325 : Cut2 := mk 4325 [(.rbx, .var 61), (.r12, .var 71), (.r13, .var 72)] (ret := 4333) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4333. -/
def c4333 : Cut2 := mk 4333 [(.rbx, .var 61), (.r12, .var 71)] (ret := 4341) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4341. -/
def c4341 : Cut2 := mk 4341 [(.rbx, .var 61), (.r12, .var 71), (.r14, .var 73)] (ret := 4346) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4346. -/
def c4346 : Cut2 := mk 4346 [(.rbx, .var 61), (.r12, .var 71), (.r14, .var 73)] (ret := 4352) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4352. -/
def c4352 : Cut2 := mk 4352 [(.r12, .var 71), (.r14, .var 73)] (ret := 4371) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4371. -/
def c4371 : Cut2 := mk 4371 [(.rax, .var 60), (.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4389. -/
def c4389 : Cut2 := mk 4389 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rbp, .var 66), (.r9, .var 68), (.r10, .lit 8), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 24)])
  (aliases := [(.var 62, 11, 16)]) (vregs := [])

/-- Directive 4391. -/
def c4391 : Cut2 := mk 4391 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rbp, .var 66), (.r8, .var 67), (.r9, .var 68), (.r10, .lit 8), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 24)])
  (aliases := [(.var 62, 11, 16)]) (vregs := [])

/-- Directive 4401. -/
def c4401 : Cut2 := mk 4401 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rbp, .var 66), (.r9, .var 68), (.r10, .lit 8), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 73, 11, 0)]) (vregs := [])

/-- Directive 4419. -/
def c4419 : Cut2 := mk 4419 [(.rax, .var 60), (.r10, .lit 8), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 4439) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4439. -/
def c4439 : Cut2 := mk 4439 [(.rax, .var 60), (.rbx, .var 61), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4454. -/
def c4454 : Cut2 := mk 4454 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 24)])
  (aliases := [(.var 63, 11, 16)]) (vregs := [])

/-- Directive 4456. -/
def c4456 : Cut2 := mk 4456 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rbp, .var 66), (.r8, .var 67), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 24)])
  (aliases := [(.var 63, 11, 16)]) (vregs := [])

/-- Directive 4465. -/
def c4465 : Cut2 := mk 4465 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rbp, .var 66), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 73, 11, 0)]) (vregs := [])

/-- Directive 4485. -/
def c4485 : Cut2 := mk 4485 [(.rcx, .var 62), (.r10, .var 69), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 4503) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4503. -/
def c4503 : Cut2 := mk 4503 [(.rax, .var 60), (.rbx, .var 61), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4523. -/
def c4523 : Cut2 := mk 4523 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 24)])
  (aliases := [(.var 63, 11, 16)]) (vregs := [])

/-- Directive 4525. -/
def c4525 : Cut2 := mk 4525 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r8, .var 67), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 24)])
  (aliases := [(.var 63, 11, 16)]) (vregs := [])

/-- Directive 4534. -/
def c4534 : Cut2 := mk 4534 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.r12, .var 71), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 73, 11, 0)]) (vregs := [])

/-- Directive 4549. -/
def c4549 : Cut2 := mk 4549 [(.rax, .var 60), (.rcx, .var 62), (.r15, .var 74)] (ret := 4566) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4566. -/
def c4566 : Cut2 := mk 4566 [] (ret := 4570) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4570. -/
def c4570 : Cut2 := mk 4570 [(.rax, .ptr 11 0)] (ret := 4599) (rs := [(90, 96)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 96)])
  (aliases := []) (vregs := [])

/-- Directive 4599. -/
def c4599 : Cut2 := mk 4599 [(.rax, .var 60), (.rbx, .var 61), (.r12, .var 71), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 4614. -/
def c4614 : Cut2 := mk 4614 [(.rax, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.194"), (.rbx, .var 61), (.rbp, .var 66), (.r8, .lit 1), (.r9, .var 68), (.r10, .var 69), (.r11, .var 70), (.r12, .var 71), (.r13, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.193"), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 16)])
  (aliases := [(.var 69, 11, 8)]) (vregs := [])

/-- Directive 4617. -/
def c4617 : Cut2 := mk 4617 [(.rax, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.194"), (.rbx, .var 61), (.rdx, .var 63), (.rsi, .var 64), (.rbp, .var 66), (.r8, .lit 1), (.r9, .var 68), (.r10, .var 69), (.r11, .var 70), (.r12, .var 71), (.r13, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.193"), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 16)])
  (born := [11]) (ro := []) (dirty := [(11, 0, 16)])
  (aliases := [(.var 69, 11, 8)]) (vregs := [])

/-- Directive 4625. -/
def c4625 : Cut2 := mk 4625 [(.rax, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.194"), (.rbx, .var 61), (.rbp, .var 66), (.r8, .lit 1), (.r9, .var 68), (.r10, .var 69), (.r11, .var 70), (.r12, .var 71), (.r13, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.193"), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 73, 11, 16)]) (vregs := [])

/-- Directive 4628. -/
def c4628 : Cut2 := mk 4628 [(.rax, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.194"), (.rbx, .var 61), (.rbp, .var 66), (.r8, .lit 1), (.r9, .var 68), (.r10, .var 69), (.r11, .var 70), (.r12, .var 71), (.r13, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.193"), (.r14, .var 73), (.r15, .var 74)] (ret := 0) (rs := [(92, 24)])
  (born := [11]) (ro := [11]) (dirty := [])
  (aliases := [(.var 73, 11, 16)]) (vregs := [])

/-- Directive 4712. -/
def c4712 : Cut2 := mk 4712 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 67), (.r9, .var 68), (.r11, .var 70), (.r12, .var 71), (.r14, .ptr 9 0), (.r15, .ptr 0 1272)] (ret := 0) (rs := [(92, 96), (93, 64)])
  (born := [11, 12]) (ro := [11]) (dirty := [(12, 0, 64)])
  (aliases := [(.var 67, 11, 0), (.var 65, 12, 0)]) (vregs := [])

/-- Directive 4737. -/
def c4737 : Cut2 := mk 4737 [(.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 67), (.r11, .var 70), (.r12, .var 71), (.r14, .ptr 9 0), (.r15, .ptr 0 1272)] (ret := 0) (rs := [(92, 24), (93, 16)])
  (born := [11, 12]) (ro := [11]) (dirty := [(12, 0, 16)])
  (aliases := [(.var 64, 11, 0), (.var 67, 12, 8)]) (vregs := [])

/-- Directive 4795. -/
def c4795 : Cut2 := mk 4795 [(.rax, .var 60), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 67), (.r9, .var 68), (.r12, .var 71), (.r14, .ptr 9 0), (.r15, .ptr 0 1272)] (ret := 0) (rs := [(92, 96), (93, 64)])
  (born := [11, 12]) (ro := [11]) (dirty := [(12, 0, 64)])
  (aliases := [(.var 67, 11, 0), (.var 65, 12, 0)]) (vregs := [])

/-- Directive 4820. -/
def c4820 : Cut2 := mk 4820 [(.rax, .var 60), (.rcx, .var 62), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 67), (.r12, .var 71), (.r14, .ptr 9 0), (.r15, .ptr 0 1272)] (ret := 0) (rs := [(92, 24), (93, 16)])
  (born := [11, 12]) (ro := [11]) (dirty := [(12, 0, 16)])
  (aliases := [(.var 64, 11, 0), (.var 67, 12, 8)]) (vregs := [])

/-- Directive 4853. -/
def c4853 : Cut2 := mk 4853 [(.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .ptr 0 488), (.r8, .var 67), (.r9, .var 68)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 7383. -/
def c7383 : Cut2 := mk 7383 [(.rbx, .var 61), (.rbp, .var 66)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 7395. -/
def c7395 : Cut2 := mk 7395 [(.rbx, .var 61), (.rbp, .var 66)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- Directive 7406. -/
def c7406 : Cut2 := mk 7406 [(.rbx, .var 61)] (ret := 0) (rs := [])
  (born := []) (ro := []) (dirty := [])
  (aliases := []) (vregs := [])

/-- The cuts of G4's walks. -/
def cuts : List Nat :=
  [3748, 3756, 3769, 3784, 3801, 3827, 3839, 3844, 3867, 3898, 3914, 3924, 3936, 3948, 3976, 4007, 4024, 4049, 4055,
    4058, 4064, 4084, 4093, 4100, 4106, 4110, 4121, 4146, 4175, 4191, 4207, 4211, 4217, 4221, 4223, 4230, 4234,
    4271, 4281, 4291, 4299, 4309, 4317, 4325, 4333, 4341, 4346, 4352, 4371, 4389, 4391, 4401, 4419, 4439, 4454,
    4456, 4465, 4485, 4503, 4523, 4525, 4534, 4549, 4566, 4570, 4599, 4614, 4617, 4625, 4628, 4712, 4737, 4795,
    4820, 4853, 7383, 7395, 7406]

end

end ProverAsm.Prove.Exec.G4
