module

public import ProverAsm.Bus.X64.Balance.Trees.T1Cuts
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.Balance.Trees.T1Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# The trees of `leaf::prove_balance`: the walks of the sort and from the last side to the product trees' call (x86-64)

The ranges of a side are sorted by their starts (3313 to 3358): `ipnsort` from 21 ranges on, else an insertion sort. Then the three trees go to a copy, the levels' iterators are dropped, the blocks of `build_leaves` are freed (3359 to 3454), and `prove_products_with` is called (3466).

| Template | Directive | To |
| --- | --- | --- |
| `s0` | 3313 | the call of `ipnsort`, or 3334 |
| `s1` | 3358, `ipnsort` returned | 3278 |
| `s2` | 3334, a range and the one before it | 3278, 3334, or 3341 |
| `s3` | 3341, the hole is at the second place | 3278 or 3334 |
| `s4` | 3341, the hole is behind it | 3341 or 3352 (3323 is the hole at the second place) |
| `s5` | 3352, the hole's place is found | 3278 or 3334 |
| `u0` | 3359 | the call of `memcpy` |
| `u1` | 3369 | the call of the iterators' drop |
| `f0` | 3371, the tasks | 3375, or a `free` |
| `f1` | 3375, the groups | 3389 or 3416 |
| `f2` | 3389, a group | 3402 or 3408 |
| `f3` | 3402, a block of it | 3398, or a `free` |
| `f4` | 3398, the next block | 3402 or 3408 |
| `f5` | 3408, the group's blocks | 3385, or a `free` |
| `f6` | 3385, the next group | 3389 or 3416 |
| `f7`, `f8` | 3416, 3421, the groups' and the shapes' buffers | 3421, 3426, or a `free` |
| `f9` | 3426, the `LeafBlock`s | 3438 or 3444 |
| `g0` | 3438, one | 3434, or a `free` |
| `g1` | 3434, the next | 3438 or 3444 |
| `g2`, `g3` | 3444, 3449, their buffer and the columns' | 3449, 3454, or a `free` |
| `u2` | 3454 | the call of `memcpy` |
| `u3` | 3462 | the call of `prove_products_with` |
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Serial
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- The jumps from the last side on. -/
def jtF : List (Nat × Nat) :=
  [(3372, 3375), (3381, 3416), (3384, 3389), (3388, 3416), (3395, 3408), (3397, 3402), (3401, 3408), (3404, 3398), (3407, 3398), (3412, 3385), (3415, 3385), (3418, 3421), (3423, 3426), (3430, 3444), (3433, 3438), (3437, 3444), (3440, 3434), (3443, 3434), (3446, 3449), (3451, 3454)]

def s0 : Cut2 := tm 3313 [] 0 [] [fw 144 (va 0), fw 16 (va 1)] [] 3358
def s1 : Cut2 := tm 3358 [] 0 [] []
def s2 : Cut2 := tm 3334 [32] 1 [(.rdi, .ptr 1 0), (.rsi, .ptr 1 16), (.rax, va 0), (.rcx, va 1)] [⟨1, 0, 8, va 2⟩, ⟨1, 16, 8, va 3⟩, ⟨1, 24, 8, va 4⟩]
def s3 : Cut2 := tm 3341 [32] 1 [(.r9, .lit 16), (.rsi, va 0), (.rdi, va 1), (.rdx, va 2), (.rcx, va 3), (.rax, va 4)] [fw 16 (.ptr 1 0), ⟨1, 0, 8, va 5⟩, ⟨1, 8, 8, va 6⟩]
def s4 : Cut2 := tm 3341 [48] 1 [(.r9, va 0), (.rsi, va 1)] [fw 16 (va 2), ⟨1, 0, 8, va 3⟩, ⟨1, 16, 8, va 4⟩, ⟨1, 24, 8, va 5⟩, ⟨1, 8, 8, va 6⟩] [] 0 [] [] [(.bin .add .W64 (va 2) (va 0), 1, 32)]
def s5 : Cut2 := tm 3352 [16] 1 [(.r8, va 0), (.rsi, va 1), (.rdi, va 2), (.rdx, va 3), (.rcx, va 4), (.rax, va 5)] [fw 16 (va 6)] [] 0 [] [] [(.bin .add .W64 (va 6) (va 0), 1, 0)]

/-- A template with the GOT slot of `free` alone. -/
def fr (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 := tm i [8] 0 regs (⟨1, 0, 8, .label "free"⟩ :: words) [(gotLabel "free", 1)] ret

/-- The same with a region before it. -/
def fr1 (i n : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 := tm i [n, 8] 1 regs (⟨2, 0, 8, .label "free"⟩ :: words) [(gotLabel "free", 2)] ret

def u0 : Cut2 := tm 3359 [8] 0 [] [⟨1, 0, 8, .label "memcpy"⟩] [(gotLabel "memcpy", 1)] 3369
def u1 : Cut2 := tm 3369 [] 0 [] [] [] 3371
def f0 : Cut2 := fr 3371 [] [fw 848 (va 0), fw 856 (va 1)] 3375
def f1 : Cut2 := fr 3375 [] [fw 824 (va 0), fw 832 (va 1)]
/-- Two forms of `24 g` behind an address, as the walk writes it. -/
def alG (b : Nat) : List (Sym × Nat × Int) := [(.bin .add .W64 (va b) (.bin .shl .W64 (.bin .add .W64 (va 0) (.bin .mul .W64 (va 0) (.lit 2))) (.lit 3)), 1, 0), (.bin .add .W64 (va b) (.bin .mul .W64 (.bin .add .W64 (va 0) (.bin .mul .W64 (va 0) (.lit 2))) (.lit 8)), 1, 0)]
def f2 : Cut2 := tm 3389 [24] 1 [(.r12, va 0)] [fw 16 (va 1), ⟨1, 8, 8, va 2⟩, ⟨1, 16, 8, va 3⟩] [] 0 [] [] (alG 1)
def f3 : Cut2 := fr1 3402 16 [(.rbx, .ptr 1 8), (.r13, .label "free")] [⟨1, 0, 8, va 0⟩, ⟨1, 8, 8, va 1⟩] 3407
def f3r : Cut2 := tm 3407 [] 0 [] []
def f4 : Cut2 := tm 3398 [] 0 [(.rbx, va 0), (.r15, va 1)] []
def f5 : Cut2 := tm 3408 [24, 8] 1 [(.rbp, .bin .add .W64 (va 0) (.bin .mul .W64 (va 0) (.lit 2))), (.r14, va 1), (.r13, .label "free")] [fw 16 (va 2), ⟨1, 0, 8, va 3⟩, ⟨2, 0, 8, .label "free"⟩] [(gotLabel "free", 2)] 3415 [] [] (alG 2)
def f5r : Cut2 := tm 3415 [] 0 [] []
def f6 : Cut2 := tm 3385 [] 0 [(.r12, va 0)] [fw 64 (va 1)]
def f7 : Cut2 := fr 3416 [] [fw 816 (va 0), fw 16 (va 1)] 3421
def f8 : Cut2 := fr 3421 [] [fw 640 (va 0), fw 672 (va 1)] 3426
def f9 : Cut2 := fr 3426 [] [fw 656 (va 0), fw 664 (va 1)]
def g0 : Cut2 := fr1 3438 16 [(.r15, .ptr 1 8), (.r12, .label "free")] [⟨1, 0, 8, va 0⟩, ⟨1, 8, 8, va 1⟩] 3443
def g0r : Cut2 := tm 3443 [] 0 [] []
def g1 : Cut2 := tm 3434 [] 0 [(.r15, va 0), (.r14, va 1)] []
def g2 : Cut2 := fr 3444 [(.rbx, va 0)] [fw 648 (va 1)] 3449
def g3 : Cut2 := fr 3449 [] [fw 872 (va 0), fw 880 (va 1)] 3454
def u2 : Cut2 := tm 3454 [8] 0 [] [⟨1, 0, 8, .label "memcpy"⟩] [(gotLabel "memcpy", 1)] 3462
def u3 : Cut2 := tm 3462 [] 0 [(.rbx, va 0)] [fw 2520 (va 1)] [] 3467

end

public section

sym_walk z0 := run code jtT [3334] s0.i s0.S
sym_walk z1 := run code jtT [3278] s1.i s1.S
sym_walk z2 := run code jtT [3278, 3334, 3341] s2.i s2.S
sym_walk z3 := run code jtT [3278, 3334] s3.i s3.S
sym_walk z4 := run code jtT [3323, 3341, 3352] s4.i s4.S
sym_walk z5 := run code jtT [3278, 3334] s5.i s5.S
sym_walk v0 := run code jtF [] u0.i u0.S
sym_walk v1 := run code jtF [] u1.i u1.S
sym_walk h0 := run code jtF [3375] f0.i f0.S
sym_walk h1 := run code jtF [3389, 3416] f1.i f1.S
sym_walk h2 := run code jtF [3402, 3408] f2.i f2.S
sym_walk h3 := run code jtF [3398] f3.i f3.S
sym_walk h3r := run code jtF [3398] f3r.i f3r.S
sym_walk h4 := run code jtF [3402, 3408] f4.i f4.S
sym_walk h5 := run code jtF [3385] f5.i f5.S
sym_walk h5r := run code jtF [3385] f5r.i f5r.S
sym_walk h6 := run code jtF [3389, 3416] f6.i f6.S
sym_walk h7 := run code jtF [3421] f7.i f7.S
sym_walk h8 := run code jtF [3426] f8.i f8.S
sym_walk h9 := run code jtF [3438, 3444] f9.i f9.S
sym_walk i0 := run code jtF [3434] g0.i g0.S
sym_walk i0r := run code jtF [3434] g0r.i g0r.S
sym_walk i1 := run code jtF [3438, 3444] g1.i g1.S
sym_walk i2 := run code jtF [3449] g2.i g2.S
sym_walk i3 := run code jtF [3454] g3.i g3.S
sym_walk v2 := run code jtF [] u2.i u2.S
sym_walk v3 := run code jtF [] u3.i u3.S

end

end ProverAsm.Bus.X64.Balance.Trees
