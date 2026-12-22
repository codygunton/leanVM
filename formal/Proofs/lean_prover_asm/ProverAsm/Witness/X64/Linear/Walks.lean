module

public import ProverAsm.Witness.X64.Lanes.Tpl
public import ProverAsm.Witness.X64.Transpose.Stage
public import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Transpose.Stage
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
public meta import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# The walks of `positions::linear` on `[u64; 8]`

`keccak256::positions::linear::<[u64; 8], witness::xor>` (`WitnessXor.code`, 224 directives)
reserves a 40960-byte frame (`F`, RSP after the stack probe) and computes, word by word of the
positions' 8 words:

1. the entry (`0 → 14`): three pushes, the stack probe;
2. a zeroing loop over the frame's bytes `[0, 20480)` (`14`, 40 iterations), dead code for the
   result;
3. `c`'s loop (`42`, 320 iterations `n = 64 x + z`): `c[64x + z]` at frame offset `64 n`, the XOR of
   the five positions `64 (x + 5 y) + z` of `a`;
4. a zeroing loop over `[20480, 40960)` (`65`, 40 iterations);
5. `d`'s five loops (`89`, `106`, `124`, `141`, `157`; 64 iterations each, `n = 64 X + z`):
   `d[64X + z]` at frame offset `20480 + 64 n`, `c[64 ((X + 1) % 5) + (z + 63) % 64]` XOR
   `c[64 ((X + 4) % 5) + z]`;
6. the stores (`178` per lane, `191` per position of a lane; 1600 iterations `n = 64 lane + z`): `a`'s
   position `64 lane + z` XOR `d[64 (lane % 5) + z]` into `out`'s position
   `64 PI[lane] + (z + RHO[lane]) % 64`; the bounds check `PI[lane] · 64 ≤ 1599` never fails;
7. the return (`212`).

The executor's walks between these cuts:

- `wE` (`eT`, region 0 the frame, the pushes and the return address);
- the zeroing loops' and `d`'s iterations, each from a template whose registers are literals
  (`zT n`, `dT n`, region 0 the frame): every iteration's walk is checked by the kernel
  (`z1_ok`, `z2_ok`, `d_ok`), as `litOk` says: one leaf, at the next iteration's head with its
  registers, the writes in the iteration's range and, for `d`, the words written (`dSym`);
- `wC`, one iteration of `c`'s loop from symbolic registers (`cT`): the 64 bytes at `c`'s position
  (region 1) the XOR of the five positions of `a` (region 0, from `a`'s position `64 x + z`);
- `fh_ok`: each lane's head (`fhT L`), `RHO[L]` and `PI[L]` read from the tables (regions 0, 1);
- `wF`, one store from symbolic registers (`fT`): `out`'s position (region 2) `a`'s (region 0) XOR
  `d`'s (region 1);
- `wX` (`xT`): the return.

The facts the proofs read off the walks are checked here, by the kernel on the literal states.
-/

namespace ProverAsm.Witness.X64.Linear

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.Keccak.WitnessXor
open ProverAsm.Witness.X64.Transpose (Keeps)
open LeanVM.Parameters (keccakRho keccakPi)

@[expose] public section

/-! ## Templates -/

/-- `PI`'s label (`[usize; 25]`). -/
def piLabel : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.37"

/-- `RHO`'s label (`[u32; 25]`). -/
def rhoLabel : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.38"

/-- The frame's size. -/
def frameSize : Nat := 40960

/-- The frame, the three pushes and the return address. -/
def stackSize : Nat := 40992

/-- The constant `mulx` divides by 5 with (`⌈2^66 / 5⌉`). -/
def magic : Nat := 14757395258967641293

/-- The registers every walk from the entry's end on keeps. -/
def keepRegs : List Reg64 := [.rbp, .r12, .r13, .rsi]

/-- A template on the frame (region 0, RSP its base), with registers `regs` and vector registers
`vregs`. -/
def frameT (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym) := []) : Tpl where
  sizes := [frameSize]
  regs := (.rsp, .ptr 0 0) :: regs
  vregs := vregs

/-- The entry's template: region 0 the frame, the pushes and the return address, RSP at its
offset `40984`. -/
def eT : Tpl where
  sizes := [stackSize]
  regs := [(.rsp, .ptr 0 40984)]

/-- YMM0 zero, as `vxorps %xmm0, %xmm0, %xmm0` leaves it. -/
def zeroLanes : List Sym := [.lit 0, .lit 0]

/-- A zeroing loop's iteration `n`: RAX `448 + 512 n`, YMM0 zero. -/
def zT (n : Nat) : Tpl := frameT [(.rax, .lit (448 + 512 * n))] [(.mm0, zeroLanes)]

/-- `d`'s loop `X`'s registers at its iteration `z`: the counter `63 + z`, the offset `64 z`, the
base `F + 16384` (RAX, from `d`'s first loop to its fourth) and, in the second and third loops, RDX
`F + 8192`, `F + 12288`. -/
def dRegs (X z : Nat) : List (Reg64 × Sym) :=
  if X = 0 then [(.rax, .ptr 0 16384), (.rcx, .lit (63 + z)), (.rdx, .lit (64 * z))]
  else if X = 1 then
    [(.rax, .ptr 0 16384), (.rcx, .lit (63 + z)), (.rdx, .ptr 0 8192), (.r8, .lit (64 * z))]
  else if X = 2 then
    [(.rax, .ptr 0 16384), (.rcx, .lit (63 + z)), (.rdx, .ptr 0 12288), (.r8, .lit (64 * z))]
  else if X = 3 then [(.rax, .ptr 0 16384), (.rcx, .lit (63 + z)), (.rdx, .lit (64 * z))]
  else [(.rax, .lit (63 + z)), (.rcx, .lit (64 * z))]

/-- `d`'s iteration `n = 64 X + z`. -/
def dT (n : Nat) : Tpl := frameT ((.rdi, .reg .rdi) :: dRegs (n / 64) (n % 64))

/-- `c`'s loop's iteration: RAX `a + 81952 + 4096 x` (ghost 30), RCX `F + 32 + 4096 x` (31), RDX
`x + 1` (32), R8 `64 z` (33); region 0 `a` from its position `64 x + z` (81984 bytes, its rows
`y < 5` 20480 bytes apart), region 1 `c`'s position `64 x + z`. -/
def cT : Tpl where
  sizes := [81984, 64]
  ro := [0]
  regs := [(.rax, .var 30), (.rcx, .var 31), (.rdx, .var 32), (.r8, .var 33)]
  aliases := [(.bin .add .W64 (.var 30) (.var 33), 0, 81952),
    (.bin .add .W64 (.var 31) (.var 33), 1, 32)]

/-- A lane's head: region 0 `RHO` (R9), region 1 `PI` (R10), their words known; RDX the lane, R8
`magic`. -/
def fhT (L : Nat) : Tpl where
  sizes := [100, 200]
  ro := [0, 1]
  regs := [(.r9, .ptr 0 0), (.r10, .ptr 1 0), (.rdx, .lit L), (.r8, .lit magic)]
  known := (List.range 25).map (fun i ↦ (⟨0, 4 * i, 4, .lit (keccakRho.getD i 0)⟩ : Write)) ++
    (List.range 25).map fun i ↦ (⟨1, 8 * i, 8, .lit (keccakPi i)⟩ : Write)

/-- `out`'s position offset the code forms: `((RBX & 63) | R14) << 6`, RBX `RHO[lane] + z`
(ghost 40), R14 `64 PI[lane]` (ghost 41). -/
def dstSym : Sym :=
  .bin .shl .W64 (.bin .or .W64 (.bin .and .W32 (.un .trunc .W32 (.var 40)) (.lit 63)) (.var 41))
    (.lit 6)

/-- A store: RBX, R14 (ghosts 40, 41), RSI `out` (42), RDI `a + 32 + 4096 lane` (43), R11
`F + 20512 + 4096 (lane % 5)` (44), R15 `64 z` (45), RDX `lane + 1` (46), RCX (47); region 0 `a`'s
position `64 lane + z`, region 1 `d`'s position `64 (lane % 5) + z`, region 2 `out`'s position. -/
def fT : Tpl where
  sizes := [64, 64, 64]
  ro := [0, 1]
  regs := [(.rbx, .var 40), (.r14, .var 41), (.rsi, .var 42), (.rdi, .var 43), (.r11, .var 44),
    (.r15, .var 45), (.rdx, .var 46), (.rcx, .var 47)]
  aliases := [(.bin .add .W64 (.var 43) (.var 45), 0, 32), (.bin .add .W64 (.var 44) (.var 45), 1, 32),
    (.bin .add .W64 (.var 42) dstSym, 2, 0)]

/-- The return's template: region 0 the frame, the pushes and the return address, RSP its base. -/
def xT : Tpl where
  sizes := [stackSize]
  regs := [(.rsp, .ptr 0 0)]

/-! ## The checks of the literal iterations -/

/-- A walk with one leaf, at `j`, without conditions: RSP the frame's base, the registers `regs'`,
the registers `keep` kept, the writes in `lim`, and `extra`. -/
def litOk (o : Option (List Leaf)) (j : Nat) (regs' : List (Reg64 × Sym)) (keep : List Reg64)
    (lim : List (Nat × Nat × Nat)) (extra : SState → Bool) : Bool :=
  match o with
  | some [⟨[], S, .at j'⟩] =>
    j' == j && S.reg .rsp == some (.ptr 0 0) && regs'.all (fun p ↦ S.reg p.1 == some p.2) &&
      Keeps S keep && writesWithin S lim && extra S
  | _ => false

/-- The zeroing loops' iterations. -/
def zIters : Nat := 40

/-- Where a zeroing loop's iteration `n` goes: its head, RAX the next iteration's, YMM0 zero; after
the last, `last`. -/
def zNext (head : Nat) (last : Nat × List (Reg64 × Sym)) (n : Nat) : Nat × List (Reg64 × Sym) :=
  if n + 1 < zIters then (head, [(.rax, .lit (448 + 512 * (n + 1)))]) else last

/-- A zeroing loop's iteration `n`, from `head` to `exit`, its writes in `[lo, lo + 20480)`. -/
def zOk (head exit lo : Nat) (last : List (Reg64 × Sym)) (n : Nat) : Bool :=
  litOk (run code (jumpTable code) [head, exit] head (zT n).S) (zNext head (exit, last) n).1
    ((.rdi, .reg .rdi) :: (zNext head (exit, last) n).2) keepRegs [(0, lo, lo + 20480)]
    fun S ↦ n + 1 == zIters || S.vreg .mm0 == some zeroLanes

/-- After the first zeroing loop, at `c`'s loop's head: RAX `a + 81952`, RCX `F + 32`, RDX `1`, R8
`0`. -/
def z1Last : List (Reg64 × Sym) :=
  [(.rax, .bin .add .W64 (.reg .rdi) (.lit 81952)), (.rcx, .ptr 0 32), (.rdx, .lit 1), (.r8, .lit 0)]

/-- The cuts of `d`'s loops: their heads and the stores' first lane head. -/
def dCuts : List Nat := [89, 106, 124, 141, 157, 178]

/-- `d`'s loop `X`'s head. -/
def dHead (X : Nat) : Nat := dCuts.getD X 0

/-- At the stores' first lane head: RCX `F + 20512`, RDX `0`, R8 `magic`, R9, R10 the tables, RDI
`a + 32`. -/
def fhRegs : List (Reg64 × Sym) :=
  [(.rcx, .ptr 0 20512), (.rdx, .lit 0), (.r8, .lit magic), (.r9, .label rhoLabel),
    (.r10, .label piLabel), (.rdi, .bin .add .W64 (.lit 32) (.reg .rdi))]

/-- Where `d`'s iteration `n` goes. -/
def dNext (n : Nat) : Nat × List (Reg64 × Sym) :=
  if n + 1 < 320 then (dHead ((n + 1) / 64), (.rdi, .reg .rdi) :: dRegs ((n + 1) / 64) ((n + 1) % 64))
  else (178, fhRegs)

/-- The word `w` `d`'s iteration `n = 64 X + z` writes: `c[64 ((X + 1) % 5) + (z + 63) % 64]` XOR
`c[64 ((X + 4) % 5) + z]`, as frame words. -/
def dSym (n w : Nat) : Sym :=
  .bin .xor .W64
    (.load 0 (4096 * ((n / 64 + 1) % 5) + 64 * ((n % 64 + 63) % 64) + 8 * w) 8)
    (.load 0 (4096 * ((n / 64 + 4) % 5) + 64 * (n % 64) + 8 * w) 8)

/-- `d`'s iteration `n`: its 64 bytes at frame offset `20480 + 64 n` the words `dSym n`. -/
def dOk (n : Nat) : Bool :=
  litOk (run code (jumpTable code) dCuts (dHead (n / 64)) (dT n).S) (dNext n).1 (dNext n).2 keepRegs
    [(0, 20480 + 64 * n, 20480 + 64 * n + 64)]
    fun S ↦ (List.range 64).all fun i ↦
      findWrite 0 (20480 + 64 * n + i) S.mem == some (dSym n (i / 8), i % 8)

/-- A lane's head walk: to the store loop's head, nothing written, RBX `RHO[L]`, R14 `64 PI[L]`,
R11 `RCX - 20480 (L / 5)`, R15 `0`, RDX `L + 1`, the template's other registers kept. -/
def fhOk (L : Nat) : Bool :=
  match run code (jumpTable code) [191] 178 (fhT L).S with
  | some [⟨[], S, .at 191⟩] =>
    S.mem.isEmpty && S.reg .rbx == some (.lit (keccakRho.getD L 0)) &&
      S.reg .r14 == some (.lit (64 * keccakPi L)) &&
      S.reg .r11 == some (if L / 5 = 0 then .reg .rcx else .bin .sub .W64 (.reg .rcx) (.lit (20480 * (L / 5)))) &&
      S.reg .r15 == some (.lit 0) && S.reg .rdx == some (.lit (L + 1)) &&
      Keeps S [.rcx, .rsi, .rdi, .rsp, .rbp, .r12, .r13] &&
      [Reg64.r8, .r9, .r10].all fun r ↦ S.reg r == (fhT L).S.reg r
  | _ => false

/-! ## The symbolic iterations' values -/

/-- The word `w` `c`'s iteration writes: the XOR of `a`'s rows `4, 0, 3, 2, 1` (region 0, 20480
bytes apart). -/
def cSym (w : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.load 0 (81920 + 8 * w) 8)
    (.load 0 (8 * w) 8)) (.load 0 (61440 + 8 * w) 8)) (.load 0 (40960 + 8 * w) 8))
    (.load 0 (20480 + 8 * w) 8)

/-- The word `w` a store writes: `a`'s XOR `d`'s. -/
def fSym (w : Nat) : Sym := .bin .xor .W64 (.load 0 (8 * w) 8) (.load 1 (8 * w) 8)

/-- A leaf's 64 bytes of region `r` the words `f`, and its writes in them. -/
def WordsOk (S : SState) (r : Nat) (f : Nat → Sym) : Bool :=
  writesWithin S [(r, 0, 64)] &&
    (List.range 64).all fun i ↦ findWrite r i S.mem == some (f (i / 8), i % 8)

/-- `out`'s position offset `dstSym` as a function of RBX and R14. -/
def dstF (x y : BitVec 64) : BitVec 64 :=
  BinOp.apply .shl .W64 (BinOp.apply .or .W64
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 63)) y) (BitVec.ofNat 64 6)

/-- The bounds check's failure (`R14 > 1599`) as a function of R14. -/
def boundF (y : BitVec 64) : Bool :=
  (!CmpOp.apply .ult .W64 y (BitVec.ofNat 64 1599)) && !CmpOp.apply .eq .W64 y (BitVec.ofNat 64 1599)

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wE := run code (jumpTable code) [14] 0 eT.S

sym_walk wC := run code (jumpTable code) [42, 65] 42 cT.S

sym_walk wF := run code (jumpTable code) [191, 178, 212, 218] 191 fT.S

sym_walk wX := run code (jumpTable code) [] 212 xT.S

/-! ## The literal iterations, by the kernel -/

theorem z1_ok : ∀ n < zIters, zOk 14 42 0 z1Last n = true := by decide +kernel

theorem z2_ok : ∀ n < zIters, zOk 65 89 20480 (dRegs 0 0) n = true := by decide +kernel

theorem d0_ok : ∀ z < 64, dOk z = true := by decide +kernel

theorem d1_ok : ∀ z < 64, dOk (64 + z) = true := by decide +kernel

theorem d2_ok : ∀ z < 64, dOk (128 + z) = true := by decide +kernel

theorem d3_ok : ∀ z < 64, dOk (192 + z) = true := by decide +kernel

theorem d4_ok : ∀ z < 64, dOk (256 + z) = true := by decide +kernel

/-- **Each lane's head.** -/
theorem fh_ok : ∀ L < 25, fhOk L = true := by decide +kernel

/-! ## The symbolic walks' leaves, by the kernel -/

theorem wE_facts : wE.S0.reg .rax = some (.lit 448) ∧ wE.S0.reg .rsp = some (.ptr 0 0) ∧
    wE.S0.vreg .mm0 = some zeroLanes ∧ Keeps wE.S0 (.rdi :: keepRegs) = true ∧
    writesWithin wE.S0 [(0, 0, 40984)] = true ∧
    (∀ i < 8, findWrite 0 (40960 + i) wE.S0.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 0 (40968 + i) wE.S0.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 0 (40976 + i) wE.S0.mem = some (.reg .r15, i)) := by
  decide +kernel

theorem wC_words : ∀ S ∈ [wC.S0, wC.S1, wC.S2],
    WordsOk S 1 cSym = true ∧ Keeps S (.rsp :: .rdi :: keepRegs) = true := by
  decide +kernel

theorem wC_regs : wC.S0.reg .rax = some (.var 30) ∧ wC.S0.reg .rcx = some (.var 31) ∧
    wC.S0.reg .rdx = some (.var 32) ∧ wC.S0.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 33)) ∧
    wC.S1.reg .rax = some (.bin .add .W64 (.lit 4096) (.var 30)) ∧
    wC.S1.reg .rcx = some (.bin .add .W64 (.lit 4096) (.var 31)) ∧
    wC.S1.reg .rdx = some (.bin .add .W64 (.var 32) (.lit 1)) ∧ wC.S1.reg .r8 = some (.lit 0) ∧
    wC.S2.reg .rax = some (.lit 448) ∧ wC.S2.vreg .mm0 = some zeroLanes := by
  decide +kernel

theorem wF_words : ∀ S ∈ [wF.S1, wF.S2],
    WordsOk S 2 fSym = true ∧ Keeps S [.rsp, .rbp, .r12, .r13, .r8, .r9, .r10] = true := by
  decide +kernel

theorem wF_regs : wF.S1.reg .rbx = some (.bin .add .W64 (.var 40) (.lit 1)) ∧
    wF.S1.reg .r14 = some (.var 41) ∧ wF.S1.reg .rsi = some (.var 42) ∧
    wF.S1.reg .rdi = some (.var 43) ∧ wF.S1.reg .r11 = some (.var 44) ∧
    wF.S1.reg .r15 = some (.bin .add .W64 (.lit 64) (.var 45)) ∧ wF.S1.reg .rdx = some (.var 46) ∧
    wF.S1.reg .rcx = some (.var 47) ∧
    wF.S2.reg .rsi = some (.var 42) ∧ wF.S2.reg .rdi = some (.bin .add .W64 (.lit 4096) (.var 43)) ∧
    wF.S2.reg .rcx = some (.bin .add .W64 (.lit 4096) (.var 47)) ∧ wF.S2.reg .rdx = some (.var 46) := by
  decide +kernel

/-! ## The tables and the stores' offsets, by the kernel -/

theorem rhoBytes_length : ProverAsm.Statement.Keccak.rhoBytes.length = 100 := by decide +kernel

theorem piBytes_length : ProverAsm.Statement.Keccak.piBytes.length = 200 := by decide +kernel

/-- `RHO`'s bytes: `keccakRho`, 4 bytes each. -/
theorem rho_bytes : ∀ j < 25, ∀ i < 4, ProverAsm.Statement.Keccak.rhoBytes[4 * j + i]? =
    some (byteOf (BitVec.ofNat 64 (keccakRho.getD j 0)) i) := by
  decide +kernel

/-- `PI`'s bytes: `keccakPi`, 8 bytes each. -/
theorem pi_bytes : ∀ j < 25, ∀ i < 8, ProverAsm.Statement.Keccak.piBytes[8 * j + i]? =
    some (byteOf (BitVec.ofNat 64 (keccakPi j)) i) := by
  decide +kernel

/-- `out`'s position offset: `64 (64 p + b % 64)` for RBX `b < 128` and R14 `64 p`, `p < 25`. -/
theorem dstF_eq : ∀ b < 128, ∀ p < 25,
    dstF (BitVec.ofNat 64 b) (BitVec.ofNat 64 (64 * p)) = BitVec.ofNat 64 (64 * (64 * p + b % 64)) := by
  decide +kernel

/-- The bounds check never fails: `64 p ≤ 1599` for `p < 25`. -/
theorem bound_ok : ∀ p < 25, boundF (BitVec.ofNat 64 (64 * p)) = false := by decide +kernel

theorem wX_facts : wX.S0.reg .rbx = some (.load 0 40960 8) ∧ wX.S0.reg .r14 = some (.load 0 40968 8) ∧
    wX.S0.reg .r15 = some (.load 0 40976 8) ∧ wX.S0.reg .rsp = some (.ptr 0 40992) ∧
    Keeps wX.S0 [.rbp, .r12, .r13] = true ∧ wX.S0.mem = [] := by
  decide +kernel

end

end ProverAsm.Witness.X64.Linear
