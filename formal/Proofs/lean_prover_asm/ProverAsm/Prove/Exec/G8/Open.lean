module

public import ProverAsm.Prove.Exec.G6.Base
public meta import ProverAsm.Prove.Exec.G6.Base
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Prove.Exec.G7.Prove
public meta import ProverAsm.Prove.Exec.G7.Prove

/-!
# `cpu::prove_execution`, piece G8: the witness's drop, `into_pcs_claims` and `pcs::open`'s call

From `Witness::prove`'s return (directive 6335, assembly line 106721) to `pcs::open`'s return (6457, line 106847):
the witness at `480(%rsp)` dropped (each extent's buffer, the `Vec<Extent>`'s, then the buffer at `512` when its
capacity at `504` is positive), `Opening::into_pcs_claims(848, &opening at 2640, offset)`, the arguments of
`pcs::open(&ps, committed, q, slots, &ring)` copied, and its call.

| directive | callee | back at |
| --- | --- | --- |
| 6349 | `free`, an extent's buffer (capacity not `0`) | 6350 |
| 6394 | `free`, the `Vec<Extent>`'s buffer | 6395 |
| 6400 | `free`, the buffer at `512` | 6401 |
| 6406 | `into_pcs_claims(848, 2640, offset)` | 6407 |
| 6456 | `pcs::open(960, 1344, 720, slots, len, 848)` | 6457 |

The opening's two buffers (its point and its `s_hat`) are not freed here: `into_pcs_claims` moves them into its
block, and G9 frees them with the ring-switch claims (agreed with `Witness::prove`'s owner).

Regions past the base: in the extents' loop `15` the extent (`40` bytes, ghost `95`). Ghosts: `96` the extents
left, `97` the `Vec<Extent>`'s buffer, `98` `q_keccak`'s offset (RBX), `99` `pcs::open`'s result.
-/

namespace ProverAsm.Prove.Exec.G8

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Prove.Exec.G6

set_option Elab.async false

@[expose] public section

def jt : List (Nat × Nat) :=
  [(6338, 6390), (6340, 6345), (6344, 6390), (6347, 6341), (6350, 6341), (6392, 6395), (6398, 6401)]

/-- The registers G8 keeps: R15 the `ProverState`, RBX the offset, RBP (`72(%rsp)`). -/
def keepR : List (Reg64 × Sym) := [(.r15, .ptr 0 968), (.rbx, .var 98), (.rbp, .var 103)]

def c6335 : Cut2 := G7.c6335

/-- **The extents' loop** (`.LBB325_957`, 6345) and its `free`'s return (6350): R13 at word `1` of the extent,
R12 the extents left, R14 the buffer. -/
def cE (i : Nat) : Cut2 :=
  mk i ([(.r13, .ptr 15 8), (.r12, .var 96), (.r14, .var 97)] ++ keepR) [(95, 40)] (born := [15]) (ret := 6350)

def c6390 : Cut2 := mk 6390 ((.r14, .var 97) :: keepR) (ret := 6395)

def c6395 : Cut2 := mk 6395 keepR (ret := 6401)

/-- The literal `2^63` (`ProveError`'s niche base, `GrindFailed` at `+4`) in R12. -/
def niche : Nat := 9223372036854775808

def c6401 : Cut2 := mk 6401 ((.r12, .lit niche) :: keepR) (ret := 6407)

/-- **`into_pcs_claims`' return** (6407): R14 the ring-switch claims' address. -/
def c6407 : Cut2 := mk 6407 [(.r12, .lit niche), (.r15, .ptr 0 968), (.r14, .ptr 0 856), (.rbp, .var 103)] (ret := 6457)

/-- **`pcs::open`'s return** (6457): AL its result. -/
def c6457 : Cut2 := mk 6457 [(.rax, .var 99), (.r12, .lit niche), (.rbp, .var 103)] (ret := 6489)

def cuts : List Nat := [6345, 6350, 6390, 6395, 6401, 6407, 6457]

sym_walk w6335 := run code jt cuts c6335.i c6335.S
sym_walk w6345 := run code jt cuts (cE 6345).i (cE 6345).S
sym_walk w6350 := run code jt cuts (cE 6350).i (cE 6350).S
sym_walk w6390 := run code jt cuts c6390.i c6390.S
sym_walk w6395 := run code jt cuts c6395.i c6395.S
sym_walk w6401 := run code jt cuts c6401.i c6401.S
sym_walk w6407 := run code jt cuts c6407.i c6407.S

/-! ## The edge checks -/

/-- The extent's loop: R13 `8` into the extent, R12 the extents left, R14 the buffer. -/
def extIn (S : SState) : List (Nat × Sym) :=
  [(95, subBase (regOf S .r13) 8), (96, regOf S .r12), (97, regOf S .r14)]

theorem w6335_ok : (leavesOf w6335).all (fun lf => match lf.stop with
    | .at 6390 => edgeOk2 [(97, regOf lf.S .r14)] c6335 c6390 15 lf.S c6335.dirty
    | .at 6345 => edgeOk2 (extIn lf.S) c6335 (cE 6345) 15 lf.S c6335.dirty
    | _ => false) = true := by
  decide +kernel

/-- From the loop's head or its `free`'s return: the next extent, the end, or the `free`. -/
def extOk (i : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 6390 => edgeOk2 [] (cE i) c6390 15 lf.S (cE i).dirty
    | .at 6345 => edgeOk2 (extIn lf.S) (cE i) (cE 6345) 15 lf.S (cE i).dirty
    | .call _ 6350 => i == 6345 && callOk2 [] [] [] (cE i) (cE 6350) 16 lf.S (cE i).dirty [] []
    | _ => false

theorem w6345_ok : extOk 6345 (leavesOf w6345) = true := by decide +kernel
theorem w6350_ok : extOk 6350 (leavesOf w6350) = true := by decide +kernel

theorem w6390_ok : (leavesOf w6390).all (fun lf => match lf.stop with
    | .at 6395 => edgeOk2 [] c6390 c6395 15 lf.S c6390.dirty
    | .call _ 6395 => callOk2 [] [] [] c6390 c6395 15 lf.S c6390.dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w6395_ok : (leavesOf w6395).all (fun lf => match lf.stop with
    | .at 6401 => edgeOk2 [] c6395 c6401 15 lf.S c6395.dirty
    | .call _ 6401 => callOk2 [] [] [] c6395 c6401 15 lf.S c6395.dirty [] []
    | _ => false) = true := by
  decide +kernel

/-- **`into_pcs_claims`**: it writes its result's `32` bytes at `848`. -/
theorem w6401_ok : (leavesOf w6401).all (fun lf => match lf.stop with
    | .call _ 6407 => callOk2 [] [] [] c6401 c6407 15 lf.S c6401.dirty [(0, 856, 888)] []
    | _ => false) = true := by
  decide +kernel

/-- What `pcs::open` writes: the `ProverState`, its arguments' copies at `480` to `768` and `1344` to `1584`, the
ring-switch claims. -/
def openW : List (Nat × Nat × Nat) := [(0, 968, 1256), (0, 488, 776), (0, 1352, 1592), (0, 856, 888)]

/-- **`pcs::open`**: AL its result (ghost `99`). -/
theorem w6407_ok : (leavesOf w6407).all (fun lf => match lf.stop with
    | .call _ 6457 => callOk2 [] [(.rax, 99)] [] c6407 c6457 15 lf.S c6407.dirty openW []
    | _ => false) = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G8
