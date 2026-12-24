module

public import ProverAsm.Prove.Exec.G6.Base
public import ProverAsm.Prove.Exec.G6.Refute
public meta import ProverAsm.Prove.Exec.G6.Base
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `cpu::prove_execution`, piece G6d: the public input's claims, `slot_claims` and `Witness::from_committed`

From `.LBB325_921` (directive 5976, assembly line 106356) to `Witness::from_committed`'s return (6327, line
106712): `bind_pi_claim` (the point `vec![0; n]` with `r_pi` first, `n` placement `0`'s variables: `__rust_alloc`,
`memset`; three clones of it, each with its limb line's value at `r_pi`), the three claims appended to the claims'
`Vec` at `240(%rsp)` (`do_reserve_and_handle` at `.LBB325_1194`, 7496, back at `.LBB325_939`, 6230, when fewer than
three slots are free), `slot_claims` in place over every claim (`.LBB325_941`, 6258, with at most five placements;
`.LBB325_963`, 6367, else: a claim's column's offset from its placement, a Keccak column's from `q_keccak`'s, placement
`5`), the `StackClaim`s' `Vec` at `296(%rsp)`, and `from_committed(480, shape, steps, q_keccak's window)` with the
Keccak reduction's data at `2112(%rsp)` and the window from placement `5` (`1832(%rsp)` the stacked witness).

| directive | callee | back at |
| --- | --- | --- |
| 6000 | `__rust_alloc(24 n, 8)`, the point | 6001 |
| 6018 | `memset`, its first `n - 1` words | 6019 |
| 6036, 6089, 6139 | `__rust_alloc(24 n, 8)`, a clone | 6037, 6090, 6140 |
| 6043, 6096, 6146 | `memcpy` into it | 6044, 6097, 6147 |
| 6203 | `free`, the point (capacity not `0`) | 6204 |
| 7502 | `do_reserve_and_handle(240, len, 3)` | 7503 |
| 6326 | `Witness::from_committed(480, n_log, depth, steps, window, 2^vars)` | 6327 |

Regions past the base: `15` the layout's placements (ghost `74`, `210` placements of `24` bytes, at `1976(%rsp)`)
from 5981 to the loops; `16` the point's last word (ghost `79`) at 6026, its first (ghost `80`) at 6030, the three
claims' slots at `248(%rsp) + 56 len` (ghost `94`, `168` bytes) at 6230, the claim in the loops (ghost `87`, `56`
bytes); at 6301 `15` placement `5` and before (ghost `91`, `144` bytes). The loops' indexed reads of the placements
are bounded: `3 col < 628` (`colIdx`), the columns below `N_COLUMNS = 210`.

The stop cuts: `panic_bounds_check` (7935, 7992, 7986: no placement, an empty point, fewer than six placements;
7624, 7622: a column past the placements), `expect_failed` (7447, 6843, 7507: a placement `None`),
`slice_index_fail` (7514, 7453: `q_keccak`'s window past the witness), `handle_error` (5990: the point's bytes
overflow; 6005, 7971, 7975, 7979: an allocation failed).
-/

namespace ProverAsm.Prove.Exec.G6.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The jumps G6d's walks take. -/
def jt : List (Nat × Nat) :=
  [(5979, 7935), (5982, 7447), (5989, 5995), (5997, 6008), (6004, 6011), (6014, 6022), (6021, 6026), (6025, 7992),
    (6038, 7971), (6091, 7975), (6141, 7979), (6200, 6204), (6229, 7496), (6253, 6289), (6257, 6367),
    (6264, 6271), (6267, 7624), (6270, 7624), (6273, 7622), (6276, 6843), (6285, 6258), (6299, 7986),
    (6302, 7507), (6307, 7514), (6312, 7453), (6356, 6843), (6366, 6286), (6373, 6383), (6376, 7624),
    (6379, 6843), (6382, 6359), (6385, 6351), (6388, 6354), (6389, 6374), (7506, 6230)]

/-- The placements (`210`, `24` bytes each). -/
def plR : List (Nat × Nat) := [(74, 5040)]

/-- The registers the claims' part keeps: R14 the placements, R15 their count. -/
def plRegs : List (Reg64 × Sym) := [(.r14, .ptr 15 0), (.r15, .var 73)]

/-- The point's registers: R13 its buffer, R12 its bytes, RBP its length. -/
def ptRegs : List (Reg64 × Sym) := [(.r13, .var 75), (.r12, .var 76), (.rbp, .var 78)] ++ plRegs

def c5976 : Cut2 := mk 5976 []

def c5981 : Cut2 := mk 5981 plRegs plR (born := [15]) (ret := 6001)

def c6001 : Cut2 := mk 6001 ([(.rax, .var 75), (.r12, .var 76), (.rbp, .var 78)] ++ plRegs) plR (born := [15])

def c6011 : Cut2 := mk 6011 ((.rax, .var 77) :: ptRegs) plR (born := [15]) (ret := 6019)

def c6019 : Cut2 := mk 6019 ptRegs plR (born := [15])

/-- **`.LBB325_933`** (6026): RAX the point's last word (region `16`). -/
def c6026 : Cut2 := mk 6026 ((.rax, .ptr 16 0) :: ptRegs) (plR ++ [(79, 24)]) (born := [15, 16])

/-- **The point's first word** (6030, region `16`). -/
def c6030 : Cut2 :=
  mk 6030 [(.r13, .ptr 16 0), (.r12, .var 76), (.rbp, .var 78), (.r14, .ptr 15 0), (.r15, .var 73)]
    (plR ++ [(80, 24)]) (born := [15, 16]) (ret := 6037)

/-- **A clone's `__rust_alloc`'s return** (6037, 6090, 6140): RAX the block (ghosts `81` to `83`). -/
def cA (i g ret : Nat) : Cut2 := mk i ((.rax, .var g) :: ptRegs) plR (born := [15]) (ret := ret)

/-- **Its `memcpy`'s return** (6044, 6097, 6147): RBX the clone. -/
def cM (i g ret : Nat) : Cut2 := mk i ((.rbx, .var g) :: ptRegs) plR (born := [15]) (ret := ret)

def c6204 : Cut2 := mk 6204 plRegs plR (born := [15]) (ret := 7503)

def c7496 : Cut2 := mk 7496 plRegs plR (born := [15]) (ret := 7503)

def c7503 : Cut2 := mk 7503 plRegs plR (born := [15])

/-- The three claims' slots: `248(%rsp) + 56 len`. -/
def slotsAt (len : Sym) : Sym := .bin .add .W64 (.load 0 256 8) (.bin .mul .W64 len (.lit 56))

/-- **`.LBB325_939`** (6230): RAX the claims' capacity, RSI their length, region `16` the three slots. -/
def c6230 : Cut2 :=
  mk 6230 ([(.rax, .var 84), (.rsi, .var 85), (.rbp, .var 86)] ++ plRegs) (plR ++ [(94, 168)]) (born := [15, 16])
    (aliases := [(slotsAt (.var 85), 16, 0)])

/-- `3 col`, the placements' index of a claim's column (`leaq (%r8,%r8,2)`), the column at `24` of the claim. -/
def colIdx : Sym := .bin .add .W64 (.load 16 24 8) (.bin .mul .W64 (.load 16 24 8) (.lit 2))

/-- **A claim of `slot_claims`' loop** (6258 with at most five placements, 6367 else): RBX the claim (region
`16`), RCX the bytes left, RDX the end, R12 the buffer, RAX the capacity. -/
def cQ (i : Nat) : Cut2 :=
  mk i ([(.rbx, .ptr 16 0), (.rcx, .var 88), (.rdx, .var 89), (.r12, .var 90), (.rax, .var 84)] ++ plRegs)
    (plR ++ [(87, 56)]) (born := [15, 16]) (bounds := [(colIdx, 628)])

/-- **Placement `5`** (6301): RAX the placements (region `15`, ghost `91`, the `144` bytes read). -/
def c6301 : Cut2 := mk 6301 [(.rax, .ptr 15 0), (.rbp, .var 103)] [(91, 144)] (born := [15]) (ret := 6327)

/-- **`from_committed`'s return** (6327): R12 the window, R14 its length, RBX its offset (kept for
`into_pcs_claims`). -/
def c6327 : Cut2 := mk 6327 [(.r12, .var 92), (.r14, .var 93), (.rbx, .var 98), (.rbp, .var 103)] (ret := 6335)

def stops : List Nat :=
  [7935, 7447, 5990, 6005, 7992, 7971, 7975, 7979, 7624, 7622, 6843, 7986, 7507, 7514, 7453]

def cuts : List Nat :=
  [5981, 6001, 6011, 6019, 6026, 6030, 6037, 6044, 6090, 6097, 6140, 6147, 6204, 7496, 7503, 6230, 6258, 6367,
    6301, 6327] ++ stops

/-! ## The walks -/

sym_walk w5976 := run code jt cuts c5976.i c5976.S
sym_walk w5981 := run code jt cuts c5981.i c5981.S
sym_walk w6001 := run code jt cuts c6001.i c6001.S
sym_walk w6011 := run code jt cuts c6011.i c6011.S
sym_walk w6019 := run code jt cuts c6019.i c6019.S
sym_walk w6026 := run code jt cuts c6026.i c6026.S
sym_walk w6030 := run code jt cuts c6030.i c6030.S
sym_walk w6037 := run code jt cuts (cA 6037 81 6044).i (cA 6037 81 6044).S
sym_walk w6044 := run code jt cuts (cM 6044 81 6090).i (cM 6044 81 6090).S
sym_walk w6090 := run code jt cuts (cA 6090 82 6097).i (cA 6090 82 6097).S
sym_walk w6097 := run code jt cuts (cM 6097 82 6140).i (cM 6097 82 6140).S
sym_walk w6140 := run code jt cuts (cA 6140 83 6147).i (cA 6140 83 6147).S
sym_walk w6147 := run code jt cuts (cM 6147 83 6204).i (cM 6147 83 6204).S
sym_walk w6204 := run code jt cuts c6204.i c6204.S
sym_walk w7496 := run code jt cuts c7496.i c7496.S
sym_walk w7503 := run code jt cuts c7503.i c7503.S
sym_walk w6230 := run code jt cuts c6230.i c6230.S
sym_walk w6258 := run code jt cuts (cQ 6258).i (cQ 6258).S
sym_walk w6367 := run code jt cuts (cQ 6367).i (cQ 6367).S
sym_walk w6301 := run code jt cuts c6301.i c6301.S

/-! ## The edge checks

`memset`, `memcpy` (into blocks that are no region), the allocators and `free` write none of the regions;
`do_reserve_and_handle` the `Vec` at `240`; `from_committed` its result at `480` (`88` bytes). -/

def isStop (i : Nat) : Bool := stops.contains i

/-- A leaf at a stop cut. -/
def stopOk (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => isStop i && edgeOk2 [] A (stopCut i) 15 lf.S A.dirty
  | _ => false

theorem w5976_ok : (leavesOf w5976).all (fun lf => match lf.stop with
    | .at 5981 => edgeOk2 [(73, .load 0 1992 8), (74, .load 0 1984 8)] c5976 c5981 15 lf.S c5976.dirty
    | _ => stopOk c5976 lf) = true := by
  decide +kernel

/-- The point's registers after `__rust_alloc` or with no word: R12 its bytes, RBP its length. -/
def ptIn (S : SState) : List (Nat × Sym) := [(76, regOf S .r12), (78, regOf S .rbp)]

theorem w5981_ok : (leavesOf w5981).all (fun lf => match lf.stop with
    | .call _ 6001 => callOk2 (ptIn lf.S) [(.rax, 75)] [] c5981 c6001 16 lf.S c5981.dirty [] []
    | .at 6011 => edgeOk2 ([(75, regOf lf.S .r13), (77, regOf lf.S .rax)] ++ ptIn lf.S) c5981 c6011 16 lf.S
        c5981.dirty
    | _ => stopOk c5981 lf) = true := by
  decide +kernel

theorem w6001_ok : (leavesOf w6001).all (fun lf => match lf.stop with
    | .at 6011 => edgeOk2 [(77, regOf lf.S .rax)] c6001 c6011 16 lf.S c6001.dirty
    | _ => stopOk c6001 lf) = true := by
  decide +kernel

theorem w6011_ok : (leavesOf w6011).all (fun lf => match lf.stop with
    | .call _ 6019 => callOk2 [] [] [] c6011 c6019 16 lf.S c6011.dirty [] []
    | .at 6026 => edgeOk2 [(79, regOf lf.S .rax)] c6011 c6026 16 lf.S c6011.dirty
    | _ => stopOk c6011 lf) = true := by
  decide +kernel

theorem w6019_ok : (leavesOf w6019).all (fun lf => match lf.stop with
    | .at 6026 => edgeOk2 [(79, regOf lf.S .rax)] c6019 c6026 16 lf.S c6019.dirty
    | _ => false) = true := by
  decide +kernel

theorem w6026_ok : (leavesOf w6026).all (fun lf => match lf.stop with
    | .at 6030 => edgeOk2 [(80, .var 75)] c6026 c6030 16 lf.S c6026.dirty
    | _ => false) = true := by
  decide +kernel

theorem w6030_ok : (leavesOf w6030).all (fun lf => match lf.stop with
    | .call _ 6037 => callOk2 [(75, .ptr 16 0)] [(.rax, 81)] [] c6030 (cA 6037 81 6044) 16 lf.S c6030.dirty [] []
    | _ => false) = true := by
  decide +kernel

/-- A clone: `__rust_alloc`'s return to `memcpy`'s call (or the stop), `memcpy`'s return to the next
`__rust_alloc` (or, the third, to the point's `free`). -/
def allocOk (i g ret : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .call _ j => j == ret && callOk2 [] [] [] (cA i g ret) (cM ret g 0) 16 lf.S (cA i g ret).dirty [] []
    | _ => stopOk (cA i g ret) lf

theorem w6037_ok : allocOk 6037 81 6044 (leavesOf w6037) = true := by decide +kernel
theorem w6090_ok : allocOk 6090 82 6097 (leavesOf w6090) = true := by decide +kernel
theorem w6140_ok : allocOk 6140 83 6147 (leavesOf w6140) = true := by decide +kernel

theorem w6044_ok : (leavesOf w6044).all (fun lf => match lf.stop with
    | .call _ 6090 => callOk2 [] [(.rax, 82)] [] (cM 6044 81 6090) (cA 6090 82 6097) 16 lf.S
        (cM 6044 81 6090).dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w6097_ok : (leavesOf w6097).all (fun lf => match lf.stop with
    | .call _ 6140 => callOk2 [] [(.rax, 83)] [] (cM 6097 82 6140) (cA 6140 83 6147) 16 lf.S
        (cM 6097 82 6140).dirty [] []
    | _ => false) = true := by
  decide +kernel

theorem w6147_ok : (leavesOf w6147).all (fun lf => match lf.stop with
    | .call _ 6204 => callOk2 [] [] [] (cM 6147 83 6204) c6204 16 lf.S (cM 6147 83 6204).dirty [] []
    | .at 6204 => edgeOk2 [] (cM 6147 83 6204) c6204 16 lf.S (cM 6147 83 6204).dirty
    | _ => false) = true := by
  decide +kernel

/-- The claims' `Vec` at `.LBB325_939`: its capacity, length, the slots of the three. -/
def vecIn (S : SState) : List (Nat × Sym) :=
  [(84, regOf S .rax), (85, regOf S .rsi), (86, regOf S .rbp), (94, slotsAt (regOf S .rsi))]

theorem w6204_ok : (leavesOf w6204).all (fun lf => match lf.stop with
    | .at 7496 => edgeOk2 [] c6204 c7496 16 lf.S c6204.dirty
    | .at 6230 => edgeOk2 (vecIn lf.S) c6204 c6230 16 lf.S c6204.dirty
    | _ => false) = true := by
  decide +kernel

theorem w7496_ok : (leavesOf w7496).all (fun lf => match lf.stop with
    | .call _ 7503 => callOk2 [] [] [] c7496 c7503 16 lf.S c7496.dirty [(0, 248, 272)] []
    | _ => false) = true := by
  decide +kernel

theorem w7503_ok : (leavesOf w7503).all (fun lf => match lf.stop with
    | .at 6230 => edgeOk2 (vecIn lf.S) c7503 c6230 16 lf.S c7503.dirty
    | _ => false) = true := by
  decide +kernel

/-- A claim of the loops: RBX the claim (its base the leaf's), RCX, RDX, R12. -/
def claimIn (S : SState) : List (Nat × Sym) :=
  [(87, regOf S .rbx), (88, regOf S .rcx), (89, regOf S .rdx), (90, regOf S .r12)]

/-- Placement `5`'s region at `1976(%rsp)`; RBP (`72(%rsp)`, tested in G9) kept from here. -/
def pl5In (S : SState) : List (Nat × Sym) := [(91, .load 0 1984 8), (103, regOf S .rbp)]

theorem w6230_ok : (leavesOf w6230).all (fun lf => match lf.stop with
    | .at 6258 => edgeOk2 (claimIn lf.S) c6230 (cQ 6258) 16 lf.S c6230.dirty
    | .at 6367 => edgeOk2 (claimIn lf.S) c6230 (cQ 6367) 16 lf.S c6230.dirty
    | .at 6301 => edgeOk2 (pl5In lf.S) c6230 c6301 15 lf.S c6230.dirty
    | _ => stopOk c6230 lf) = true := by
  decide +kernel

/-- From a claim: the next (its loop's head), placement `5`, or a stop. -/
def claimOk (i : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 6301 => edgeOk2 (pl5In lf.S) (cQ i) c6301 15 lf.S (cQ i).dirty
    | .at j => if j == i then edgeOk2 (claimIn lf.S) (cQ i) (cQ i) 16 lf.S (cQ i).dirty else stopOk (cQ i) lf
    | _ => false

theorem w6258_ok : claimOk 6258 (leavesOf w6258) = true := by decide +kernel
theorem w6367_ok : claimOk 6367 (leavesOf w6367) = true := by decide +kernel

/-- **`from_committed`**: R12, R14 and RBX kept. -/
theorem w6301_ok : (leavesOf w6301).all (fun lf => match lf.stop with
    | .call _ 6327 => callOk2 [(92, regOf lf.S .r12), (93, regOf lf.S .r14), (98, regOf lf.S .rbx)] [] [] c6301 c6327 15 lf.S
        c6301.dirty [(0, 488, 576)] []
    | _ => stopOk c6301 lf) = true := by
  decide +kernel


/-! ## The internal panics refuted (decision 14 (c))

Under the facts the composition proves at each walk's cut (`Facts.dead`): the layout has `210` placements
(`1984(%rsp)`, ghost `73`), placement `0` and placement `5` are `Some` (tag word `1`), placement `0`'s variables `n`
are at least `1` and at most `384307168202282325` (`24 n ≤ isize::MAX`), each claim's column below `210`, `q_keccak`'s
window inside the stacked witness (`136(placement 5) + 2^vars ≤ 1840(%rsp)`). The `slot_claims` loop for at most
five placements (6258) is never entered. -/

def panics : List Nat := [7935, 7447, 5990, 7992, 7624, 7622, 6843, 7986, 7507, 7514, 7453, 6258]

def f5976 : Facts := { iv := [(.load 0 1992 8, 210, 210)] }
def f5981 : Facts := { iv := [(.load 15 0 1, 1, 1), (.load 15 8 8, 1, 384307168202282325)] }
def fPt : Facts := { iv := [(.var 78, 1, 18446744073709551615)] }
def f6230 : Facts := { iv := [(.var 73, 210, 210), (.load 0 1992 8, 210, 210)] }
def f6367 : Facts := { iv := [(.var 73, 210, 210), (.load 0 1992 8, 210, 210), (.load 16 24 8, 0, 209),
  (.load 15 120 8, 1, 1)], arr := [(15, 0, 24, 210, 8, 1, 1)] }
/-- `q_keccak`'s window: `1 << vars`, `vars` the byte at `128` of placement `5`. -/
def winLen : Sym := .bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 15 128 1))
def f6301 : Facts :=
  { iv := [(.load 15 120 1, 1, 1)], le := [(.load 15 136 8, .load 0 1848 8),
    (winLen, .bin .sub .W64 (.load 0 1848 8) (.load 15 136 8))] }

theorem dead5976 : f5976.deadIn panics (leavesOf w5976) = true := by decide +kernel
theorem dead5981 : f5981.deadIn panics (leavesOf w5981) = true := by decide +kernel
theorem dead6001 : fPt.deadIn panics (leavesOf w6001) = true := by decide +kernel
theorem dead6011 : fPt.deadIn panics (leavesOf w6011) = true := by decide +kernel
theorem dead6019 : fPt.deadIn panics (leavesOf w6019) = true := by decide +kernel
theorem dead6230 : f6230.deadIn panics (leavesOf w6230) = true := by decide +kernel
theorem dead6301 : f6301.deadIn panics (leavesOf w6301) = true := by decide +kernel
theorem dead6367 : f6367.deadIn panics (leavesOf w6367) = true := by decide +kernel

/-! ### The other walks reach no panic -/

theorem dead6026 : ({} : Facts).deadIn panics (leavesOf w6026) = true := by decide +kernel
theorem dead6030 : ({} : Facts).deadIn panics (leavesOf w6030) = true := by decide +kernel
theorem dead6037 : ({} : Facts).deadIn panics (leavesOf w6037) = true := by decide +kernel
theorem dead6044 : ({} : Facts).deadIn panics (leavesOf w6044) = true := by decide +kernel
theorem dead6090 : ({} : Facts).deadIn panics (leavesOf w6090) = true := by decide +kernel
theorem dead6097 : ({} : Facts).deadIn panics (leavesOf w6097) = true := by decide +kernel
theorem dead6140 : ({} : Facts).deadIn panics (leavesOf w6140) = true := by decide +kernel
theorem dead6147 : ({} : Facts).deadIn panics (leavesOf w6147) = true := by decide +kernel
theorem dead6204 : ({} : Facts).deadIn panics (leavesOf w6204) = true := by decide +kernel
theorem dead7496 : ({} : Facts).deadIn panics (leavesOf w7496) = true := by decide +kernel
theorem dead7503 : ({} : Facts).deadIn panics (leavesOf w7503) = true := by decide +kernel

end

end ProverAsm.Prove.Exec.G6.Claims
