module

public import ProverAsm.Witness.X64.Glue.Announce.PreCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Witness.X64.Glue.Announce.PreLane
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Glue.Announce.PreCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import ProverAsm.Witness.X64.Glue.Announce.PreLane

/-!
# The prefix's walks (`ProverAsm.Witness.X64.Glue.Announce.PreCuts`) and their edges

One walk from each cut: `wS` from the start (leaves: `c0` for no placement, `pA`, `pB`, `pC` by the length);
`wA` the sixteen-loop's body (`pA` again, or out to `pC` or `pB`); `wB` the four-loop's (`pB`, or out to `pC`);
`wC` the scalar loop's (`pC`, or out to `c0`). Each edge's ghosts are the leaf's values (`rv`, `vl`); each edge is
checked by the kernel (`decide +kernel`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wS := run code jtP cutsP s0.i s0.S
sym_walk wA := run code jtP cutsP pA.i pA.S
sym_walk wB := run code jtP cutsP pB.i pB.S
sym_walk wC := run code jtP cutsP pC.i pC.S

/-- A leaf's register `r`. -/
def rv (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- A leaf's lane `j` of vector register `r`. -/
def vl (S : SState) (r : RegMm) (j : Nat) : Sym := vlaneAt ((S.vreg r).getD []) j

/-- The ghosts `a` to `a + 3` the lanes of `r` in the leaf `S`. -/
def σL (S : SState) (r : RegMm) (a : Nat) : List (Nat × Sym) := (List.range 4).map fun j ↦ (a + j, vl S r j)

/-- The sixteen-loop's head's ghosts from a leaf. -/
def σA (S : SState) : List (Nat × Sym) :=
  [(57, rv S .rdi), (58, rv S .r8), (59, rv S .rsi), (60, rv S .rdx)] ++ σL S .mm0 124 ++ σL S .mm4 128 ++
    σL S .mm5 132 ++ σL S .mm6 136

/-- The four-loop's head's ghosts from a leaf. -/
def σB (S : SState) : List (Nat × Sym) := [(61, rv S .rdi), (62, rv S .rsi), (63, rv S .rdx)] ++ σL S .mm0 124

/-- The scalar loop's head's ghosts from a leaf: the placement 8 bytes before RCX. -/
def σC (S : SState) : List (Nat × Sym) :=
  [(140, .bin .sub .W64 (rv S .rcx) (.lit 8)), (141, rv S .rax), (142, rv S .r8)]

/-- The chain's start's ghost from a leaf: `committed_size`. -/
def σ0 (S : SState) : List (Nat × Sym) := [(51, rv S .r8)]

/-! ## The edges -/

theorem eS0 : edgeOkF 18 (σ0 wS.S0) s0 c0 3 wS.S0 limP = true := by decide +kernel
theorem eS1 : edgeOkF 18 (σA wS.S1) s0 pA 6 wS.S1 limP = true := by decide +kernel
theorem eS2 : edgeOkF 18 (σB wS.S2) s0 pB 6 wS.S2 limP = true := by decide +kernel
theorem eS3 : edgeOkF 18 (σC wS.S3) s0 pC 6 wS.S3 limP = true := by decide +kernel
theorem eA0 : edgeOkF 18 (σA wA.S0) pA pA 6 wA.S0 limP = true := by decide +kernel
theorem eA1 : edgeOkF 18 (σC wA.S1) pA pC 6 wA.S1 limP = true := by decide +kernel
theorem eA2 : edgeOkF 18 (σB wA.S2) pA pB 6 wA.S2 limP = true := by decide +kernel
theorem eB0 : edgeOkF 18 (σB wB.S0) pB pB 6 wB.S0 limP = true := by decide +kernel
theorem eB1 : edgeOkF 18 (σC wB.S1) pB pC 6 wB.S1 limP = true := by decide +kernel
theorem eC0 : edgeOkF 18 (σC wC.S0) pC pC 6 wC.S0 limP = true := by decide +kernel
theorem eC1 : edgeOkF 18 (σ0 wC.S0) pC c0 3 wC.S0 limP = true := by decide +kernel

/-! ## The leaves' values

What the proofs of the prefix's steps read of the leaves (whose states this module defines): the registers, the
lanes read back (`nz`, `addL`), the writes in `limP`. -/

/-- `n mod 16` (or `16`) and `n mod 4` (or `4`), as the code computes them from `n` in ghost 53. -/
def remS (m : Nat) : Sym :=
  .ite (.not (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 53)) (.lit m)) (.lit 0)))
    (.bin .and .W32 (.un .trunc .W32 (.var 53)) (.lit m)) (.lit (m + 1))

/-- `24 d` bytes into the placements, `d` a ghost. -/
def at24 (d : Nat) : Sym :=
  .bin .add .W64 (.var 52) (.bin .mul .W64 (.bin .add .W64 (.var d) (.bin .mul .W64 (.var d) (.lit 2))) (.lit 8))

/-- The vector register and the lane of the sixteen-loop's accumulator `i`. -/
def grpA (i : Nat) : RegMm := [RegMm.mm0, .mm4, .mm5, .mm6].getD (i / 4) .mm0

/-- The sums of the first `m` placements' lanes and accumulators. -/
def accL (m : Nat) : List Sym := (List.range m).flatMap fun j ↦ [laneS (24 * j), .var (124 + j)]

theorem wS_vals : rv wS.S0 .r8 = .lit 0 ∧
    rv wS.S1 .rdi = .var 52 ∧ rv wS.S1 .r8 = .var 53 ∧ rv wS.S1 .rsi = remS 15 ∧
      rv wS.S1 .rdx = .bin .sub .W64 (.var 53) (remS 15) ∧
    rv wS.S2 .rdi = .var 52 ∧ rv wS.S2 .rsi = .bin .sub .W64 (remS 3) (.var 53) ∧
      rv wS.S2 .rdx = .bin .sub .W64 (.var 53) (remS 3) ∧
    rv wS.S3 .rcx = .bin .add .W64 (.lit 8) (.var 52) ∧ rv wS.S3 .rax = .var 53 ∧ rv wS.S3 .r8 = .lit 0 := by
  decide +kernel

theorem wS_lanes : (List.range 16).all (fun i ↦ vl wS.S1 (grpA i) (i % 4) == .lit 0) ∧
    (List.range 4).all (fun i ↦ vl wS.S2 .mm0 i == .lit 0) := by
  decide +kernel

theorem wS_wi : writesWithin wS.S0 limP ∧ writesWithin wS.S1 limP ∧ writesWithin wS.S2 limP ∧
    writesWithin wS.S3 limP := by
  decide +kernel

theorem wA_vals : rv wA.S0 .rdi = .ptr 6 384 ∧ rv wA.S0 .r8 = .bin .add .W64 (.lit 18446744073709551600) (.var 58) ∧
    rv wA.S0 .rsi = .var 59 ∧ rv wA.S0 .rdx = .var 60 ∧
    rv wA.S1 .rcx = .bin .add .W64 (.lit 8) (at24 60) ∧ rv wA.S1 .rax = .bin .sub .W64 (.var 53) (.var 60) ∧
    rv wA.S2 .rdi = at24 60 ∧ rv wA.S2 .rsi = .bin .sub .W64 (.bin .add .W64 (.var 60) (remS 3)) (.var 53) ∧
      rv wA.S2 .rdx = .bin .sub .W64 (.var 53) (remS 3) := by
  decide +kernel

theorem wA_lanes : (List.range 16).all (fun i ↦
      nz 64 (vl wA.S0 (grpA i) (i % 4)) == .bin .add .W64 (laneS (24 * i)) (.var (124 + i))) ∧
    (addL 64 (nz 64 (rv wA.S1 .r8))).isPerm (accL 16) ∧ (addL 64 (nz 64 (vl wA.S2 .mm0 0))).isPerm (accL 16) ∧
    vl wA.S2 .mm0 1 = .lit 0 ∧ vl wA.S2 .mm0 2 = .lit 0 ∧ vl wA.S2 .mm0 3 = .lit 0 := by
  decide +kernel

theorem wA_wi : writesWithin wA.S0 limP ∧ writesWithin wA.S1 limP ∧ writesWithin wA.S2 limP := by
  decide +kernel

theorem wB_vals : rv wB.S0 .rdi = .ptr 6 96 ∧ rv wB.S0 .rsi = .bin .add .W64 (.lit 4) (.var 62) ∧
    rv wB.S0 .rdx = .var 63 ∧
    rv wB.S1 .rcx = .bin .add .W64 (.lit 8) (at24 63) ∧ rv wB.S1 .rax = .bin .sub .W64 (.var 53) (.var 63) := by
  decide +kernel

theorem wB_lanes : (List.range 4).all (fun i ↦
      nz 64 (vl wB.S0 .mm0 i) == .bin .add .W64 (laneS (24 * i)) (.var (124 + i))) ∧
    (addL 64 (nz 64 (rv wB.S1 .r8))).isPerm (accL 4) := by
  decide +kernel

theorem wB_wi : writesWithin wB.S0 limP ∧ writesWithin wB.S1 limP := by
  decide +kernel

theorem wC_vals : rv wC.S0 .r8 = .bin .add .W64 scalS (.var 142) ∧ rv wC.S0 .rcx = .ptr 6 32 ∧
    rv wC.S0 .rax = .bin .sub .W64 (.var 141) (.lit 1) ∧ writesWithin wC.S0 limP := by
  decide +kernel

end

end ProverAsm.Witness.X64.Glue.Announce
