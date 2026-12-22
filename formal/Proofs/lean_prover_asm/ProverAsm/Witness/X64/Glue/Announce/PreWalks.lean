module

public import ProverAsm.Witness.X64.Glue.Announce.PreCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Glue.Announce.PreCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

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

/-- The writes' ranges: `vpbroadcastq`'s mask at `192(%rsp)`. -/
def limP : List (Nat × Nat × Nat) := [(0, 200, 232)]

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

end

end ProverAsm.Witness.X64.Glue.Announce
