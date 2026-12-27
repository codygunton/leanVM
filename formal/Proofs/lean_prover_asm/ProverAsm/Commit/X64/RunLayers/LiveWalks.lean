module

public import ProverAsm.Commit.X64.RunLayers.WideWalks
public meta import ProverAsm.Commit.X64.RunLayers.WideWalks
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverAsm.Commit.X64.RunLayers.WideWalks
import ProverAsm.Heavy

/-!
# `run_layers`: its walks, for a call with a list of live rows

A sweep takes the list in runs of rows of one block. Each of its three copies, for sweeps of 3, 2 and 1 layers, has its
own registers: the rows left (`curR` at the first one, `remR` of them), and the rows of the run (`lenR`).

- `wS`: from the head of a sweep (44) to its first run (`headL`), or to its end (`endL`) if the list is empty.
- `wHd`: a run's first row. A run of the last row goes to its call (`runL`), another one to the loop (`innL`).
- `wIn`: the run's next row. It is of the same block, or the run ends before it.
- `wRn`: the run's call. `wBk`: from its return to the next run, or to the sweep's end.
- `wEn`: from the sweep's end to the next sweep, or to the return (286).

Regions `0` and `1` are those of `WideWalks`. Region `2` is read only: the row that the code reads.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk octL quadL loneL)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the code. -/
def jtL : List (Nat × Nat) :=
  jtW ++ [(102, 35), (105, 117), (109, 295), (116, 35), (121, 110), (129, 107), (132, 124), (134, 110), (158, 268),
    (161, 173), (165, 295), (172, 268), (177, 166), (185, 163), (188, 180), (190, 166), (214, 282), (217, 229),
    (221, 295), (228, 282), (233, 222), (241, 219), (244, 236), (246, 222)]

/-- The cuts of the loops over the live rows. -/
def cutsL : List Nat := [44, 286, 250, 261, 275, 35, 268, 282, 117, 173, 229, 124, 180, 236, 110, 166, 222, 295]

/-- The first row of a run, its next row, its call, the call's return, and the end of a sweep of `r` layers. -/
def headL : Nat → Nat
  | 3 => 117
  | 2 => 173
  | _ => 229
def innL : Nat → Nat
  | 3 => 124
  | 2 => 180
  | _ => 236
def runL : Nat → Nat
  | 3 => 110
  | 2 => 166
  | _ => 222
def bakL : Nat → Nat
  | 3 => 115
  | 2 => 171
  | _ => 227
def endL : Nat → Nat
  | 3 => 35
  | 2 => 268
  | _ => 282

/-- The rows left: the address of the first one, and their number. The rows of the run. -/
def curR : Nat → Reg64
  | 2 => .r12
  | _ => .r15
def remR : Nat → Reg64
  | 3 => .rbx
  | 2 => .r15
  | _ => .r12
def lenR : Nat → Reg64
  | 3 => .r12
  | _ => .rbx

/-- The leaf of a sweep of `r` layers. -/
def leafL : Nat → Label
  | 3 => octL
  | 2 => quadL
  | _ => loneL

/-- The addresses above the frame, with the number of the live rows. -/
def upL : List (Sym × Nat × Int) := upA ++ [(.ptr 0 272, 1, 48)]

/-- The address of the run's next row. -/
def nxtW (r : Nat) : Sym := .bin .add .W64 (.reg (curR r)) (.bin .mul .W64 (.reg (lenR r)) (.lit 8))

/-- The state at a run's first row, at its next row, and at the other cuts. -/
def sR (r : Nat) : SState :=
  initRo [1, 2] [224, 56, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 0 56)] [] [] (upL ++ [(.reg (curR r), 2, 0)])
def sI (r : Nat) : SState :=
  initRo [1, 2] [224, 56, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 0 56)] [] [] (upL ++ [(nxtW r, 2, 0)])
def sH : SState := initRo [1] [224, 56] [(.rsp, .ptr 0 8), (.r13, .ptr 0 56)] [] [] upL

sym_walk wS := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 44 sH

sym_walk wHd3 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 117 (sR 3)

sym_walk wHd2 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 173 (sR 2)

sym_walk wHd1 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 229 (sR 1)

sym_walk wIn3 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 124 (sI 3)

sym_walk wIn2 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 180 (sI 2)

sym_walk wIn1 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 236 (sI 1)

sym_walk wRn3 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 110 sH

sym_walk wRn2 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 166 sH

sym_walk wRn1 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 222 sH

sym_walk wBk3 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 115 sH

sym_walk wBk2 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 171 sH

sym_walk wBk1 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 227 sH

sym_walk wEn3 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 35 sH

sym_walk wEn2 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 268 sH

sym_walk wEn1 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtL cutsL 282 sH

/-! ## The values -/

/-- There is no list; the list is empty. -/
def cNoList : SBool := .cmp .eq .W64 (.load 1 40 8) (.lit 0)
def cEmpty : SBool := .cmp .eq .W64 (.load 1 48 8) (.lit 0)

/-- One row is left. -/
def cOne (r : Nat) : SBool := .cmp .eq .W64 (.reg (remR r)) (.lit 1)

/-- The next row is of another block. -/
def cOther : SBool :=
  .not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rcx) (.reg .rbp)) (.bin .shr .W64 (.load 2 0 8) (.reg .rbp)))

/-- The run is longer than the list: the panic. -/
def cLong (r : Nat) : SBool :=
  .and (.not (.cmp .ult .W64 (.reg (lenR r)) (.reg (remR r)))) (.not (.cmp .eq .W64 (.reg (lenR r)) (.reg (remR r))))

/-- There is a row after the next one. -/
def cRow (r : Nat) : SBool := .not (.cmp .eq .W64 (.reg (remR r)) (.bin .add .W64 (.reg (lenR r)) (.lit 1)))

/-- The run is the last one. -/
def cLast (r : Nat) : SBool := .cmp .eq .W64 (.reg (remR r)) (.reg (lenR r))

/-- The registers that hold in a sweep, with the rows left. -/
def loopRs (r : Nat) (cur rem : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r13, .ptr 0 56), (.r14, .reg .r14), (.rbp, .reg .rbp), (curR r, cur), (remR r, rem)]
def keepRs (r : Nat) : List (Reg64 × Sym) := loopRs r (.reg (curR r)) (.reg (remR r))

/-- The registers at the end of a sweep, and at the head of its first run. -/
def endRs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r13, .ptr 0 56), (.r14, .reg .r14)]
def firstRs (r : Nat) : List (Reg64 × Sym) :=
  endRs ++ [(.rbp, cntW), (curR r, .load 1 40 8), (remR r, .load 1 48 8)]

/-- The registers at a run's call. -/
def runRs (r : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.r13, .ptr 0 56), (.r14, .reg .r14), (.rbp, .reg .rbp), (curR r, nxtW r),
    (remR r, .reg (remR r)), (lenR r, .reg (lenR r)), (.rdi, .ptr 0 56), (.rsi, .bin .shr .W64 (.reg .rax) (.reg .rbp))]

/-- The three leaves of a sweep's head, for its number of layers: no list, no row, a first run. -/
def firstOk (r : Nat) (S0 S1 S2 : SState) : Bool :=
  frameOk (headWs r ++ capS r) S0 && (frameOk (headWs r ++ capS r) S1 && regsOk endRs S1) &&
    (frameOk (headWs r ++ capS r) S2 && regsOk (firstRs r) S2)

end

public section

theorem wS_run : ∃ A0 A1 A2 B0 B1 B2 C0 C1 C2, run code jtL cutsL 44 sH =
      some [⟨[(cNoList, true), (cTwoW, true)], A0, .at 261⟩,
        ⟨[(cEmpty, true), (cNoList, false), (cTwoW, true)], A1, .at 268⟩,
        ⟨[(cEmpty, false), (cNoList, false), (cTwoW, true)], A2, .at 173⟩,
        ⟨[(cNoList, true), (cNot3W, true), (cTwoW, false)], B0, .at 275⟩,
        ⟨[(cEmpty, true), (cNoList, false), (cNot3W, true), (cTwoW, false)], B1, .at 282⟩,
        ⟨[(cEmpty, false), (cNoList, false), (cNot3W, true), (cTwoW, false)], B2, .at 229⟩,
        ⟨[(cNoList, true), (cNot3W, false), (cTwoW, false)], C0, .at 250⟩,
        ⟨[(cEmpty, true), (cNoList, false), (cNot3W, false), (cTwoW, false)], C1, .at 35⟩,
        ⟨[(cEmpty, false), (cNoList, false), (cNot3W, false), (cTwoW, false)], C2, .at 117⟩] ∧
    firstOk 2 A0 A1 A2 = true ∧ firstOk 1 B0 B1 B2 = true ∧ firstOk 3 C0 C1 C2 = true :=
  ⟨_, _, _, _, _, _, _, _, _, wS, by decide +kernel⟩

/-- **A run's first row.** -/
theorem hd_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S0 S1, run code jtL cutsL (headL r) (sR r) =
      some [⟨[(cOne r, true)], S0, .at (runL r)⟩, ⟨[(cOne r, false)], S1, .at (innL r)⟩] ∧
    (frameOk [] S0 = true ∧ regsOk (keepRs r) S0 = true ∧
      regsOk [(.rax, .load 2 0 8), (lenR r, .lit 1)] S0 = true) ∧
    frameOk [] S1 = true ∧ regsOk (keepRs r) S1 = true ∧
      regsOk [(.rax, .load 2 0 8), (lenR r, .lit 1), (.rcx, .load 2 0 8)] S1 = true := by
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, _, wHd1, by decide +kernel⟩
  · exact ⟨_, _, wHd2, by decide +kernel⟩
  · exact ⟨_, _, wHd3, by decide +kernel⟩

/-- **A run's next row.** -/
theorem in_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S0 S1 S2 S3, run code jtL cutsL (innL r) (sI r) =
      some [⟨[(cLong r, true), (cOther, true)], S0, .at 295⟩, ⟨[(cLong r, false), (cOther, true)], S1, .at (runL r)⟩,
        ⟨[(cRow r, true), (cOther, false)], S2, .at (innL r)⟩, ⟨[(cRow r, false), (cOther, false)], S3, .at (runL r)⟩] ∧
    (frameOk [] S1 = true ∧ regsOk (keepRs r) S1 = true ∧
      regsOk [(.rax, .reg .rax), (lenR r, .reg (lenR r))] S1 = true) ∧
    (frameOk [] S2 = true ∧ regsOk (keepRs r) S2 = true ∧
      regsOk [(.rax, .reg .rax), (lenR r, .bin .add .W64 (.reg (lenR r)) (.lit 1)), (.rcx, .load 2 0 8)] S2 = true) ∧
    frameOk [] S3 = true ∧ regsOk (keepRs r) S3 = true ∧
      regsOk [(.rax, .reg .rax), (lenR r, .reg (remR r))] S3 = true := by
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, _, _, _, wIn1, by decide +kernel⟩
  · exact ⟨_, _, _, _, wIn2, by decide +kernel⟩
  · exact ⟨_, _, _, _, wIn3, by decide +kernel⟩

/-- **A run's call.** -/
theorem rn_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S, run code jtL cutsL (runL r) sH =
    some [⟨[], S, .call (leafL r) (bakL r)⟩] ∧ frameOk [] S = true ∧ regsOk (runRs r) S = true := by
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, wRn1, by decide +kernel⟩
  · exact ⟨_, wRn2, by decide +kernel⟩
  · exact ⟨_, wRn3, by decide +kernel⟩

/-- **After a run's call.** -/
theorem bk_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S0 S1, run code jtL cutsL (bakL r) sH =
      some [⟨[(cLast r, true)], S0, .at (endL r)⟩, ⟨[(cLast r, false)], S1, .at (headL r)⟩] ∧
    (frameOk [] S0 = true ∧ regsOk endRs S0 = true) ∧ frameOk [] S1 = true ∧
      regsOk (loopRs r (.reg (curR r)) (.bin .sub .W64 (.reg (remR r)) (.reg (lenR r)))) S1 = true := by
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, _, wBk1, by decide +kernel⟩
  · exact ⟨_, _, wBk2, by decide +kernel⟩
  · exact ⟨_, _, wBk3, by decide +kernel⟩

/-- **The end of a sweep.** -/
theorem en_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S0 S1, run code jtL cutsL (endL r) sH =
      some [⟨[(cEndW r, true)], S0, .at 286⟩, ⟨[(cEndW r, false)], S1, .at 44⟩] ∧
    (frameOk [(16, nextW r), (128, .lit 0)] S0 = true ∧ regsOk [(.rsp, .ptr 0 8)] S0 = true) ∧
    frameOk [(16, nextW r), (128, .lit 0)] S1 = true ∧ regsOk [(.rsp, .ptr 0 8), (.r13, .ptr 0 56),
      (.r14, .reg .r14), (.rbp, nextW r), (.rbx, .load 0 160 8)] S1 = true := by
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, _, wEn1, by decide +kernel⟩
  · exact ⟨_, _, wEn2, by decide +kernel⟩
  · exact ⟨_, _, wEn3, by decide +kernel⟩

end

#guard_axioms wS_run
#guard_axioms hd_walk
#guard_axioms in_walk
#guard_axioms rn_walk
#guard_axioms bk_walk
#guard_axioms en_walk

end ProverAsm.Commit.X64.RunLayers.Wide
