module

public import ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
import ProverAsm.Heavy

/-!
# `run_layers`: its walks, for a call with no list of live rows

- `wE`: from the entry to 27, to the call of `memcpy` (a source, and no layer to run), or to the panic at 300.
- `wB`: from 27 to the head of the loop over the sweeps (44), or to the return (286).
- `wH`: from 44 to the loop over the sweep's blocks, by the number of the sweep's layers: 3 (250), 2 (261), 1 (275).
  It writes the closure's captures at 56.
- `wK3`, `wK2`, `wK1`: a block's call. `wN3`, `wN2`, `wN1`: from its return to the next block, to the next sweep, or
  to the return.
- `wX`: the return.

Region `0` is the frame, 224 bytes from the return address of a callee to the entry's RSP. Region `1` is read only: the
return address and the six stack arguments, 56 bytes. The code reaches it from RSP, at 224 and up, so the walks take
these addresses as aliases (`upA`). Region `2` of `wE` is `memcpy`'s GOT slot. The word at 40 of region `1`, the pointer
to the live rows, is 0: the walks take it as a known word, so no leaf is in the code for live rows.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk octL quadL loneL)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers (code)

set_option Elab.async false

@[expose] public section

/-- The jumps, each with its target, without the code for live rows. -/
def jtW : List (Nat × Nat) :=
  [(20, 27), (22, 300), (30, 286), (33, 44), (43, 286), (77, 135), (79, 191), (100, 247), (156, 258),
    (212, 272), (256, 250), (257, 35), (267, 261), (271, 38), (281, 275), (285, 38)]

/-- The cuts of the prologue, and those of the loops. -/
def cutsE : List Nat := [27, 300]
def cutsW : List Nat := [44, 250, 261, 275, 286]

/-- The addresses above the frame are addresses of region `1`. -/
def upA : List (Sym × Nat × Int) :=
  [(.ptr 0 224, 1, 0), (.ptr 0 232, 1, 8), (.ptr 0 240, 1, 16), (.ptr 0 248, 1, 24), (.ptr 0 256, 1, 32),
    (.ptr 0 264, 1, 40)]

/-- The state at the entry, at 27 and at the return, and in the loops. -/
def sE : SState := initRo [1, 2] [224, 56, 8] [(.rsp, .ptr 0 224)] [(gotLabel "memcpy", 2)] [] upA
def sB : SState := initRo [1] [224, 56] [(.rsp, .ptr 0 8)] [] [] upA
def sW : SState :=
  (initRo [1] [224, 56] [(.rsp, .ptr 0 8), (.r13, .ptr 0 56)] [] [] upA).withKnownBytes 1 40 8 (.lit 0)

sym_walk wE := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsE 0 sE

sym_walk wB := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 27 sB

sym_walk wH := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 44 sW

sym_walk wK3 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 250 sW

sym_walk wK2 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 261 sW

sym_walk wK1 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 275 sW

sym_walk wN3 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 254 sW

sym_walk wN2 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 265 sW

sym_walk wN1 := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 279 sW

sym_walk wX := run ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code jtW cutsW 286 sB

/-! ## The values -/

/-- No copy at the entry: the source is null, or the first layer is below the last one. The code sets a byte for each
test, and takes the bytes' `or`. -/
def cNull : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)
def cBelow : SBool := .cmp .ult .W64 (.load 1 16 8) (.reg .r9)
def cSkip : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rdx) (.ite cBelow (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rax) (.ite cNull (.lit 1) (.lit 0)))) (.lit 0))

/-- The source's length is not the buffer's. -/
def cLen : SBool := .not (.cmp .eq .W64 (.reg .rdx) (.reg .r8))

/-- What the prologue writes. -/
def saveWs : List (Nat × Sym) :=
  [(216, .reg .rbp), (208, .reg .r15), (200, .reg .r14), (192, .reg .r13), (184, .reg .r12), (176, .reg .rbx),
    (32, .reg .rsi), (40, .reg .rdi), (128, .reg .rcx), (136, .reg .r8)]

/-- The registers after the prologue. -/
def saveRs : List (Reg64 × Sym) := [(.r14, .reg .r9), (.rbx, .reg .rdx), (.rbp, .load 1 16 8)]

/-- There is no layer. -/
def cNone : SBool := .not (.cmp .ult .W64 (.reg .rbp) (.reg .r14))

/-- The layers left, and the shift count that the code makes of them. -/
def leftW : Sym := .bin .sub .W64 (.reg .r14) (.reg .rbp)
def cntW : Sym := .bin .and .W32 (.un .trunc .W32 leftW) (.lit 63)

/-- The blocks of the sweep: `1 << (layer - outer)`. -/
def blocksW : Sym := .bin .shl .W64 (.lit 1) (.bin .sub .W32 (.un .trunc .W32 (.reg .rbp)) (.load 1 24 8))

/-- The layers of the sweep, as in `radS`. -/
def min3W : Sym := .ite (.cmp .ult .W64 leftW (.lit 3)) leftW (.lit 3)
def radW : Sym :=
  .ite (.cmp .ult .W64 leftW (.lit 4)) min3W
    (.ite (.cmp .ult .W64 (.bin .add .W64 (.lit 6148914691236517205)
      (.bin .mul .W64 leftW (.lit 12297829382473034411))) (.lit 6148914691236517205)) (.lit 2) min3W)
def cTwoW : SBool := .cmp .eq .W64 radW (.lit 2)
def cNot3W : SBool := .not (.cmp .eq .W64 radW (.lit 3))

/-- What the head of a sweep of `r` layers writes, beside the captures. -/
def headWs (r : Nat) : List (Nat × Sym) :=
  [(168, blocksW), (48, .bin .shl .W64 (.load 1 8 8) cntW), (144, .ptr 0 256), (152, .ptr 0 168),
    (24, .bin .shr .W64 (.bin .shl .W64 (.lit 1) cntW) (.lit r))]

/-- The captures of the leaf of a sweep of `r` layers, at 56. -/
def capS : Nat → List (Nat × Sym)
  | 3 => [(56, .load 0 40 8), (64, .ptr 0 16), (72, .ptr 0 144), (80, .ptr 0 48), (88, .load 0 32 8), (96, .reg .rbx),
      (104, .ptr 0 128), (112, .ptr 0 24), (120, .ptr 0 232)]
  | 2 => [(56, .ptr 0 144), (64, .load 0 40 8), (72, .ptr 0 16), (80, .ptr 0 48), (88, .load 0 32 8), (96, .reg .rbx),
      (104, .ptr 0 128), (112, .ptr 0 24), (120, .ptr 0 232)]
  | _ => [(56, .load 0 40 8), (64, .ptr 0 16), (72, .ptr 0 144), (80, .ptr 0 48), (88, .ptr 0 128), (96, .load 0 32 8),
      (104, .reg .rbx), (112, .ptr 0 24), (120, .ptr 0 232)]

/-- The registers at the head of the loop over a sweep's blocks. -/
def headRs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, blocksW), (.r13, .ptr 0 56), (.r14, .reg .r14), (.rsi, .lit 0)]

/-- The registers at a block's call. -/
def callRs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .bin .add .W64 (.reg .rsi) (.lit 1)), (.r12, .reg .r12), (.r13, .ptr 0 56),
    (.r14, .reg .r14), (.rdi, .ptr 0 56), (.rsi, .reg .rsi)]

/-- There is one more block. -/
def cMoreW : SBool := .not (.cmp .eq .W64 (.reg .r12) (.reg .rbx))

/-- The next layer after a sweep of `r` layers, and the test that there is none. -/
def nextW (r : Nat) : Sym :=
  if r = 1 then .bin .add .W64 (.load 0 16 8) (.lit 1) else .bin .add .W64 (.lit r) (.load 0 16 8)
def cEndW (r : Nat) : SBool := .not (.cmp .ult .W64 (nextW r) (.reg .r14))

/-- **A leaf that writes the slots `ws`** of the frame, each with its value, and at most a callee's return address. -/
def frameOk (ws : List (Nat × Sym)) (S : SState) : Bool :=
  ws.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S.mem) && ProverX64V3Clmul.Trace.writesIn [0] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 224 ((0, 8) :: ws.map fun w => (w.1, w.1 + 8)) S.mem

/-- The leaves of a block's return, after a sweep of `r` layers. -/
def backOk (r : Nat) (S0 S1 S2 : SState) : Bool :=
  (frameOk [] S0 && regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.r13, .ptr 0 56), (.r14, .reg .r14),
      (.rsi, .reg .rbx)] S0) &&
    (frameOk [(16, nextW r), (128, .lit 0)] S1 && regsOk [(.rsp, .ptr 0 8)] S1) &&
    (frameOk [(16, nextW r), (128, .lit 0)] S2 && regsOk [(.rsp, .ptr 0 8), (.r13, .ptr 0 56), (.r14, .reg .r14),
      (.rbp, nextW r), (.rbx, .load 0 160 8)] S2)

/-- The registers at the return: those of the caller. -/
def exitRs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 232), (.rbx, .load 0 176 8), (.r12, .load 0 184 8), (.r13, .load 0 192 8), (.r14, .load 0 200 8),
    (.r15, .load 0 208 8), (.rbp, .load 0 216 8)]

end

public section

theorem wE_run : ∃ S0 S1 S2, run code jtW cutsE 0 sE =
      some [⟨[(cSkip, true)], S0, .at 27⟩, ⟨[(cLen, true), (cSkip, false)], S1, .at 300⟩,
        ⟨[(cLen, false), (cSkip, false)], S2, .callAt (.load 2 0 8) 27⟩] ∧
    (frameOk saveWs S0 = true ∧ regsOk ((.rsp, .ptr 0 8) :: saveRs) S0 = true) ∧
    frameOk saveWs S2 = true ∧ regsOk ((.rsp, .ptr 0 0) :: (.rdi, .reg .rsi) :: (.rsi, .reg .rcx) ::
      (.rdx, .bin .mul .W64 (.reg .rdx) (.lit 8)) :: saveRs) S2 = true :=
  ⟨_, _, _, wE, by decide +kernel⟩

theorem wB_run : ∃ S0 S1, run code jtW cutsW 27 sB =
      some [⟨[(cNone, true)], S0, .at 286⟩, ⟨[(cNone, false)], S1, .at 44⟩] ∧
    (frameOk [(16, .reg .rbp)] S0 = true ∧ regsOk [(.rsp, .ptr 0 8)] S0 = true) ∧
    frameOk [(16, .reg .rbp), (160, .reg .rbx)] S1 = true ∧ regsOk [(.rsp, .ptr 0 8), (.r13, .ptr 0 56),
      (.r14, .reg .r14), (.rbp, .reg .rbp), (.rbx, .reg .rbx)] S1 = true :=
  ⟨_, _, wB, by decide +kernel⟩

theorem wH_run : ∃ S2 S1 S3, run code jtW cutsW 44 sW =
      some [⟨[(cTwoW, true)], S2, .at 261⟩, ⟨[(cNot3W, true), (cTwoW, false)], S1, .at 275⟩,
        ⟨[(cNot3W, false), (cTwoW, false)], S3, .at 250⟩] ∧
    (frameOk (headWs 2 ++ capS 2) S2 = true ∧ regsOk headRs S2 = true) ∧
    (frameOk (headWs 1 ++ capS 1) S1 = true ∧ regsOk headRs S1 = true) ∧
    frameOk (headWs 3 ++ capS 3) S3 = true ∧ regsOk headRs S3 = true :=
  ⟨_, _, _, wH, by decide +kernel⟩

theorem wK3_run : ∃ S, run code jtW cutsW 250 sW = some [⟨[], S, .call octL 254⟩] ∧ frameOk [] S = true ∧
    regsOk callRs S = true :=
  ⟨_, wK3, by decide +kernel⟩

theorem wK2_run : ∃ S, run code jtW cutsW 261 sW = some [⟨[], S, .call quadL 265⟩] ∧ frameOk [] S = true ∧
    regsOk callRs S = true :=
  ⟨_, wK2, by decide +kernel⟩

theorem wK1_run : ∃ S, run code jtW cutsW 275 sW = some [⟨[], S, .call loneL 279⟩] ∧ frameOk [] S = true ∧
    regsOk callRs S = true :=
  ⟨_, wK1, by decide +kernel⟩

theorem wN3_run : ∃ S0 S1 S2, run code jtW cutsW 254 sW =
      some [⟨[(cMoreW, true)], S0, .at 250⟩, ⟨[(cEndW 3, true), (cMoreW, false)], S1, .at 286⟩,
        ⟨[(cEndW 3, false), (cMoreW, false)], S2, .at 44⟩] ∧ backOk 3 S0 S1 S2 = true :=
  ⟨_, _, _, wN3, by decide +kernel⟩

theorem wN2_run : ∃ S0 S1 S2, run code jtW cutsW 265 sW =
      some [⟨[(cMoreW, true)], S0, .at 261⟩, ⟨[(cEndW 2, true), (cMoreW, false)], S1, .at 286⟩,
        ⟨[(cEndW 2, false), (cMoreW, false)], S2, .at 44⟩] ∧ backOk 2 S0 S1 S2 = true :=
  ⟨_, _, _, wN2, by decide +kernel⟩

theorem wN1_run : ∃ S0 S1 S2, run code jtW cutsW 279 sW =
      some [⟨[(cMoreW, true)], S0, .at 275⟩, ⟨[(cEndW 1, true), (cMoreW, false)], S1, .at 286⟩,
        ⟨[(cEndW 1, false), (cMoreW, false)], S2, .at 44⟩] ∧ backOk 1 S0 S1 S2 = true :=
  ⟨_, _, _, wN1, by decide +kernel⟩

theorem wX_run : ∃ S, run code jtW cutsW 286 sB = some [⟨[], S, .ret (.load 1 0 8)⟩] ∧ S.mem = [] ∧
    regsOk exitRs S = true :=
  ⟨_, wX, by decide +kernel⟩

end

#guard_axioms wE_run
#guard_axioms wB_run
#guard_axioms wH_run
#guard_axioms wK3_run
#guard_axioms wN3_run
#guard_axioms wN2_run
#guard_axioms wN1_run
#guard_axioms wX_run

end ProverAsm.Commit.X64.RunLayers.Wide
