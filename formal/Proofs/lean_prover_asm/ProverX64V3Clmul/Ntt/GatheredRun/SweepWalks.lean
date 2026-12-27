module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.Ntt.Fused
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks of the first block's layers (1002 to 1206)

- `wS`: from 1002 to the head of the loop over the sweeps (1029), or to the write-back (1207) if there is no layer.
- `wL`: from 1029 to the loop over the sweep's blocks, by the number of the sweep's layers: 3 (1083), 2 (1116),
  1 (1150). It writes the closure's captures at 272.
- `wC3`, `wC2`, `wC1`: a block's call. `wR3`, `wR2`, `wR1`: from its return to the next block, to the next sweep
  (1029), or to the write-back (1207).

The regions are those of `sLoop`. `radS_eval`, `pow_eval`, `diff_eval`, `width_eval` and `slab_eval` give the numbers
that the code computes: the sweep's layers, its blocks, a block's words, and a slab's rows.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Ntt
open ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The leaves' labels: a sweep's block of three, two, and one layers. -/
def octL : Label :=
  "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss0_0B8_"
def quadL : Label :=
  "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss1_0B8_"
def loneL : Label :=
  "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss2_0B8_"

/-- The jumps of the layers, each with its target. -/
def jtL : List (Nat × Nat) :=
  [(1017, 1203), (1020, 1029), (1028, 1203), (1059, 1095), (1061, 1128), (1090, 1083), (1093, 1024), (1123, 1116),
    (1126, 1024), (1157, 1150), (1158, 1021)]

/-- The cuts of the layers. -/
def cutsL : List Nat := [1029, 1083, 1116, 1150, 1207]

sym_walk wS := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1002 sLoop

sym_walk wL := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1029 sLoop

sym_walk wC3 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1083 sLoop

sym_walk wC2 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1116 sLoop

sym_walk wC1 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1150 sLoop

sym_walk wR3 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1088 sLoop

sym_walk wR2 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1121 sLoop

sym_walk wR1 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1155 sLoop

/-- The last layer, and the test that there is none. -/
def endS : Sym := .bin .add .W64 (.load 1 80 8) (.load 1 88 8)
def cNoLayer : SBool := .not (.cmp .ult .W64 (.load 1 80 8) endS)

/-- What the head writes, with `i` in the slot 24. -/
def startWs (i : Sym) : List (Nat × Sym) :=
  [(144, .load 1 80 8), (176, .reg .r13), (96, .load 1 96 8), (24, i), (344, .lit 0), (232, .load 1 144 8),
    (448, .reg .r14)]

/-- The layers left. -/
def leftS' : Sym := .bin .sub .W64 (.reg .r14) (.reg .rax)

/-- The blocks of the sweep: `1 << (layer - first)`. -/
def blocksS : Sym := .bin .shl .W64 (.lit 1) (.bin .sub .W32 (.un .trunc .W32 (.reg .rax)) (.reg .rbp))

/-- The layers of the sweep, `min left 3`, but 2 if `left` is at least 4 and 1 modulo 3. The code multiplies by the
inverse of 3. -/
def min3S : Sym := .ite (.cmp .ult .W64 leftS' (.lit 3)) leftS' (.lit 3)
def radS : Sym :=
  .ite (.cmp .ult .W64 leftS' (.lit 4)) min3S
    (.ite (.cmp .ult .W64 (.bin .add .W64 (.lit 6148914691236517205)
      (.bin .mul .W64 leftS' (.lit 12297829382473034411))) (.lit 6148914691236517205)) (.lit 2) min3S)
def cTwo : SBool := .cmp .eq .W64 radS (.lit 2)
def cNot3 : SBool := .not (.cmp .eq .W64 radS (.lit 3))

/-- What the head of a sweep of `r` layers writes, beside the captures. -/
def sweepWs (r : Nat) : List (Nat × Sym) :=
  [(456, blocksS), (264, .bin .shl .W64 (.load 0 232 8) leftS'), (360, .ptr 0 448), (368, .ptr 0 456),
    (208, .bin .shr .W64 (.bin .shl .W64 (.lit 1) leftS') (.lit r))]

/-- The captures of the three leaves, at 272. -/
def cap3 : List (Nat × Sym) :=
  [(272, .reg .r12), (280, .ptr 0 144), (288, .ptr 0 360), (296, .ptr 0 264), (304, .load 0 56 8), (312, .load 0 80 8),
    (320, .ptr 0 344), (328, .ptr 0 208), (336, .ptr 0 232)]
def cap2 : List (Nat × Sym) :=
  [(272, .ptr 0 360), (280, .reg .r12), (288, .ptr 0 144), (296, .ptr 0 264), (304, .load 0 56 8), (312, .load 0 80 8),
    (320, .ptr 0 344), (328, .ptr 0 208), (336, .ptr 0 232)]
def cap1 : List (Nat × Sym) :=
  [(272, .reg .r12), (280, .ptr 0 144), (288, .ptr 0 360), (296, .ptr 0 264), (304, .ptr 0 344), (312, .load 0 56 8),
    (320, .load 0 80 8), (328, .ptr 0 208), (336, .ptr 0 232)]

/-- The registers in the loop over a sweep's blocks. -/
def sweepRs (b : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.r14, .reg .r14), (.rbp, .reg .rbp), (.rbx, b)]

/-- The next block, and the test that there is one. -/
def nextB : Sym := .bin .add .W64 (.reg .rbx) (.lit 1)
def cMore : SBool := .not (.cmp .eq .W64 (.reg .r13) nextB)

/-- The next layer after a sweep of `r` layers, and the test that it is the last one. -/
def nextL (r : Nat) : Sym :=
  if r = 1 then .bin .add .W64 (.load 0 144 8) (.lit 1) else .bin .add .W64 (.lit r) (.load 0 144 8)
def cEnd (r : Nat) : SBool := .not (.cmp .ult .W64 (nextL r) (.reg .r14))

/-- The leaves of a block's return, after a sweep of `r` layers. -/
def sweepBackOk (r : Nat) (S0 S1 S2 : SState) : Bool :=
  (loopOk [] S0 && regsOk ((.r13, .reg .r13) :: sweepRs nextB) S0) &&
    (loopOk [(144, nextL r), (344, .lit 0), (24, .bin .mul .W64 (.load 0 24 8) (.load 0 96 8))] S1 &&
      regsOk [(.rsp, .ptr 0 8)] S1) &&
    (loopOk [(144, nextL r), (344, .lit 0)] S2 &&
      regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.r14, .reg .r14), (.rbp, .reg .rbp), (.rax, nextL r)] S2)

end

public section

theorem wS_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1002 sLoop =
      some [⟨[(cNoLayer, true)], S0, .at 1207⟩, ⟨[(cNoLayer, false)], S1, .at 1029⟩] ∧
    (loopOk (startWs (.bin .mul .W64 (.load 1 136 8) (.load 1 96 8))) S0 = true ∧ regsOk [(.rsp, .ptr 0 8)] S0 = true) ∧
    loopOk (startWs (.load 1 136 8)) S1 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.r14, endS), (.rbp, .load 1 80 8), (.rax, .load 1 80 8)] S1 = true :=
  ⟨_, _, wS, by decide +kernel⟩

theorem wL_run : ∃ S2 S1 S3, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1029 sLoop =
      some [⟨[(cTwo, true)], S2, .at 1116⟩, ⟨[(cNot3, true), (cTwo, false)], S1, .at 1150⟩,
        ⟨[(cNot3, false), (cTwo, false)], S3, .at 1083⟩] ∧
    (loopOk (sweepWs 2 ++ cap2) S2 = true ∧ regsOk ((.r13, blocksS) :: sweepRs (.lit 0)) S2 = true) ∧
    (loopOk (sweepWs 1 ++ cap1) S1 = true ∧ regsOk ((.r13, blocksS) :: sweepRs (.lit 0)) S1 = true) ∧
    loopOk (sweepWs 3 ++ cap3) S3 = true ∧ regsOk ((.r13, blocksS) :: sweepRs (.lit 0)) S3 = true :=
  ⟨_, _, _, wL, by decide +kernel⟩

/-- The registers at a block's call. -/
theorem wC3_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1083 sLoop =
      some [⟨[], S, .call octL 1088⟩] ∧ loopOk [] S = true ∧
    regsOk [(.rsp, .ptr 0 0), (.r12, .reg .r12), (.r14, .reg .r14), (.rbp, .reg .rbp), (.rbx, .reg .rbx),
      (.r13, .reg .r13), (.rdi, .ptr 0 272), (.rsi, .reg .rbx)] S = true :=
  ⟨_, wC3, by decide +kernel⟩

theorem wC2_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1116 sLoop =
      some [⟨[], S, .call quadL 1121⟩] ∧ loopOk [] S = true ∧
    regsOk [(.rsp, .ptr 0 0), (.r12, .reg .r12), (.r14, .reg .r14), (.rbp, .reg .rbp), (.rbx, .reg .rbx),
      (.r13, .reg .r13), (.rdi, .ptr 0 272), (.rsi, .reg .rbx)] S = true :=
  ⟨_, wC2, by decide +kernel⟩

theorem wC1_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1150 sLoop =
      some [⟨[], S, .call loneL 1155⟩] ∧ loopOk [] S = true ∧
    regsOk [(.rsp, .ptr 0 0), (.r12, .reg .r12), (.r14, .reg .r14), (.rbp, .reg .rbp), (.rbx, .reg .rbx),
      (.r13, .reg .r13), (.rdi, .ptr 0 272), (.rsi, .reg .rbx)] S = true :=
  ⟨_, wC1, by decide +kernel⟩

theorem wR3_run : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1088 sLoop =
      some [⟨[(cMore, true)], S0, .at 1083⟩, ⟨[(cEnd 3, true), (cMore, false)], S1, .at 1207⟩,
        ⟨[(cEnd 3, false), (cMore, false)], S2, .at 1029⟩] ∧ sweepBackOk 3 S0 S1 S2 = true :=
  ⟨_, _, _, wR3, by decide +kernel⟩

theorem wR2_run : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1121 sLoop =
      some [⟨[(cMore, true)], S0, .at 1116⟩, ⟨[(cEnd 2, true), (cMore, false)], S1, .at 1207⟩,
        ⟨[(cEnd 2, false), (cMore, false)], S2, .at 1029⟩] ∧ sweepBackOk 2 S0 S1 S2 = true :=
  ⟨_, _, _, wR2, by decide +kernel⟩

theorem wR1_run : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL 1155 sLoop =
      some [⟨[(cMore, true)], S0, .at 1150⟩, ⟨[(cEnd 1, true), (cMore, false)], S1, .at 1207⟩,
        ⟨[(cEnd 1, false), (cMore, false)], S2, .at 1029⟩] ∧ sweepBackOk 1 S0 S1 S2 = true :=
  ⟨_, _, _, wR1, by decide +kernel⟩

/-! ## The numbers -/

section
variable [Kraken.Labels] {env : Env}

/-- The layers left. -/
theorem left_eval {e l : Nat} (h14 : env.regs .r14 = BitVec.ofNat 64 e) (hax : env.regs .rax = BitVec.ofNat 64 l)
    (h : l ≤ e) : leftS'.eval env = BitVec.ofNat 64 (e - l) := by
  show BinOp.apply .sub .W64 (env.regs .r14) (env.regs .rax) = _
  rw [h14, hax]
  simp only [BinOp.apply, low_W64, ext_W64]
  change BitVec.ofNat 64 e - BitVec.ofNat 64 l = _
  rw [show BitVec.ofNat 64 e = BitVec.ofNat 64 (e - l) + BitVec.ofNat 64 l by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h], BitVec.add_sub_cancel]

/-- **The code's choice of a sweep's layers is the model's.** -/
theorem radS_eval {n : Nat} (h : leftS'.eval env = BitVec.ofNat 64 n) (hn : n < 64) :
    radS.eval env = BitVec.ofNat 64 (radixLayers n) := by
  have key : ∀ n < 64, (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = true then
        (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = true then BitVec.ofNat 64 n
          else BitVec.ofNat 64 3)
      else if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 6148914691236517205)
          (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 12297829382473034411)))
          (BitVec.ofNat 64 6148914691236517205) = true then BitVec.ofNat 64 2
        else (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = true then BitVec.ofNat 64 n
          else BitVec.ofNat 64 3)) = BitVec.ofNat 64 (radixLayers n) := by decide +kernel
  refine Eq.trans ?_ (key n hn)
  rw [← h]
  rfl

omit [Kraken.Labels] in
/-- `1 << n`. -/
theorem pow_eval {n : Nat} (hn : n < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n) := by
  have key : ∀ n < 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n) := by
    decide +kernel
  exact key n hn

/-- **The blocks of a sweep.** -/
theorem blocks_eval {l f : Nat} (hax : env.regs .rax = BitVec.ofNat 64 l) (hbp : env.regs .rbp = BitVec.ofNat 64 f)
    (h : f ≤ l) (hl : l < 64) : blocksS.eval env = BitVec.ofNat 64 (2 ^ (l - f)) := by
  have key : ∀ l < 64, ∀ f < 64, f ≤ l → BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 l)) (BitVec.ofNat 64 f)) = BitVec.ofNat 64 (2 ^ (l - f)) := by
    decide +kernel
  refine Eq.trans ?_ (key l hl f (by omega) h)
  rw [← hax, ← hbp]
  rfl

omit [Kraken.Labels] in
/-- A block's words. -/
theorem width_eval {n : Nat} (hn : n < 58) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 64) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n * 64) := by
  have key : ∀ n < 58, BinOp.apply .shl .W64 (BitVec.ofNat 64 64) (BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (2 ^ n * 64) := by decide +kernel
  exact key n hn

omit [Kraken.Labels] in
/-- A slab's rows. -/
theorem slab_eval {n r : Nat} (hn : n < 64) (hr : r ≤ n) (hr4 : r < 4) :
    BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 r) =
      BitVec.ofNat 64 (2 ^ (n - r)) := by
  have key : ∀ n < 64, ∀ r < 4, r ≤ n → BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (BitVec.ofNat 64 n)) (BitVec.ofNat 64 r) = BitVec.ofNat 64 (2 ^ (n - r)) := by decide +kernel
  exact key n hn r hr4 hr

end

end

end ProverX64V3Clmul.Ntt.GatheredRun
