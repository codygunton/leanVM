module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the walks

One `sym_walk` per cut (`Get.Cuts`); the leaves' states' facts the steps read (`heavy_decide`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

/-! ## `get(k)` -/

sym_walk wK := run code jt [7725, 7737, 9665] 7713 tK.S
sym_walk wKA := run code jt [7755, 9665] 7737 tK.S
sym_walk wKo := run code jt [7808, 8545] 7725 tKo.S
sym_walk wKs := run code jt [7760] 7755 tKs.S
sym_walk wKR := run code jt [7760] 7749 tN.S
sym_walk wKV := run code jt [7808, 8545, 7785] 7760 tV.S
sym_walk wKE := run code jt [7793] 7785 tE.S
sym_walk wKG := run code jt [7808] 7793 (tG .r14).S
sym_walk wKZ := run code jt [8551, 10497] 7808 tN.S
sym_walk wKB := run code jt [8551, 10497] 8545 tB.S

/-! ## `get(c)` -/

sym_walk wC := run code jt [8562, 8573, 9665] 8551 tC.S
sym_walk wCA := run code jt [8589, 9665] 8573 tC.S
sym_walk wCo := run code jt [8641] 8562 tCo.S
sym_walk wCs := run code jt [8593] 8589 tCs.S
sym_walk wCR := run code jt [8593] 8583 tN.S
sym_walk wCV := run code jt [8641, 8618] 8593 tV.S
sym_walk wCE := run code jt [8625] 8618 tEc.S
sym_walk wCG := run code jt [8641] 8625 (tG .rbx).S

/-! ## The leaves' states -/

public section

/-- Registers a leaf keeps: R12, RBP (the cells `a`, `b`). -/
abbrev Keeps12 (S : SState) : Prop := S.reg .r12 = some (.reg .r12) ∧ S.reg .rbp = some (.reg .rbp)

/-! ### `get(k)` -/

theorem sK01 : (∀ S ∈ [wK.S0, wK.S1], S.reg .rbx = some kSel ∧ S.reg .r10 = some (.ptr 1 0) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ Keeps12 S ∧ S.mem = []) := by heavy_decide
theorem sK2 : wK.S2.reg .rax = some (pageOf kSel) ∧ wK.S2.reg .rbx = some kSel ∧
    wK.S2.reg .r10 = some (.ptr 1 0) ∧ wK.S2.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wK.S2 ∧
    wK.S2.mem = [] := by heavy_decide
theorem sKA0 : wKA.S0.reg .rcx = some (pageOf (.reg .rbx)) ∧ wKA.S0.reg .rbx = some (.reg .rbx) ∧
    wKA.S0.reg .r14 = some own2K ∧ wKA.S0.reg .r10 = some (.ptr 1 0) ∧
    wKA.S0.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wKA.S0 ∧ wKA.S0.mem = [] := by heavy_decide
theorem sKA1 : wKA.S1.reg .rsp = some (.ptr 0 0) ∧ wKA.S1.reg .rdi = some (.ptr 1 0) ∧
    wKA.S1.reg .rsi = some (.un .trunc .W32 (.reg .rbx)) ∧ wKA.S1.reg .rbx = some (.reg .rbx) ∧
    wKA.S1.reg .r14 = some own2K ∧ Keeps12 wKA.S1 ∧ wKA.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by
  heavy_decide
theorem sKo : wKo.S0.reg .r13 = some (.load 3 0 8) ∧ wKo.S0.reg .rdx = some (.load 3 8 8) ∧
    wKo.S0.reg .r14 = some (.load 3 16 8) ∧ wKo.S0.reg .rdi = some (.ptr 1 0) ∧
    wKo.S0.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wKo.S0 ∧ wKo.S0.mem = [] := by heavy_decide
theorem sKs : wKs.S0.reg .rax = some (.bin .add .W64 (.load 2 0 8) offK) ∧
    wKs.S0.reg .rbx = some (.reg .rbx) ∧ wKs.S0.reg .r14 = some (.reg .r14) ∧
    wKs.S0.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wKs.S0 ∧ wKs.S0.mem = [] := by heavy_decide
theorem sKR : (∀ r ∈ allRegs, wKR.S0.reg r = some (.reg r)) ∧ wKR.S0.mem = [] := by heavy_decide

/-- The writes of `get(k)`'s copy: lane 1 at `144(%rsp)`, lane 2 at `160`. -/
def wrK : List Write := [⟨0, 168, 8, .load 2 16 8⟩, ⟨0, 152, 8, .load 2 8 8⟩]

theorem sKV_lanes : ∀ S ∈ [wKV.S0, wKV.S2, wKV.S5], S.reg .r13 = some (.load 2 0 8) ∧
    S.reg .rdx = some (.load 2 8 8) ∧ S.reg .r14 = some (.load 2 16 8) ∧
    S.reg .rdi = some (.ptr 1 0) ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.reg .rbx) ∧
    Keeps12 S := by heavy_decide
theorem sKV_ev : ∀ S ∈ [wKV.S1, wKV.S3, wKV.S4], S.reg .r13 = some (.load 2 0 8) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.reg .rbx) ∧ Keeps12 S ∧ S.mem = wrK := by
  heavy_decide
theorem sKV_mem : wKV.S0.mem = wrK ∧ wKV.S2.mem = wrK ∧
    wKV.S5.mem = ⟨1, 264, 1, .lit 1⟩ :: wrK := by heavy_decide
theorem sKE0 : wKE.S0.reg .r14 = some (.load 1 16 8) ∧ wKE.S0.reg .rsp = some (.ptr 0 8) ∧
    wKE.S0.reg .rbx = some (.reg .rbx) ∧ wKE.S0.reg .r13 = some (.reg .r13) ∧ Keeps12 wKE.S0 ∧
    wKE.S0.mem = [] := by heavy_decide
theorem sKE1 : wKE.S1.reg .rsp = some (.ptr 0 0) ∧ wKE.S1.reg .rdi = some (.ptr 1 0) ∧
    wKE.S1.reg .r14 = some (.load 1 16 8) ∧ wKE.S1.reg .rbx = some (.reg .rbx) ∧
    wKE.S1.reg .r13 = some (.reg .r13) ∧ Keeps12 wKE.S1 ∧
    wKE.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by heavy_decide

/-- The event's push: the length plus one at the segment's `16`, the tag `2` and the cell. -/
def wrEv (len cell : Sym) : List Write :=
  [⟨1, 16, 8, .bin .add .W64 len (.lit 1)⟩, ⟨2, 4, 4, .un .trunc .W32 cell⟩, ⟨2, 0, 4, .lit 2⟩]

theorem sKG : wKG.S0.reg .rdx = some (.load 0 152 8) ∧ wKG.S0.reg .r14 = some (.load 0 168 8) ∧
    wKG.S0.reg .r13 = some (.reg .r13) ∧ wKG.S0.reg .rdi = some (.ptr 1 0) ∧
    wKG.S0.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wKG.S0 ∧
    wKG.S0.mem = wrEv (.reg .r14) (.reg .rbx) := by heavy_decide
theorem sKZ : (∀ r ∈ [Reg64.rdx, .rdi, .rsp, .rbp, .r12, .r13, .r14], wKZ.S0.reg r = some (.reg r)) ∧
    wKZ.S0.mem = [] := by heavy_decide
theorem sKB : (∀ r ∈ [Reg64.rdx, .rsp, .rbp, .r12, .r13, .r14], wKB.S0.reg r = some (.reg r)) ∧
    wKB.S0.reg .rdi = some (.ptr 0 0) ∧ wKB.S0.mem = [⟨0, 264, 1, .lit 1⟩] := by heavy_decide

/-! ### `get(c)` -/

/-- Lane 1 of `k` at `144(%rsp)`. -/
def wrC : List Write := [⟨0, 152, 8, .reg .rdx⟩]

theorem sC01 : ∀ S ∈ [wC.S0, wC.S1], S.reg .rsi = some (.load 0 56 8) ∧
    S.reg .rdi = some (.ptr 1 0) ∧ S.reg .rsp = some (.ptr 0 8) ∧ Keeps12 S ∧
    S.reg .r13 = some (.reg .r13) ∧ S.reg .r14 = some (.reg .r14) ∧ S.mem = wrC := by heavy_decide
theorem sC2 : wC.S2.reg .rax = some (pageOf (.load 0 56 8)) ∧ wC.S2.reg .rdi = some (.ptr 1 0) ∧
    wC.S2.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wC.S2 ∧ wC.S2.reg .r13 = some (.reg .r13) ∧
    wC.S2.reg .r14 = some (.reg .r14) ∧ wC.S2.mem = wrC := by heavy_decide
theorem sCA0 : wCA.S0.reg .rcx = some (pageOf (.reg .rsi)) ∧ wCA.S0.reg .rbx = some own2C ∧
    wCA.S0.reg .rdi = some (.ptr 1 0) ∧ wCA.S0.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wCA.S0 ∧
    wCA.S0.reg .r13 = some (.reg .r13) ∧ wCA.S0.reg .r14 = some (.reg .r14) ∧
    wCA.S0.mem = [] := by heavy_decide
theorem sCA1 : wCA.S1.reg .rsp = some (.ptr 0 0) ∧ wCA.S1.reg .rdi = some (.ptr 1 0) ∧
    wCA.S1.reg .rsi = some (.reg .rsi) ∧ wCA.S1.reg .rbx = some own2C ∧ Keeps12 wCA.S1 ∧
    wCA.S1.reg .r13 = some (.reg .r13) ∧ wCA.S1.reg .r14 = some (.reg .r14) ∧
    wCA.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by heavy_decide

/-- `c`'s lanes copied: `160(%rsp)`, `168`, `472`, from the cell region `r`. -/
def wrV (r : Nat) : List Write :=
  [⟨0, 480, 8, .load r 16 8⟩, ⟨0, 176, 8, .load r 8 8⟩, ⟨0, 168, 8, .load r 0 8⟩]

theorem sCo : ∀ S ∈ [wCo.S0, wCo.S1], S.reg .rsp = some (.ptr 0 8) ∧ Keeps12 S ∧
    S.reg .r13 = some (.reg .r13) ∧ S.reg .r14 = some (.reg .r14) := by heavy_decide
theorem sCo_mem : wCo.S0.mem = ⟨1, 264, 1, .lit 1⟩ :: wrV 3 ∧ wCo.S1.mem = wrV 3 := by
  heavy_decide
theorem sCs : wCs.S0.reg .rax = some (.bin .add .W64 (.load 2 0 8) offC) ∧
    wCs.S0.reg .rbx = some (.reg .rbx) ∧ wCs.S0.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wCs.S0 ∧
    wCs.S0.reg .r13 = some (.reg .r13) ∧ wCs.S0.reg .r14 = some (.reg .r14) ∧
    wCs.S0.mem = [] := by heavy_decide
theorem sCR : (∀ r ∈ allRegs, wCR.S0.reg r = some (.reg r)) ∧ wCR.S0.mem = [] := by heavy_decide
theorem sCV : ∀ S ∈ [wCV.S0, wCV.S1, wCV.S2, wCV.S3, wCV.S4, wCV.S5],
    S.reg .rsp = some (.ptr 0 8) ∧ Keeps12 S ∧ S.reg .r13 = some (.reg .r13) ∧
    S.reg .r14 = some (.reg .r14) := by heavy_decide
theorem sCV_ev : ∀ S ∈ [wCV.S0, wCV.S3, wCV.S4], S.reg .rax = some (.ptr 1 0) := by heavy_decide
theorem sCV_mem : wCV.S0.mem = wrV 2 ∧ wCV.S1.mem = wrV 2 ∧
    wCV.S2.mem = ⟨1, 264, 1, .lit 1⟩ :: wrV 2 ∧ wCV.S3.mem = wrV 2 ∧ wCV.S4.mem = wrV 2 ∧
    wCV.S5.mem = ⟨1, 264, 1, .lit 1⟩ :: wrV 2 := by heavy_decide
theorem sCE0 : wCE.S0.reg .rbx = some (.load 1 16 8) ∧ wCE.S0.reg .rsp = some (.ptr 0 8) ∧
    Keeps12 wCE.S0 ∧ wCE.S0.reg .r13 = some (.reg .r13) ∧ wCE.S0.reg .r14 = some (.reg .r14) ∧
    wCE.S0.mem = [] := by heavy_decide
theorem sCE1 : wCE.S1.reg .rsp = some (.ptr 0 0) ∧ wCE.S1.reg .rdi = some (.ptr 1 0) ∧
    wCE.S1.reg .rbx = some (.load 1 16 8) ∧ Keeps12 wCE.S1 ∧
    wCE.S1.reg .r13 = some (.reg .r13) ∧ wCE.S1.reg .r14 = some (.reg .r14) ∧
    wCE.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by heavy_decide
theorem sCG : wCG.S0.reg .rsp = some (.ptr 0 8) ∧ Keeps12 wCG.S0 ∧
    wCG.S0.reg .r13 = some (.reg .r13) ∧ wCG.S0.reg .r14 = some (.reg .r14) ∧
    wCG.S0.mem = wrEv (.reg .rbx) (.load 0 56 8) := by heavy_decide

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
