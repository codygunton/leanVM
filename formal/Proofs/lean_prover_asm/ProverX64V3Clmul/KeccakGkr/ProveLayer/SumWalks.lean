module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartJoin
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CoefWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.CoefWalks
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the walks of the workers' sums (x86-64)

Directives `741` to `883`: `calloc` of the total, then for each of the workers' slots: an empty one is skipped; of a full one the payloads and the rows are freed, the sums are added into the total, `192` bytes a turn, and freed.
At the end the slots are freed.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

abbrev nnS (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- To `calloc`. -/
def smA : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "calloc"⟩, ⟨0, 48, 8, .var 0⟩, ⟨0, 208, 8, .var 1⟩] [] [(.label "calloc@GOTPCREL", 1, 0)]
/-- The total's block, to the first slot. -/
def smB : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [⟨0, 272, 8, .var 0⟩] [] []))
/-- A slot, at region `1`: its words. -/
def slotW (f : Sym) : List Write := [⟨1, 0, 8, f⟩, ⟨1, 8, 8, .var 1⟩, ⟨1, 24, 8, .lit 1⟩, ⟨1, 32, 8, .var 2⟩, ⟨1, 48, 8, .lit 1536⟩, ⟨1, 56, 8, .var 3⟩, ⟨1, 64, 8, .lit 1536⟩]
/-- An empty slot. -/
def smE : SState := withB [] (withV [] (vS [128] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .lit 18446744073709551615⟩] [] [(.reg .r14, 1, 0)]))
/-- A full one, to the first `free`. -/
def smC : SState := vS [128, 8] [1, 2] [(.rsp, .ptr 0 16)] (⟨2, 0, 8, .label "free"⟩ :: slotW (.lit 1)) [] [(.reg .r14, 1, 0), (.label "free@GOTPCREL", 2, 0)]
def smD : SState := vS [8] [1] [(.rsp, .ptr 0 16), (.rbx, .lit 1)] [⟨1, 0, 8, .label "free"⟩, ⟨0, 176, 8, .var 0⟩, ⟨0, 80, 8, .lit 1536⟩] [] [(.label "free@GOTPCREL", 1, 0)]
def smF : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.rbx, .lit 1536)] [] [] []))
/-- One turn: `24` words of the total at region `1`, of the sums at region `2`. -/
def smG : SState := withB [] (withV [] (vS [192, 192] [2] [(.rsp, .ptr 0 16)] ((List.range 24).map (fun i ↦ ⟨1, 8 * i, 8, .var i⟩) ++ (List.range 24).map fun i ↦ ⟨2, 8 * i, 8, .var (24 + i)⟩) []
  [(.bin .add .W64 (.reg .r15) (.reg .r8), 1, 0), (.bin .add .W64 (.reg .r12) (.reg .r8), 2, 0)]))
def smH : SState := vS [8] [1] [(.rsp, .ptr 0 16), (.rdx, .lit 1536), (.rsi, .lit 1536)] [⟨1, 0, 8, .label "free"⟩, ⟨0, 48, 8, .lit 1536⟩] [] [(.label "free@GOTPCREL", 1, 0)]
def smI : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))
def smJ : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "free"⟩, ⟨0, 208, 8, .var 0⟩, ⟨0, 272, 8, .var 1⟩] [] [(.label "free@GOTPCREL", 1, 0)]

/-! ## The leaves -/

def toSmA : To where
  stop := .call "calloc" 751
  rsp := 8
  regs := same [.r12, .r14] ++ [(.rdi, .lit 73728), (.rsi, .lit 1), (.r13, .bin .add .W64 (.reg .r12) (.var 0))]
  fr := [(11472, 11504)]
def smNo : List (SBool × Bool) := [(nnS (.reg .r14), true), (nnS (.reg .rax), true)]
def toSmB : To where
  stop := .at 766
  regs := same [.r13] ++ [(.r14, .var 0), (.r15, .reg .rax)]
  words := [(0, 112, .bin .add .W64 (.lit 32) (.reg .rax))]
  fr := [(112, 120)]
/-- The next slot. -/
abbrev smNx : Sym := .bin .sub .W64 (.reg .r14) (.lit 18446744073709551488)
def toSmI (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same [.r13, .r15] ++ [(.r14, smNx)]
  conds := [(.cmp .eq .W64 smNx (.reg .r13), b)]
def toSmC : To where
  stop := .call "free" 783
  rsp := 8
  regs := same [.r13, .r14, .r15] ++ [(.rbx, .lit 1), (.rdi, .var 1), (.r12, .var 3)]
  words := [(0, 48, .lit 1536), (0, 176, .var 2), (0, 80, .lit 1536)]
  fr := [(48, 56), (80, 88), (176, 184)]
def toSmD : To where
  stop := .call "free" 791
  rsp := 8
  regs := same [.r12, .r13, .r14, .r15] ++ [(.rbx, .lit 1536), (.rdi, .var 0)]
/-- The number of the sums, as the code finds it from the iterator's two ends. -/
abbrev bzS : Sym := .bin .bzhi .W64 (.lit 1152921504606848511) (.bin .merge .W8 (.reg .rcx) (.lit 60))
abbrev ctS : Sym := .ite (.cmp .ult .W64 bzS (.lit 1535)) (.bin .add .W64 bzS (.lit 1)) (.bin .add .W64 (.lit 1535) (.lit 1))
abbrev smEnd : Sym := .bin .and .W64 (.bin .shl .W64 ctS (.lit 4)) (.lit 18446744073709551552)
def toSmF : To where
  stop := .at 823
  regs := same [.r12, .r13, .r14, .r15] ++ [(.rdx, ctS), (.rsi, .bin .and .W32 (.un .trunc .W32 ctS) (.lit 4092)), (.rdi, .bin .add .W64 smEnd (.bin .mul .W64 smEnd (.lit 2))), (.r8, .lit 0)]
def smR : List Reg64 := [.r12, .r13, .r14, .r15, .rdx, .rsi, .rdi]
def toSmG (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same smR ++ [(.r8, .bin .add .W64 (.lit 192) (.reg .r8))]
  words := (List.range 24).map fun i ↦ (1, 8 * i, .bin .xor .W64 (.var i) (.var (24 + i)))
  hp := [(1, [(0, 192)])]
  conds := [(.not (.cmp .eq .W64 (.reg .rdi) (.bin .add .W64 (.lit 192) (.reg .r8))), b)]
def toSmH : To where
  stop := .call "free" 876
  rsp := 8
  regs := same [.r13, .r14, .r15] ++ [(.rdi, .reg .r12)]
def toSmJ : To where
  stop := .call "free" 883
  rsp := 8
  regs := same [.r15] ++ [(.rdi, .var 1)]

end

public section

sym_walk ksmA := run Rows.layerCode jumpTargets [] 741 smA
sym_walk ksmB := run Rows.layerCode jumpTargets [766, 877, 10517] 751 smB
sym_walk ksmE := run Rows.layerCode jumpTargets [766, 877] 766 smE
sym_walk ksmC := run Rows.layerCode jumpTargets [766, 877] 766 smC
sym_walk ksmD := run Rows.layerCode jumpTargets [792] 783 smD
sym_walk ksmF := run Rows.layerCode jumpTargets [823, 847, 870] 791 smF
sym_walk ksmG := run Rows.layerCode jumpTargets [823, 845] 823 smG
sym_walk ksmH := run Rows.layerCode jumpTargets [847, 766, 877] 845 smH
sym_walk ksmI := run Rows.layerCode jumpTargets [766, 877] 876 smI
sym_walk ksmJ := run Rows.layerCode jumpTargets [883] 877 smJ

sym_walk krf751 := run Rows.layerCode jumpTargets [] 751 rf51

theorem oksmA : ∃ lv, run Rows.layerCode jumpTargets [] 741 smA = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSmA].any (·.ok lf)) = true := ⟨_, ksmA, by heavy_decide⟩
theorem oksmB : ∃ lv, run Rows.layerCode jumpTargets [766, 877, 10517] 751 smB = some lv ∧ lv.all (fun lf ↦ deadLf smNo lf || [toSmB].any (·.ok lf)) = true := ⟨_, ksmB, by heavy_decide⟩
theorem oksmE : ∃ lv, run Rows.layerCode jumpTargets [766, 877] 766 smE = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSmI 766 false, toSmI 877 true].any (·.ok lf)) = true := ⟨_, ksmE, by heavy_decide⟩
theorem oksmC : ∃ lv, run Rows.layerCode jumpTargets [766, 877] 766 smC = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSmC].any (·.ok lf)) = true := ⟨_, ksmC, by heavy_decide⟩
theorem oksmD : ∃ lv, run Rows.layerCode jumpTargets [792] 783 smD = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSmD].any (·.ok lf)) = true := ⟨_, ksmD, by heavy_decide⟩
theorem oksmF : ∃ lv, run Rows.layerCode jumpTargets [823, 847, 870] 791 smF = some lv ∧ lv.all (fun lf ↦ deadLf [(.not (.cmp .ult .W64 bzS (.lit 3)), false)] lf || [toSmF].any (·.ok lf)) = true := ⟨_, ksmF, by heavy_decide⟩
theorem oksmG : ∃ lv, run Rows.layerCode jumpTargets [823, 845] 823 smG = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSmG 823 true, toSmG 845 false].any (·.ok lf)) = true := ⟨_, ksmG, by heavy_decide⟩
theorem oksmH : ∃ lv, run Rows.layerCode jumpTargets [847, 766, 877] 845 smH = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSmH].any (·.ok lf)) = true := ⟨_, ksmH, by heavy_decide⟩
theorem oksmI : ∃ lv, run Rows.layerCode jumpTargets [766, 877] 876 smI = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSmI 766 false, toSmI 877 true].any (·.ok lf)) = true := ⟨_, ksmI, by heavy_decide⟩
theorem oksmJ : ∃ lv, run Rows.layerCode jumpTargets [883] 877 smJ = some lv ∧ lv.all (fun lf ↦ deadLf [(.cmp .eq .W64 (.var 0) (.lit 0), true)] lf || [toSmJ].any (·.ok lf)) = true := ⟨_, ksmJ, by heavy_decide⟩
theorem okrf751 : ∃ lv, run Rows.layerCode jumpTargets [] 751 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10521 8].any (·.ok lf)) = true := ⟨_, krf751, by heavy_decide⟩
theorem call750 : (750, some "calloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
