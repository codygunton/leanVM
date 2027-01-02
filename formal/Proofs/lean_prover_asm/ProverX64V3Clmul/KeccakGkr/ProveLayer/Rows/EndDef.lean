module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.SumFoldWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Point
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.SumFoldWalks
public meta import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Point
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The claim that `prove_layer` leaves, its walks up to the weights' loop (x86-64)

From the end of the position rounds (`9317`): the last entry's three scalars are sent, `β` is drawn, the claim's value `t₀ + β (t₁ + β t₂)` is made, `mu_at`, `eq_table` and `calloc` are called, and `β` and `β²` are in
registers at the loop's head (`9592`).

The value's last limbs are made only after the calls: `s7` is the code's term of the limb `2`, from the word at `264` and R14, and `subS` puts the terms of the walk before the calls in it.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Bus.X64
open ProverX64V3Clmul.KeccakGkr.Rows (addScalarSym)
open ProverAsm.Statement.TranscriptTier (duplexSym)
open ProverX64V3Clmul.Runtime (wroteAt)
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
open ToRound
open ToSkip (sqP xors)

set_option Elab.async false

@[expose] public section

/-! ## A term in another walk's terms -/

mutual

/-- The term with its loads and registers replaced by `f`. -/
def subS (f : Sym → Option Sym) : Sym → Option Sym
  | .lit n => some (.lit n)
  | .reg r => f (.reg r)
  | .load r o n => f (.load r o n)
  | .bin op w a b => match subS f a, subS f b with
    | some x, some y => some (.bin op w x y)
    | _, _ => none
  | .un op w a => match subS f a with
    | some x => some (.un op w x)
    | none => none
  | .ite c a b => match subB f c, subS f a, subS f b with
    | some z, some x, some y => some (.ite z x y)
    | _, _, _ => none
  | _ => none

def subB (f : Sym → Option Sym) : SBool → Option SBool
  | .lit b => some (.lit b)
  | .not b => match subB f b with
    | some x => some (.not x)
    | none => none
  | .cmp op w a b => match subS f a, subS f b with
    | some x, some y => some (.cmp op w x y)
    | _, _ => none
  | _ => none

end

/-! ## The scalars and the challenge -/

/-- At `add_scalar` with the element at the kit's offset `o`. -/
def toAdd (j o : Nat) (ws : List (Nat × Nat × Sym)) (fr : List (Nat × Nat)) : To where
  stop := .call addScalarSym j
  rsp := 8
  regs := [(.rdi, .reg .r15), (.rsi, .ptr 0 o)] ++ same [.r15]
  words := ws
  fr := fr

/-- The last entry's scalars in the frame. -/
def tWs : List (Nat × Nat × Sym) := (List.range 9).map fun t ↦ (0, 3024 + 8 * t, .load 1 (24 + 8 * t) 8)

def sE1 : SState := sS [] [] [96] [(.r12, .lit 1), (.r13, .ptr 1 0)] [] [] [] [] []

def toDup : To where
  stop := .call duplexSym 9382
  rsp := 8
  regs := [(.rdi, .ptr 0 2000), (.rsi, .reg .r15)]

/-! ## The value -/

/-- `β`, `t₂`, `t₁`, the elements `0`, `1`, `2`, in the frame. -/
def atF1 : List (Sym × List Nat) := splL 0 1984 2000 ++ splL 1 3056 3072 ++ splL 2 3032 3048

/-- At `9440`: `β` in registers, `t₁ + β t₂` in XMM1 and RDX. -/
def toF1 : To where
  stop := .at 9440
  regs := [(.r12, fL 1984), (.rbx, fL 1992), (.r15, fL 2000), (.rdi, fL 992)]
  more S := xors [(.mm8, [fL 1984], [fL 1992]), (.mm9, [fL 2000], [fL 1984, fL 1992]), (.mm10, [fL 1984, fL 2000], [fL 1992, fL 2000]), (.mm0, [fL 2000], [fL 2000])] S &&
    laneIs S .mm1 0 (isLimb atF1 [.m [0] [1], .s [2]] 0) && laneIs S .mm1 1 (isLimb atF1 [.m [0] [1], .s [2]] 1) && regIs S .rdx (isLimb atF1 [.m [0] [1], .s [2]] 2) &&
    laneIs S .mm7 0 (· = .lit ProverX64V3Clmul.Field.Powers.gSpillLo) && laneIs S .mm7 1 (· = .lit ProverX64V3Clmul.Field.Powers.gSpillHi)

def sF2 : SState := sS [.red] [] [] [] [] [.mm0, .mm1, .mm8, .mm9, .mm10] [litR .mm7] [] []

/-- `β`, `t₁ + β t₂`, `t₀`, the elements `0`, `1`, `2`, at `9440`. -/
def atF2 : List (Sym × List Nat) := [(.vreg .mm8 0, [0]), (.vreg .mm8 1, [1]), (.vreg .mm9 0, [2]), (.vreg .mm9 1, [0, 1]), (.vreg .mm10 0, [0, 2]), (.vreg .mm10 1, [1, 2]), (.vreg .mm0 0, [2]), (.vreg .mm0 1, [2]),
  (.vreg .mm1 0, [3]), (.vreg .mm1 1, [4]), (.reg .rdx, [5])] ++ splL 2 3008 3024

/-- The word written at the kit's offset `o`. -/
def wv (S : SState) (o : Nat) : Sym := match findWrite 0 o S.mem with
  | some (v, _) => v
  | none => .lit 0

/-- At `calloc`'s return: `.L1005`, or the loop's head. -/
def sG : SState := sS [.red] [] [] [] [] [] [] [] []

end

public section

section
variable [Kraken.Labels] {e e' : Env} {f : Sym → Option Sym}

mutual

theorem subS_eval (hf : ∀ s s', f s = some s' → s'.eval e' = s.eval e) : ∀ (s : Sym) {s' : Sym}, subS f s = some s' → s'.eval e' = s.eval e
  | .lit n, _, h => by simp only [subS, Option.some.injEq] at h; subst h; rfl
  | .reg r, _, h => by simp only [subS] at h; exact hf _ _ h
  | .load r o n, _, h => by simp only [subS] at h; exact hf _ _ h
  | .bin op w a b, _, h => by
    simp only [subS] at h
    split at h
    · rename_i x y h1 h2
      simp only [Option.some.injEq] at h
      subst h
      simp only [Sym.eval, subS_eval hf a h1, subS_eval hf b h2]
    · cases h
  | .un op w a, _, h => by
    simp only [subS] at h
    split at h
    · rename_i x h1
      simp only [Option.some.injEq] at h
      subst h
      simp only [Sym.eval, subS_eval hf a h1]
    · cases h
  | .ite c a b, _, h => by
    simp only [subS] at h
    split at h
    · rename_i z x y h0 h1 h2
      simp only [Option.some.injEq] at h
      subst h
      simp only [Sym.eval, subB_eval hf c h0, subS_eval hf a h1, subS_eval hf b h2]
    · cases h
  | .var _, _, h | .ptr _ _, _, h | .label _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h | .tern _ _ _ _ _, _, h => by simp [subS] at h

theorem subB_eval (hf : ∀ s s', f s = some s' → s'.eval e' = s.eval e) : ∀ (s : SBool) {s' : SBool}, subB f s = some s' → s'.eval e' = s.eval e
  | .lit b, _, h => by simp only [subB, Option.some.injEq] at h; subst h; rfl
  | .not b, _, h => by
    simp only [subB] at h
    split at h
    · rename_i x h1
      simp only [Option.some.injEq] at h
      subst h
      simp only [SBool.eval, subB_eval hf b h1]
    · cases h
  | .cmp op w a b, _, h => by
    simp only [subB] at h
    split at h
    · rename_i x y h1 h2
      simp only [Option.some.injEq] at h
      subst h
      simp only [SBool.eval, subS_eval hf a h1, subS_eval hf b h2]
    · cases h
  | .and _ _, _, h | .or _ _, _, h | .beq _ _, _, h | .ite _ _ _, _, h | .msb _ _, _, h | .flagCF, _, h | .flagZF, _, h | .flagSF, _, h | .flagOF, _, h => by simp [subB] at h

end

end

sym_walk kG := run code jumpTargets [9592, 10733] 9504 sG

/-- Limb `2` of the value, as the code makes it after the calls. -/
@[expose] def s7 : Sym := wv kG.S1 208

end

@[expose] public section

/-- The word at `264` and R14 are `z` and `r`. -/
def f7 (z r : Sym) (s : Sym) : Option Sym := if s = fL 264 then some z else if s = .reg .r14 then some r else none

/-- At `mu_at`: the value's parts in the frame and in R14. -/
def toF2 : To where
  stop := .call Layer.MuAt.muAtLabel 9485
  rsp := 8
  regs := [(.rdi, .ptr 0 5328), (.rsi, .ptr 0 11472), (.r13, .ptr 0 11472)] ++ same [.rbx, .r12, .r15]
  words := [(0, 400, .vreg .mm8 0), (0, 408, .vreg .mm8 1), (0, 368, .vreg .mm9 0), (0, 376, .vreg .mm9 1), (0, 176, .vreg .mm10 0), (0, 184, .vreg .mm10 1), (0, 11472, fL 1416), (0, 11480, fL 1424), (0, 11488, .reg .rdi)]
  fr := [(176, 192), (208, 224), (272, 288), (368, 384), (400, 416), (528, 544), (11472, 11496)]
  more S := [208, 216, 280, 528, 536].all (fun o ↦ wroteAt 0 o 8 (wv S o) S.mem) && isLimb atF2 [.m [0] [1], .s [2]] 0 (.bin .xor .W64 (wv S 528) (wv S 208)) && isLimb atF2 [.m [0] [1], .s [2]] 1 (.bin .xor .W64 (wv S 536) (wv S 216)) &&
    match S.reg .r14 with
    | some r => match subS (f7 (wv S 280) r) s7 with
      | some s => isLimb atF2 [.m [0] [1], .s [2]] 2 s
      | none => false
    | none => false

/-! ## The calls -/

def toEq : To where
  stop := .call Field.MultilinearEqTable.entryLabel 9497
  rsp := 8
  regs := [(.rdi, .ptr 0 2448), (.rsi, fL 1320), (.rdx, fL 1328)] ++ same [.r12, .r13, .r14, .r15]
  words := [(0, 752, .reg .rbx), (0, 112, fL 1432), (0, 496, fL 1440), (0, 720, fL 1448), (0, 624, fL 1320)]
  fr := [(752, 760), (112, 120), (496, 504), (720, 728), (624, 632)]

def toCa : To where
  stop := .call "calloc" 9504
  rsp := 8
  regs := [(.rdi, .lit 38400), (.rsi, .lit 1)] ++ same [.r12, .r13, .r14, .r15]
  words := [(0, 48, fL 2440), (0, 80, fL 2448)]
  fr := [(48, 56), (80, 88)]

/-- The limbs of `β²`, `β`'s in R12, at `736`, in R15. -/
def q0L : List Sym := [LeafFill.sqS (.reg .r12)]
def q1L : List Sym := [LeafFill.sqS (.reg .r15)]
def q2L : List Sym := sqP (fL 736) (.reg .r15)

/-- At the weights' loop: the value in XMM13 and at `192`, `β` and `β²` in registers. -/
def toG : To where
  stop := .at 9592
  regs := [(.rbx, .reg .rax), (.rax, .lit 16), (.rdi, .lit 0)] ++ same [.r13]
  words := [(0, 208, s7)]
  fr := [(208, 216)]
  conds := [(raxZ, false)]
  more := xors [(.mm13, [fL 512, fL 192], [fL 520, fL 200]), (.mm14, [fL 384], [fL 392]), (.mm15, [fL 352], [fL 360]), (.mm0, q0L, q1L), (.mm1, q2L, q0L ++ q1L), (.mm2, q0L ++ q2L, q1L ++ q2L)]

end

public section

theorem e1Run : ∃ lv, run code jumpTargets [] 9317 sE1 = some lv ∧ lv.all (fun lf ↦ [toAdd 9348 3024 tWs [(3024, 3096), (11472, 11544)]].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem e2Run : ∃ lv, run code jumpTargets [] 9348 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toAdd 9351 3048 [] []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem e3Run : ∃ lv, run code jumpTargets [] 9351 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toAdd 9354 3072 [] []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem e4Run : ∃ lv, run code jumpTargets [] 9356 (sS [] [] [] [(.rax, .lit 0)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toDup].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
/-- The tag of a grind's challenge before `β`. -/
theorem e4gRun : ∃ lv, run code jumpTargets [9356] 9354 ToSkip.gdS = some lv ∧ lv.all (ToSkip.okG 9356) = true := ranOk_get (by heavy_decide)
theorem f1Run : ∃ lv, run code jumpTargets [9440] 9382 (sS [.red] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toF1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem f2Run : ∃ lv, run code jumpTargets [] 9440 sF2 = some lv ∧ lv.all (fun lf ↦ [toF2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem eqRun : ∃ lv, run code jumpTargets [] 9485 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toEq].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem caRun : ∃ lv, run code jumpTargets [] 9497 (sS [.got "calloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toCa].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem gRun : ∃ lv, run code jumpTargets [9592, 10733] 9504 sG = some lv ∧ lv.all (fun lf ↦ [toG, toNull 10733].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem g0Run : ∃ lv, run code jumpTargets [] 10733 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10737 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem call_9347 : (9347, some addScalarSym) ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_9350 : (9350, some addScalarSym) ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_9353 : (9353, some addScalarSym) ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_9484 : (9484, some Layer.MuAt.muAtLabel) ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_9496 : (9496, some Field.MultilinearEqTable.entryLabel) ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_9503 : (9503, some "calloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish
