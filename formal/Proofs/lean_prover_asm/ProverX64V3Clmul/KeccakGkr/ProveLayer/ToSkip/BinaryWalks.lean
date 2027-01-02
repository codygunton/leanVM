module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks of the binary points' sums (x86-64)

From `2036` to the call of `malloc` before `2253`: two Horner loops for each of the 16 packs (`L2_ok`, `L3_ok`), the sum of their two products (`okb3`, `b3W_ok`), the copy.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

/-- The Horner loops of a pack's product and of the second half's. -/
def L2 : HL where
  i := 2062
  j := 2083
  e := 2107
  acc := .mm6
  hi := .rdx
  s0 := .mm13
  s1 := .mm14
  s2 := .mm0
  tab := .mm15
  bs := .rcx
  ix := .rsi
  off := 24
  z := 0
  mid := [(.mm6, [.var 200, .var 201]), (.mm7, [.var 202, .var 203]), (.mm9, [.var 204, .var 205])]
  xv := [.mm1, .mm2, .mm3, .mm4, .mm5]
  xr := [.rsp, .rbp, .rax, .rbx, .r12, .r13, .r14, .r15]
def L3 : HL where
  i := 2110
  j := 2131
  e := 2156
  acc := .mm7
  hi := .rsi
  s0 := .mm13
  s1 := .mm14
  s2 := .mm0
  tab := .mm15
  bs := .rcx
  ix := .rdi
  off := 16
  z := 18040
  mid := [(.mm7, [.var 200, .var 201]), (.mm8, [.var 202, .var 203]), (.mm10, [.var 204, .var 205])]
  xv := [.mm1, .mm2, .mm3, .mm4, .mm5, .mm6]
  xr := [.rsp, .rbp, .rax, .rbx, .rdx, .r12, .r13, .r14, .r15]

/-- The start: coordinate `4` of the point is region `1`, the reduction's table region `2`. -/
def bhS : SState := withB [frAl, alignFact 2 16] (withV [] (vS [24, 16] [1, 2] [(.rsp, .ptr 0 16)] [⟨2, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨2, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩] [] [(.reg .r15, 1, -96), (.label ".LCPI228_3", 2, 0)]))
def hL (t : Nat) : Sym := .load 1 (8 * t) 8
def gL (t : Nat) : Sym := if t = 0 then xS (hL 0) (.lit 1) else hL t
def bhV : List (RegMm × List Sym) := [(.mm1, [gL 0, gL 1]), (.mm2, [gL 2, xS (gL 0) (gL 1)]), (.mm3, [hL 2, xS (hL 0) (hL 1)]), (.mm4, [xS (gL 2) (gL 0), xS (gL 2) (gL 1)]), (.mm5, [xS (hL 2) (hL 0), xS (hL 2) (hL 1)]), (.mm15, tabS)]
def toBh : To where
  stop := .at 2055
  regs := same [.r13] ++ [(.r15, .bin .add .W64 (.lit 96) (.reg .r15)), (.rax, .lit 0), (.rcx, lS 616)]
  words := [(0, 112, hL 0), (0, 120, hL 1)]
  fr := [(112, 128)]
  more := nrm [] bhV

/-- The operands of the two products: `1 + h` in the variables from `103`, `h` from `109`. -/
def bpV : List (RegMm × List Sym) := [(.mm1, [.var 103, .var 104]), (.mm2, [.var 105, xV 103 104]), (.mm3, [.var 111, xV 109 110]), (.mm4, [xV 103 105, xV 104 105]), (.mm5, [xV 109 111, xV 110 111]), (.mm15, tabS)]
def b1S : SState := withB [frAl] (withV bpV (vS [] [] [(.rsp, .ptr 0 16)] []))
def toB1 : To where
  stop := .at 2062
  regs := same [.rax, .rcx, .r13, .r15] ++ [(.rsi, .lit 1128), (.rdx, .lit 0)]
  more := nrm [] ([(.mm6, [.lit 0, .lit 0]), (.mm13, [lS 48, lS 56]), (.mm14, [lS 80, lS 88]), (.mm0, [lS 176, lS 184])] ++ bpV)
def b2V : List (RegMm × List Sym) := [(.mm6, [.var 100, .var 101]), (.mm13, [.var 112, .var 113]), (.mm14, [.var 114, xV 112 113]), (.mm0, [xV 112 114, xV 113 114])] ++ bpV
def b2S : SState := withB [] (withV b2V (vS [] [] [(.rsp, .ptr 0 16)] []))
def toB2 : To where
  stop := .at 2110
  regs := same [.rax, .rcx, .rdx, .r13, .r15] ++ [(.rdi, .lit 19168), (.rsi, .lit 0)]
  more := nrm [] ((.mm7, [.lit 0, .lit 0]) :: b2V)
def b3S (q : Nat) : SState := withB [frAl] (withV ([(.mm6, [.var 100, .var 101]), (.mm7, [.var 106, .var 107])] ++ bpV) (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit q), (.rdx, .var 102), (.rsi, .var 108)] [⟨0, 112, 8, .var 109⟩, ⟨0, 120, 8, .var 110⟩]))
def atB : List (Sym × List Nat) := (List.range 12).map fun j ↦ (.var (100 + j), [j])

def toBm : To where
  stop := .call "memcpy" 2249
  rsp := 8
  regs := same [.r13, .r15] ++ [(.rdi, .ptr 0 4944), (.rsi, .ptr 0 11472), (.rdx, .lit 384)]
def toBn : To where
  stop := .call "malloc" 2253
  rsp := 8
  regs := same [.r13, .r15] ++ [(.rdi, .bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.lit 2)))]

end

public section
sym_walk kbh := run Rows.layerCode jumpTargets [2055] 2036 bhS
sym_walk kb1 := run Rows.layerCode jumpTargets [2062] 2055 b1S
sym_walk kb2 := run Rows.layerCode jumpTargets [2110] 2107 b2S
sym_walk kb3 := run Rows.layerCode jumpTargets [2055, 2245] 2156 (b3S 0)
sym_walk kbm := run Rows.layerCode jumpTargets [] 2245 (libS "memcpy")
sym_walk kbn := run Rows.layerCode jumpTargets [] 2249 (libS "malloc")
sym_walk kL2 := run Rows.layerCode jumpTargets [2083] L2.head.i L2.head.S
sym_walk kL2c := run Rows.layerCode jumpTargets [2062, 2107] L2.midC.i L2.midC.S
sym_walk kL3 := run Rows.layerCode jumpTargets [2131] L3.head.i L3.head.S
sym_walk kL3c := run Rows.layerCode jumpTargets [2110, 2156] L3.midC.i L3.midC.S

theorem okbh : ∃ lv, run Rows.layerCode jumpTargets [2055] 2036 bhS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toBh].any (·.ok lf)) = true := ⟨_, kbh, by heavy_decide⟩
theorem okb1 : ∃ lv, run Rows.layerCode jumpTargets [2062] 2055 b1S = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toB1].any (·.ok lf)) = true := ⟨_, kb1, by heavy_decide⟩
theorem okb2 : ∃ lv, run Rows.layerCode jumpTargets [2110] 2107 b2S = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toB2].any (·.ok lf)) = true := ⟨_, kb2, by heavy_decide⟩
theorem okbm : ∃ lv, run Rows.layerCode jumpTargets [] 2245 (libS "memcpy") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toBm].any (·.ok lf)) = true := ⟨_, kbm, by heavy_decide⟩
theorem okbn : ∃ lv, run Rows.layerCode jumpTargets [] 2249 (libS "malloc") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toBn].any (·.ok lf)) = true := ⟨_, kbn, by heavy_decide⟩

/-- Word `t` of a pack's sum, as the code makes it. -/
@[expose] def b3W (t : Nat) : Sym := ((kb3.S0.mem.find? fun w ↦ w.off = 11472 + 8 * t).map (·.v)).getD (.lit 0)
@[expose] def toB3 (q : Nat) : To where
  stop := .at (if q = 15 then 2245 else 2055)
  regs := same [.r13, .r15] ++ [(.rax, .lit (q + 1)), (.rcx, .bin .add .W64 (.lit 1128) (.reg .rcx))]
  words := (List.range 3).map fun t ↦ (0, 11472 + 24 * q + 8 * t, b3W t)
  fr := [(11472 + 24 * q, 11496 + 24 * q)]
  more := nrm [] bpV

theorem b3W_ok : ((List.range 3).all fun t ↦ Round.isLimb atB [.m [0] [1], .m [2] [3]] t (b3W t)) = true := by heavy_decide
theorem okb3 : ((List.range 16).all fun q ↦ walkOk [2055, 2245] 2156 (b3S q) [] [toB3 q]) = true := by heavy_decide

/-- The checks of the loop at `2062`. -/
theorem L2_ok [Kraken.Labels] : L2.Ok Rows.layerCode jumpTargets := by
  have h : ((stepTab (fun i ↦ [(0, .v i)]) [] (mkσ L2.midC kL2.S0) HL.gs []).any fun e ↦ roStage [] HL.gs L2.xr L2.head L2.midC kL2.S0 [] e && (L2.two kL2c.S0).all (L2.leafOk e)) = true := by heavy_decide
  generalize stepTab _ _ _ _ _ = o at h
  cases o with
  | none => cases h
  | some e => exact ⟨_, L2.two kL2c.S0, e, kL2, (Bool.and_eq_true_iff.mp h).1, kL2c, (Bool.and_eq_true_iff.mp h).2⟩

/-- The checks of the loop at `2110`. -/
theorem L3_ok [Kraken.Labels] : L3.Ok Rows.layerCode jumpTargets := by
  have h : ((stepTab (fun i ↦ [(0, .v i)]) [] (mkσ L3.midC kL3.S0) HL.gs []).any fun e ↦ roStage [] HL.gs L3.xr L3.head L3.midC kL3.S0 [] e && (L3.two kL3c.S0).all (L3.leafOk e)) = true := by heavy_decide
  generalize stepTab _ _ _ _ _ = o at h
  cases o with
  | none => cases h
  | some e => exact ⟨_, L3.two kL3c.S0, e, kL3, (Bool.and_eq_true_iff.mp h).1, kL3c, (Bool.and_eq_true_iff.mp h).2⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.L3_ok
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okb3
