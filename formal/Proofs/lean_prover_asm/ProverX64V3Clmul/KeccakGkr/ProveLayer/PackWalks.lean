module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumTotal
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumTotal
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the walks of the packs' coefficients (x86-64)

Directives `883` to `959`: for each of the `32` packs, the first `47` of its `48` sums are reduced into the frame, and the row is copied twice, at last into a new block; then the total, the groups and the tasks' weights are freed.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

def pcB : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))
/-- The reduction's table. -/
def pcC : SState := withB [alignFact 1 16] (withV [] (vS [16] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩] [] [(.label ".LCPI228_3", 1, 0)]))
/-- One sum at region `1`: its six words are the names `0` to `5`. -/
def pcD : SState := withB [] (withV [(.mm4, tabS)] (vS [48] [1] [(.rsp, .ptr 0 16)] ((List.range 6).map fun i ↦ ⟨1, 8 * i, 8, .var (100 + i)⟩) []
  [(.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 2)), 1, 32)]))
/-- The store of coefficient `j`. -/
def pcE (j : Nat) : SState := withB [] (withV [(.mm0, [.var 0, .var 1]), (.mm4, tabS)] (vS [] [] [(.rsp, .ptr 0 16), (.rsi, .var 2), (.rax, .lit (16 + 24 * j))] [] [] []))
def pcG : SState := vS [] [] [(.rsp, .ptr 0 16), (.rbx, .label "memcpy")] [⟨0, 616, 8, .var 0⟩] []
def pcI (o p : Nat) : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "free"⟩, ⟨0, o, 8, .var 0⟩, ⟨0, p, 8, .var 1⟩, ⟨0, 608, 8, .var 2⟩] [] [(.label "free@GOTPCREL", 1, 0)]

/-! ## The reduction's terms -/

/-- The terms of limb `k` of the reduced sum: its low word is the name `2 k`, its high word the next. -/
def rdT (k : Nat) : List Term :=
  let h : List Term := [(0, .v (2 * k + 1))]
  [(0, .v (2 * k))] ++ (h ++ (h.map (fun t ↦ (1, t.2)) ++ (h.map (fun t ↦ (3, t.2)) ++ (h.map (fun t ↦ (4, t.2)) ++ h.map fun t ↦ (65, t.2)))))
def eqR (k : Nat) (s : Sym) : Bool := match nf (look []) s with
  | some l => decide (addT l (rdT k) = [])
  | none => false
/-- The leaf has the three limbs. -/
def okR (S : SState) : Bool := nrm [] [(.mm4, tabS)] S && match S.vreg .mm0, S.reg .rsi with
  | some [a, b], some s => eqR 0 a && eqR 1 b && eqR 2 s
  | _, _ => false

/-! ## The leaves -/

def toPcA : To where
  stop := .call "malloc" 887
  rsp := 8
  regs := same [.r15] ++ [(.rdi, .lit 36096)]
def toPcB : To where
  stop := .at 893
  regs := same [.r15] ++ [(.r12, .reg .r15), (.r14, .lit 0)]
  words := [(0, 616, .reg .rax)]
  fr := [(616, 624)]
def pcR : List Reg64 := [.r12, .r14, .r15]
def toPcC : To where
  stop := .at 897
  regs := same pcR ++ [(.rax, .lit 16)]
  more := nrm [] [(.mm4, tabS)]
def toPcD : To where
  stop := .at 922
  regs := same (.rax :: pcR)
  more := okR
def toPcE (j : Nat) : To where
  stop := .at (if j = 46 then 927 else 897)
  regs := same pcR ++ [(.rax, .lit (16 + 24 * (j + 1)))]
  words := [(0, 11472 + 24 * j, .var 0), (0, 11480 + 24 * j, .var 1), (0, 11488 + 24 * j, .var 2)]
  fr := [(11472 + 24 * j, 11496 + 24 * j)]
  more := nrm [] [(.mm4, tabS)]
def toPcF : To where
  stop := .call "memcpy" 933
  rsp := 8
  regs := same pcR ++ [(.rbx, .label "memcpy"), (.r13, .bin .add .W64 (.reg .r14) (.lit 1)), (.rdi, .ptr 0 49872), (.rsi, .ptr 0 11472), (.rdx, .lit 1128)]
def toPcG : To where
  stop := .call "memcpy" 938
  rsp := 8
  regs := same [.r12, .r13, .r15] ++ [(.rdi, .bin .add .W64 (.var 0) (.bin .mul .W64 (.reg .r14) (.lit 1128))), (.rsi, .ptr 0 49872), (.rdx, .lit 1128)]
def toPcH (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same [.r15] ++ [(.r12, .bin .add .W64 (.lit 2304) (.reg .r12)), (.r14, .reg .r13)]
  conds := [(.not (.cmp .eq .W64 (.reg .r13) (.lit 32)), b)]
def toPcI : To where
  stop := .call "free" 944
  rsp := 8
  regs := [(.rdi, .reg .r15)]
def toPcJ (n : Nat) (rs : List (Reg64 × Sym)) : To where
  stop := .call "free" n
  rsp := 8
  regs := rs ++ [(.rdi, .var 1)]
def pcNo : List (SBool × Bool) := [(.cmp .eq .W64 (.var 0) (.lit 0), true)]

end

public section

sym_walk kpcA := run Rows.layerCode jumpTargets [] 883 (libS "malloc")
sym_walk kpcB := run Rows.layerCode jumpTargets [893, 10522] 887 pcB
sym_walk kpcC := run Rows.layerCode jumpTargets [897] 893 pcC
sym_walk kpcD := run Rows.layerCode jumpTargets [922] 897 pcD
sym_walk kpcF := run Rows.layerCode jumpTargets [] 927 (libS "memcpy")
sym_walk kpcG := run Rows.layerCode jumpTargets [] 933 pcG
sym_walk kpcH := run Rows.layerCode jumpTargets [893, 942] 938 pcB
sym_walk kpcI := run Rows.layerCode jumpTargets [] 942 (libS "free")
sym_walk kpcJ := run Rows.layerCode jumpTargets [948] 944 (pcI 5328 5336)
sym_walk kpcK := run Rows.layerCode jumpTargets [954] 948 (pcI 5352 5360)
sym_walk kpcL := run Rows.layerCode jumpTargets [959] 954 (pcI 2448 2456)
sym_walk krf887 := run Rows.layerCode jumpTargets [] 887 rf51

theorem okpcA : ∃ lv, run Rows.layerCode jumpTargets [] 883 (libS "malloc") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPcA].any (·.ok lf)) = true := ⟨_, kpcA, by heavy_decide⟩
theorem okpcB : ∃ lv, run Rows.layerCode jumpTargets [893, 10522] 887 pcB = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toPcB].any (·.ok lf)) = true := ⟨_, kpcB, by heavy_decide⟩
theorem okpcC : ∃ lv, run Rows.layerCode jumpTargets [897] 893 pcC = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPcC].any (·.ok lf)) = true := ⟨_, kpcC, by heavy_decide⟩
theorem okpcD : ∃ lv, run Rows.layerCode jumpTargets [922] 897 pcD = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPcD].any (·.ok lf)) = true := ⟨_, kpcD, by heavy_decide⟩
theorem okpcE : (List.range 47).all (fun j ↦ walkOk [897, 927] 922 (pcE j) [] [toPcE j]) = true := by decide +kernel
theorem okpcF : ∃ lv, run Rows.layerCode jumpTargets [] 927 (libS "memcpy") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPcF].any (·.ok lf)) = true := ⟨_, kpcF, by heavy_decide⟩
theorem okpcG : ∃ lv, run Rows.layerCode jumpTargets [] 933 pcG = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPcG].any (·.ok lf)) = true := ⟨_, kpcG, by heavy_decide⟩
theorem okpcH : ∃ lv, run Rows.layerCode jumpTargets [893, 942] 938 pcB = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPcH 893 true, toPcH 942 false].any (·.ok lf)) = true := ⟨_, kpcH, by heavy_decide⟩
theorem okpcI : ∃ lv, run Rows.layerCode jumpTargets [] 942 (libS "free") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPcI].any (·.ok lf)) = true := ⟨_, kpcI, by heavy_decide⟩
theorem okpcJ : ∃ lv, run Rows.layerCode jumpTargets [948] 944 (pcI 5328 5336) = some lv ∧ lv.all (fun lf ↦ deadLf pcNo lf || [toPcJ 948 (same [.r15])].any (·.ok lf)) = true := ⟨_, kpcJ, by heavy_decide⟩
theorem okpcK : ∃ lv, run Rows.layerCode jumpTargets [954] 948 (pcI 5352 5360) = some lv ∧ lv.all (fun lf ↦ deadLf pcNo lf || [toPcJ 954 [(.r15, .var 2)]].any (·.ok lf)) = true := ⟨_, kpcK, by heavy_decide⟩
theorem okpcL : ∃ lv, run Rows.layerCode jumpTargets [959] 954 (pcI 2448 2456) = some lv ∧ lv.all (fun lf ↦ deadLf pcNo lf || [toPcJ 959 (same [.r15])].any (·.ok lf)) = true := ⟨_, kpcL, by heavy_decide⟩
theorem okrf887 : ∃ lv, run Rows.layerCode jumpTargets [] 887 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10526 8].any (·.ok lf)) = true := ⟨_, krf887, by heavy_decide⟩
theorem call886 : (886, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
