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

end

public section

sym_walk kpcA := run Row.layerCode jumpTargets [] 883 (libS "malloc")
sym_walk kpcB := run Row.layerCode jumpTargets [893, 10522] 887 pcB
sym_walk kpcC := run Row.layerCode jumpTargets [897] 893 pcC
sym_walk kpcD := run Row.layerCode jumpTargets [922] 897 pcD
sym_walk kpcE := run Row.layerCode jumpTargets [897, 927] 922 (pcE 0)
sym_walk kpcF := run Row.layerCode jumpTargets [] 927 (libS "memcpy")
sym_walk kpcG := run Row.layerCode jumpTargets [] 933 pcG
sym_walk kpcH := run Row.layerCode jumpTargets [893, 942] 938 pcB
sym_walk kpcI := run Row.layerCode jumpTargets [] 942 (libS "free")
sym_walk kpcJ := run Row.layerCode jumpTargets [948] 944 (pcI 5328 5336)
sym_walk kpcK := run Row.layerCode jumpTargets [954] 948 (pcI 5352 5360)
sym_walk kpcL := run Row.layerCode jumpTargets [959] 954 (pcI 2448 2456)
sym_walk krf887 := run Row.layerCode jumpTargets [] 887 rf51

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
