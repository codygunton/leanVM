module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.StartCuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundCuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Place
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Closed
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.KeccakGkr.Layer.Model
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.StartCuts
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Place
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer

/-!
# The position tables of `prove_layer`: the walks and the edges up to the first round (x86-64)

`idx_ok`: for each of the 1600 entries the code's bounds checks hold, and its indices are `keccakAlong`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr
open ProverAsm.Commit.X64.RunLayers (learnOk)
open ProverAsm.Model.KeccakGkr.Layer LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Round (c8373)

set_option Elab.async false

sym_walk_shared w8263 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts (gotW "malloc" c8263).i (gotW "malloc" c8263).S
sym_walk_shared w8266 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8266.i c8266.S
sym_walk_shared w8277 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8277.i c8277.S
sym_walk_shared w8317 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8317W.i c8317W.S
sym_walk_shared w8349 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8349.i c8349.S
sym_walk_shared w8352 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts (gotW "malloc" c8352).i (gotW "malloc" c8352).S
sym_walk_shared w8355 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8355.i c8355.S

public section

@[expose] section

def σ8277 : List (Nat × Sym) := [(55, .lit 0), (56, .lit 0)]

/-- The indices, as the code computes them. -/
noncomputable def σ8317 : List (Nat × Sym) := [(57, (w8277.S3.reg .rdx).getD (.lit 0)), (58, (w8277.S3.reg .rbx).getD (.lit 0))]

def σR : List (Nat × Sym) :=
  [(70, .bin .add .W64 (.var 53) (.var 56)), (71, .bin .add .W64 (.var 23) (.var 56)),
    (72, .bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .add .W64 (.var 57) (.bin .mul .W64 (.var 57) (.lit 2))) (.lit 8))),
    (73, .bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .add .W64 (.var 58) (.bin .mul .W64 (.var 58) (.lit 2))) (.lit 8))),
    (74, .bin .add .W64 (.var 60) (.bin .mul .W64 (.var 56) (.lit 4)))]

def σL : List (Nat × Sym) := [(55, .bin .add .W64 (.var 55) (.lit 1)), (56, .bin .add .W64 (.lit 24) (.var 56))]

def σ8352 : List (Nat × Sym) := [(39, .lit 1600)]

def σ8373 : List (Nat × Sym) :=
  [(30, .bin .add .W64 (.var 24) (.lit 8)), (40, .lit 11), (41, .var 59), (42, .lit 0), (54, .var 60), (58, .lit 0), (61, .lit 1600)]

def lC : List (Nat × Nat × Nat) := [(0, 8, 16)]
def l8266 : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 176, 184)]
def l8317 : List (Nat × Nat × Nat) := [(0, 11472, 11568), (5, 0, 96)]
def l8349 : List (Nat × Nat × Nat) := [(0, 1264, 1288)]
def l8355 : List (Nat × Nat × Nat) := [(0, 1072, 1080), (0, 1328, 1352)]

end

theorem o8263 : libOk "malloc" c8263 c8266 w8263.S0 lC [(0, 16)] [(.rax, 60)] [] = true := by decide +kernel

theorem k8277 : edgeT σ8277 c8266 c8277 1 w8266.S1 l8266 [] [] = true := by decide +kernel

theorem k8317 : edgeT σ8317 c8277 c8317 1 w8277.S3 [(0, 336, 344)] [] [] = true := by decide +kernel

theorem kR : edgeT σR c8317 c8317R 1 c8317.S [] alS [] = true ∧ learnOk c8317R entW = true := by decide +kernel

theorem kL : edgeT σL c8317W c8277 1 w8317.S0 l8317 [] [] = true := by decide +kernel

theorem k8349 : edgeT [] c8317W c8349 1 w8317.S0 l8317 [] [] = true := by decide +kernel

theorem k8352 : edgeT σ8352 c8349 c8352 1 w8349.S0 l8349 [] [] = true := by decide +kernel

theorem o8352 : libOk "malloc" c8352 c8355 w8352.S0 lC [(0, 16)] [(.rax, 59)] [] = true := by decide +kernel

theorem k8373 : edgeT σ8373 c8355 c8373 1 w8355.S1 l8355 [] [] = true := by decide +kernel

/-- No entry fails a bounds check. -/
theorem pan_8277 : panOk 55 1600 8317 10642 ((run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8277.i c8277.S).getD []) = true := by decide +kernel

/-- The two indices are the lanes' of the row. -/
theorem idx_8277 : (List.range 1600).all (fun i ↦ decide (clS 55 (BitVec.ofNat 64 i) (sv σ8317 57) = some (BitVec.ofNat 64 (keccakAlong i 1))) &&
    decide (clS 55 (BitVec.ofNat 64 i) (sv σ8317 58) = some (BitVec.ofNat 64 (keccakAlong i 2)))) = true := by decide +kernel

theorem wr_8317 : (List.range 12).all (fun i ↦ ProverX64V3Clmul.Runtime.wroteAt 5 (8 * i) 8 (.var (100 + i)) w8317.S0.mem) = true := by decide +kernel

theorem ent_known : (List.range 12).all (fun i ↦ decide ((⟨1 + i / 3, 8 * (i % 3), 8, .var (100 + i)⟩ : Write) ∈ c8317W.words)) = true := by decide +kernel

theorem start_words : c8263.words.all (fun w ↦ decide (w.r = 0) && decide (w.off + 8 ≤ 74480) && decide (w.n = 8)) = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start
