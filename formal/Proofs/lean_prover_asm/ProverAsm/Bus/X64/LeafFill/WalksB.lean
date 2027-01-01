module

public import ProverAsm.Bus.X64.LeafFill.Edges
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LeafFill.Edges
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill

/-!
# `LeafBlock::fill`: the walks and their edges, the coefficients and a term's source

A walk from each cut (`w…`), and the checks of its leaves' edges (`e…`) and values (`v…`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.LeafBlockFill (code)

set_option Elab.async false

sym_walk wAm := run code jt cuts am.i am.S
sym_walk wCo2 := run code jt cuts co2.i co2.S
sym_walk wCo1 := run code jt cuts co1.i co1.S
sym_walk_shared wCd := run code jt cuts cd.i cd.S
sym_walk wLq := run code jt cuts lq.i lq.S
sym_walk wLt := run code jt cuts lt.i lt.S
sym_walk_shared wLp := run code jt cuts lp.i lp.S
sym_walk wLc := run code jt cuts lc.i lc.S

public section

theorem eAm2 : eOk (sAm2) am co2 [.rd, .heap] 8 [alignFact 9 32] wAm.S3 [] = true := by decide +kernel
theorem eAm1 : eOk (sAm1) am co1 [.rd, .heap] 8 [alignFact 9 32] wAm.S4 [] = true := by decide +kernel
theorem eCo22 : eOk (sCo22) co2 co2 [.rd, .heap] 8 [alignFact 9 32] wCo2.S0 [(9, 0, 192)] = true := by decide +kernel
theorem eCo2D : eOk ([]) co2 cd [] 8 [] wCo2.S1 [(9, 0, 192)] = true := by decide +kernel
theorem eCo21 : eOk (sCo21) co2 co1 [.rd, .heap] 8 [alignFact 9 32] wCo2.S1 [(9, 0, 192)] = true := by decide +kernel
theorem eCo1 : eOk ([]) co1 cd [] 8 [] wCo1.S0 [(9, 0, 96)] = true := by decide +kernel
theorem eCdF : eOk (sK) cd fr [] 8 [] wCd.S0 [] = true := by decide +kernel
theorem eCdL : eOk (sCdL) cd lq [.out] 8 [] wCd.S1 [] = true := by decide +kernel
theorem eLqE : eOk (sZ) lq le [.out] 9 [] wLq.S0 [] = true := by decide +kernel
theorem eLqT : eOk (sLqT) lq lt [.out, .rd, .heap] 9 [alignFact 10 32] wLq.S2 [] = true := by decide +kernel
theorem eLtC : eOk (sLtC) lt lc [.out, .rd, .rd] 9 [] wLt.S0 [] = true := by decide +kernel
theorem eLtK : eOk (sLtK) lt lk [.out] 9 [] wLt.S1 [] = true := by decide +kernel
theorem eLtP : eOk (sLtP) lt lp [.out, .rd, .rd, .rd, .rd, .rd] 10 [] wLt.S0 [] = true := by decide +kernel
theorem eLpK : eOk (sLpK wLp.S3) lp lk [.out] 9 [] wLp.S3 [] = true := by decide +kernel
theorem eLcK : eOk (sLcK) lc lk [.out] 9 [] wLc.S2 [] = true := by decide +kernel
theorem rAm : wAm.S0.reg .rdi = some (.lit 32) ∧ wAm.S1.reg .rdi = some (.lit 32) := by decide +kernel
theorem vCo2 : copyOk wCo2.S0 2 = true := by decide +kernel
theorem vCo2' : copyOk wCo2.S1 2 = true := by decide +kernel
theorem vCo1 : copyOk wCo1.S0 1 = true := by decide +kernel
theorem vLp : prodOk wLp.S3 .mm15 (fun j ↦ .load 12 (8 * j) 8) (fun j ↦ .load 13 (8 * j) 8) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LeafFill
