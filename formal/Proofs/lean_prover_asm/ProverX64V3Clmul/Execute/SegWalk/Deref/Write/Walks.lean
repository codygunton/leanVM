module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: the walks before the put

One walk per cut (`Write.Cuts`); the edges' checks are here (`decide +kernel`):

- `wE` (`ent`): the mode's dispatch: `Pc`'s and `Fp`'s `k` covered (`pcCov`, `fpCov`), not covered
  (`abandoned` set, `1` in R13: `pcOut`, `fpOut`), `Cell` (`cellEnt`); the two leaves to `pcPow`,
  `fpPow` take the cover test both ways;
- `wPC`, `wFC` (`pcCov`, `fpCov`): the cache's insert of `g^k` (RSI the product, EDX `k`);
- `wPI`, `wFI` (`pcIns`, `fpIns`): the cover test again, to the product (`pcPow`, `fpPow`), or (its
  other way, never taken) `abandoned`;
- `wPP`, `wFP` (`pcPow`, `fpPow`): `g^k` into R13, to `put`'s entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [pcCov.i, fpCov.i, cellEnt.i, pcPow.i, fpPow.i, pcOut.i, fpOut.i]
  ent.i ent.S

sym_walk wPC := run code jt [pcIns.i] pcCov.i pcCov.S

sym_walk wPI := run code jt [pcPow.i, pcOut.i] pcIns.i pcIns.S

sym_walk wPP := run code jt [pcOut.i] pcPow.i pcPow.S

sym_walk wFC := run code jt [fpIns.i] fpCov.i fpCov.S

sym_walk wFI := run code jt [fpPow.i, fpOut.i] fpIns.i fpIns.S

sym_walk wFP := run code jt [fpOut.i] fpPow.i fpPow.S

@[expose] public section

/-- The dispatch's write: `a3`'s copy at `24(%rsp)`. -/
def lim24 : List (Nat × Nat × Nat) := [(0, 32, 40)]

/-- The flag `abandoned`. -/
def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]

/-- The insert's call: the return slot; the segment. -/
def limIns : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climIns : List (Nat × Nat × Nat) := [(1, 0, 272)]
/-- The insert's memory result: the g-power table's pointer at `184` of the segment (ghost 62). -/
def resIns : List (Nat × Nat × Nat) := [(1, 184, 62)]

/-- The product, `g^k`: the stride (region 4) times the first power (region 5). -/
def powT : Sym := ProverX64V3Clmul.Field.Inv.mulT (.load 4 0 8) (.load 5 0 8)

/-- The new ghost at `put`'s entry: `g^k`'s lane. -/
def σOut (v : Sym) : List (Nat × Sym) := [(61, v)]

end

public section

/-! ## `Pc` -/

theorem ok_EPc : edgeOk2 (σCov kHiPc kLoPc) ent pcCov 4 wE.S6 lim24 = true ∧
    (ent.dirty ++ lim24).all (covered (σCov kHiPc kLoPc) [] ent pcCov) = true := by decide +kernel

theorem ok_EPcOut : edgeOk2 (σOut (.lit 1)) ent pcOut 4 wE.S4 (limAb ++ lim24) = true ∧
    (ent.dirty ++ (limAb ++ lim24)).all (covered (σOut (.lit 1)) [] ent pcOut) = true ∧
    findWrite 1 264 wE.S4.mem = some (.lit 1, 0) := by decide +kernel

theorem ok_PC : callOk2 [] [] resIns pcCov pcIns pcIns.rs.length wPC.S0 limIns climIns [] = true ∧
    writesWithin wPC.S0 limIns = true ∧
    (pcCov.dirty ++ limIns ++ climIns).all (covered [] (exOf [] resIns) pcCov pcIns) = true ∧
    wPC.S0.reg .rsp = some (.ptr 0 0) ∧ wPC.S0.reg .rdi = some (.ptr 1 192) ∧
    wPC.S0.reg .rdx = some (.un .trunc .W32 (.var 52)) ∧ wPC.S0.reg .rsi = some powT := by
  decide +kernel

theorem ok_PI : edgeOk2 (σCov kHiPc kLoPc' (.var 62)) pcIns pcPow 4 wPI.S0 [] = true ∧
    pcIns.dirty.all (covered (σCov kHiPc kLoPc' (.var 62)) [] pcIns pcPow) = true := by decide +kernel

theorem ok_PP : edgeOk2 (σOut powT) pcPow pcOut 4 wPP.S0 [] = true ∧
    pcPow.dirty.all (covered (σOut powT) [] pcPow pcOut) = true ∧
    wPP.S0.reg .r13 = some powT := by decide +kernel

/-! ## `Fp` -/

theorem ok_EFp : edgeOk2 (σCov kHiFp kLoFp) ent fpCov 4 wE.S2 lim24 = true ∧
    (ent.dirty ++ lim24).all (covered (σCov kHiFp kLoFp) [] ent fpCov) = true := by decide +kernel

theorem ok_EFpOut : edgeOk2 (σOut (.lit 1)) ent fpOut 4 wE.S0 (limAb ++ lim24) = true ∧
    (ent.dirty ++ (limAb ++ lim24)).all (covered (σOut (.lit 1)) [] ent fpOut) = true ∧
    findWrite 1 264 wE.S0.mem = some (.lit 1, 0) := by decide +kernel

theorem ok_FC : callOk2 [] [] resIns fpCov fpIns fpIns.rs.length wFC.S0 limIns climIns [] = true ∧
    writesWithin wFC.S0 limIns = true ∧
    (fpCov.dirty ++ limIns ++ climIns).all (covered [] (exOf [] resIns) fpCov fpIns) = true ∧
    wFC.S0.reg .rsp = some (.ptr 0 0) ∧ wFC.S0.reg .rdi = some (.ptr 1 192) ∧
    wFC.S0.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 53)) ∧ wFC.S0.reg .rsi = some powT := by
  decide +kernel

theorem ok_FI : edgeOk2 (σCov kHiFp kLoFp (.var 62)) fpIns fpPow 4 wFI.S0 [] = true ∧
    fpIns.dirty.all (covered (σCov kHiFp kLoFp (.var 62)) [] fpIns fpPow) = true := by decide +kernel

theorem ok_FP : edgeOk2 (σOut powT) fpPow fpOut 4 wFP.S0 [] = true ∧
    fpPow.dirty.all (covered (σOut powT) [] fpPow fpOut) = true ∧
    wFP.S0.reg .r13 = some powT := by decide +kernel

/-! ## `Cell` -/

theorem ok_ECell : edgeOk2 [] ent cellEnt 4 wE.S3 lim24 = true ∧
    (ent.dirty ++ lim24).all (covered [] [] ent cellEnt) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
