module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.CutsP
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit.Call
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.CutsP
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04

/-!
# `quicksort`'s walks: the partitions and the recursion

Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.FieldKClosure04

set_option Elab.async false

@[expose] public section

sym_walk wEP := run code (jumpTable code) cutsP entry.i entry.S

sym_walk wLp := run code (jumpTable code) cutsP lp.i lp.S

sym_walk wDr := run code (jumpTable code) cutsP dr.i dr.S

sym_walk wDc := run code (jumpTable code) cutsP dc.i dc.S

sym_walk wMd := run code (jumpTable code) cutsP md.i md.S

sym_walk wM3 := run code (jumpTable code) cutsP m3.i m3.S

sym_walk wPk := run code (jumpTable code) cutsP pk.i pk.S

sym_walk wAn := run code (jumpTable code) cutsP an.i an.S

sym_walk wP0 := run code (jumpTable code) cutsP p0.i p0.S

sym_walk wPs1 := run code (jumpTable code) cutsP ps1.i ps1.S

sym_walk wPi1 := run code (jumpTable code) cutsP pi1.i pi1.S

sym_walk wS1 := run code (jumpTable code) cutsP s1.i s1.S

sym_walk wJ1 := run code (jumpTable code) cutsP j1.i j1.S

sym_walk wPv1 := run code (jumpTable code) cutsP pv1.i pv1.S

sym_walk wCl1 := run code (jumpTable code) cutsP cl1.i cl1.S

sym_walk wRc1 := run code (jumpTable code) cutsP rc1.i rc1.S

sym_walk wRo1 := run code (jumpTable code) cutsP ro1.i ro1.S

sym_walk wRd1 := run code (jumpTable code) cutsP rd1.i rd1.S

sym_walk wRq := run code (jumpTable code) cutsP rq.i rq.S

sym_walk wE0 := run code (jumpTable code) cutsP e0.i e0.S

sym_walk wPs2 := run code (jumpTable code) cutsP ps2.i ps2.S

sym_walk wPi2 := run code (jumpTable code) cutsP pi2.i pi2.S

sym_walk wS2 := run code (jumpTable code) cutsP s2.i s2.S

sym_walk wJ2 := run code (jumpTable code) cutsP j2.i j2.S

sym_walk wPv2 := run code (jumpTable code) cutsP pv2.i pv2.S

sym_walk wCl2 := run code (jumpTable code) cutsP cl2.i cl2.S

sym_walk wRc2 := run code (jumpTable code) cutsP rc2.i rc2.S

sym_walk wRo2 := run code (jumpTable code) cutsP ro2.i ro2.S

sym_walk wRd2 := run code (jumpTable code) cutsP rd2.i rd2.S

/-- The median's edge: the pivot is the leaf's R12. -/
def σMp : List (Nat × Sym) := [(27, (wMd.S0.reg .r12).getD (.lit 0))]

theorem okELp : edgeOkF 18 σE entry lp 2 wEP.S0 (Kit.writable F entry) = true := by
  decide +kernel

theorem okESs : edgeOkF 18 σEs entry ss 2 wEP.S1 (Kit.writable F entry) = true := by
  decide +kernel

theorem okLpDr : edgeOkF 18 [] lp dr 2 wLp.S0 (Kit.writable F lp) = true := by
  decide +kernel

theorem okLpM3 : callOk2 [] [] [] lp m3 2 wLp.S1 (Kit.writable F lp) [] [] = true := by
  decide +kernel

theorem okLpMd : edgeOkF 18 σMd lp md 2 wLp.S2 (Kit.writable F lp) = true := by
  decide +kernel

theorem okDrDc : callOk2 [] [] [] dr dc 2 wDr.S0 (Kit.writable F dr) [] [] = true := by
  decide +kernel

theorem okDcX : edgeOkF 18 [] dc x 2 wDc.S0 (Kit.writable F dc) = true := by
  decide +kernel

theorem okMdPk : edgeOkF 18 σMp md pk 2 wMd.S0 (Kit.writable F md) = true := by
  decide +kernel

theorem okM3Pk : edgeOkF 18 σM3 m3 pk 2 wM3.S0 (Kit.writable F m3) = true := by
  decide +kernel

theorem okPkP0 : edgeOkF 18 σPk pk p0 2 wPk.S0 (Kit.writable F pk) = true := by
  decide +kernel

theorem okPkAn : edgeOkF 18 σPk pk an 2 wPk.S0 (Kit.writable F pk) = true := by
  decide +kernel

theorem okAnE0 : edgeOkF 18 [] an e0 2 wAn.S0 (Kit.writable F an) = true := by
  decide +kernel

theorem okAnP0 : edgeOkF 18 [] an p0 2 wAn.S0 (Kit.writable F an) = true := by
  decide +kernel

theorem okP0Ps : edgeOkF 18 σS0 p0 ps1 2 wP0.S1 (Kit.writable F p0) = true := by
  decide +kernel

theorem okPsJ1 : edgeOkF 18 [] ps1 j1 2 wPs1.S0 (Kit.writable F ps1) = true := by
  decide +kernel

theorem okPsPi1 : edgeOkF 18 σSg ps1 pi1 2 wPs1.S0 (Kit.writable F ps1) = true := by
  decide +kernel

theorem okPiS1 : edgeOkF 18 (σSt bas1) pi1 s1 2 wPi1.S0 (Kit.writable F pi1) = true := by
  decide +kernel

theorem okS1Pi : edgeOkF 18 σN1 s1 pi1 2 wS1.S0 (Kit.writable F s1) = true := by
  decide +kernel

theorem okS1J : edgeOkF 18 σN1 s1 j1 2 wS1.S0 (Kit.writable F s1) = true := by
  decide +kernel

theorem okJ1Cl : callOk2 σCl [] [] j1 cl1 2 wJ1.S0 (Kit.writable F j1) [] [] = true := by
  decide +kernel

theorem okJ1Pv : edgeOkF 18 σPv1 j1 pv1 2 wJ1.S1 (Kit.writable F j1) = true := by
  decide +kernel

theorem okPv1 : edgeOkF 18 σPn1 pv1 ps1 2 wPv1.S0 (Kit.writable F pv1) = true := by
  decide +kernel

theorem okCl1Rd : edgeOkF 18 σRd1 cl1 rd1 2 wCl1.S0 (Kit.writable F cl1) = true := by
  decide +kernel

theorem okCl1Rc : edgeOkF 18 σRc1 cl1 rc1 2 wCl1.S1 (Kit.writable F cl1) = true := by
  decide +kernel

theorem okCl1Ro : edgeOkF 18 σRo1 cl1 ro1 2 wCl1.S2 (Kit.writable F cl1) = true := by
  decide +kernel

theorem okRc1 : edgeOkF 18 σRcN rc1 rc1 2 wRc1.S0 (Kit.writable F rc1) = true := by
  decide +kernel

theorem okRc1Rd : edgeOkF 18 [] rc1 rd1 2 wRc1.S1 (Kit.writable F rc1) = true := by
  decide +kernel

theorem okRc1Ro : edgeOkF 18 σRcO rc1 ro1 2 wRc1.S1 (Kit.writable F rc1) = true := by
  decide +kernel

theorem okRo1 : edgeOkF 18 [] ro1 rd1 2 wRo1.S0 (Kit.writable F ro1) = true := by
  decide +kernel

theorem okRd1E0 : edgeOkF 18 [] rd1 e0 2 wRd1.S0 (Kit.writable F rd1) = true := by
  decide +kernel

theorem okRd1Rq : callOk2 σRq [] [] rd1 rq 2 wRd1.S2 (Kit.writable F rd1) [] [] = true := by
  decide +kernel

theorem okRqLp : edgeOkF 18 σRqN rq lp 2 wRq.S0 (Kit.writable F rq) = true := by
  decide +kernel

theorem okRqSs : edgeOkF 18 σRqN rq ss 2 wRq.S1 (Kit.writable F rq) = true := by
  decide +kernel

theorem okE0Ps : edgeOkF 18 σS0 e0 ps2 2 wE0.S1 (Kit.writable F e0) = true := by
  decide +kernel

theorem okPsJ2 : edgeOkF 18 [] ps2 j2 2 wPs2.S0 (Kit.writable F ps2) = true := by
  decide +kernel

theorem okPsPi2 : edgeOkF 18 σSg ps2 pi2 2 wPs2.S0 (Kit.writable F ps2) = true := by
  decide +kernel

theorem okPiS2 : edgeOkF 18 (σSt bas2) pi2 s2 2 wPi2.S0 (Kit.writable F pi2) = true := by
  decide +kernel

theorem okS2Pi : edgeOkF 18 σN2 s2 pi2 2 wS2.S0 (Kit.writable F s2) = true := by
  decide +kernel

theorem okS2J : edgeOkF 18 σN2 s2 j2 2 wS2.S0 (Kit.writable F s2) = true := by
  decide +kernel

theorem okJ2Cl : callOk2 σCl [] [] j2 cl2 2 wJ2.S0 (Kit.writable F j2) [] [] = true := by
  decide +kernel

theorem okJ2Pv : edgeOkF 18 σPv2 j2 pv2 2 wJ2.S1 (Kit.writable F j2) = true := by
  decide +kernel

theorem okPv2 : edgeOkF 18 σPn2 pv2 ps2 2 wPv2.S0 (Kit.writable F pv2) = true := by
  decide +kernel

theorem okCl2X : edgeOkF 18 [] cl2 x 2 wCl2.S0 (Kit.writable F cl2) = true := by
  decide +kernel

theorem okCl2Rc : edgeOkF 18 σRc2 cl2 rc2 2 wCl2.S1 (Kit.writable F cl2) = true := by
  decide +kernel

theorem okCl2Ro : edgeOkF 18 σRo2 cl2 ro2 2 wCl2.S2 (Kit.writable F cl2) = true := by
  decide +kernel

theorem okRc2 : edgeOkF 18 σRcN rc2 rc2 2 wRc2.S0 (Kit.writable F rc2) = true := by
  decide +kernel

theorem okRc2Rd : edgeOkF 18 [] rc2 rd2 2 wRc2.S1 (Kit.writable F rc2) = true := by
  decide +kernel

theorem okRc2Ro : edgeOkF 18 σRcO rc2 ro2 2 wRc2.S1 (Kit.writable F rc2) = true := by
  decide +kernel

theorem okRo2 : edgeOkF 18 [] ro2 rd2 2 wRo2.S0 (Kit.writable F ro2) = true := by
  decide +kernel

theorem okRd2Lp : edgeOkF 18 σRdN rd2 lp 2 wRd2.S1 (Kit.writable F rd2) = true := by
  decide +kernel

theorem okRd2Ss : edgeOkF 18 σRdS rd2 ss 2 wRd2.S2 (Kit.writable F rd2) = true := by
  decide +kernel

/-! ## What the leaves write -/

/-- The leaves that write only the frame. -/
theorem fr_EP0 : writesWithin wEP.S0 limF = true := by decide +kernel
theorem fr_EP1 : writesWithin wEP.S1 limF = true := by decide +kernel
theorem fr_Lp0 : writesWithin wLp.S0 limF = true := by decide +kernel
theorem fr_Lp2 : writesWithin wLp.S2 limF = true := by decide +kernel
theorem fr_Md0 : writesWithin wMd.S0 limF = true := by decide +kernel
theorem fr_M30 : writesWithin wM3.S0 limF = true := by decide +kernel
theorem fr_Pk0 : writesWithin wPk.S0 limF = true := by decide +kernel
theorem fr_An0 : writesWithin wAn.S0 limF = true := by decide +kernel
theorem fr_P01 : writesWithin wP0.S1 limF = true := by decide +kernel
theorem fr_Ps10 : writesWithin wPs1.S0 limF = true := by decide +kernel
theorem fr_Pi10 : writesWithin wPi1.S0 limF = true := by decide +kernel
theorem fr_J10 : writesWithin wJ1.S0 limF = true := by decide +kernel
theorem fr_J11 : writesWithin wJ1.S1 limF = true := by decide +kernel
theorem fr_Cl10 : writesWithin wCl1.S0 limF = true := by decide +kernel
theorem fr_Cl11 : writesWithin wCl1.S1 limF = true := by decide +kernel
theorem fr_Cl12 : writesWithin wCl1.S2 limF = true := by decide +kernel
theorem fr_Rd10 : writesWithin wRd1.S0 limF = true := by decide +kernel
theorem fr_Rd12 : writesWithin wRd1.S2 limF = true := by decide +kernel
theorem fr_Rq0 : writesWithin wRq.S0 limF = true := by decide +kernel
theorem fr_Rq1 : writesWithin wRq.S1 limF = true := by decide +kernel
theorem fr_E01 : writesWithin wE0.S1 limF = true := by decide +kernel
theorem fr_Ps20 : writesWithin wPs2.S0 limF = true := by decide +kernel
theorem fr_Pi20 : writesWithin wPi2.S0 limF = true := by decide +kernel
theorem fr_J20 : writesWithin wJ2.S0 limF = true := by decide +kernel
theorem fr_J21 : writesWithin wJ2.S1 limF = true := by decide +kernel
theorem fr_Cl20 : writesWithin wCl2.S0 limF = true := by decide +kernel
theorem fr_Cl21 : writesWithin wCl2.S1 limF = true := by decide +kernel
theorem fr_Cl22 : writesWithin wCl2.S2 limF = true := by decide +kernel
theorem fr_Rd21 : writesWithin wRd2.S1 limF = true := by decide +kernel
theorem fr_Rd22 : writesWithin wRd2.S2 limF = true := by decide +kernel

/-- The stores of one entry. -/
theorem st_S10 : writesWithin wS1.S0 lim3 = true ∧ EntFrom 3 0 2 wS1.S0 = true := by decide +kernel
theorem st_Pv10 : writesWithin wPv1.S0 lim3 = true ∧ EntFrom 3 0 2 wPv1.S0 = true := by decide +kernel
theorem st_Ro10 : writesWithin wRo1.S0 lim3 = true ∧ EntFrom 3 0 2 wRo1.S0 = true := by decide +kernel
theorem st_S20 : writesWithin wS2.S0 lim3 = true ∧ EntFrom 3 0 2 wS2.S0 = true := by decide +kernel
theorem st_Pv20 : writesWithin wPv2.S0 lim3 = true ∧ EntFrom 3 0 2 wPv2.S0 = true := by decide +kernel
theorem st_Ro20 : writesWithin wRo2.S0 lim3 = true ∧ EntFrom 3 0 2 wRo2.S0 = true := by decide +kernel

/-- The copies of two entries. -/
theorem st_Rc10 : writesWithin wRc1.S0 lim4 = true ∧ EntFrom 4 0 2 wRc1.S0 = true ∧
    EntFrom 4 32 3 wRc1.S0 = true := by decide +kernel
theorem st_Rc11 : writesWithin wRc1.S1 lim4 = true ∧ EntFrom 4 0 2 wRc1.S1 = true ∧
    EntFrom 4 32 3 wRc1.S1 = true := by decide +kernel
theorem st_Rc20 : writesWithin wRc2.S0 lim4 = true ∧ EntFrom 4 0 2 wRc2.S0 = true ∧
    EntFrom 4 32 3 wRc2.S0 = true := by decide +kernel
theorem st_Rc21 : writesWithin wRc2.S1 lim4 = true ∧ EntFrom 4 0 2 wRc2.S1 = true ∧
    EntFrom 4 32 3 wRc2.S1 = true := by decide +kernel

/-! ## The calls' arguments and the comparisons -/

/-- `median3_rec`'s arguments. -/
theorem wLp_call : wLp.S1.reg .rsp = some (.ptr 0 0) ∧ wLp.S1.reg .rdi = some (.var 20) ∧
    wLp.S1.reg .rsi = some cB ∧ wLp.S1.reg .rdx = some cC ∧ wLp.S1.reg .rcx = some q8 := by
  decide +kernel

/-- Eager `drift::sort`'s. -/
theorem wDr_call : wDr.S0.reg .rsp = some (.ptr 0 0) ∧ wDr.S0.reg .rdi = some (.var 20) ∧
    wDr.S0.reg .rsi = some (.var 21) ∧ wDr.S0.reg .rdx = some (.var 3) ∧ wDr.S0.reg .rcx = some (.var 2) ∧
    wDr.S0.reg .r8 = some (.lit 1) := by
  decide +kernel

/-- The left parts' `memcpy`s'. -/
theorem wJ1_call : wJ1.S0.reg .rsp = some (.ptr 0 0) ∧ wJ1.S0.reg .rdi = some (.var 20) ∧
    wJ1.S0.reg .rsi = some (.var 3) ∧ wJ1.S0.reg .rdx = some (shl5 (.var 32)) := by
  decide +kernel

theorem wJ2_call : wJ2.S0.reg .rsp = some (.ptr 0 0) ∧ wJ2.S0.reg .rdi = some (.var 20) ∧
    wJ2.S0.reg .rsi = some (.var 3) ∧ wJ2.S0.reg .rdx = some (shl5 (.var 32)) := by
  decide +kernel

/-- The recursive call's: the right part, the whole scratch, the limit, the pivot's copy in the frame as
the ancestor. -/
theorem wRd1_call : wRd1.S2.reg .rsp = some (.ptr 0 0) ∧ wRd1.S2.reg .rdi = some (add64 (.var 20) (.var 38)) ∧
    wRd1.S2.reg .rsi = some (.var 45) ∧ wRd1.S2.reg .rdx = some (.var 3) ∧ wRd1.S2.reg .rcx = some (.var 2) ∧
    wRd1.S2.reg .r8 = some limS ∧ wRd1.S2.reg .r9 = some (.ptr 0 56) := by
  decide +kernel

/-- A choice among the ghosts `js`. -/
def pickV (js : List Nat) : Sym → Bool
  | .var j => js.contains j
  | .ite _ a b => pickV js a && pickV js b
  | _ => false

/-- The median is one of the three entries' addresses. -/
theorem wMd_pick : pickV [20, 25, 26] ((wMd.S0.reg .r12).getD (.lit 0)) = true := by
  decide +kernel

/-- The carry at the store: the comparison's. -/
theorem wPi_cf : wPi1.S0.flags.cf = some (.cmp .ult .W64 (.load 2 24 8) (.load 3 24 8)) ∧
    wPi2.S0.flags.cf = some (.cmp .ult .W64 (.load 3 24 8) (.load 2 24 8)) := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
