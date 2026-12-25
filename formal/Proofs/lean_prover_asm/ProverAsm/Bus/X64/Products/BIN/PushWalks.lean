module

public import ProverAsm.Bus.X64.Products.BIN.Walks
public meta import ProverAsm.Bus.X64.Products.BIN.Walks

/-!
# `gkr::prove_products_with`: the binary layer's six pushes' walks and their edges

From `BIN.t2x` (tree 2's nodes copied) the code adds the six nodes as `R` adds the roots: per push
`j` (`BIN.P j`), the lane store `lnC` (its walk run with the count `c` a literal, `R.lnS`: the node's
limbs, ghosts `160 + 3 j` on, at lane `4 c`, `R.LnOk`), `do_reserve_and_handle` back at `rvC`, the
push at `hdC` (`R.PushedAt`), the count's load after it at `pdC`, and from there the next lane store or
`duplex` back at the next push's `dxC`; after the last push the challenge's draw (`chl`, grounded or
by `duplex`, its 24 bytes at 672).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

namespace BIN


sym_walk wkT2x := run code jumpTargets BIN.stops t2x.i t2x.S
sym_walk wkDx0 := run code jumpTargets BIN.stops (P 0).dxC.i (P 0).dxC.S
sym_walk wkLn00 := run code jumpTargets BIN.stops (P 0).lnC.i (R.lnS (P 0).lnC 0)
sym_walk wkLn01 := run code jumpTargets BIN.stops (P 0).lnC.i (R.lnS (P 0).lnC 1)
sym_walk wkLn02 := run code jumpTargets BIN.stops (P 0).lnC.i (R.lnS (P 0).lnC 2)
sym_walk wkLn03 := run code jumpTargets BIN.stops (P 0).lnC.i (R.lnS (P 0).lnC 3)
sym_walk wkRv0 := run code jumpTargets BIN.stops (P 0).rvC.i (P 0).rvC.S
sym_walk wkPh0 := run code jumpTargets BIN.stops (P 0).hdC.i (P 0).hdC.S
sym_walk wkPd0 := run code jumpTargets BIN.stops (P 0).pdC.i (P 0).pdC.S
sym_walk wkDx1 := run code jumpTargets BIN.stops (P 1).dxC.i (P 1).dxC.S
sym_walk wkLn10 := run code jumpTargets BIN.stops (P 1).lnC.i (R.lnS (P 1).lnC 0)
sym_walk wkLn11 := run code jumpTargets BIN.stops (P 1).lnC.i (R.lnS (P 1).lnC 1)
sym_walk wkLn12 := run code jumpTargets BIN.stops (P 1).lnC.i (R.lnS (P 1).lnC 2)
sym_walk wkLn13 := run code jumpTargets BIN.stops (P 1).lnC.i (R.lnS (P 1).lnC 3)
sym_walk wkRv1 := run code jumpTargets BIN.stops (P 1).rvC.i (P 1).rvC.S
sym_walk wkPh1 := run code jumpTargets BIN.stops (P 1).hdC.i (P 1).hdC.S
sym_walk wkPd1 := run code jumpTargets BIN.stops (P 1).pdC.i (P 1).pdC.S
sym_walk wkDx2 := run code jumpTargets BIN.stops (P 2).dxC.i (P 2).dxC.S
sym_walk wkLn20 := run code jumpTargets BIN.stops (P 2).lnC.i (R.lnS (P 2).lnC 0)
sym_walk wkLn21 := run code jumpTargets BIN.stops (P 2).lnC.i (R.lnS (P 2).lnC 1)
sym_walk wkLn22 := run code jumpTargets BIN.stops (P 2).lnC.i (R.lnS (P 2).lnC 2)
sym_walk wkLn23 := run code jumpTargets BIN.stops (P 2).lnC.i (R.lnS (P 2).lnC 3)
sym_walk wkRv2 := run code jumpTargets BIN.stops (P 2).rvC.i (P 2).rvC.S
sym_walk wkPh2 := run code jumpTargets BIN.stops (P 2).hdC.i (P 2).hdC.S
sym_walk wkPd2 := run code jumpTargets BIN.stops (P 2).pdC.i (P 2).pdC.S
sym_walk wkDx3 := run code jumpTargets BIN.stops (P 3).dxC.i (P 3).dxC.S
sym_walk wkLn30 := run code jumpTargets BIN.stops (P 3).lnC.i (R.lnS (P 3).lnC 0)
sym_walk wkLn31 := run code jumpTargets BIN.stops (P 3).lnC.i (R.lnS (P 3).lnC 1)
sym_walk wkLn32 := run code jumpTargets BIN.stops (P 3).lnC.i (R.lnS (P 3).lnC 2)
sym_walk wkLn33 := run code jumpTargets BIN.stops (P 3).lnC.i (R.lnS (P 3).lnC 3)
sym_walk wkRv3 := run code jumpTargets BIN.stops (P 3).rvC.i (P 3).rvC.S
sym_walk wkPh3 := run code jumpTargets BIN.stops (P 3).hdC.i (P 3).hdC.S
sym_walk wkPd3 := run code jumpTargets BIN.stops (P 3).pdC.i (P 3).pdC.S
sym_walk wkDx4 := run code jumpTargets BIN.stops (P 4).dxC.i (P 4).dxC.S
sym_walk wkLn40 := run code jumpTargets BIN.stops (P 4).lnC.i (R.lnS (P 4).lnC 0)
sym_walk wkLn41 := run code jumpTargets BIN.stops (P 4).lnC.i (R.lnS (P 4).lnC 1)
sym_walk wkLn42 := run code jumpTargets BIN.stops (P 4).lnC.i (R.lnS (P 4).lnC 2)
sym_walk wkLn43 := run code jumpTargets BIN.stops (P 4).lnC.i (R.lnS (P 4).lnC 3)
sym_walk wkRv4 := run code jumpTargets BIN.stops (P 4).rvC.i (P 4).rvC.S
sym_walk wkPh4 := run code jumpTargets BIN.stops (P 4).hdC.i (P 4).hdC.S
sym_walk wkPd4 := run code jumpTargets BIN.stops (P 4).pdC.i (P 4).pdC.S
sym_walk wkDx5 := run code jumpTargets BIN.stops (P 5).dxC.i (P 5).dxC.S
sym_walk wkLn50 := run code jumpTargets BIN.stops (P 5).lnC.i (R.lnS (P 5).lnC 0)
sym_walk wkLn51 := run code jumpTargets BIN.stops (P 5).lnC.i (R.lnS (P 5).lnC 1)
sym_walk wkLn52 := run code jumpTargets BIN.stops (P 5).lnC.i (R.lnS (P 5).lnC 2)
sym_walk wkLn53 := run code jumpTargets BIN.stops (P 5).lnC.i (R.lnS (P 5).lnC 3)
sym_walk wkRv5 := run code jumpTargets BIN.stops (P 5).rvC.i (P 5).rvC.S
sym_walk wkPh5 := run code jumpTargets BIN.stops (P 5).hdC.i (P 5).hdC.S
sym_walk wkPd5 := run code jumpTargets BIN.stops (P 5).pdC.i (P 5).pdC.S

@[expose] public section

/-- The count's load (`232(ps)`), ghost 144. -/
abbrev cntS : List (Nat × Sym) := [(144, R.ldp 232)]

/-- **A count's load after a push or `t2x`** (`A`): the next lane store `Ln` (leaf `S0`, writing the
stack) and the call of `duplex(672(%rsp), ps)` back at `Dx` (leaf `S1`, writing the stack). -/
def CntOk (A Ln Dx : Cut2) (S0 S1 : SState) : Prop :=
  edgeOk2 cntS A Ln 26 S0 R.lims = true ∧ writesWithin S0 R.stk = true ∧
    callOk2 [] [] [] A Dx 26 S1 R.lims R.duplexLim [] = true ∧ writesWithin S1 R.stk = true ∧
    writesWithin S1 R.lnLim = true ∧ S1.reg .rsp = some (.ptr 8 (-8)) ∧ S1.reg .rdi = some (.ptr 8 672) ∧
    S1.reg .rsi = some (.var 3)

/-- **A push** `j`'s checks: after `duplex` the lane store (`dx`), the lane store with each count `c`
(`ln c`), after `do_reserve_and_handle` the push (`rv`), the push to the count's load (`ph`). -/
structure PushOk (j : Nat) (dx rv ph : SState) (ln : Nat → SState × SState) : Prop where
  dx : edgeOk2 cntS (P j).dxC (P j).lnC 26 dx R.lims = true ∧ writesWithin dx R.stk = true
  ln : ∀ c < 4, R.LnOk (P j).lnC (P j).rvC (P j).hdC (ln c).1 (ln c).2 (160 + 3 * j) c 146 ∧ R.LnCall (ln c).1
  rv : writesWithin rv R.stk = true ∧ writesWithin rv R.lnLim = true ∧
    edgeOk2 (R.pushσ 146) (P j).rvC (P j).hdC 26 rv R.lims = true
  ph : R.PushedAt ph (160 + 3 * j) ∧ writesWithin ph R.pushLim = true ∧ edgeOk2 [] (P j).hdC (P j).pdC 26 ph R.lims = true

end

public section

theorem pushOk0 : PushOk 0 wkDx0.S0 wkRv0.S0 wkPh0.S1
    (fun c => match c with | 0 => (wkLn00.S0, wkLn00.S1) | 1 => (wkLn01.S0, wkLn01.S1) | 2 => (wkLn02.S0, wkLn02.S1) | _ => (wkLn03.S0, wkLn03.S1)) := by
  refine ⟨by decide +kernel, fun c hc => ?_, by decide +kernel, by unfold R.PushedAt; decide +kernel⟩
  match c, hc with
  | 0, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 1, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 2, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 3, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel

theorem pushOk1 : PushOk 1 wkDx1.S0 wkRv1.S0 wkPh1.S1
    (fun c => match c with | 0 => (wkLn10.S0, wkLn10.S1) | 1 => (wkLn11.S0, wkLn11.S1) | 2 => (wkLn12.S0, wkLn12.S1) | _ => (wkLn13.S0, wkLn13.S1)) := by
  refine ⟨by decide +kernel, fun c hc => ?_, by decide +kernel, by unfold R.PushedAt; decide +kernel⟩
  match c, hc with
  | 0, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 1, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 2, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 3, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel

theorem pushOk2 : PushOk 2 wkDx2.S0 wkRv2.S0 wkPh2.S1
    (fun c => match c with | 0 => (wkLn20.S0, wkLn20.S1) | 1 => (wkLn21.S0, wkLn21.S1) | 2 => (wkLn22.S0, wkLn22.S1) | _ => (wkLn23.S0, wkLn23.S1)) := by
  refine ⟨by decide +kernel, fun c hc => ?_, by decide +kernel, by unfold R.PushedAt; decide +kernel⟩
  match c, hc with
  | 0, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 1, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 2, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 3, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel

theorem pushOk3 : PushOk 3 wkDx3.S0 wkRv3.S0 wkPh3.S1
    (fun c => match c with | 0 => (wkLn30.S0, wkLn30.S1) | 1 => (wkLn31.S0, wkLn31.S1) | 2 => (wkLn32.S0, wkLn32.S1) | _ => (wkLn33.S0, wkLn33.S1)) := by
  refine ⟨by decide +kernel, fun c hc => ?_, by decide +kernel, by unfold R.PushedAt; decide +kernel⟩
  match c, hc with
  | 0, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 1, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 2, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 3, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel

theorem pushOk4 : PushOk 4 wkDx4.S0 wkRv4.S0 wkPh4.S1
    (fun c => match c with | 0 => (wkLn40.S0, wkLn40.S1) | 1 => (wkLn41.S0, wkLn41.S1) | 2 => (wkLn42.S0, wkLn42.S1) | _ => (wkLn43.S0, wkLn43.S1)) := by
  refine ⟨by decide +kernel, fun c hc => ?_, by decide +kernel, by unfold R.PushedAt; decide +kernel⟩
  match c, hc with
  | 0, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 1, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 2, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 3, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel

theorem pushOk5 : PushOk 5 wkDx5.S0 wkRv5.S0 wkPh5.S0
    (fun c => match c with | 0 => (wkLn50.S0, wkLn50.S1) | 1 => (wkLn51.S0, wkLn51.S1) | 2 => (wkLn52.S0, wkLn52.S1) | _ => (wkLn53.S0, wkLn53.S1)) := by
  refine ⟨by decide +kernel, fun c hc => ?_, by decide +kernel, by unfold R.PushedAt; decide +kernel⟩
  match c, hc with
  | 0, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 1, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 2, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel
  | 3, _ => unfold R.LnOk R.StoredAt R.LnCall; decide +kernel

theorem cntT2x : CntOk t2x (P 0).lnC (P 0).dxC wkT2x.S0 wkT2x.S1 := by unfold CntOk; decide +kernel

theorem cntPd0 : CntOk (P 0).pdC (P 1).lnC (P 1).dxC wkPd0.S0 wkPd0.S1 := by
  unfold CntOk; decide +kernel

theorem cntPd1 : CntOk (P 1).pdC (P 2).lnC (P 2).dxC wkPd1.S0 wkPd1.S1 := by
  unfold CntOk; decide +kernel

theorem cntPd2 : CntOk (P 2).pdC (P 3).lnC (P 3).dxC wkPd2.S0 wkPd2.S1 := by
  unfold CntOk; decide +kernel

theorem cntPd3 : CntOk (P 3).pdC (P 4).lnC (P 4).dxC wkPd3.S0 wkPd3.S1 := by
  unfold CntOk; decide +kernel

theorem cntPd4 : CntOk (P 4).pdC (P 5).lnC (P 5).dxC wkPd4.S0 wkPd4.S1 := by
  unfold CntOk; decide +kernel

/-- After the last push, the challenge: taken grounded (the tag zeroed, its 24 bytes copied from the
ground's value to 672, `S1`) or by `duplex(672(%rsp), ps)` (`S0`). -/
theorem chlPd5 : edgeOk2 (srcσ wkPd5.S1 σChl) (P 5).pdC chl 26 wkPd5.S1 R.lims = true ∧
    writesWithin wkPd5.S1 R.lnLim = true ∧
    (∀ j < 240, findWrite (own 0) j wkPd5.S1.mem = if j < 8 then some (.lit 0, j) else none) ∧
    (∀ j < 240, findWrite (own 0) j wkPd5.S0.mem = if j < 8 then some (.lit 0, j) else none) ∧
    callOk2 [] [] chlM (P 5).pdC chl 26 wkPd5.S0 R.lims R.duplexLim [] = true ∧
    writesWithin wkPd5.S0 R.lnLim = true ∧ wkPd5.S0.reg .rsp = some (.ptr 8 (-8)) ∧
    wkPd5.S0.reg .rdi = some (.ptr 8 672) ∧ wkPd5.S0.reg .rsi = some (.var 3) := by
  decide +kernel

/-- The grounded challenge's ghosts: its limbs, the `ProverState`'s words at 8, 16 and 24. -/
theorem srcChl : srcσ wkPd5.S1 σChl = [(178, .load (own 0) 8 8), (179, .load (own 0) 16 8), (180, .load (own 0) 24 8)] := by
  decide +kernel

end

end BIN

end ProverAsm.Bus.X64.Products
