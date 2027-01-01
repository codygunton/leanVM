module

public import ProverAsm.Runtime.X64.CallRule
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Structure

/-!
# `call_rule`: the calling rule at a call site

`by call_rule hdf` proves `CallRule m` from `hdf : m.df = false`. It searches the hypotheses, inside conjunctions, structures and definitions, for the alignment of RSP at a
function's entry `m0` (`(rspOf m0).toNat % 16 = 8`), and for an equation that puts RSP at `m` a known number of bytes below it. The terms that it makes are `CallRule.of`,
`CallRule.of_sub` and `CallRule.of_frame`, so nothing here is trusted.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

/-- The rule at a call from a frame of `n` bytes, RSP `d` bytes above its base. -/
theorem CallRule.of_frame {m m0 : MachineData} {n d : Nat} (h : (rspOf m0).toNat % 16 = 8)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 n + BitVec.ofNat 64 d) (hn : n % 16 = d % 16) (hd : m.df = false) : CallRule m := by
  refine .of ?_ hd
  have := (rspOf m0).isLt
  rw [hr, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The rule where RSP is the entry's. -/
theorem CallRule.of_same {m m0 : MachineData} (h : (rspOf m0).toNat % 16 = 8) (hr : rspOf m = rspOf m0) (hd : m.df = false) : CallRule m :=
  .of (by rw [hr]; exact h) hd

end

public meta section

open Lean Meta Elab Tactic

/-- What the search found: proofs that RSP is aligned at a state, and equations of 64-bit words that speak of a register. -/
structure CallFacts where
  align : Array (Expr × Expr) := #[]
  rsp : Array (Expr × Expr × Expr) := #[]
  /-- Numbers known to be multiples of 16: a frame's size that is a variable. -/
  mods : Array (Expr × Expr) := #[]

private def stops : List Name := [``LE.le, ``LT.lt, ``Not, ``Ne, ``Or, ``Exists, ``Iff, ``GE.ge, ``GT.gt, ``HEq, ``Membership.mem, ``Dvd.dvd, ``List.Perm, ``List.Pairwise]

/-- Collects the facts in the proof `p` of `ty`. -/
partial def collectCallFacts (p ty : Expr) (fuel : Nat) : StateRefT CallFacts MetaM Unit := do
  let ty ← whnfCore (← instantiateMVars ty)
  match ty.and? with
  | some (a, b) =>
    collectCallFacts (mkApp3 (mkConst ``And.left) a b p) a fuel
    collectCallFacts (mkApp3 (mkConst ``And.right) a b p) b fuel
  | none =>
  match ty.eq? with
  | some (α, l, r) =>
    if α.isConstOf ``Nat then
      if l.isAppOf ``HMod.hMod then
        let m ← mkFreshExprMVar (mkConst ``MachineData)
        let pat ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[← mkAppM ``rspOf #[m]], mkNatLit 16]) (mkNatLit 8)
        if ← isDefEq pat ty then
          let m ← instantiateMVars m
          modify fun s ↦ { s with align := s.align.push (m, p) }
        else
          let n ← mkFreshExprMVar (mkConst ``Nat)
          if ← isDefEq (← mkEq (← mkAppM ``HMod.hMod #[n, mkNatLit 16]) (mkNatLit 0)) ty then
            let n ← instantiateMVars n
            modify fun s ↦ { s with mods := s.mods.push (n, p) }
    else if α.isAppOf ``BitVec && (l.find? fun e ↦ e.isConstOf ``rspOf || e.isConstOf ``Reg64.rsp).isSome then
      modify fun s ↦ { s with rsp := s.rsp.push (l, r, p) }
  | none =>
    if fuel = 0 then return
    let .const n _ := ty.getAppFn | return
    if stops.contains n then return
    if isStructure (← getEnv) n then
      for f in getStructureFields (← getEnv) n do
        let q ← mkProjection p f
        let t ← inferType q
        if ← isProp t then collectCallFacts q t (fuel - 1)
    else if let some ty' ← unfoldDefinition? ty then
      collectCallFacts p ty' (fuel - 1)

private def decideMod' (n d : Expr) : MetaM Expr := do
  let val (e : Expr) : MetaM Expr := do
    match ← getNatValue? (← withAtLeastTransparency .default (whnf e)) with
    | some v => return mkNatLit v
    | none => return e
  let n ← val n
  let d ← val d
  let t ← mkEq (← mkAppM ``HMod.hMod #[n, mkNatLit 16]) (← mkAppM ``HMod.hMod #[d, mkNatLit 16])
  let v ← mkDecideProof t
  unless (← withAtLeastTransparency .default <| whnf (← mkDecide t)).isConstOf ``Bool.true do throwError "not a multiple"
  return v

private def decideMod (mods : Array (Expr × Expr)) (n d : Expr) : MetaM Expr := do
  for (x, p) in mods do
    if ← isDefEq x n then return ← mkAppM ``Eq.trans #[p, ← decideMod' (mkNatLit 0) d]
  decideMod' n d

/-- Definitional equality that says no where Lean runs out of steps. -/
private def same (a b : Expr) : MetaM Bool := tryCatchRuntimeEx (isDefEq a b) fun _ ↦ return false

/-- `t` and what its head unfolds to. -/
private partial def heads (t : Expr) (fuel : Nat := 6) : MetaM (Array Expr) := do
  if fuel = 0 then return #[t]
  match ← unfoldDefinition? t with
  | some t' => return #[t] ++ (← heads (← whnfCore t') (fuel - 1))
  | none => return #[t]

private def nat? : MetaM Expr := mkFreshExprMVar (mkConst ``Nat)

/-- `call_rule hdf` proves `CallRule m` from `hdf : m.df = false`, the alignment at an entry and the equation of RSP at `m`, both found in the hypotheses. -/
elab "call_rule " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  unless ty.isAppOf ``CallRule do throwError "call_rule: the goal is not a `CallRule`"
  let m := ty.appArg!
  let hd ← elabTermEnsuringType e (← mkEq (← mkProjection m `df) (mkConst ``Bool.false))
  let mut s : CallFacts := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      let s0 := s
      s ← tryCatchRuntimeEx (do return (← (collectCallFacts d.toExpr d.type 9).run s0).2 : MetaM CallFacts) fun _ ↦ return s0
  let try? (x : MetaM Expr) : TacticM Bool := do
    let o : Option Expr ← (tryCatchRuntimeEx (observing? (do let v ← x; Meta.check v; pure v)) fun _ ↦ return none : MetaM (Option Expr))
    match o with
    | some v => g.assign (← instantiateMVars v); return true
    | none => return false
  for (m0, ha) in s.align do
    if ← try? (do
      unless ← isDefEq m0 m do throwError ""
      mkAppM ``CallRule.of #[ha, hd]) then return
  let r ← mkAppM ``rspOf #[m]
  for (l, t0, p) in s.rsp do
    unless ← same l r do continue
    for t in ← heads t0 do
      for (m0, ha) in s.align do
        let r0 ← mkAppM ``rspOf #[m0]
        let ofNat (n : Expr) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) n
        if ← try? (do
          let n ← nat?; let d ← nat?
          unless ← isDefEq t (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[r0, ofNat n], ofNat d]) do throwError ""
          let n ← instantiateMVars n; let d ← instantiateMVars d
          mkAppOptM ``CallRule.of_frame #[m, m0, n, d, ha, p, ← decideMod s.mods n d, hd]) then return
        if ← try? (do
          let n ← nat?
          unless ← isDefEq t (← mkAppM ``HSub.hSub #[r0, ofNat n]) do throwError ""
          let n ← instantiateMVars n
          mkAppOptM ``CallRule.of_sub #[m, m0, n, ha, p, ← decideMod s.mods n (mkNatLit 0), hd]) then return
        if ← try? (do
          unless ← isDefEq t r0 do throwError ""
          mkAppOptM ``CallRule.of_same #[m, m0, ha, p, hd]) then return
  let eqs ← s.rsp.filterMapM fun (l, t, _) ↦ do if ← same l r then return some t else return none
  throwError "call_rule: no way from the facts found\nalignment at: {s.align.map (·.1)}\nRSP at the call: {eqs}"

end

/-! The three forms, as call sites have them. -/

private structure Pre (m : MachineData) : Prop where
  a : (rspOf m).toNat % 16 = 8 ∧ m.df = false

private def low (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48

example {m m0 : MachineData} (h : Pre m0) (hr : rspOf m = low m0) (hd : m.df = false) : CallRule m := by call_rule hd
example {m m0 : MachineData} (h : Pre m0) (hr : reg m .rsp = low m0 + BitVec.ofNat 64 0) (hd : m.df = false) : CallRule m := by call_rule hd
example {m m0 : MachineData} (h : CallRule m0) (hr : rspOf m = rspOf m0) (hd : m.df = false) : CallRule m := by call_rule hd
example {m m0 : MachineData} {F : Nat} (h : CallRule m0) (hF : 0 < F ∧ F % 16 = 0) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 F) (hd : m.df = false) :
    CallRule m := by call_rule hd

end ProverAsm.Runtime
