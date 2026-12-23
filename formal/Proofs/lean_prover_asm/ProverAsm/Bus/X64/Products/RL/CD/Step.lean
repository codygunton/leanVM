module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.RL.CD.Cuts
public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Bus.X64.Products.E.Step

/-!
# `gkr::prove_products_with`: `RL`'s parts c and d, from cut to cut

The cuts of parts c and d are `cutL`'s (`cut3` with `BIN.wLoop`'s words, `IN_TASK`'s byte shared
region 24 on ghost 41, and the `ProverState`, own region 0, ghost 3), most `RL.Plain`; the chunks'
slot cuts have their own region 1, born. A walk's leaves are checked by `RL.walkR`, its calls'
callees `cdCallee`, its panics `cdPanics`; `cd_to` is `RL.rl_walkR` for a walk with no call.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN RL
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- The callees of parts c and d, by the cut their call returns to: `posix_memalign` (EAX, the
block at 672, its range), `__rust_alloc` and `__rust_realloc` (RAX), `coarsen` (the `Vec` at 1344,
its range); `free` has none. -/
def cdCallee (c : Cut2) : Callee :=
  match c.i with
  | 6352 | 7267 | 7325 => { res := [(.rax, 1230)], resM := [(8, 672, 1231)], clim := [(8, 672, 680)] }
  | 7500 => { res := [(.rax, 1320)] }
  | 7597 => { res := [(.rax, 1328)] }
  | 7629 => { resM := [(8, 1344, 1300), (8, 1352, 1301), (8, 1360, 1302)], clim := [(8, 1344, 1368)] }
  | 7640 => { resM := [(8, 1344, 1303), (8, 1352, 1304), (8, 1360, 1305)], clim := [(8, 1344, 1368)] }
  | 7652 => { resM := [(8, 1344, 1306), (8, 1352, 1307), (8, 1360, 1308)], clim := [(8, 1344, 1368)] }
  | _ => {}

/-- The panics' calls of parts c and d: `handle_error`'s (8896, 8906). -/
def cdPanics : List Nat := [8896, 8906]

omit [Host] in
theorem cdPanics_sites : ∀ n ∈ cdPanics, n ∈ panicSites := by decide

/-- The trees part c has handled at its cut `i` (by directive): `t` at `cf<t>` (its old groups'
block being freed), `t + 1` after tree `t`'s `free` or allocation, `3` at part d's entry. -/
def cdIdx (i : Nat) : Nat :=
  match i with
  | 6334 => 0
  | 7248 => 1
  | 7306 => 2
  | 6335 | 6352 => 1
  | 7249 | 7267 => 2
  | 7307 | 7325 | 7429 => 3
  | _ => 0

/-- The `free`s of the groups' old blocks (`cf<t>`). -/
def cfCut (i : Nat) : Bool := i == 6334 || i == 7248 || i == 7306

omit [Host] in
theorem cfCut_lt {i : Nat} (h : cfCut i = true) : cdIdx i < 3 := by
  simp only [cfCut, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

/-- Ghost `j` not `0`: the branch a leaf takes when `j` is not `0` (`test`, `je`). -/
def nzC (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)

theorem nzC_ne {env : Env} {j : Nat} (h : (nzC j).eval env = false) : env.vars j ≠ 0 := by
  intro h0
  revert h
  show (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars j) (env.vars j)) (BitVec.ofNat 64 0)) = false → False
  rw [h0]
  decide

/-- Each leaf of a walk from `A` at a cut of `Bs` goes on to trees part c has handled no fewer of
(`cdIdx`), and to a `cf<t>` only when tree `t`'s groups' capacity (ghost `1700 + 10 t + 7`) is not
`0`. -/
def xcOk (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => !(Bs.any (·.i == n)) || (decide (cdIdx A.i ≤ cdIdx n) &&
        (!cfCut n || l.conds.contains (nzC (1700 + 10 * cdIdx n + 7), false)))
    | _ => true
  | none => false

/-- Each call of a walk returning to `C` is to `lb`. -/
def lbOk (C : Cut2) (lb : Label) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call lb' n => n != C.i || lb' == lb
    | _ => true
  | none => false

omit [Host] in
theorem lbOk_leaf {C : Cut2} {lb : Label} {lv : List Leaf} (h : lbOk C lb (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) {lb' : Label} (hs : l.stop = .call lb' C.i) : lb' = lb := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hs, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h'
  exact h'

/-- At a cut of parts c and d with `PR`, `X` its part's facts. -/
abbrev CDAt (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (A : Cut2)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st

/-- **A walk of parts c and d with no call and no stop left to the caller** (`rl_walkR`): from a
`Plain` cut with `PR`, at one of the `Plain` cuts `Bs` with `PR`, the part's facts carried by `hX`,
or at a stop. -/
theorem cd_to (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A Bs [] cdCallee [] cdPanics (some lv) = true)
    (hX : ∀ σr (g' : Nat → BitVec 64) (d' : MachineData), (∀ j, rlKeep j = true → g' j = g j) →
      Kept st.data.dmem d'.dmem → X σr g st.data → X' σr g' d') :
    Eventually (step1 Host.exe)
      (fun s => (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B X' s) ∨ AtStop s) st :=
  rl_walkR hp hpre hS hAp hBs hA hw hok cdPanics_sites (X' := fun _ => X')
    (fun _ _ _ _ _ _ σr d' _ hg hk _ hx => hX σr _ d' hg hk hx) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, hB, g', h⟩)) (fun _ _ _ _ hC => absurd hC List.not_mem_nil)
    (fun _ _ _ hn => absurd hn List.not_mem_nil)

end

/-! ## The cuts with no region of their own -/

theorem c0_plain : Plain c0 := cutL_plain
theorem h721_plain : Plain h721 := cutL_plain
theorem cf0_plain : Plain cf0 := cutL_plain.withRet _
theorem fr0_plain : Plain fr0 := cutL_plain.withRet _
theorem pm0_plain : Plain pm0 := cutL_plain
theorem cf1_plain : Plain cf1 := cutL_plain.withRet _
theorem fr1_plain : Plain fr1 := cutL_plain.withRet _
theorem pm1_plain : Plain pm1 := cutL_plain
theorem cf2_plain : Plain cf2 := cutL_plain.withRet _
theorem fr2_plain : Plain fr2 := cutL_plain.withRet _
theorem pm2_plain : Plain pm2 := cutL_plain
theorem d0_plain : Plain d0 := cutL_plain.withRet _
theorem chA_plain (k : Nat) : Plain (chA k) := cutL_plain
theorem chG_plain (k : Nat) : Plain (chG k) := cutL_plain
theorem cc0_plain : Plain cc0 := cutL_plain.withRet _
theorem co0_plain : Plain co0 := cutL_plain.withRet _
theorem co1_plain : Plain co1 := cutL_plain.withRet _
theorem co2_plain : Plain co2 := cutL_plain

end

end ProverAsm.Bus.X64.Products.RL.CD
