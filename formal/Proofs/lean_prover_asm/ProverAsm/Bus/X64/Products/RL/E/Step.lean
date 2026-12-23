module

public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Bus.X64.Products.RL.E.Cuts

/-!
# `gkr::prove_products_with`: `RL`'s part e, from cut to cut

Part e's cuts with no region past the `ProverState` (`RL.Plain`): `sl`, `sf`, the setup, `ti`, the
dispatch's cuts before `POOL`'s load, `j969`, part f's `cutF`. The others (the slots' tags, the
`Pool`, a sleeper, a slot) take `RL.e_step` and `RL.e_call` with their regions. `eOk`: a walk's
check, `walkOk` and `limsOk` with the regions `hsOf` the caller shows in the heap part.
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open R BIN RL

@[expose] public section

theorem sl_plain : Plain sl := cutL_plain.withRet _
theorem sf_plain : Plain sf := cutL_plain
theorem ti0_plain : Plain ti0 := cutL_plain
theorem tq_plain : Plain tq := cutL_plain.withRet _
theorem pm_plain : Plain pm := cutL_plain
theorem zs_plain : Plain zs := cutL_plain
theorem zj_plain : Plain zj := cutL_plain.withRet _
theorem ti_plain (i : Nat) : Plain (ti i) := cutL_plain.withRet _
theorem c944_plain : Plain c944 := cutL_plain.withRet _
theorem c967_plain : Plain c967 := cutL_plain.withRet _
theorem c947_plain : Plain c947 := cutL_plain.withRet _
theorem j969_plain : Plain j969 := cutL_plain.withRet _
theorem cutF_plain : Plain (cutF 8350) := cutL_plain

/-- The regions of a cut of part e whose bytes a leaf from it writes or leaves dirty past the next
cut: the slots' tags (`z4`, `z1`: the slots' block, from `posix_memalign`), the `Pool` (`c965`,
`fw2`: the mutex released, into `j969`), a sleeper's thread (`sk`: its futex word). -/
def hsOf : Nat → List Nat
  | 7971 | 7989 | 8113 | 8588 => [own 1]
  | 8508 => [own 3]
  | _ => []

/-- A walk of part e from `A`: `walkOk`, and its leaves' ranges `limsOk` with `hsOf`. -/
def eOk (A : Cut2) (w : Option (List Leaf)) : Bool :=
  walkOk callee eStops A eTgts w && limsOk callee A eTgts (hsOf A.i) w

theorem eOk.walk {A : Cut2} {w : Option (List Leaf)} (h : eOk A w = true) :
    walkOk callee eStops A eTgts w = true :=
  (Bool.and_eq_true _ _ ▸ h).1

theorem eOk.lims {A : Cut2} {w : Option (List Leaf)} (h : eOk A w = true) :
    limsOk callee A eTgts (hsOf A.i) w = true :=
  (Bool.and_eq_true _ _ ▸ h).2

/-- The calls of a walk from `A` returning to `C` (`callee`): the ghosts the leaf and the results set
keep the base ones and miss `rlKeep`'s, the results' are keys, the new regions start past a
`Plain` cut's 26, the leaf's and the callee's ranges are the stack's, RSP the return address's, the
registers `regs` as given. -/
def callR (A C : Cut2) (regs : List (Reg64 × Sym)) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call _ n => n != C.i || (
        let ex := exOf (callee n).res (callee n).resM
        let σ := σOf ex A C l.S
        KeepsBase σ && ex.all keyOk && decide (26 ≤ pOf σ ex A C) && σ.all (fun q => !rlKeep q.1) &&
          !ex.any rlKeep && (limOf l.S ++ (callee n).clim).all StackLim &&
          l.S.reg .rsp == some (.ptr 8 (-8)) && regs.all fun q => l.S.reg q.1 == some q.2)
    | _ => true
  | none => false

theorem callR_leaf {A C : Cut2} {regs : List (Reg64 × Sym)} {lv : List Leaf} (h : callR A C regs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) {lb : Label} (hs : l.stop = .call lb C.i) :
    let ex := exOf (callee C.i).res (callee C.i).resM
    let σ := σOf ex A C l.S
    KeepsBase σ = true ∧ ex.all keyOk = true ∧ 26 ≤ pOf σ ex A C ∧ σ.all (fun q => !rlKeep q.1) = true ∧
      ex.any rlKeep = false ∧ (∀ q ∈ limOf l.S ++ (callee C.i).clim, StackLim q = true) ∧
      l.S.reg .rsp = some (.ptr 8 (-8)) ∧ ∀ q ∈ regs, l.S.reg q.1 = some q.2 := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hs, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq, List.all_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h'
  exact ⟨h1, List.all_eq_true.mpr h2, h3, List.all_eq_true.mpr h4, h5, h6, h7, h8⟩

end

end ProverAsm.Bus.X64.Products.RL.E
