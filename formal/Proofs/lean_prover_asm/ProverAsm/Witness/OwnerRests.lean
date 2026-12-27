module

public import ProverAsm.Witness.PlaceOwners
public meta import Lean.Elab.Tactic
import ProverAsm.Heavy

/-!
# The rests of the owners' numbers, cheaply

`labelKey` reads the bytes of a label from its `ByteArray`. The kernel builds that array byte by byte, and to read it
back costs a number of steps that grows with the square of the length. The number itself has two or three digits
for each character. Both are avoided here for a label whose characters are ASCII.

- `restOf M ns`: the rest modulo `M` of the label with the character codes `ns`, folded with a rest at each step.
- `key_rest`: it is the rest of `labelKey`.
- `owner_rests`: a tactic for `rests M fs = rs`. It reads each label's text and gives its codes to `key_rest`. The
  kernel checks the result, so a fault of the tactic is an error and proves nothing wrong.
-/

namespace ProverAsm.Witness.OwnerRests

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceOwners

@[expose] public section

/-- The rest modulo `M` of the number of a label with the codes `ns`. -/
noncomputable def restOf (M : Nat) (ns : List Nat) : Nat :=
  @List.rec Nat (fun _ ↦ Nat) 0 (fun n _ s ↦ Nat.mod (Nat.add (Nat.add n 1) (Nat.mul 257 s)) M) ns

/-- The codes are ASCII. -/
noncomputable def ascii (ns : List Nat) : Bool :=
  @List.rec Nat (fun _ ↦ Bool) true (fun n _ b ↦ Nat.ble n 127 && b) ns

theorem ascii_char : ∀ n < 128, String.utf8EncodeChar (Char.ofNat n) = [UInt8.ofNat n] := by decide +kernel

theorem ascii_byte : ∀ n < 128, (UInt8.ofNat n).toNat = n := by decide +kernel

theorem ascii_cons {n : Nat} {ns : List Nat} (h : ascii (n :: ns) = true) : n < 128 ∧ ascii ns = true := by
  have h : (Nat.ble n 127 && ascii ns) = true := h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1), h2⟩

theorem ascii_bytes : ∀ {ns : List Nat}, ascii ns = true →
    (ns.map Char.ofNat).flatMap String.utf8EncodeChar = ns.map UInt8.ofNat
  | [], _ => rfl
  | n :: ns, h => by
    obtain ⟨h1, h2⟩ := ascii_cons h
    exact congr (congrArg (· ++ ·) (ascii_char n h1)) (ascii_bytes h2)

/-- A rest in the place of the number does not change the rest of the sum. -/
theorem step_mod (c x M : Nat) : (c + 257 * (x % M)) % M = (c + 257 * x) % M := by
  have h : c + 257 * x = c + 257 * (x % M) + M * (257 * (x / M)) := by
    have e := Nat.div_add_mod x M
    rw [Nat.mul_left_comm M 257]
    generalize M * (x / M) = q at *
    generalize x % M = r at *
    omega
  rw [h, Nat.add_mul_mod_self_left]

theorem restOf_eq (M : Nat) : ∀ {ns : List Nat}, ascii ns = true → restOf M ns = encBytes (ns.map UInt8.ofNat) % M
  | [], _ => (Nat.zero_mod M).symm
  | n :: ns, h => by
    obtain ⟨h1, h2⟩ := ascii_cons h
    show (n + 1 + 257 * restOf M ns) % M = ((UInt8.ofNat n).toNat + 1 + 257 * encBytes (ns.map UInt8.ofNat)) % M
    rw [restOf_eq M h2, ascii_byte n h1]
    exact step_mod _ _ M

/-- **The rest of a label's number**, from the label's codes. -/
theorem key_rest {l : Label} {ns : List Nat} {M a : Nat} (hl : l.toByteArray = List.utf8Encode (ns.map Char.ofNat))
    (hn : ascii ns = true) (hr : Nat.beq (restOf M ns) a = true) : Nat.mod (labelKey l) M = a := by
  have e : labelKey l = encBytes (ns.map UInt8.ofNat) := by
    show encBytes l.toByteArray.data.toList = _
    rw [hl]
    show encBytes ((ns.map Char.ofNat).flatMap String.utf8EncodeChar).toByteArray.data.toList = _
    rw [List.toList_data_toByteArray, ascii_bytes hn]
  rw [e]
  exact (restOf_eq M hn).symm.trans (Nat.eq_of_beq_eq_true hr)

theorem rests_nil (M : Nat) : rests M [] = [] := rfl

theorem rests_cons {M : Nat} {f : Fn} {fs : List Fn} {a b : Nat} {rs : List Nat}
    (h1 : Nat.mod (labelKey f.sym) M = a) (h2 : Nat.mod (labelKey f.pre) M = b) (h : rests M fs = rs) :
    rests M (f :: fs) = a :: b :: rs := by
  subst h1 h2 h
  rfl

end

/-! ## The tactic -/

public section

open Lean Meta Elab Tactic

/-- The rest that `restOf` gives. -/
meta def restVal (m : Nat) (ns : List Nat) : Nat := ns.foldr (fun n s ↦ (n + 1 + 257 * s) % m) 0

/-- A list of numbers as an expression, each a plain literal. -/
meta def natsExpr (ns : List Nat) : Expr :=
  ns.foldr (fun n e ↦ mkApp3 (.const ``List.cons [0]) (.const ``Nat []) (mkRawNatLit n) e)
    (.app (.const ``List.nil [0]) (.const ``Nat []))

/-- The rest of the label `l`, with the proof by `key_rest`. -/
meta def labelRest (M : Expr) (m : Nat) (l : Expr) : MetaM (Expr × Expr) := do
  let .lit (.strVal s) ← whnfD l | throwError "owner_rests: not a string literal{indentExpr l}"
  let ns := s.toList.map Char.toNat
  let nsE := natsExpr ns
  let a := mkRawNatLit (restVal m ns)
  let codes := mkApp4 (.const ``List.map [0, 0]) (.const ``Nat []) (.const ``Char []) (.const ``Char.ofNat []) nsE
  let hl := mkApp2 (.const ``Eq.refl [1]) (.const ``ByteArray []) (.app (.const ``List.utf8Encode []) codes)
  let ok := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
  return (a, mkAppN (.const ``key_rest []) #[l, nsE, M, a, hl, ok, ok])

/-- The rests of the functions `fs`, with the proof. -/
meta partial def listRests (M : Expr) (m : Nat) (fs : Expr) : MetaM (Expr × Expr) := do
  let fs ← whnfD fs
  if fs.isAppOfArity ``List.nil 1 then return (natsExpr [], .app (.const ``rests_nil []) M)
  unless fs.isAppOfArity ``List.cons 3 do throwError "owner_rests: not a list of functions{indentExpr fs}"
  let f := fs.appFn!.appArg!
  let tl := fs.appArg!
  let (a, h1) ← labelRest M m (.app (.const ``Fn.sym []) f)
  let (b, h2) ← labelRest M m (.app (.const ``Fn.pre []) f)
  let (rs, h) ← listRests M m tl
  let cons x e := mkApp3 (.const ``List.cons [0]) (.const ``Nat []) x e
  return (cons a (cons b rs), mkAppN (.const ``rests_cons []) #[M, f, tl, a, b, rs, h1, h2, h])

/-- Proves `rests M fs = rs` from the texts of the labels. The kernel compares the rests with `rs`. -/
elab "owner_rests" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := target.eq? | throwError "owner_rests: not an equation"
  unless lhs.isAppOfArity ``rests 2 do throwError "owner_rests: not the rests of a list of functions"
  let M := lhs.appFn!.appArg!
  let .lit (.natVal m) ← whnfD M | throwError "owner_rests: the modulus is not a number{indentExpr M}"
  goal.assign (← listRests M m lhs.appArg!).2

end

#guard_axioms key_rest

end ProverAsm.Witness.OwnerRests
