module

public import ProverAsm.Runtime.X64.LoadedCode
public import ProverAsm.Runtime.X64.LoadedBlock
public import Std.Data.HashMap
import ProverAsm.Heavy

/-!
# The checks on the file, with a fast look-up of the addresses

`layoutAddr` searches two lists for each label. `proverRunFast` and `proverFirstFast` are `proverRunOk` and
`proverFirstOk` with two hash maps, made once: `proverRunFast_eq`, `proverFirstFast_eq`. They are for an evaluation.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-- The first entry of each key. -/
def mapOf (es : List (Nat × Nat)) : Std.HashMap Nat Nat := es.foldl (fun h e ↦ h.insertIfNew e.1 e.2) ∅

/-- `addrTab`, with the maps of its two lists. -/
def fastAddr (tab code : Std.HashMap Nat Nat) (l : Label) : Option Nat :=
  let k := labelKey l
  match tab[k]? with
  | some a => if a < 2 ^ 64 then some a else none
  | none => match code[k]? with
    | some a => if a < 2 ^ 64 then some a else none
    | none => none

/-- `proverRunOk`, for an evaluation. -/
def proverRunFast (spec : X64ElfSpec) (lay : X64ElfLayout) (P lib : List (FlatSec Instr ConstExpr)) (bs : ByteArray) :
    Bool :=
  let tab := mapOf (labelTab (dataSecs spec lay P))
  let code := mapOf (codeTab (lay.rawSectionsExt spec P))
  proverLayoutOk spec lay (P ++ lib) && proverCodeOk spec P &&
    match NativeRustc.Binary.Elf64.parse bs with
    | .ok f => (imageOk f (fastAddr tab code) proveImageAll && imageOk f (fastAddr tab code) execOnly) &&
        (f.ehdr.eMachine == EM_X86_64 && f.hasNonExecStack &&
          codeFileOk f (fastAddr tab code) (lay.rawSectionsExt spec P) && lib.all (offFile f) &&
          namesOk f (fastAddr tab code) (lay.rawSectionsExt spec P) lib &&
          dataOk f (fastAddr tab code) proveImageAll && dataOk f (fastAddr tab code) execOnly &&
          partOk f (fastAddr tab code) setupConst.1 0 setupConst.2)
    | .error _ => false

/-- `proverFirstOk`, for an evaluation. -/
def proverFirstFast (spec : X64ElfSpec) (lay : X64ElfLayout) (P : List (FlatSec Instr ConstExpr)) (bs : ByteArray)
    (k size top : Nat) : Bool :=
  let tab := mapOf (labelTab (dataSecs spec lay P))
  let code := mapOf (codeTab (lay.rawSectionsExt spec P))
  placesOk (fastAddr tab code) k size top proveImageAll execOnly &&
    match NativeRustc.Binary.Elf64.parse bs with
    | .ok f => tlsBlock f == some k && firstOk f (fastAddr tab code) k proveImageAll &&
        indexOk f (fastAddr tab code) proveImageAll
    | .error _ => false

end

public section

private theorem foldl_get (k : Nat) : ∀ (es : List (Nat × Nat)) (h : Std.HashMap Nat Nat),
    (es.foldl (fun h e ↦ h.insertIfNew e.1 e.2) h)[k]? = (h[k]?).or (keyIn es k)
  | [], h => by simp [keyIn]
  | e :: es, h => by
    rw [List.foldl_cons, foldl_get k es, Std.HashMap.getElem?_insertIfNew]
    have hk : Nat.beq k e.1 = (e.1 == k) := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, eq_comm]
    unfold keyIn
    rw [List.find?_cons, hk]
    by_cases he : e.1 = k
    · subst he
      by_cases hm : e.1 ∈ h
      · rw [ite_eq_right (fun c ↦ c.2 hm), Std.HashMap.getElem?_eq_some_getElem hm]
        rfl
      · rw [ite_eq_left ⟨BEq.rfl, hm⟩, Std.HashMap.getElem?_eq_none hm]
        simp
    · rw [ite_eq_right (fun c ↦ he (beq_iff_eq.mp c.1)), show (e.1 == k) = false from beq_eq_false_iff_ne.mpr he]

/-- **The map has what the list's search finds.** -/
theorem mapOf_get (es : List (Nat × Nat)) (k : Nat) : (mapOf es)[k]? = keyIn es k := by
  unfold mapOf
  rw [foldl_get, Std.HashMap.getElem?_empty, Option.none_or]

theorem fastAddr_eq (tab code : List (Nat × Nat)) : fastAddr (mapOf tab) (mapOf code) = addrTab tab code := by
  funext l
  unfold fastAddr addrTab
  dsimp only
  rw [mapOf_get, mapOf_get]
  cases keyIn tab (labelKey l) with
  | some a => rfl
  | none => cases keyIn code (labelKey l) <;> rfl

/-- **The fast check is the check.** -/
theorem proverRunFast_eq (spec : X64ElfSpec) (lay : X64ElfLayout) (P lib : List (FlatSec Instr ConstExpr))
    (bs : ByteArray) : proverRunFast spec lay P lib bs = proverRunOk spec lay P lib bs := by
  unfold proverRunFast proverRunOk
  simp only [fastAddr_eq]
  cases NativeRustc.Binary.Elf64.parse bs <;> rfl

theorem proverFirstFast_eq (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (bs : ByteArray) (k size top : Nat) :
    proverFirstFast spec lay X bs k size top = proverFirstOk spec lay X bs k size top := by
  unfold proverFirstFast proverFirstOk
  simp only [fastAddr_eq]
  cases NativeRustc.Binary.Elf64.parse bs <;> rfl

end

#guard_axioms proverRunFast_eq
#guard_axioms proverFirstFast_eq

end ProverAsm.Runtime.X64
