import ProverAsm.Wave0.Disc.SymFind
import ProverAsm.Wave0.Cert.SymCert
import ProverAsm.Wave0.Cert.Global
import ProverAsm.Wave0.Host

/-!
# The functions' names on numbers: the literals (depends on the pinned list of functions)
-/

namespace Wave0.Disc

noncomputable section

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert Wave0.Host ProverAsm.Statement ProverAsm.Statement.X64

/-! ## A long name's key from its characters

The kernel appends each byte of a literal's array at the end, so `labelKey` of a long literal costs the square of its
length. `String.ofList cs` is compared with the literal at once, and `encC cs` is linear. -/

def encC : List Char → Nat
  | [] => 0
  | c :: cs => c.val.toNat + 1 + 257 * encC cs

theorem encBytes_chars : ∀ {cs : List Char}, cs.all (fun c => Nat.ble c.val.toNat 127) = true →
    encBytes (cs.flatMap String.utf8EncodeChar) = encC cs
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 : c.val.toNat ≤ 127 := Nat.ble_eq.mp h.1
    have h2 : String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := ite_eq_left_iff.mpr fun h3 => absurd h1 h3
    have h3 : (UInt8.ofNat c.val.toNat).toNat = c.val.toNat := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    rw [List.flatMap_cons, h2, List.singleton_append, encBytes, h3, encBytes_chars h.2, encC]

theorem key_ofList {cs : List Char} (h : cs.all (fun c => Nat.ble c.val.toNat 127) = true) :
    labelKey (String.ofList cs) = encC cs := by
  unfold labelKey
  rw [String.toByteArray_ofList, List.utf8Encode, List.toList_data_toByteArray]
  exact encBytes_chars h

def charsP (cs : List Char) (q : Nat × Nat) : Bool :=
  cs.all (fun c => Nat.ble c.val.toNat 127) && Nat.beq (encC cs) q.1

def addrP (p : Label × Nat) (q : Nat × Nat) : Bool := Nat.beq p.2 q.2

theorem keys_of : ∀ {tb : List (Label × Nat)} {css : List (List Char)} {ls : List (Nat × Nat)},
    tb.map (·.1) = css.map String.ofList → all2 charsP css ls = true → all2 addrP tb ls = true → tb.map byKey = ls
  | [], _, [], _, _, _ => rfl
  | p :: tb, cs :: css, q :: ls, h, h1, h2 => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    simp only [all2, charsP, addrP, Bool.and_eq_true] at h1 h2
    rw [List.map_cons, keys_of h.2 h1.2 h2.2, byKey, h.1, key_ofList h1.1.1, Nat.eq_of_beq_eq_true h1.1.2,
      Nat.eq_of_beq_eq_true h2.1]
  | [], _, _ :: _, _, _, h => by cases h
  | _ :: _, _, [], _, _, h => by cases h
  | _ :: _, [], _ :: _, h, _, _ => by cases h

/-- The functions' names with their addresses. -/
def fnTab : List (Label × Nat) := (pinnedSpec.codeFns.zip lay0.codeAddrs).map fun x => (x.1.1, x.2)

run_cmd liftTermElabM do
  let tb := (pinnedSpec.codeFns.zip lay0.codeAddrs).mapIdx fun i x => (labelKey x.1.1, i, x.2)
  addDecl (.defnDecl (mkDefinitionValEx `Wave0.Disc.fnTree [] (mkConst ``KTree) (← treeE tb) .abbrev .safe [`Wave0.Disc.fnTree]))
  addDecl (.defnDecl (mkDefinitionValEx `Wave0.Disc.fnLit [] (mkApp (mkConst ``List [0]) natPairT)
    (pairsE (tb.map fun t => (t.1, t.2.2))) .abbrev .safe [`Wave0.Disc.fnLit]))
  let charT := mkConst ``Char
  let chars := fun (l : String) => listE charT (l.toList.map fun c => mkApp (mkConst ``Char.ofNat) (natE c.toNat))
  let strT := mkApp (mkConst ``List [0]) charT
  addDecl (.defnDecl (mkDefinitionValEx `Wave0.Disc.csLit [] (mkApp (mkConst ``List [0]) strT)
    (listE strT ((pinnedSpec.codeFns.zip lay0.codeAddrs).map fun x => chars x.1.1)) .abbrev .safe [`Wave0.Disc.csLit]))
  let names := Std.HashSet.ofList (tb.map (·.1))
  let hs := (sy0.filter fun k => k.shndx != 0 && k.size > 0 && names.contains k.key).map (·.key)
  let ty := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  addDecl (.defnDecl (mkDefinitionValEx `Wave0.Disc.hitLit [] ty (listE (mkConst ``Nat) (hs.map natE)) .abbrev .safe [`Wave0.Disc.hitLit]))
  let pos := Std.HashMap.ofList (hs.mapIdx fun i k => (k, i))
  addDecl (.defnDecl (mkDefinitionValEx `Wave0.Disc.hitPos [] ty
    (listE (mkConst ``Nat) (tb.map fun t => natE (pos.getD t.1 0))) .abbrev .safe [`Wave0.Disc.hitPos]))
  logInfo m!"{tb.length} functions, {hs.length} symbols of their names"

end

end Wave0.Disc
