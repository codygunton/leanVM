import ProverAsm.Wave0.Cert.Checks
import ProverAsm.Wave0.Cert.Image
import ProverAsm.Wave0.Cert.Gen.Elf

/-!
# The relocations of the image, in chunks (the image alone)

`relT_eq`: on the image the parser of relocation tables gives the two literal tables. `dynW r F` is `parseDynamic` with `F`
in place of that parser, so that the kernel evaluates the rest of `parseDynamic` on the literals.
-/

namespace Wave0.Cert

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness

#reader_copy parseRelasAux

namespace P
export R.NativeRustc.Binary.Elf64 (parseRelasAux parseRelasAux_eq)
end P

noncomputable section

def r0 : Rd := win imgTree 0 imgSize

def relaEq (a b : Rela) : Bool :=
  Nat.beq a.offset b.offset && Nat.beq a.symIdx.toNat b.symIdx.toNat && Nat.beq a.rType.toNat b.rType.toNat &&
    Nat.beq a.addend.toBitVec.toNat b.addend.toBitVec.toNat

theorem relaEq_eq {a b : Rela} (h : relaEq a b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [relaEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h2),
    UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h3),
    Int64.toBitVec_inj.mp (BitVec.toNat_inj.mp (Nat.eq_of_beq_eq_true h4))]

/-- The entry at `base` is `k`. -/
def relOne (r : Rd) (base : Nat) (k : Rela) : Bool :=
  match r.u64 base, r.u64 (base + 8), r.u64 (base + 16) with
  | some o, some i, some a => relaEq ⟨o.toNat, (i >>> 32).toUInt32, i.toUInt32, Int64.ofBitVec a.toBitVec⟩ k
  | _, _, _ => false

/-- The entries from the index `i` on are `ks`. -/
def relsOk (r : Rd) (sec : Nat) : Nat → List Rela → Bool
  | _, [] => true
  | i, k :: ks => relOne r (sec + i * 24) k && relsOk r sec (i + 1) ks

theorem relsOk_append {r : Rd} {sec : Nat} : ∀ {ks ls : List Rela} {i : Nat}, relsOk r sec i ks = true →
    relsOk r sec (i + ks.length) ls = true → relsOk r sec i (ks ++ ls) = true
  | [], _, _, _, h => h
  | k :: ks, ls, i, h, h' => by
    simp only [relsOk, Bool.and_eq_true] at h
    simp only [List.cons_append, relsOk, Bool.and_eq_true]
    refine ⟨h.1, relsOk_append h.2 ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact h'

theorem rels_parse {bs : ByteArray} {sec : Nat} : ∀ (ks : List Rela) (i : Nat) (acc : List Rela),
    relsOk (Rd.of bs) sec i ks = true → parseRelasAux bs sec ks.length i acc = .ok (acc.reverse ++ ks)
  | [], _, acc, _ => by
    rw [List.append_nil]
    rfl
  | k :: ks, i, acc, h => by
    simp only [relsOk, Bool.and_eq_true] at h
    have h1 := h.1
    unfold relOne at h1
    split at h1
    · rename_i o j a e1 e2 e3
      have e1 : readU64LE bs (sec + i * 24) = some o := e1
      have e2 : readU64LE bs (sec + i * 24 + 8) = some j := e2
      have e3 : readI64LE bs (sec + i * 24 + 16) = some (Int64.ofBitVec a.toBitVec) :=
        congrArg (Option.map fun u : UInt64 => Int64.ofBitVec u.toBitVec) e3
      rw [List.length_cons, parseRelasAux]
      dsimp only
      rw [e1, e2, e3]
      dsimp only
      rw [relaEq_eq h1, rels_parse ks (i + 1) (k :: acc) h.2, List.reverse_cons, List.append_assoc]
      rfl
    · cases h1

/-- The first `j` entries at `sec` are `ks`. -/
def RelsTo (sec j : Nat) (ks : List Rela) : Prop := relsOk r0 sec 0 ks = true ∧ ks.length = j

def relChunk (sec i n : Nat) (ks : List Rela) : Bool := relsOk r0 sec i ks && Nat.beq ks.length n

theorem RelsTo.base {sec n : Nat} {ks : List Rela} (h : relChunk sec 0 n ks = true) : RelsTo sec n ks :=
  ⟨(and_split h).1, Nat.eq_of_beq_eq_true (and_split h).2⟩

theorem RelsTo.step {sec i n j : Nat} {ks ls : List Rela} (h : RelsTo sec i ks) (hc : relChunk sec i n ls = true)
    (hj : i + n = j) : RelsTo sec j (ks ++ ls) := by
  subst hj
  obtain ⟨h1, h2⟩ := and_split hc
  exact ⟨relsOk_append h.1 (by rw [h.2, Nat.zero_add]; exact h1),
    by rw [List.length_append, h.2, Nat.eq_of_beq_eq_true h2]⟩

theorem RelsTo.parse {sec n : Nat} {ks : List Rela} (h : RelsTo sec n ks) : P.parseRelasAux r0 sec n 0 [] = .ok ks := by
  rw [← show Rd.of wave0 = r0 from img_rd imgTree imgSize, ← P.parseRelasAux_eq, ← h.2]
  exact rels_parse ks 0 [] (by rw [show Rd.of wave0 = r0 from img_rd imgTree imgSize]; exact h.1)

-- `rel_k`: the chunk `rl0_k`; `rels_D`, `rels_P`: the two tables
run_cmd do
  let q (k : Nat) : TSyntax `term := quote k
  let (oD, nD, oP, nP) := relTabs
  let c := (nD + 49) / 50
  for k in List.range c do
    let t ← `(relChunk $(q oD) $(q (50 * k)) $(q (min 50 (nD - 50 * k))) $(mkIdent (Name.mkSimple s!"rl0_{k}")))
    liftTermElabM do kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"rel_{k}") (← elabBool t)
  let t ← `(relChunk $(q oP) 0 $(q nP) $(mkIdent (Name.mkSimple s!"rl0_{c}")))
  liftTermElabM do kernelTrue `Wave0.Cert.rel_P (← elabBool t)
  let mut pf ← `(RelsTo.base $(mkIdent `rel_0))
  for k in (List.range c).drop 1 do
    pf ← `(RelsTo.step (i := $(q (50 * k))) (n := $(q (min 50 (nD - 50 * k)))) $pf $(mkIdent (Name.mkSimple s!"rel_{k}")) rfl)
  elabCommand (← `(theorem $(mkIdent `rels_D) : RelsTo $(q oD) $(q nD) rlD0 := $pf))
  elabCommand (← `(theorem $(mkIdent `rels_P) : RelsTo $(q oP) $(q nP) rlP0 := RelsTo.base $(mkIdent `rel_P)))

/-- The parser of relocation tables, with the two tables of the image as literals. -/
def relT (o n i : Nat) (acc : List Rela) : Except String (List Rela) :=
  match Nat.beq i 0 && acc.isEmpty with
  | false => P.parseRelasAux r0 o n i acc
  | true =>
    match Nat.beq o relTabs.1 && Nat.beq n relTabs.2.1 with
    | true => .ok rlD0
    | false =>
      match Nat.beq o relTabs.2.2.1 && Nat.beq n relTabs.2.2.2 with
      | true => .ok rlP0
      | false => P.parseRelasAux r0 o n i acc

theorem relT_eq : relT = P.parseRelasAux r0 := by
  funext o n i acc
  unfold relT
  split
  · rfl
  · rename_i h
    obtain ⟨h1, h2⟩ := and_split h
    rw [Nat.eq_of_beq_eq_true h1, List.isEmpty_iff.mp h2]
    split
    · rename_i h
      obtain ⟨h1, h2⟩ := and_split h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
      exact rels_D.parse.symm
    · split
      · rename_i h
        obtain ⟨h1, h2⟩ := and_split h
        rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
        exact rels_P.parse.symm
      · rfl

-- `dynW r F`: the reader's `parseDynamic` with `F` for `parseRelasAux r`; `dynW_eq`: with that function it is the same
run_cmd liftTermElabM do
  let rel := `Wave0.Cert.R.NativeRustc.Binary.Elf64.parseRelasAux
  let dyn := `Wave0.Cert.R.NativeRustc.Binary.Elf64.parseDynamic
  let some v := (← getConstInfo dyn).value? | throwError "parseDynamic"
  let .forallE _ _ relTy _ := (← getConstInfo rel).type | throwError "parseRelasAux"
  lambdaTelescope v fun xs b => withLocalDeclD `F relTy fun F => do
    let r := xs[0]!
    let b' := b.replace fun e => if e.isApp && e.appFn!.isConstOf rel && e.appArg! == r then some F else none
    if (b'.find? (·.isConstOf rel)).isSome then throwError "parseRelasAux remains"
    let ys := #[r, F] ++ xs.extract 1 xs.size
    let w ← mkLambdaFVars ys b'
    addDecl (.defnDecl ⟨⟨`Wave0.Cert.dynW, [], ← inferType w⟩, w, .abbrev, .safe, [`Wave0.Cert.dynW]⟩)
    let l := mkAppN (mkConst dyn) xs
    let rhs := mkAppN (mkConst `Wave0.Cert.dynW) (#[r, mkApp (mkConst rel) r] ++ xs.extract 1 xs.size)
    addDecl (.thmDecl ⟨⟨`Wave0.Cert.dynW_eq, [], ← mkForallFVars xs (← mkEq l rhs)⟩, ← mkLambdaFVars xs (← mkEqRefl l),
      [`Wave0.Cert.dynW_eq]⟩)

theorem dyn_eq (eh : Ehdr) (ph : List Phdr) (sh : List Shdr) : P.parseDynamic r0 eh ph sh = dynW r0 relT eh ph sh := by
  rw [relT_eq]
  exact dynW_eq r0 eh ph sh

#print axioms relT_eq

end

end Wave0.Cert
