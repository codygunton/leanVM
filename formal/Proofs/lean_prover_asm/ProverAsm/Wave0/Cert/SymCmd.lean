import ProverAsm.Wave0.Cert.ElfCert

/-!
# The command for the symbols' certificates (the image alone)

`#sym_chunks a b`: for each `k` from `a` to `b - 1`, the 50 symbols from the index `50 k` are the literal chunk `sy0_k`.
-/

namespace Wave0.Cert

open Lean Elab Command

noncomputable section

/-- The symbols `0` to `j - 1` are `ks`. -/
def SymsTo (j : Nat) (ks : List SymK) : Prop :=
  symsOk r0 symSec.1 symSec.2.1 symSec.2.2 0 ks = true ∧ ks.length = j

def symChunk (i n : Nat) (ks : List SymK) : Bool := symsOk r0 symSec.1 symSec.2.1 symSec.2.2 i ks && Nat.beq ks.length n

theorem SymsTo.base {n : Nat} {ks : List SymK} (h : symChunk 0 n ks = true) : SymsTo n ks :=
  ⟨(and_split h).1, Nat.eq_of_beq_eq_true (and_split h).2⟩

theorem SymsTo.step {i n j : Nat} {ks ls : List SymK} (h : SymsTo i ks) (hc : symChunk i n ls = true) (hj : i + n = j) :
    SymsTo j (ks ++ ls) := by
  subst hj
  obtain ⟨h1, h2⟩ := and_split hc
  exact ⟨symsOk_append h.1 (by rw [h.2, Nat.zero_add]; exact h1),
    by rw [List.length_append, h.2, Nat.eq_of_beq_eq_true h2]⟩

end

def symLen (k : Nat) : Nat := min 50 (sy0.length - 50 * k)

elab "#sym_chunks " a:num b:num : command => do
  for k in (List.range b.getNat).drop a.getNat do
    let t ← `(symChunk $(quote (50 * k)) $(quote (symLen k)) $(mkIdent (Name.mkSimple s!"sy0_{k}")))
    liftTermElabM do kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"sy_{k}") (← elabBool t)

/-- `syms_to : SymsTo n sy0`, from the chunks `0` to `n - 1`. -/
elab "#sym_join " n:num : command => do
  let mut pf ← `(SymsTo.base $(mkIdent `sy_0))
  for k in (List.range n.getNat).drop 1 do
    pf ← `(SymsTo.step (i := $(quote (50 * k))) (n := $(quote (symLen k))) $pf $(mkIdent (Name.mkSimple s!"sy_{k}")) rfl)
  elabCommand (← `(theorem $(mkIdent `syms_to) : SymsTo $(quote sy0.length) sy0 := $pf))

end Wave0.Cert
