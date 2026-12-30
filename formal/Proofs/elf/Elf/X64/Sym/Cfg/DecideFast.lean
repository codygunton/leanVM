module

public import Elf.X64.Sym.Cfg.CallFast

/-!
# `decide` on a cut's checks, by the faster forms

A proof `by decide +kernel` of `edgeOk2 … = true`, of `callOk2 … = true` or of a list of `wordOk` or
`cwordOk2` evaluates the instance below: one search for each word (`edgeOkF`, `callOkX`, `wordOkF`, `cwordOkX`), and
the check as it is written only if that fails.
So a module that imports this one keeps its statements and its proofs, and the kernel does less.
The instances are scoped: they are there where `NativeRustcX64.Sym.Cfg` is open.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

scoped instance (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) :
    Decidable (edgeOk2 σ A B p S lim = true) :=
  if h : edgeOkF 18 σ A B p S lim = true then .isTrue (edgeOk2_of_edgeOkF h) else instDecidableEqBool _ _

/-- `callOk2`, decided by `callOkX` first. Compiled code decides `callOk2` itself (`decCall_csimp`). -/
noncomputable def decCall (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2)
    (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat)) :
    Decidable (callOk2 σ res resM A B p S lim clim [] = true) :=
  if h : callOkX 18 σ res resM A B p S lim clim = true then .isTrue (callOk2_of_callOkX h) else instDecidableEqBool _ _

def decCallC (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2)
    (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat)) :
    Decidable (callOk2 σ res resM A B p S lim clim [] = true) := instDecidableEqBool _ _

@[csimp] theorem decCall_csimp : @decCall = @decCallC := by
  funext
  exact Subsingleton.elim _ _

scoped instance (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2)
    (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat)) :
    Decidable (callOk2 σ res resM A B p S lim clim [] = true) := decCall σ res resM A B p S lim clim

scoped instance (A B : Cut) (S : SState) (ws : List Write) : Decidable (ws.all (wordOk [] [] A B S) = true) :=
  if h : ws.all (wordOkF 18 [] A B S) = true then
    .isTrue (List.all_eq_true.mpr fun w hw => wordOk_of_wordOkF rfl (List.all_eq_true.mp h w hw))
  else instDecidableEqBool _ _

/-- A list of the words of a call, decided by `cwordOkX` first. Compiled code decides `cwordOk2` itself. -/
noncomputable def decWords (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut) (S : SState) (clim : List (Nat × Nat × Nat)) (p : Nat) (ws : List Write) :
    Decidable (ws.all (cwordOk2 σ res resM A B S clim [] p) = true) :=
  if h : σ.all (fun q => Nat.ble 18 q.1) = true ∧ ws.all (cwordOkX 18 σ res resM A B S clim p) = true then
    .isTrue (List.all_eq_true.mpr fun w hw => cwordOk2_of_cwordOkX h.1 (List.all_eq_true.mp h.2 w hw))
  else instDecidableEqBool _ _

def decWordsC (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut) (S : SState) (clim : List (Nat × Nat × Nat)) (p : Nat) (ws : List Write) :
    Decidable (ws.all (cwordOk2 σ res resM A B S clim [] p) = true) := instDecidableEqBool _ _

@[csimp] theorem decWords_csimp : @decWords = @decWordsC := by
  funext
  exact Subsingleton.elim _ _

scoped instance (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut) (S : SState) (clim : List (Nat × Nat × Nat)) (p : Nat) (ws : List Write) :
    Decidable (ws.all (cwordOk2 σ res resM A B S clim [] p) = true) := decWords σ res resM A B S clim p ws

/-! ## Cuts with one list of labels

`labelsOk` looks up each label of the target in the list of the source, and the kernel compares labels character by
character. Where all cuts of a phase have the same list `L`, one check of `L` is enough: each edge then compares the
two lists with `L` only, and sees that each label region goes to itself. -/

/-- The cut without its labels. -/
def Cut2.noLabels (c : Cut2) : Cut2 := { c with labels := [] }

/-- Each label of `L` is found with its own region. -/
abbrev OwnLabels (L : List (Label × Nat)) : Prop := ∀ q ∈ L, L.lookup q.1 = some q.2

theorem labelsOk_of_own {L : List (Label × Nat)} (hL : OwnLabels L) {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2}
    (hA : A.labels = L) (hB : B.labels = L) (h : ∀ q ∈ L, rmap σ ex A.toCut B.toCut q.2 = some q.2) :
    labelsOk σ ex A B = true := by
  unfold labelsOk
  rw [hA, hB]
  refine List.all_eq_true.mpr fun q hq => ?_
  simp only [h q hq, hL q hq, beq_self_eq_true]

theorem edgeOk2_of_labels {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A.noLabels B.noLabels p S lim = true) (hl : labelsOk σ [] A B = true) :
    edgeOk2 σ A B p S lim = true := by
  unfold edgeOk2 at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, hl⟩

theorem callOk2_of_labels {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {S : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A.noLabels B.noLabels p S lim clim cp = true) (hl : labelsOk σ (exOf res resM) A B = true) :
    callOk2 σ res resM A B p S lim clim cp = true := by
  unfold callOk2 at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨h.1.1.1, hl⟩, h.1.2⟩, h.2⟩

/-- `edgeOk2` between cuts that may have the labels `L`. -/
abbrev decEdgeL {L : List (Label × Nat)} (hL : OwnLabels L) (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Decidable (edgeOk2 σ A B p S lim = true) :=
  if h : (A.labels = L ∧ B.labels = L ∧ ∀ q ∈ L, rmap σ [] A.toCut B.toCut q.2 = some q.2) ∧
      edgeOk2 σ A.noLabels B.noLabels p S lim = true then
    .isTrue (edgeOk2_of_labels h.2 (labelsOk_of_own hL h.1.1 h.1.2.1 h.1.2.2))
  else inferInstance

/-- `callOk2` between cuts that may have the labels `L`. -/
abbrev decCallL {L : List (Label × Nat)} (hL : OwnLabels L) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat))
    (resM : List (Nat × Nat × Nat)) (A B : Cut2) (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat)) :
    Decidable (callOk2 σ res resM A B p S lim clim [] = true) :=
  if h : (A.labels = L ∧ B.labels = L ∧ ∀ q ∈ L, rmap σ (exOf res resM) A.toCut B.toCut q.2 = some q.2) ∧
      callOk2 σ res resM A.noLabels B.noLabels p S lim clim [] = true then
    .isTrue (callOk2_of_labels h.2 (labelsOk_of_own hL h.1.1 h.1.2.1 h.1.2.2))
  else inferInstance

end

end NativeRustcX64.Sym.Cfg
