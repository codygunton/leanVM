module

public import ProverAsm.Bus.X64.Balance.LeafChk
public import Elf.X64.Sym.Cfg.CallFast

/-!
# `prove_balance`'s part B: `walkB`'s form for the kernel

`walkBF` is `walkB` with each edge by `edgeOkF 18` first, and each call that copies nothing by `callOkX 18` first: one
search a word, in place of one a byte. `walkB_of_F` gives `walkB` back.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `edgeB` with the edge by `edgeOkF 18` first. -/
def edgeBF (A B : Cut2) (p : Nat) (S : SState) : Bool :=
  let σ := sigmaOf A B S
  (edgeOkF 18 σ A B p S (limOf S) || edgeOk2 σ A B p S (limOf S)) &&
    (A.dirty ++ limOf S).all (coveredB σ [] A B) && limB A (limOf S) && keepsLow σ

/-- `callB` with a call that copies nothing by `callOkX 18` first. -/
noncomputable def callBF (A : Cut2) (c : CallB) (S : SState) : Bool :=
  let ex := exOf c.res c.resM
  let σ := sigmaOf A c.B S ex
  ((c.cp.isEmpty && callOkX 18 σ c.res c.resM A c.B c.p S (limOf S) c.clim) ||
      callOk2 σ c.res c.resM A c.B c.p S (limOf S) c.clim c.cp) &&
    (A.dirty ++ limOf S ++ c.clim).all (coveredB σ ex A c.B) && limB A (limOf S) && keepsLow σ &&
    (ex.all fun j => decide (31 ≤ j)) && S.reg .rsp == some (.ptr 0 0)

/-- `leafOk` with the edges by `edgeBF` and the calls by `callBF`. -/
noncomputable def leafOkF (A : Cut2) : LeafB → Leaf → Bool
  | .edge B p σ ws, lf => lf.stop == .at B.i && edgeBF A B p lf.S && σ.all (· == sigmaOf A B lf.S) &&
      ws.all (· == lf.S.mem)
  | .callTo c, lf => (match lf.stop with
    | .call _ i => i == c.B.i
    | .callAt _ i => i == c.B.i
    | _ => false) && callBF A c lf.S && c.σ.all (· == sigmaOf A c.B lf.S (exOf c.res c.resM)) &&
      c.ws.all (· == lf.S.mem) && c.args.all fun q => lf.S.reg q.1 == some q.2
  | e, lf => leafOk A e lf

/-- `walkB` with the leaves by `leafOkF`. -/
noncomputable def walkBF (A : Cut2) (es : List LeafB) (lv : List Leaf) : Bool :=
  es.length == lv.length && (es.zip lv).all fun q => leafOkF A q.1 q.2

theorem edgeB_of_F {A B : Cut2} {p : Nat} {S : SState} (h : edgeBF A B p S = true) : edgeB A B p S = true := by
  unfold edgeBF at h
  unfold edgeB
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨⟨⟨h.1.1.1.elim edgeOk2_of_edgeOkF id, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem callB_of_F {A : Cut2} {c : CallB} {S : SState} (h : callBF A c S = true) : callB A c S = true := by
  unfold callBF at h
  unfold callB
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h ⊢
  refine ⟨⟨⟨⟨⟨?_, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  rcases h.1.1.1.1.1 with ⟨hc, hx⟩ | hx
  · rw [hc]
    exact callOk2_of_callOkX hx
  · exact hx

theorem leafOk_of_F {A : Cut2} {e : LeafB} {lf : Leaf} (h : leafOkF A e lf = true) : leafOk A e lf = true := by
  cases e with
  | edge B p σ ws =>
    simp only [leafOkF, leafOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, edgeB_of_F h.1.1.2⟩, h.1.2⟩, h.2⟩
  | callTo c =>
    simp only [leafOkF, leafOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, callB_of_F h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | _ => exact h

/-- **`walkBF` gives `walkB`**, of a walk's leaves. -/
theorem walkB_of_F {A : Cut2} {es : List LeafB} {o : Option (List Leaf)} (h : o.all (walkBF A es) = true) :
    o.all (walkB A es) = true := by
  cases o with
  | none => rfl
  | some lv =>
    simp only [Option.all_some, walkBF, walkB, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨h.1, fun q hq => leafOk_of_F (h.2 q hq)⟩

end

end ProverAsm.Bus.X64.Balance
