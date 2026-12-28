module

public import ProverAsm.Layout.X64.Build.WalkFast
public import ProverAsm.Layout.X64.Build.CallFast

/-!
# `split_stack`'s allocations (S2): `walkOkS`'s form for the kernel

`walkOkSX` is `walkOkSF` with `malloc`'s calls checked by `callOkX 93`, one search a word, in place of `callOk2`, one a
byte. `walkOkS_of_X` gives `walkOkS` back.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- `leafOkSF` with each call by `callOkX 93`. -/
noncomputable def leafOkSX (A : Cut2) (tgt : Nat → Option Cut2) (res : Nat) (lim : List (Nat × Nat × Nat))
    (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l r => l == "malloc" && r == A.ret && match tgt r with
    | some B => callOkX 93 (σOfX [res] B lf.S) [(.rax, res)] [] A B (pOf A B) lf.S lim [] &&
        (A.dirty ++ lim).all (covered (σOfX [res] B lf.S) [res] A B)
    | none => false
  | _ => leafOkSF A tgt res lim lf

theorem leafOkS_of_X {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkSX A tgt res lim lf = true) : leafOkS A tgt res lim lf = true := by
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | call l r =>
    unfold leafOkSX at h
    unfold leafOkS
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · rename_i B hB
      rw [hB]
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨callOk2_of_callOkX h2.1, h2.2⟩
    · cases h2
  | _ => exact leafOkS_of_F h

/-- `walkOkS` with the leaves by `leafOkSX`. -/
noncomputable def walkOkSX (A : Cut2) (tgt : Nat → Option Cut2) (res : Nat) : Bool :=
  match run code jt cutsS2 A.i A.S with
  | some lv => lv.all (leafOkSX A tgt res (limS2 A))
  | none => false

/-- **`walkOkSX` gives `walkOkS`.** -/
theorem walkOkS_of_X {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} (h : walkOkSX A tgt res = true) :
    walkOkS A tgt res = true := by
  unfold walkOkSX at h
  unfold walkOkS
  split at h
  · rename_i lv hlv
    rw [hlv]
    exact List.all_eq_true.mpr fun lf hl => leafOkS_of_X (List.all_eq_true.mp h lf hl)
  · cases h

end

end ProverAsm.Layout.X64.Build
