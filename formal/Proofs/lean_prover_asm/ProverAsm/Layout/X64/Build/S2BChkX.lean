module

public import ProverAsm.Layout.X64.Build.S2BChk
public import ProverAsm.Layout.X64.Build.CallFast

/-!
# `split_stack` (S2), its placements: `walkOkBG`'s form for the kernel

`walkOkBX` is `walkOkBG` with a call that has results (`malloc`'s block, `do_reserve_and_handle`'s two words) checked
by `callOkX 93`, one search a word, in place of `callOk2`, one a byte. `walkOkBG_of_X` gives `walkOkBG` back.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- `callOkB` with the call by `callOkX 93`. -/
noncomputable def callOkBX (A : Cut2) (tgt : Nat → Option EdgeB) (lim : List (Nat × Nat × Nat)) (l : Label) (r : Nat)
    (S : SState) : Bool :=
  r == A.ret && match tgt r with
    | some e => e.call == some l &&
        let σ := σB e S
        let ex := exOf e.res e.resM
        let p := pB σ ex A e.B
        callOkX 93 σ e.res e.resM A e.B p S lim e.clim && (covL A p (A.dirty ++ e.clim)).all (covered σ ex A e.B)
    | none => false

theorem callOkBF_of_X {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {l : Label} {r : Nat}
    {S : SState} (h : callOkBX A tgt lim l r S = true) : callOkBF A tgt lim l r S = true := by
  unfold callOkBX at h
  unfold callOkBF
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i e he
    rw [he]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h2 ⊢
    exact ⟨h2.1, .inr (callOk2_of_callOkX h2.2.1), h2.2.2⟩
  · cases h2

/-- `leafOkBF` with each call by `callOkBX`. -/
noncomputable def leafOkBX (A : Cut2) (tgt : Nat → Option EdgeB) (lim : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l r => callOkBX A tgt lim l r lf.S
  | _ => leafOkBF A tgt lim lf

theorem leafOkBF_of_X {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkBX A tgt lim lf = true) : leafOkBF A tgt lim lf = true := by
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | call l r => exact callOkBF_of_X h
  | _ => exact h

/-- `walkOkBG` with the leaves by `leafOkBX`. -/
noncomputable def walkOkBX (A : Cut2) (tgt : Nat → Option EdgeB) (f : Leaf → Bool) : Bool :=
  match run code jt cutsB A.i A.S with
  | some lv => lv.all fun lf => leafOkBX A tgt (limS2 A) lf && f lf
  | none => false

/-- **`walkOkBX` gives `walkOkBG`.** -/
theorem walkOkBG_of_X {A : Cut2} {tgt : Nat → Option EdgeB} {f : Leaf → Bool} (h : walkOkBX A tgt f = true) :
    walkOkBG A tgt f = true := by
  unfold walkOkBX at h
  unfold walkOkBG
  split at h
  · rename_i lv hlv
    rw [hlv]
    simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
    exact fun lf hl => ⟨leafOkBF_of_X (h lf hl).1, (h lf hl).2⟩
  · cases h

end

end ProverAsm.Layout.X64.Build
