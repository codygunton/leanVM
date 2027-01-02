module

public import Elf.X64.Sym.Cfg.Cut

/-!
# The word that a walk leaves at a place (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The word a run leaves at `o` of region `r`. -/
def wroteS (S : SState) (r o : Nat) : Sym := ((findWrite r o S.mem).map Prod.fst).getD (.lit 0)

/-- The run leaves one word at `o` of region `r`. -/
def wrote8 (S : SState) (r o : Nat) : Bool := (List.range 8).all fun t ↦ decide (findWrite r (o + t) S.mem = some (wroteS S r o, t))

end

public section

theorem wrote8_at {S : SState} {r o : Nat} (h : wrote8 S r o = true) : ∀ t < 8, findWrite r (o + t) S.mem = some (wroteS S r o, t) := fun t ht ↦
  of_decide_eq_true (List.all_eq_true.1 h t (List.mem_range.2 ht))

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
