module

public import ProverX64V3Clmul.Mle.C1.SquareSitesStatement

/-!
# C1.02, the fused square's first anchor is found once in `prove_layer`

`scan p l n`: the places `n + j` where the tails of `l` start with `p`, by one pass over `l` (each test
stops at the first unequal directive). `scan_mem`: a prefix of `l.drop i` is found. `fusedFirst_unique`:
`fusedSquareAt`'s first window sits at offset `3224` only.
-/

namespace ProverX64V3Clmul.Mle.C1

open NativeRustcX64 Deployment.C1

public section

/-- The offsets `n + j` at which `p` is a prefix of the `j`th tail of `l`. -/
def scan (p : List Directive) : List Directive → Nat → List Nat
  | [], _ => []
  | x :: t, n => (if p.IsPrefix (x :: t) then [n] else []) ++ scan p t (n + 1)

/-- A prefix of a tail is found, at its offset. -/
theorem scan_mem (p : List Directive) :
    ∀ (l : List Directive) (n i : Nat), p.IsPrefix (l.drop i) → i < l.length → n + i ∈ scan p l n
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: t, n, 0, h, _ => by
    simp only [scan, List.drop_zero] at h ⊢
    simp only [h, ite_true, Nat.add_zero]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  | x :: t, n, j + 1, h, hl => by
    have := scan_mem p t (n + 1) j h (by simpa using hl)
    simp only [scan]
    refine List.mem_append_right _ ?_
    rwa [show n + (j + 1) = n + 1 + j by omega]

theorem fusedFirst_length : fusedSquareFirst.length = 4 := by decide

/-- The scan of `prove_layer` for the first anchor. -/
theorem scan_fusedFirst :
    scan fusedSquareFirst ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code 0 = [3224] := by
  decide +kernel

/-- The first anchor is found once in `prove_layer`, at `3224`. -/
theorem fusedFirst_unique {i : Nat}
    (h : fusedSquareFirst.IsInfixAt ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code i) : i = 3224 := by
  have hp : fusedSquareFirst.IsPrefix (ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code.drop i) := h
  have hlt : i < ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code.length := by
    have := hp.length_le
    rw [List.length_drop, fusedFirst_length] at this
    omega
  have hm := scan_mem _ _ 0 i hp hlt
  rw [scan_fusedFirst] at hm
  simpa using hm

end

end ProverX64V3Clmul.Mle.C1
