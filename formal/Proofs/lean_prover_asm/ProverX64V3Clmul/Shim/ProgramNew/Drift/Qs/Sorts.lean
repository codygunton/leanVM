module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Loop
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Small
public import ProverAsm.Runtime.Mono

/-!
# `quicksort`'s contract, for every limit

`qs_spec`: by induction on the limit `L`. A frame is `144` bytes, a level of the recursion takes one from the
limit, so `144 (L + 1) + N` bytes of stack suffice, `N` what the callees below the last frame need:
`median3_rec`'s `256` (its runs are shorter than `8^4`), `memcpy`'s and eager `drift::sort`'s. The small sort
and the return are `Qs.Small`'s.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverX64V3Clmul.Isa.FieldKClosure04
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {k : Nat}

/-- **`quicksort`'s contract for the limit `L`**, given its callees'. -/
theorem qs_level {S L : Nat} (hp : Placed code k) (hcl : Callees rt S L) : QsSpec rt S L := by
  intro σ xs m0 hpre
  by_cases h32 : xs.length ≤ 32
  · exact qs_small hp hcl.frame L σ xs h32 m0 hpre
  have hl : Kraken.label! qsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  obtain ⟨rm, hb, hanc⟩ := base_ex hpre
  refine qs_long (D := Done rt S σ xs m0) hp hcl hpre (by omega) hb hanc (fun st h => ?_)
    fun st ⟨_, hA⟩ => x_run hp hb hcl.frame hA
  obtain ⟨_, hA⟩ := atq_mono (Q' := SsQ xs m0) h fun _ _ ⟨A, cur, B, h1, h2, h3, h4, h5⟩ =>
    ⟨A, cur, B, h1, h2.all, h3, h4, h5⟩
  exact ss_run hp hb hcl.frame hpre.2.2.2.2.2.2.1 hA

/-- **`quicksort`'s contract**, for every limit `L`, with `144 (L + 1) + N` bytes of stack. -/
theorem qs_spec {km : Nat} (hp : Placed code k) (hpm : Placed ProverX64V3Clmul.Isa.FieldKClosure02.code km)
    {M Sd N : Nat} (hcpy : MemcpySpec rt M) (hdr : DriftSpec rt Sd true) (hM : M ≤ N) (hSd : Sd ≤ N)
    (hN : 256 ≤ N) : ∀ L S, 144 * (L + 1) + N ≤ S → QsSpec rt S L := by
  have hF : F = 144 := rfl
  intro L
  induction L with
  | zero =>
    intro S hS
    exact qs_level hp ⟨by omega, hcpy.up (by omega), ⟨Sd, by omega, hdr⟩, fun h => absurd h (lt_irrefl 0),
      fun h => absurd h (lt_irrefl 0)⟩
  | succ L ih =>
    intro S hS
    exact qs_level hp ⟨by omega, hcpy.up (by omega), ⟨Sd, by omega, hdr⟩,
      fun _ => ⟨256, by omega, Med3.med3_spec (d := 4) hpm le_rfl⟩, fun _ => ⟨S - F, by omega, ih (S - F) (by omega)⟩⟩

end

#guard_axioms qs_spec

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
