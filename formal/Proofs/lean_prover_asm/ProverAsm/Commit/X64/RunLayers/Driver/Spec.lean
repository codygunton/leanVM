module

public import ProverAsm.Commit.X64.TrustedFields

/-!
# `run_layers`' contract, from the C library's memory functions

`run_layers_spec_memSpecs`: `RunLayersSpec S` from the placed code of `run_layers`, of its three closures and of
`twiddle`, and the contracts of the C library's memory functions (`MemSpecs`) with `Sm` bytes of stack,
`Sm + 1824 ≤ S`. It is `run_layers_live` at the entry that `RunLayersPre` fixes (`livePre_of`, `layersMore_of`), run as
the machine's steps (`quiet_run`).

The run of `run_layers_live` is one of `RunStepIn`, whose calls of the C library may be calls of `memmove`, `memset`
or `bcmp` too, so `quiet_run` takes all of `MemSpecs`; the closures' leaves are run from their placed code within the
caller's bytes (`oct_in`, `quad_in`, `lone_in`), so `twiddle` is placed rather than given by its contract.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64 (livePre_of layersMore_of layersWide_eq rowsOut_lt quiet_run)
open ProverX64V3Clmul.Ntt.GatheredRun (oct_in quad_in lone_in)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLive run_layers_live)

set_option Elab.async false

public section

/-- A runtime with the budget `B` and no state of its own: `quiet_run` reads only its budget. -/
def budgetRt (B : Nat) : Runtime where
  budget := B
  current := 0
  pre _ := True
  Inv _ _ := False
  inv_frame _ _ _ h _ := h
  inv_rec _ _ h := h.elim
  inv_tls _ _ _ h := h.elim

/-- **`run_layers` meets its contract**, its code, its closures' and `twiddle`'s placed, given the contracts of the C
library's memory functions with `Sm` bytes of stack, `Sm + 1824 ≤ S` (the radix-8 closure's 1600 bytes and the
driver's 224). -/
theorem run_layers_spec_memSpecs [Host] {rt : Runtime} {k kO kQ kL kT S : Nat}
    (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k)
    (hpO : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO)
    (hpQ : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ)
    (hpL : Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL)
    (hpT : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT) {Sm : Nat} (hM : MemSpecs rt Sm)
    (hS : Sm + 1824 ≤ S) : RunLayersSpec rt S := by
  obtain ⟨N0, rfl⟩ := Nat.exists_eq_add_of_le hS
  have hL : RunLayersLive (1824 + N0) := run_layers_live (NL := 1600) hp (oct_in hpO hpT (Nat.le_refl _))
    (quad_in hpQ hpT (by omega)) (lone_in hpL hpT (by omega)) (by omega)
  rw [Nat.add_assoc]
  intro a m h
  obtain ⟨ev, tb, hpre⟩ := livePre_of h (layersMore_of h)
  refine (quiet_run (rt := budgetRt Sm) hM (hL a.N ev tb a (budgetRt Sm) (fun _ => True) (fun _ => True) m hpre
    (fun _ _ => trivial) fun _ _ => trivial)).mono fun st h => ?_
  obtain ⟨hpc, hsp, hpost⟩ := h
  obtain ⟨ho, hf, -, hN, hs⟩ := hpre.layers
  refine .inl ⟨hpc, hsp, fun r hr l hl => ?_, hpost.same, hpost.saved⟩
  rw [← layersWide_eq hN ho hf hs (rowsOut_lt hpre hr) hl]
  exact hpost.rows r hr l hl

end

#guard_axioms run_layers_spec_memSpecs

end ProverAsm.Commit.X64.RunLayers.Driver
