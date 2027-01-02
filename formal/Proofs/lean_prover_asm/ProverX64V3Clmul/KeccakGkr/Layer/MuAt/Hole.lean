module

public import ProverX64V3Clmul.KeccakGkr.HoleLift
public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Spec
import ProverAsm.Heavy

/-!
# `mu_at` leaves the hole of the C library's data alone (x86-64)

`muAt_hole`: `mu_at`'s contract as `prove_layer` needs it, a return with the hole left alone (`HoleKept`), or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers ProverAsm.FieldE

public section

/-- **`mu_at`'s contract, the hole left alone.** -/
theorem muAt_hole [Host] {rt : Runtime} {S k kp : Nat} (hp : Placed ProtocolMuAt.code k) (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp)
    (hmal : MallocSpec rt S) (hcpy : MemcpySpec rt S) (hfree : FreeSpec rt S) (σ : RtState) (s : F192) :
    SpecOrAbort (Kraken.label! muAtLabel) (MuAtPre rt S σ s) fun m m' ↦ MuAtPost rt S σ s m m' ∧ HoleKept m m' := by
  intro m hm
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  have hA : ∀ {a : BitVec 64} {n T : Nat}, Area T σ m a n → Area T (withHole σ m.dmem) m a n := fun h ↦
    ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ not_own_withHole hn (h.1 i hi) (h.2.2.2 i hi)⟩
  refine (muAt_spec hp hpp (holeRt rt m.dmem) S (malloc_hole hmal) (memcpy_hole hcpy) (free_hole hfree) (withHole σ m.dmem) s m
    { hm with rt := rtPre_withHole hm.rt, out := hA hm.out, xp := hA hm.xp, one := hA hm.one, spill := hA hm.spill, rmfe := hA hm.rmfe }).mono fun st h ↦
    h.imp_left fun ⟨h1, h2, hsv, hdf, τ, hv, hF, hl⟩ ↦ ⟨h1, h2, ?_⟩
  obtain ⟨σ', rfl, hF', hn'⟩ := hF.unholed hn
  exact ⟨⟨⟨hsv.1, fun p hp hm' ↦ hsv.2 p (not_own_withHole hn hm' hp) hm'⟩, hdf, σ', hv, hF', hl⟩, fun p hp hu ↦ hn' p ⟨hp, hu⟩⟩

end

#guard_axioms muAt_hole

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
