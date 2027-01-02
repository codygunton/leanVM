module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fence
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Bus.X64.LayoutOf.StackOffsets.HoleGuard
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Whir.Open.Ring.Pre
import ProverAsm.Heavy

/-!
# The share's fold leaves the hole alone, and ends only at a refused allocation

`FoldHalvesPost` does not say that `from_iter` keeps the hole. Its contract holds for every runtime, so it does: `fold_ends` takes it at the runtime that keeps the hole's unmapped bytes (`Runtime.fence`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Bus.Closure7Closure0FromIter (code)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)

public section

/-- **`from_iter` of the share's fold returns, with the hole left alone, or ends at a refused allocation.** -/
theorem fold_ends [Host] {k : Nat} {S Sr : Nat} (hp : Placed code k) {rt : Runtime} (hmal : MallocSpec rt Sr) (hS : Sr + 48 ≤ S) (σ : RtState) (v : List LeanVM.Parameters.E) (r : LeanVM.Parameters.E) (ptr rp : BitVec 64) :
    SpecOrAbort (Kraken.label! foldHalvesLabel) (FoldHalvesPre rt S σ v r ptr rp) fun m m' ↦ FoldHalvesPost rt S σ v r m m' ∧ HoleKept m m' := by
  intro m hpre
  let H : BitVec 64 → Prop := fun p ↦ InHole p ∧ (m.dmem.get? p).isNone
  have hH : ∀ p, H p → InHole p := fun _ h ↦ h.1
  have hn : ∀ p, H p → (m.dmem.get? p).isNone := fun _ h ↦ h.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hpre
  have mapU : ∀ {a : BitVec 64} {n : Nat}, UsizeAt m.dmem a n → ∀ i < 8, (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome := fun h i hi ↦ by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]; rfl
  have hit : ∀ i < 24, (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    have add : ∀ o j, off (reg m .rsi) o + BitVec.ofNat 64 j = reg m .rsi + BitVec.ofNat 64 (o + j) := fun o j ↦ by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i) with h | h | h
    · exact mapU h7 i h
    · have := mapU h8 (i - 8) (by omega)
      rwa [add, show 8 + (i - 8) = i by omega] at this
    · have := mapU h9 (i - 16) (by omega)
      rwa [add, show 16 + (i - 16) = i by omega] at this
  have hreg : Regions (σ.guard H) m S [(reg m .rdi, 24), (reg m .rsi, 24), (ptr, 24 * v.length), (rp, 24)] := by
    refine ⟨fun q hq ↦ ?_, h14.2⟩
    obtain ⟨q1, q2, q3⟩ := h14.1 q hq
    refine ⟨q1, fun i hi ↦ RtState.not_guard hn ?_ (q2 i hi), q3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact h6 i hi
    · exact hit i hi
    · exact ProverAsm.Whir.Open.Ring.es_mapped h12 i hi
    · exact ProverAsm.Whir.Open.Ring.es_mapped h13 i hi
  have htab : ∀ t ∈ tableRegions foldHalvesTables, ∀ i < t.2, ¬ (σ.guard H).own (t.1 + BitVec.ofNat 64 i) := fun t ht i hi ↦ RtState.not_guard hn (by
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    rw [(h3 t0 ht0).1.1 i hi]; rfl) (h4 t ht i hi)
  have hrun := foldHalves_allocs hp (hmal.fence hH) hS (σ.guard H) v r ptr rp m ⟨h1.fence hn, h2, h3, htab, h5, h6, h7, h8, h9, h10, h11, h12, h13, hreg⟩
  refine hrun.mono fun st' hs ↦ hs.imp (fun ⟨hpc, hsp, hq⟩ ↦ ⟨hpc, hsp, ?_⟩) .of_stop
  obtain ⟨τ, p, k1, k0, k2, k3, k4, k5⟩ := hq
  obtain ⟨σ', rfl, k1, hn'⟩ := k1.of_fence hn
  refine ⟨⟨σ', p, k1, fun q hq ↦ (k0 q (.inl hq)).elim (fun h ↦ h.elim .inl fun h ↦ .inr (hn _ h)) .inr, k2, k3, k4.imp_right fun ⟨k4, ⟨⟨q1, q2, q3⟩, q4, q5⟩, k6⟩ ↦ ⟨k4, ⟨⟨q1, q2, fun i hi ↦ ?_⟩, q4, q5⟩, k6⟩, k5⟩, fun p hq hu ↦ hn' p ⟨hq, hu⟩⟩
  obtain ⟨r1, r2, r3⟩ := q3 i hi
  exact ⟨r1.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl (hn _ h))) .inr, fun ho ↦ r2 (.inl ho), r3⟩

#guard_axioms fold_ends

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
