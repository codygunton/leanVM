module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Med3
public import ProverAsm.Runtime.Hole

/-!
# `median3_rec<(K, Vec<u16>)>` without a stop, the hole left alone

`Median3Spec` lets the callee change bytes that were not data memory at its entry, as every `RtPost`
does. Its code changes none: the contract holds for every runtime, so also for the one that owns, beside
the runtime's bytes, those that are not data memory at the entry, and whose invariant says that they
still are not (`med3_spec`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Med3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort ProverAsm.Bus.X64.Sort.Median3K
open ProverX64V3Clmul.Isa.FieldKClosure02
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

set_option Elab.async false

@[expose] public section

theorem not_none {α : Type} {o : Option α} (h : o.isSome) : ¬o.isNone := by
  cases o <;> simp_all

/-- The runtime `rt` at `σ` that also owns the bytes `m` does not map, which stay so, and that keeps the data memory
of `σ`'s bytes. -/
theorem runtime_unm (rt : Runtime) (σ : RtState) (m : MachineData) :
    ∃ rt' : Runtime, ∀ σ' d, rt'.Inv σ' d ↔ ((∀ p, σ.own p → σ'.own p) ∧
      (∀ p, (m.dmem.get? p).isNone → σ'.own p) ∧ σ'.tls = σ.tls ∧ σ'.thr = σ.thr ∧ σ'.arg = σ.arg) ∧ rt.Inv σ d ∧
      (∀ p, (m.dmem.get? p).isNone → (d.get? p).isNone) ∧
      ∀ p, σ.own p → (m.dmem.get? p).isSome → (d.get? p).isSome := by
  refine ⟨⟨rt.budget, rt.current, rt.pre, fun σ' d => _, ?_, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · exact fun _ d d' ⟨h1, h2, h3, h4⟩ he => ⟨h1, rt.inv_frame σ d d' h2 fun p hp => he p (h1.1 p hp),
      fun p hp => by rw [he p (h1.2.1 p hp)]; exact h3 p hp, fun p ho hp => by rw [he p (h1.1 p ho)]; exact h4 p ho hp⟩
  · rintro σ' d ⟨⟨ho, -, e1, e2, e3⟩, h2, -, -⟩ i hi ht
    rw [e1] at ht
    obtain ⟨h, v, hv, hv1, hv0⟩ := rt.inv_rec σ d h2 i hi ht
    unfold ThreadRec
    rw [e1, e2, e3]
    exact ⟨fun q hq => ho q (h q hq), v, hv, hv1, fun h0 => ⟨fun q hq => ho q ((hv0 h0).1 q hq), (hv0 h0).2⟩⟩
  · rintro σ1 σ2 d ⟨⟨-, -, e1, e2, -⟩, -⟩ ⟨⟨-, -, e1', e2', -⟩, -⟩ i - -
    exact ⟨by rw [e1, e1'], by rw [e2, e2']⟩

/-- **`median3_rec<(K, Vec<u16>)>`'s contract** on runs shorter than `8^d`, with `64 d` bytes of stack: it
returns, leaves the hole alone and releases no data memory. -/
theorem med3_spec [Host] {rt : Runtime} {S k d : Nat} (hp : Placed code k) (hS : 64 * d ≤ S) :
    ∀ σ (xs : List Ent) v, Spec (Kraken.label! med3Label)
      (fun m => Median3Pre rt S σ EntAt 32 xs v m ∧ (reg m .rcx).toNat < 8 ^ d)
      (fun m m' => Median3Post rt S σ 32 xs.length v m m' ∧ HoleKept m m' ∧ Kept m.dmem m'.dmem) := by
  intro σ xs v m ⟨hpre, hlt⟩
  obtain ⟨rt', hrt'⟩ := runtime_unm rt σ m
  obtain ⟨⟨hst, hinv, hlive, hscr, hgot, hgs⟩, hv, h1, hruns, hend, hreg, hdf⟩ := hpre
  have hpre' : Median3Pre rt' S { σ with own := fun p => σ.own p ∨ (m.dmem.get? p).isNone } EntAt 32 xs v m := by
    refine ⟨⟨hst, (hrt' _ _).mpr ⟨⟨fun _ h => .inl h, fun _ h => .inr h, rfl, rfl, rfl⟩, hinv, fun _ h => h, fun _ _ h => h⟩,
      ⟨fun b hb i hi h => h.elim (hlive.1 b hb i hi) (not_none ((hlive.2.2 b hb).1 i hi)), hlive.2⟩,
      fun p hp h => h.elim (hscr p hp) (not_none (hst.2.2.isSome_of_inRange hp)),
      ⟨fun l hl => ⟨(hgot.1 l hl).1, (hgot.1 l hl).2.1, fun i hi h =>
        h.elim ((hgot.1 l hl).2.2 i hi) (not_none ((hgot.1 l hl).1.1 i hi))⟩, hgot.2⟩, hgs⟩,
      hv, h1, hruns, hend, ⟨fun r hr => ⟨(hreg.1 r hr).1, fun i hi h => ?_, (hreg.1 r hr).2.2⟩, hreg.2⟩, hdf⟩
    refine h.elim ((hreg.1 r hr).2.1 i hi) (not_none ?_)
    obtain rfl := List.mem_singleton.mp hr
    exact ElemsAt.mapped entAt_mapped hv i hi
  refine (Median3K.median3_pow (Stp := fun _ => False) C entAt_local entAt_mapped hp (hp.label (j := 0) rfl) d S hS _
    xs v m ⟨hpre', hlt⟩).mono fun st h => ?_
  obtain ⟨e1, e2, ⟨hsv, hi, hl, hso, -, hg⟩, hr, hdf'⟩ := h.resolve_right id
  obtain ⟨-, hi1, hi2, hi3⟩ := (hrt' _ _).mp hi
  have hk : Kept m.dmem st.data.dmem := fun p hp => by
    by_cases ho : σ.own p
    · exact hi3 p ho hp
    · exact hsv.2 p (fun h => h.elim (fun h => h.elim ho (not_none hp)) id) hp
  refine ⟨e1, e2, ⟨⟨⟨hsv.1, fun p _ => hk p⟩, hi1, ⟨fun b hb i h ho => hl.1 b hb i h (.inl ho), hl.2⟩, hso.mono fun p h => ?_,
    fun _ h => .inl h, ⟨fun l h => ⟨(hg.1.1 l h).1, (hg.1.1 l h).2.1, fun i hi ho => (hg.1.1 l h).2.2 i hi (.inl ho)⟩,
      hg.1.2⟩, hg.2⟩, hr, hdf'⟩, fun p _ hn => hi2 p hn, hk⟩
  rcases h with (h | h) | h | h | h
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inl h)
  · exact h.elim
  · exact .inr (.inr (.inr h))

end

#guard_axioms med3_spec

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Med3
