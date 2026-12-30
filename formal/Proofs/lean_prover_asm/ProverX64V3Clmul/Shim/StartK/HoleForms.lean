module

public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.Execute.Holed

/-!
# `push_mut`'s and a drop glue's contracts, with the hole left alone

`PushMutSpecH` and `F192VecVecDropSpecH` are `PushMutSpec` and `F192VecVecDropSpec` of `Shim/Start/Callees.lean` with `HoleKept` at the return. `PushMutSpec.hole`:
a copy of `push_mut` that meets the contract there for every runtime leaves the hole alone. The proof takes that contract at `rt.holed H`
(`Execute/Holed.lean`), with `H` the hole's bytes that are not data memory at the entry.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned)
open ProverX64V3Clmul.DropGlue (GlueSpecH vecVecFree vecVecReads VecOk)
open ProverX64V3Clmul.Shim.Start (PushMutSpec)

@[expose] public section

/-- **`push_mut`'s contract with the hole left alone**: `PushMutSpec`'s, and `HoleKept`. -/
def PushMutSpecH [Host] (sym : Label) (size : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (e : List UInt8), Spec (Kraken.label! sym)
    (fun m ↦ let v := reg m .rdi; let cap := fieldOf m.dmem v 0
        let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1); let len := fieldOf m.dmem v 2
      Callees.FPre rt S σ [(.rdi, 24)] m ∧ e.length = size ∧ BytesAt m.dmem (reg m .rsi) e ∧
        len < cap ∧ size * cap < 2 ^ 63 ∧ (ptr, size * cap) ∈ σ.live ∧
        Disjoint [(reg m .rsi, size), (ptr, size * cap), (v, 24), stackRegion m S] ∧
        NotOwned σ [(reg m .rsi, size)] ∧ GotApart (reg m .rsi) size)
    (fun m m' ↦ let v := reg m .rdi; let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1)
        let len := fieldOf m.dmem v 2
      m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange v 24 p ∨
          InRange (ptr + BitVec.ofNat 64 (size * len)) size p) m m' ∧ NoGift σ σ' m ∧
        σ'.live = σ.live ∧ fieldOf m'.dmem v 0 = fieldOf m.dmem v 0 ∧
        fieldOf m'.dmem v 1 = fieldOf m.dmem v 1 ∧ fieldOf m'.dmem v 2 = len + 1 ∧
        BytesAt m'.dmem (ptr + BitVec.ofNat 64 (size * len)) e ∧ HoleKept m m')

/-- `F192VecVecDropSpec` with the hole left alone (`GlueSpecH`). -/
def F192VecVecDropSpecH [Host] := GlueSpecH ProverX64V3Clmul.Field.Gf264x3F192Vec.entryLabel 24
  VecOk vecVecFree vecVecReads

end

public section

/-- **A copy of `push_mut` that meets `PushMutSpec` for every runtime leaves the hole alone.** -/
theorem PushMutSpec.hole [Host] {sym : Label} {size S : Nat} (h : ∀ rt, PushMutSpec sym size rt S) (rt : Runtime) :
    PushMutSpecH sym size rt S := by
  intro σ e m ⟨⟨hdf, hrt, hobj, hpw⟩, hlen, hb, hroom, hcap, hlive, hdis, hown, hgot⟩
  let H : BitVec 64 → Prop := fun p ↦ InHole p ∧ m.dmem.get? p = none
  have hH : ∀ p, H p → m.dmem.get? p = none := fun _ hp ↦ hp.2
  have hbm : Mapped m.dmem (reg m .rsi) size := fun i hi ↦ by rw [hb i (hlen ▸ hi)]; rfl
  refine (h (rt.holed H) (σ.holed H) e m
    ⟨⟨hdf, hrt.holed hH, fun o ho ↦ ?_, hpw⟩, hlen, hb, hroom, hcap, hlive, hdis, ?_, hgot⟩).mono ?_
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hobj o ho
    exact ⟨h1, h2, h3, fun i hi ↦ RtState.holed_not_own hH (h4 i hi) (h1 i hi), h5⟩
  · intro p hp
    refine RtState.holed_not_own hH (hown p hp) ?_
    obtain ⟨r, hr, hq⟩ := hp
    obtain rfl := List.mem_singleton.mp hr
    exact hbm.isSome_of_inRange hq
  · rintro st ⟨hpc, hsp, hdf', σ', hpost, hng, hl, h0, h1, h2, hbs⟩
    obtain ⟨hH', σ1, rfl, hp1⟩ := RtPostRel.unholed hpost hH
    refine ⟨hpc, hsp, hdf', σ1, hp1, fun p hp ↦ ?_, hl, h0, h1, h2, hbs, fun p hp hn ↦ ?_⟩
    · rcases hng p (.inl hp) with (h | h) | h
      · exact .inl h
      · exact .inr (Option.isNone_iff_eq_none.mpr (hH p h))
      · exact .inr h
    · exact Option.isNone_iff_eq_none.mpr (hH' p ⟨hp, Option.isNone_iff_eq_none.mp hn⟩)

end

#guard_axioms PushMutSpec.hole

end ProverX64V3Clmul.Shim.StartK
