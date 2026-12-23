module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# A frame's records: a leaf that moves forms

`Tables.GFacts.leafMv` for `Held`: a leaf that leaves a form's 24 bytes alone or copies them to another frame offset
(`Tables.movedOk`) makes the form a record at its new offset (`Held.leafMv`), its tree unchanged.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt movedOk)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The facts with other offsets of height `0`** (`GAt.setHz`). -/
theorem Held.setHz {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : Held rt σ0 m0 F P r pad g d) {hz : List Nat} (hok : r.HzOk hz) :
    Held rt σ0 m0 F P { r with hz := hz } pad g d := by
  obtain ⟨hdf, hP, hpad, σ, s, hrt, hperm, hnb, hat⟩ := h
  exact ⟨hdf, hP, hpad, σ, s, hrt, hperm, hnb, hat.setHz hok⟩

/-- **The facts across a leaf that moves forms**: `Held.leaf`, each form's bytes left alone or copied to the offset
`ρ` gives it (`hmv`), the other records' frame bytes left alone. -/
theorem Held.leafMv (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st)
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hwo : WriteOk N [] c lim = true)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn F { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedOk Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ F + 8 ∧ ρ q.1 + 24 ≤ F + 8)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz := by intro _ _ h; first | cases h | simp at h) :
    Held rt σ0 m0 F P (r.reloc ρ) pad g d1 := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  refine Held.leafWith hC hA hF hstd hbl hm hw hwo hF.2.2.1 fun s hat hag => ⟨s, hat.reloc ρ hag (fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)) (fun q hq => ?_) hz, .refl _⟩
  obtain ⟨h1, h2⟩ := hfr q hq
  have hok := List.all_eq_true.mp hmv q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
  simp only [movedOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨he, hu⟩ | hcp
  · rw [← he]
    exact untouched_same hm hb0 (by omega) hu
  · have hmap : Mapped (c.envAt k g st.data).mem0
        ((c.envAt k g st.data).base 0 + BitVec.ofNat 64 q.1) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs := copy_same hm hb0 (od := ρ q.1) (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact hs

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
