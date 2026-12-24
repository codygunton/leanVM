module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Ret

/-!
# An edge between two cuts of a drop

`next_df`: `At2.next` between two cuts (no bounds), the frame grown by `covered`. `fresh_drop`: a cut's
regions from `p` on are new at an edge, each read-only and inside the value (not born: the
function's to read) or inside a block (born: the blocks are outer memory, which callees free).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (apart_symm)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf at a cut** of the function: `B` has no bounds; the frame grows by `covered`. -/
theorem next_df (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 m0 st'.data (Out F xs σ0 S m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) B P' (gOf σ (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok hfr hal (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr) hP

/-- **A cut's regions from `p` on, new at an edge**: each read-only, of at least one byte, inside the
value (not born) or inside a block (born); the frame its only region not read-only. -/
theorem fresh_drop (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S) {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8))
    (hnro : ∀ r, r < B.rs.length → r ∉ B.ro → r = 0) {p : Nat}
    (hreg : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → r ∈ B.ro ∧ 0 < n ∧
      ((r ∉ B.born ∧ Inside rs b n) ∨ (r ∈ B.born ∧ Inside xs b n))) :
    Fresh2 m0 d (Out F xs σ0 S m0) B g' p := by
  have hC := ctx h hS
  obtain ⟨hrsA, hxsA, -⟩ := in_apart h
  have hnwrs : ∀ o ∈ rs, NoWrap o.1 o.2 := fun o ho => (hrsA o ho).1
  have hnwxs : ∀ o ∈ xs, NoWrap o.1 o.2 := fun o ho => (hxsA o ho).1
  intro r hr b n hb
  obtain ⟨hro, hn, hcase⟩ := hreg r hr b n hb
  have hfr : ∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      ∀ {os : List (BitVec 64 × Nat)}, Inside os b n → (∀ o ∈ os, NoWrap o.1 o.2) →
      (∀ o ∈ os, Apart o.1 o.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) → Apart b n b2 n2 :=
    fun r2 b2 n2 hne hb2 hro2 os hin hnw hap => by
      have hr2 : r2 = 0 := hnro r2 (regions_lt (B := B.toCut) hb2) (hro2.resolve_left (not_not.mpr hro))
      subst hr2
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact hin.apart hnw hn fun o ho => apart_frame hC (hap o ho)
  rcases hcase with ⟨hnb, hin⟩ | ⟨hbo, hin⟩
  · refine ⟨fun i hi => hk _ (inside_mine h hin hi).1, hin.noWrap hnwrs hn,
      fun r2 b2 n2 hne hb2 hro2 => hfr r2 b2 n2 hne hb2 hro2 hin hnwrs fun o ho => (hrsA o ho).2.1,
      fun _ i hi => (inside_mine h hin hi).not_out hC, fun hb' => absurd hb' hnb⟩
  · refine ⟨fun i hi => ?_, hin.noWrap hnwxs hn,
      fun r2 b2 n2 hne hb2 hro2 => hfr r2 b2 n2 hne hb2 hro2 hin hnwxs fun o ho => (hxsA o ho).2,
      fun hb' => absurd hbo hb', fun _ i hi => ?_⟩
    · obtain ⟨o, ho, j, hj, he⟩ := hin.byte hi
      rw [he]
      exact hk _ ((blk_facts h ho).2.1 j hj)
    · obtain ⟨o, ho, j, hj, he⟩ := hin.byte hi
      rw [he]
      exact .inl (.inr (.inr (blk_byte ho hj)))

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops
