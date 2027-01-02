module

public import ProverAsm.Bus.X64.LeafFns.Kit
import ProverAsm.Contract.Prove.ImageTransform

/-!
# The entry of a function, its regions given by what they are

`AtO.begin`: the entry cut `Cut2.entry`, its regions the frame and the ranges `Rs`. A range is data memory that the runtime does not hand out, off the stack. The written ones
are apart from the others; the read-only ones may overlap each other. `AtO.start` (`LayoutOf/Fn/Entry.lean`) asks also that each object is off the GOT slots, which a contract on
`inputs` does not say.
-/

namespace ProverAsm.Bus.X64.LeafFns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base apart_of_disjoint)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks)
open ProverX64V3Clmul.KeccakGkr (inRange_num toNat_sub_of_le scratchRet_iff)

public section

variable [Host] {z : Pm} {k : Nat} {rest : List (Nat × Nat)} {labs : List (Label × Nat)} {lw : List Write} {ret : Nat}
  {ro wr : List Nat} {bd : List (Sym × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} {Rs : List Blk}

/-- **The function starts at its entry cut**, the regions after the frame `Rs`. -/
theorem AtO.begin (C : z.Ok)
    (hR : (Cut2.entry z.F rest labs lw ret ro bd).regions (entryG z.m0 z.F labs) = (z.base, z.F + 8) :: Rs)
    (hreg : ∀ b ∈ Rs, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → (z.m0.dmem.get? a).isSome ∧ ¬ z.Src a ∧ ¬ scratchRet z.m0 z.S a)
    (hdis : ∀ (i j : Nat) (b b' : Blk), Rs[i]? = some b → Rs[j]? = some b' → i + 1 ∉ ro → i ≠ j → ∀ a, InRange b.1 b.2 a → ¬ InRange b'.1 b'.2 a)
    (hk : ∀ w ∈ lw, ∀ i < w.n, z.m0.dmem.get? (((Cut2.entry z.F rest labs lw ret ro bd).envAt k (entryG z.m0 z.F labs) z.m0).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval ((Cut2.entry z.F rest labs lw ret ro bd).envAt k (entryG z.m0 z.F labs) z.m0)) i))
    (hbd : ∀ q ∈ bd, (q.1.eval ((Cut2.entry z.F rest labs lw ret ro bd).envAt k (entryG z.m0 z.F labs) z.m0)).toNat < q.2)
    (hwr : ∀ r ∈ wr, 0 < r ∧ ∃ b, Rs[r - 1]? = some b ∧ b ∈ z.wl)
    (hP : ∀ d' : DataMem, (∀ a, InRegions z.gv a → d'.get? a = z.m0.dmem.get? a) → P (entryG z.m0 z.F labs) d') :
    AtO z k (Rs.length + 1) wr (Cut2.entry z.F rest labs lw ret ro bd) (fun _ ↦ z.gv) P (entryG z.m0 z.F labs) ⟨z.m0, Host.addrOf k⟩ := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have hfr : ∀ a, InRange z.base (z.F + 8) a → scratchRet z.m0 z.S a ∧
      ¬ InRange (rspOf z.m0 - BitVec.ofNat 64 z.S) (z.S - z.F) a := fun a ha ↦ by
    rw [inRange_num s4 (by omega)] at ha
    rw [scratchRet_iff s1 s2, inRange_num (toNat_sub_of_le s1) (by omega)]
    omega
  have hlow : ∀ a, InRange (rspOf z.m0 - BitVec.ofNat 64 z.S) (z.S - z.F) a → scratchRet z.m0 z.S a := fun a h ↦ by
    rw [inRange_num (toNat_sub_of_le s1) (by omega)] at h
    rw [scratchRet_iff s1 s2]
    omega
  have get : ∀ {r : Nat} {b : Blk}, ((Cut2.entry z.F rest labs lw ret ro bd).regions (entryG z.m0 z.F labs))[r]? = some b →
      (r = 0 ∧ b = (z.base, z.F + 8)) ∨ ∃ j, r = j + 1 ∧ Rs[j]? = some b := fun {r b} h ↦ by
    rw [hR] at h
    match r with
    | 0 => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | j + 1 => exact .inr ⟨j, rfl, h⟩
  have hall : ∀ {r : Nat} {b : Blk}, ((Cut2.entry z.F rest labs lw ret ro bd).regions (entryG z.m0 z.F labs))[r]? = some b →
      0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → (z.m0.dmem.get? a).isSome ∧ ¬ z.Out a := fun {r b} h ↦ by
    rcases get h with ⟨-, rfl⟩ | ⟨j, -, hj⟩
    · refine ⟨Nat.succ_pos _, by show z.base.toNat + (z.F + 8) ≤ _; omega, fun a ha ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hfr a ha
      obtain ⟨h3, h4, -⟩ := C.stack_byte h1
      exact ⟨h3, fun h ↦ h.elim h4 h2⟩
    · obtain ⟨h0, h1, h2⟩ := hreg _ (List.mem_of_getElem? hj)
      refine ⟨h0, h1, fun a ha ↦ ?_⟩
      obtain ⟨h3, h4, h5⟩ := h2 a ha
      exact ⟨h3, fun h ↦ h.elim h4 fun h ↦ h5 (hlow a h)⟩
  refine At2.toRel (At2.entry2b ⟨fun r b n h ↦ (hall h).2.1, fun r b n h i hi ↦ ((hall h).2.2 _ (inRange_base hi)).1,
    fun r r2 b b2 n n2 hr hne h h' ↦ ?_⟩ hk (fun r b n h i hi ↦ ((hall h).2.2 _ (inRange_base hi)).2) hbd ⟨fun r hr ↦ ?_, z.σ0, ?_⟩)
  · obtain ⟨p1, w1, -⟩ := hall h
    obtain ⟨p2, w2, -⟩ := hall h'
    refine apart_of_disjoint w1 w2 p1 p2 fun a ha ha' ↦ ?_
    rcases get h with ⟨rfl, e⟩ | ⟨j, rfl, hj⟩ <;> rcases get h' with ⟨rfl, e'⟩ | ⟨j', rfl, hj'⟩
    · exact hne rfl
    · cases e
      exact ((hreg _ (List.mem_of_getElem? hj')).2.2 a ha').2.2 (hfr a ha).1
    · cases e'
      exact ((hreg _ (List.mem_of_getElem? hj)).2.2 a ha).2.2 (hfr a ha').1
    · exact hdis j j' _ _ hj hj' hr (by omega) a ha ha'
  · obtain ⟨h0, b, hj, hb⟩ := hwr r hr
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨by omega, fun b' hb' ↦ ?_⟩
    rcases get hb' with ⟨rfl, -⟩ | ⟨j, rfl, hj'⟩
    · omega
    · rw [Nat.add_sub_cancel, hj'] at hj
      cases hj
      exact hb
  · have hbl : blks (Rs.length + 1) (Cut2.entry z.F rest labs lw ret ro bd) (entryG z.m0 z.F labs) = [] := by
      refine List.drop_eq_nil_of_le ?_
      show ((Cut2.entry z.F rest labs lw ret ro bd).regions (entryG z.m0 z.F labs)).length ≤ _
      rw [hR]
      simp
    rw [hbl]
    exact C.held hP

end

#guard_axioms AtO.begin

end ProverAsm.Bus.X64.LeafFns
