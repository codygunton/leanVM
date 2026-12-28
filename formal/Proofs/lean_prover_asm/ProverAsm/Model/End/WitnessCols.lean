module

public import ProverAsm.Model.End.ProgramLaws
public import ProverAsm.Model.End.Repr
import ProverAsm.Heavy

/-!
# The columns of a witness stream in memory

`ColsLaw PR`: a witness element that `PR` lays out at `e` has its columns' `Vec` at `24`: the address, not null, the
number, and each column a `Vec` of values of three lanes, all data memory. As `NameLaw`, it asks nothing of the blocks.
`shimRepr_cols`: the pinned build's representation meets it.
-/

namespace ProverAsm.Model.End

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A witness element's columns.** -/
def ColsLaw (PR : ProgramRepr) : Prop :=
  ∀ {d : DataMem} {e : BitVec 64} {x : String × List (List E)}, PR.witnessElem d e x →
    ∃ a : BitVec 64, a ≠ 0 ∧ WordAt d (e + 32#64) 8 a.toNat ∧ WordAt d (e + 40#64) 8 x.2.length ∧
      ∀ j (hj : j < x.2.length), ∃ v : VecHdr, VecHdrAt d (a + BitVec.ofNat 64 (24 * j)) v x.2[j].length ∧
        ∀ q (hq : q < x.2[j].length), LanesAt d (v.ptr + BitVec.ofNat 64 (24 * q)) x.2[j][q]

end

public section

open ProverAsm.Model.End.Repr in
theorem shimRepr_cols : ColsLaw shimRepr := by
  intro d e x h
  have h : ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e x := h
  obtain ⟨hm, -, hc⟩ := h
  set r := restrict d ((e, 48) :: elemBlocks d e)
  -- A word of the restriction, data memory, is the memory's.
  have hw : ∀ {a : BitVec 64} {n o : Nat}, Mapped r a n → o + 8 ≤ n →
      WordAt d (a + BitVec.ofNat 64 o) 8 (wordOf r (a + BitVec.ofNat 64 o) 8) := fun {a n o} hmp ho ↦ by
    have hr : ∀ i < 8, r.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
      restrict_eq (by rw [addr_add]; exact hmp _ (by omega))
    exact ⟨fun i hi ↦ by rw [← hr i hi, addr_add]; exact hmp _ (by omega), wordOf_agree fun i hi ↦ (hr i hi).symm⟩
  have ptr : ∀ {a : BitVec 64}, (BitVec.ofNat 64 (wordOf r a 8)).toNat = wordOf r a 8 := fun {a} ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using wordOf_lt_pow r a 8)]
  obtain ⟨-, hl, -, -, hnz, -, hb⟩ := hc
  refine ⟨BitVec.ofNat 64 (wordOf r (e + BitVec.ofNat 64 32) 8), fun h0 ↦ hnz ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · have := congrArg BitVec.toNat h0
    rw [ptr] at this
    exact this
  · rw [ptr]
    exact hw (o := 32) hm (by decide)
  · have h40 := hw (o := 40) hm (by decide)
    rw [show wordOf r (e + BitVec.ofNat 64 40) 8 = x.2.length from hl] at h40
    exact h40
  · obtain ⟨hmj, -, hl', hle', -, -, -, hb'⟩ := hb j hj
    refine ⟨⟨BitVec.ofNat 64 (wordOf r (elemAddr (wordOf r (e + BitVec.ofNat 64 32) 8) 24 j + BitVec.ofNat 64 0) 8),
      BitVec.ofNat 64 (wordOf r (elemAddr (wordOf r (e + BitVec.ofNat 64 32) 8) 24 j + BitVec.ofNat 64 8) 8)⟩,
      ⟨?_, ?_, ?_, ?_⟩, fun q hq ↦ ?_⟩
    · rw [ptr]
      have h0 := hw (o := 0) hmj (by decide)
      rw [BitVec.add_zero] at h0 ⊢
      exact h0
    · rw [ptr]
      exact hw (o := 8) hmj (by decide)
    · have h16 := hw (o := 16) hmj (by decide)
      rw [show wordOf r _ 8 = x.2[j].length from hl'] at h16
      exact h16
    · rw [ptr]
      exact hle'
    · obtain ⟨hmq, l0, l1, l2⟩ := hb' q hq
      refine ⟨?_, ?_, ?_⟩
      · have w := hw (o := 0) hmq (by decide)
        rw [show wordOf r _ 8 = x.2[j][q].c0.lane.toNat from l0] at w
        rwa [BitVec.add_zero] at w
      · have w := hw (o := 8) hmq (by decide)
        rwa [show wordOf r _ 8 = x.2[j][q].c1.lane.toNat from l1] at w
      · have w := hw (o := 16) hmq (by decide)
        rwa [show wordOf r _ 8 = x.2[j][q].c2.lane.toNat from l2] at w

end

#guard_axioms shimRepr_cols

end ProverAsm.Model.End
