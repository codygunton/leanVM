module

public import ProverX64V3Clmul.Hints.Insert.Place
public import ProverAsm.Runtime.X64.CallRule

/-!
# `Index::insert`'s entry (x86-64)

`entry_at`: the caller's state is at the entry cut, the outer memory the runtime's, the callees'
stack and the old blocks (`OutI`). `Geo`: the numbers the precondition's regions give (the stack,
the `Index`, the table's blocks, pairwise apart). `entry_leaf`: the entry walk's four leaves, by
the growth check: the probe's start (`TF`, the table as at the entry) when the key fits, a stop, or
`malloc`'s call.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

@[expose] public section

/-- `InsertPre` but for the stack the re-insertion's call needs. -/
def BasePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : IndexHdr) (t : Index)
    (m : MachineData) : Prop :=
  RtPre rt (S + insertFrame) σ m ∧ CallRule m ∧ IndexAt m.dmem (aOf m) h t ∧ t.WF ∧
    HeapOk σ m (S + insertFrame) (aOf m, indexBytes) (h.blocks t.slots.size) ∧ xOf m ≠ 0 ∧
    ∀ j, ¬ t.Mem (xOf m) j

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 80 (gotLabs syms)

/-- At the entry: the direction flag. -/
def PE (_ : Nat → BitVec 64) (d : MachineData) : Prop := d.df = false

/-- **The numbers of the precondition's regions**: the stack below `R` (the entry's RSP, `S + 80`
bytes and the return address), the `Index` at `A`, the slots at `Sl` (`16 n` bytes) and the tags
at `T` (`n` bytes), not wrapping and pairwise apart. -/
structure Geo (R S A Sl T n : Nat) : Prop where
  rs : S + 80 ≤ R
  r8 : R + 8 ≤ 2 ^ 64
  a : A + 56 ≤ 2 ^ 64
  sl : Sl + 16 * n ≤ 2 ^ 64
  t : T + n ≤ 2 ^ 64
  a_st : A + 56 ≤ R - (S + 80) ∨ R + 8 ≤ A
  sl_st : Sl + 16 * n ≤ R - (S + 80) ∨ R + 8 ≤ Sl
  t_st : T + n ≤ R - (S + 80) ∨ R + 8 ≤ T
  a_sl : A + 56 ≤ Sl ∨ Sl + 16 * n ≤ A
  a_t : A + 56 ≤ T ∨ T + n ≤ A
  sl_t : Sl + 16 * n ≤ T ∨ T + n ≤ Sl

end

public section

theorem geo_of {S : Nat} {m0 : MachineData} {hc : IndexHdr} {n : Nat}
    (hap : Disjoint (stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) :: hc.blocks n))
    (hs : S + insertFrame ≤ (rspOf m0).toNat) :
    Geo (rspOf m0).toNat S (aOf m0).toNat hc.slots.toNat hc.tags.toNat n := by
  obtain ⟨hnw, hpw⟩ := hap
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  have h0 := hnw _ (List.mem_cons_self ..)
  have h1 := hnw (aOf m0, indexBytes) (by simp)
  have h2 := hnw (hc.slots, 16 * n) (by simp [IndexHdr.blocks])
  have h3 := hnw (hc.tags, n) (by simp [IndexHdr.blocks])
  simp only [IndexHdr.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  have s1 := hpw.1.1
  have s2 := hpw.1.2.1
  have s3 := hpw.1.2.2
  have a2 := hpw.2.1.1
  have a3 := hpw.2.1.2
  have b23 := hpw.2.2.1
  unfold stackRegion NoWrap at h0 h1 h2 h3
  unfold stackRegion Apart at s1 s2 s3 a2 a3 b23
  simp only [hst] at h0 s1 s2 s3
  have hIF : insertFrame = 80 := rfl
  have hIB : indexBytes = 56 := rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- A byte of the old blocks, as numbers. -/
theorem inRegions_blocks {hc : IndexHdr} {n : Nat} {p : BitVec 64}
    (hS : hc.slots.toNat + 16 * n ≤ 2 ^ 64) (hT : hc.tags.toNat + n ≤ 2 ^ 64)
    (h : InRegions (hc.blocks n) p) :
    (hc.slots.toNat ≤ p.toNat ∧ p.toNat < hc.slots.toNat + 16 * n) ∨
      (hc.tags.toNat ≤ p.toNat ∧ p.toNat < hc.tags.toNat + n) := by
  obtain ⟨r, hr, hp⟩ := h
  simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl ((Runtime.inRange_iff hS).mp hp)
  · exact .inr ((Runtime.inRange_iff hT).mp hp)

/-- The callees' stack, as numbers. -/
theorem inRange_low {m0 : MachineData} {S : Nat} (hs : S + insertFrame ≤ (rspOf m0).toNat)
    {p : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)) S p) :
    (rspOf m0).toNat - (S + 80) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 80 := by
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  have hIF : insertFrame = 80 := rfl
  rw [Runtime.inRange_iff (by rw [hst]; have := (rspOf m0).isLt; omega), hst] at h
  omega

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat}

theorem g0_17 : g0 m0 17 = rspOf m0 - 80#64 := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_a : g0 m0 Reg64.rdi.idx = aOf m0 :=
  (entryG_low (by decide)).trans (fixedG_reg m0 80 .rdi)

theorem g0_18 : g0 m0 18 = gotAddr "malloc" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_19 : g0 m0 19 = gotAddr "calloc" := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_20 : g0 m0 20 = gotAddr "free" := by
  show entryG _ _ _ 20 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

omit [Host] in
theorem syms_rt {l : Label} (hl : l ∈ syms) : l ∈ runtimeSyms := by
  simp only [syms, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> decide

/-- The entry's regions. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entryC.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 88) ∨ (r = 1 ∧ b = g Reg64.rdi.idx ∧ n = 56) ∨
      (r = 2 ∧ b = g 18 ∧ n = 8) ∨ (r = 3 ∧ b = g 19 ∧ n = 8) ∨ (r = 4 ∧ b = g 20 ∧ n = 8) := by
  have h' : (entryC.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [show entryC.rs = [(17, 88), (Reg64.rdi.idx, 56), (18, 8), (19, 8), (20, 8)] from rfl] at h'
  match r, h' with
  | 0, h' => simp at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | 3, h' => simp at h'; exact .inr (.inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)))
  | 4, h' => simp at h'; exact .inr (.inr (.inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩)))
  | r + 5, h' => simp at h'

omit [Host] in
/-- A mapped range holds its bytes. -/
theorem mapped_at {d : DataMem} {b : BitVec 64} {n : Nat} (h : Mapped d b n) {q : BitVec 64}
    (hq : InRange b n q) : (d.get? q).isSome := by
  have := h (q - b).toNat hq
  have e : b + (q - b) = q := by rw [BitVec.add_comm]; exact BitVec.sub_add_cancel q b
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, e] at this

/-- The entry's regions, at the entry's ghosts. -/
theorem entry_regions0 {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entryC.envAt k (g0 m0) d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - 80#64 ∧ n = 88) ∨ (r = 1 ∧ b = aOf m0 ∧ n = 56) ∨
      (2 ≤ r ∧ r ≤ 4 ∧ n = 8 ∧ ∃ l ∈ syms, b = gotAddr l) := by
  rcases entry_regions h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, g0_17, rfl⟩
  · exact .inr (.inl ⟨rfl, g0_a, rfl⟩)
  · exact .inr (.inr ⟨by decide, by decide, rfl, _, by simp [syms], g0_18⟩)
  · exact .inr (.inr ⟨by decide, by decide, rfl, _, by simp [syms], g0_19⟩)
  · exact .inr (.inr ⟨by decide, by decide, rfl, _, by simp [syms], g0_20⟩)

omit [Host] in
/-- A byte of the frame (`80` below the entry's RSP, `88` bytes) is on the call's stack, above
the callees'. -/
theorem frame_stack {A Sl T n : Nat} (G : Geo (rspOf m0).toNat S A Sl T n) {p : BitVec 64}
    (hp : InRange (rspOf m0 - 80#64) 88 p) :
    scratchRet m0 (S + insertFrame) p ∧
      ¬ InRange (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)) S p ∧
      (rspOf m0).toNat - 80 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := by
  have hIF : insertFrame = 80 := rfl
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by have := G.rs; omega)
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le (by have := G.rs; omega)
  have := G.r8
  have := G.rs
  rw [Runtime.inRange_iff (by rw [h80]; omega), h80] at hp
  refine ⟨?_, ?_, by omega, by omega⟩
  · unfold scratchRet
    rw [Runtime.inRange_iff (by rw [hst]; omega), hst]; omega
  · rw [Runtime.inRange_iff (by rw [hst]; omega), hst]; omega

/-- **The entry is at `entryC`.** -/
theorem entry_at (hpre : BasePre rt S σ hc t m0) :
    AtI k S σ m0 (hc.blocks t.slots.size)
      entryC PE (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hrt, hdf, -, -, ⟨hbl, hmap, hdisj, hno, hga⟩, -, -⟩ := hpre
  have G := geo_of hdisj hrt.1.1
  have hgs := hrt.2.2.2.2.1
  have hgo := hrt.2.2.2.2.2
  have := G.rs
  have := G.r8
  have := G.a
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
  have hFnw : NoWrap (rspOf m0 - 80#64) 88 := by unfold NoWrap; rw [h80]; omega
  have hAnw : NoWrap (aOf m0) 56 := G.a
  -- A GOT slot's bytes: off the stack and the `Index`.
  have hgotF : ∀ l ∈ syms, Apart (rspOf m0 - 80#64) 88 (gotAddr l) 8 := fun l hl ↦
    Hints.apart_of_notIn (by decide) (by decide) hFnw fun i hi hin ↦
      hgo l (syms_rt hl) i hi (frame_stack G hin).1
  have hgotA : ∀ l ∈ syms, Apart (aOf m0) 56 (gotAddr l) 8 := fun l hl ↦
    Hints.apart_of_notIn (by decide) (by decide) hAnw fun i hi hin ↦ hga l (syms_rt hl) i hi hin
  have hFA : Apart (rspOf m0 - 80#64) 88 (aOf m0) 56 := by
    unfold Apart; rw [h80]; have := G.a_st; omega
  have hwf : (entryC.envAt k (g0 m0) m0).WFRo := by
    refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
    · rcases entry_regions0 h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, rfl, l, hl, rfl⟩
      · exact hFnw
      · exact hAnw
      · exact (hgs.1 l (syms_rt hl)).2.1
    · show (m0.dmem.get? _).isSome
      rcases entry_regions0 h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, rfl, l, hl, rfl⟩
      · have hs := frame_stack G (inRange_off0 (b := rspOf m0 - 80#64) hi)
        exact mapped_at hrt.1.2.2 hs.1
      · exact hmap i hi
      · exact (hgs.1 l (syms_rt hl)).1.1 i hi
    · have hr' : r ∉ [2, 3, 4] := hr
      have hap : ∀ {b b' : BitVec 64} {n n' : Nat}, Apart b n b' n' →
          b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat := id
      have hsym : ∀ {b b' : BitVec 64} {n n' : Nat}, Apart b n b' n' →
          b'.toNat + n' ≤ b.toNat ∨ b.toNat + n ≤ b'.toNat := fun h ↦ h.symm
      rcases entry_regions0 h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h2, h4, -, -⟩
      · rcases entry_regions0 h' with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, rfl, l, hl, rfl⟩
        · exact absurd rfl hne
        · exact hap hFA
        · exact hap (hgotF l hl)
      · rcases entry_regions0 h' with ⟨-, rfl, rfl⟩ | ⟨rfl, -, -⟩ | ⟨-, -, rfl, l, hl, rfl⟩
        · exact hsym hFA
        · exact absurd rfl hne
        · exact hap (hgotA l hl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        omega
  suffices h : At2 k m0 80 (OutI S σ m0 (hc.blocks t.slots.size)) (HI S σ m0 (hc.blocks t.slots.size)) entryC PE (g0 m0)
      ⟨m0, Host.addrOf k⟩ from ⟨h.pc, h.fixed, h.wf, h.m, Kept.toRel fun _ h ↦ h, h.frame, h.outer, h.born, h.p⟩
  refine At2.entry2 hwf (entryGot_words fun l hl i hi ↦ ?_) (fun r b n h i hi ho ↦ ?_) hdf.df
  · rw [Hints.get?_of_wordAt (hgs.1 l (syms_rt hl)).1 hi, byteOf, Nat.pow_mul]
  · rcases entry_regions0 (k := k) (d := m0) h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, -, rfl, l, hl, rfl⟩
    · have hs := frame_stack G (inRange_off0 (b := rspOf m0 - 80#64) hi)
      rcases ho with ho | ho | ho
      · exact hrt.2.2.2.1 _ hs.1 ho
      · exact hs.2.1 ho
      · have := inRegions_blocks G.sl G.t ho
        have := G.sl_st; have := G.t_st
        have := hs.2.2; omega
    · have hb : (aOf m0 + BitVec.ofNat 64 i).toNat = (aOf m0).toNat + i := toNat_off (by omega)
      rcases ho with ho | ho | ho
      · exact hno _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩ ho
      · have := inRange_low hrt.1.1 ho
        have := G.a_st; omega
      · have := inRegions_blocks G.sl G.t ho
        have := G.a_sl; have := G.a_t; omega
    · rcases ho with ho | ho | ho
      · exact (hgs.1 l (syms_rt hl)).2.2 i hi ho
      · exact hgo l (syms_rt hl) i hi (inRange_sub (o := 0) (N := S) (M := S + insertFrame + 8)
          (by omega) (by rw [BitVec.add_zero]; exact ho))
      · obtain ⟨r, hr, hp⟩ := ho
        exact hgs.2.1 r (hbl r hr).1 l (syms_rt hl) i hi hp

end

end ProverX64V3Clmul.Hints.Insert
