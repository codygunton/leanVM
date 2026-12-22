module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Step
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Contract

/-!
# `drop_glue::<Form>`: a call of `dying_next`

Entered at the frame's base with the result's 24 bytes at RDI and the iterator's 72 at RSI, the
iterator after `k` entries (`Pend`): `dying_next`'s precondition (`dn_pre`), and after it the
memory with the step's blocks freed (`mem_dn`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf (SlotsOwn)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt HandleAt DyingNextPre
  DyingNextPost count mem_foldl_erase apart_of_mem inRange_off inRange_nat PwApart nodup_of_apart)

set_option Elab.async false

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {t : Option Node} {h : Nat}
  {m0 : MachineData}

variable (C : Ctx rt S σ0 (formBlocks t) m0)
include C

/-- A byte of the stack, from `S` below the entry's RSP to its return address. -/
theorem stack_ret {a : BitVec 64} (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  have := C.T; have := C.top
  unfold scratchRet; rw [inRange_iff (by rw [C.stk]; omega), C.stk]; omega

/-- **A range of the stack is apart from `free`'s GOT slot.** -/
theorem got_apart_stack {x : BitVec 64} {n : Nat} (hn : 0 < n) (h1 : (rspOf m0).toNat - S ≤ x.toNat)
    (h2 : x.toNat + n ≤ (rspOf m0).toNat + 8) : Apart (gotAddr "free") 8 x n := by
  have := C.T; have := C.top
  refine LayoutTables.apart_of_pt (by decide) hn fun i hi j hj he => ?_
  have hx : (x + BitVec.ofNat 64 j).toNat = x.toNat + j := toNat_add_ofNat _ _ (by omega)
  exact C.pre.2.2.2.2.2 "free" (by simp [runtimeSyms]) i hi
    (by rw [he]; exact stack_ret C (by rw [hx]; omega) (by rw [hx]; omega))

/-- A range of the frame is apart from the runtime's GOT slots. -/
theorem frame_gotApart {x : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - 128 ≤ x.toNat)
    (h2 : x.toNat + n ≤ (rspOf m0).toNat + 8) : GotApart x n := by
  intro l hl i hi hin
  have := C.top
  rw [inRange_iff (by omega)] at hin
  exact (frame_facts C (by omega) (by omega)).2.2.2.1 l hl i hi rfl

variable {Sd : Nat} (hSd : Sd + 128 ≤ S) {d : MachineData} (hd : rspOf d = base m0)
include hSd hd

/-- **`dying_next`'s precondition**, entered at the frame's base after `k` entries. -/
theorem dn_pre (hrdi : reg d .rdi = outA m0) (hrsi : reg d .rsi = itA m0) (hk : Kept m0.dmem d.dmem)
    {k : Nat} {F : List (BitVec 64 × Nat)} (hP : Pend rt σ0 t h m0 k F d) :
    ∃ σ, RtI rt σ0 m0 F σ d ∧ DyingNextPre rt Sd σ (frAt t h k) d := by
  obtain ⟨-, ⟨hdf, ⟨σ, hrt⟩, -⟩, hF, hperm, hit⟩ := hP
  have hnd : (formBlocks t).Nodup := nodup_of_apart C.pw (formBlocks_pos t)
  obtain ⟨hX, hXs⟩ := part_facts hperm hnd
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hit' := C.it_toNat
  have hout' := C.out_toNat
  have hb := C.base_toNat
  have hds : (rspOf d - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - 128 - Sd := by
    rw [hd, rsp_sub (by rw [hb]; omega), hb]
  -- a byte of the frame's locals
  have hfr : ∀ {x : BitVec 64} {o n : Nat}, x.toNat = (rspOf m0).toNat - 128 + o → o + n ≤ 136 →
      (Mapped d.dmem x n ∧ ∀ i < n, ¬σ.own (off x i)) := fun {x o n} hx hon => by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
    · have hxi : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_ofNat _ _ (by omega)
      first
        | exact hk _ (frame_facts C (by rw [hxi]; omega) (by rw [hxi]; omega)).1
        | exact frame_not_own C hF hrt (by rw [off, hxi]; omega) (by rw [off, hxi]; omega)
  obtain ⟨hmI, hoI⟩ := hfr (x := itA m0) (o := 8) (n := 72) (by omega) (by omega)
  obtain ⟨hmO, hoO⟩ := hfr (x := outA m0) (o := 80) (n := 24) (by omega) (by omega)
  have hgs := hrt.1.2.2
  have hgf := hgs.1 "free" (by simp [runtimeSyms])
  refine ⟨σ, hrt, callee_rtPre C hSd hd hk hF hrt, by rw [hrsi]; exact hmI, by rw [hrdi]; exact hmO,
    by rw [hrsi]; exact hit, fun b hb' => ?_, ⟨fun r hr => ?_, ?_⟩, ⟨⟨fun l hl => ?_, ?_⟩, ?_⟩, hdf⟩
  · obtain ⟨hbs, hbF, -⟩ := hX b hb'
    rw [hrt.2.2]
    exact mem_foldl_erase (C.blk b hbs).1 hbF
  · rw [hrsi, hrdi] at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · refine ⟨⟨by unfold NoWrap; dsimp only; omega, by unfold Apart; dsimp only; rw [hds]; omega⟩, hoI,
        frame_gotApart C (by dsimp only; omega) (by dsimp only; omega)⟩
    · refine ⟨⟨by unfold NoWrap; dsimp only; omega, by unfold Apart; dsimp only; rw [hds]; omega⟩, hoO,
        frame_gotApart C (by dsimp only; omega) (by dsimp only; omega)⟩
    · obtain ⟨hbs, hbF, -⟩ := hX r hr
      obtain ⟨-, -, hnw, -, -, -, hga, hap⟩ := C.blk r hbs
      refine ⟨⟨hnw, by unfold Apart at hap ⊢; rw [C.stk] at hap; rw [hds]; omega⟩,
        fun i hi => (blk_not_own C hF hrt hbs hbF hi).1, hga⟩
  · rw [hrsi, hrdi]
    have hpw : PwApart (frAt t h k).blocks := LayoutOf.DyingNext.PwApart.subperm hXs C.pw
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hpw)
    · intro b hb'
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · unfold Apart; dsimp only; omega
      · obtain ⟨hbs, -, -⟩ := hX b hb'
        obtain ⟨-, -, -, -, -, -, -, hap⟩ := C.blk b hbs
        unfold Apart at hap ⊢; rw [C.stk] at hap; dsimp only; omega
    · intro b hb'
      obtain ⟨hbs, -, -⟩ := hX b hb'
      obtain ⟨-, -, -, -, -, -, -, hap⟩ := C.blk b hbs
      unfold Apart at hap ⊢; rw [C.stk] at hap; dsimp only; omega
  · simp only [List.mem_singleton] at hl
    subst hl
    refine ⟨fun i hi => ?_, hgf.2.1, ?_, fun a ha => ?_⟩
    · have hi8 : i < 8 := by simpa only [Int.toBytes_length] using hi
      simp only [toBytes_byteOf, List.getElem_map, List.getElem_range]
      exact LayoutTables.GotSlots.byte hgs (by simp [runtimeSyms]) hi8
    · exact got_apart_stack C (by omega) (by rw [hds]; omega) (by rw [hds]; omega)
    · rw [hrsi, hrdi] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact got_apart_stack C (by omega) (by dsimp only; omega) (by dsimp only; omega)
      · exact got_apart_stack C (by omega) (by dsimp only; omega) (by dsimp only; omega)
  · exact List.pairwise_singleton _ _
  · intro l hl i hi
    simp only [List.mem_singleton] at hl
    subst hl
    have hgf0 := C.pre.2.2.2.2.1.1 "free" (by simp [runtimeSyms])
    exact fun ho => by
      rcases hrt.2.1 _ ho with h' | h' | ⟨f, hf, hin⟩
      · exact hgf0.2.2 i hi h'
      · have := hgf0.1.1 i hi
        have h'' : m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) = none := Option.isNone_iff_eq_none.mp h'
        rw [h''] at this; cases this
      · obtain ⟨-, -, -, -, -, -, hga, -⟩ := C.blk f (hF f hf)
        exact hga "free" (by simp [runtimeSyms]) i hi hin

/-- **After `dying_next`**: the memory with the step's blocks `X` freed. -/
theorem mem_dn {σ σ' : RtState} {F X : List (BitVec 64 × Nat)} {d' : MachineData}
    (hk : Kept m0.dmem d.dmem) (hF : ∀ f ∈ F, f ∈ formBlocks t) (hrt : RtI rt σ0 m0 F σ d)
    (hkeep : Keep m0 (formBlocks t) F d) (hX : ∀ x ∈ X, x ∈ formBlocks t)
    (hrp : RtPost rt Sd σ σ' (fun p ↦ InRange (itA m0) 32 p ∨ InRange (off (itA m0) 64) 8 p ∨
      InRange (outA m0) 24 p ∨ ∃ b ∈ X, InRange b.1 b.2 p) d d')
    (hna : ∀ p, InRange (itA m0) 72 p ∨ InRange (outA m0) 24 p → ¬σ'.own p)
    (hl : σ'.live = X.foldl List.erase σ.live) (hdf : d'.df = false) :
    Mem rt σ0 m0 (formBlocks t) (F ++ X) d' := by
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hit' := C.it_toNat
  have hout' := C.out_toNat
  have h64 : (off (itA m0) 64).toNat = (rspOf m0).toNat - 56 := by
    rw [off, toNat_add_ofNat _ _ (by omega), hit']; omega
  -- a byte of the iterator or the result is in the frame
  have hio : ∀ p, InRange (itA m0) 32 p ∨ InRange (off (itA m0) 64) 8 p ∨ InRange (outA m0) 24 p →
      (InRange (itA m0) 72 p ∨ InRange (outA m0) 24 p) ∧
        (rspOf m0).toNat - 128 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := fun p hp => by
    rw [inRange_iff (by omega), inRange_iff (by omega), inRange_iff (by omega)] at hp
    rw [inRange_iff (by omega), inRange_iff (by omega)]
    rw [hit', h64, hout'] at *
    omega
  refine ⟨hdf, ⟨σ', ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2⟩, fun a ha => ?_, ?_⟩, fun b hb hbF i hi => ?_⟩
  · rcases hrp.2.2.2.2.1 a ha with h' | h' | h' | h' | h' | ⟨x, hx, hin⟩
    · rcases hrt.2.1 a h' with h'' | h'' | ⟨f, hf, hin⟩
      · exact .inl h''
      · exact .inr (.inl h'')
      · exact .inr (.inr ⟨f, List.mem_append_left _ hf, hin⟩)
    · exact .inr (.inl (LayoutTables.unm_of_kept hk h'))
    · exact absurd ha (hna a (hio a (.inl h')).1)
    · exact absurd ha (hna a (hio a (.inr (.inl h'))).1)
    · exact absurd ha (hna a (hio a (.inr (.inr h'))).1)
    · exact .inr (.inr ⟨x, List.mem_append_right _ hx, hin⟩)
  · rw [hl, hrt.2.2, List.foldl_append]
  · have hbF' : b ∉ F := fun h => hbF (List.mem_append_left _ h)
    have hbX : b ∉ X := fun h => hbF (List.mem_append_right _ h)
    obtain ⟨-, hmapb, hnwb, -, -, -, -, hapS⟩ := C.blk b hb
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_off hi (C.blk_lt hb)
    have hbn := inRange_nat hnwb hin
    obtain ⟨hno, -⟩ := blk_not_own C hF hrt hb hbF' hi
    rw [← hkeep b hb hbF' i hi]
    refine hrp.2.2.2.1 _ fun h => ?_
    rcases h with h | h | h | h
    · exact hno h
    · have hs := (callee_out C hSd hd h).2.2
      unfold scratchRet at hs
      rw [inRange_iff (by rw [C.stk]; omega), C.stk] at hs
      unfold Apart at hapS
      rw [C.stk] at hapS
      omega
    · have hfr : ∀ p, InRange (itA m0) 32 p ∨ InRange (off (itA m0) 64) 8 p ∨ InRange (outA m0) 24 p →
          p ≠ b.1 + BitVec.ofNat 64 i := fun p hp he => by
        obtain ⟨-, h1, h2⟩ := hio p hp
        exact (frame_facts C h1 h2).2.2.1 ⟨b, hb, he ▸ hin⟩
      rcases h with h | h | h | ⟨x, hx, hinx⟩
      · exact hfr _ (.inl h) rfl
      · exact hfr _ (.inr (.inl h)) rfl
      · exact hfr _ (.inr (.inr h)) rfl
      · have hxb : x ≠ b := fun he => hbX (he ▸ hx)
        have hap := apart_of_mem C.pw (hX x hx) hb hxb
        obtain ⟨-, -, hnwx, -⟩ := C.blk x (hX x hx)
        have := inRange_nat hnwx hinx
        unfold Apart at hap; omega
    · have := hk _ (hmapb i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
