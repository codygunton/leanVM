module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s handlers: a frame call writing a set of frame bytes (x86-64)

`MemCallPost.of_keep` and `On.of_frameCall` for a callee whose `RtPost` writes a set `W` of frame
bytes (not one range), none of them the runtime's after: `KECCAK`'s placed write's `next`
(`Callee.ShuntNextSpec`) writes its iterator's `start` and the residual. The proofs are theirs, the
range replaced by `W`. (At the join, `of_keep` and `of_frameCall` become these at `InRange out n`.)
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open NativeRustcX64.Sym (Env SState Match writesWithin eval_ptr)
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverAsm.Model.Hints (babyTable GPow)
open ProverAsm.Model.Execute (Mem)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le not_isNone_of_isSome not_inRange_of_apart')
open ProverX64V3Clmul.Runtime (inRange_iff)
open ProverX64V3Clmul.Execute.SegWalk (ErrNewPost NewErrAt errBytes faultBytes u32Arg OutOk)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr} {m m' : MachineData}

/-- **A call that leaves the `Mem`**, writing only the frame bytes `W` (off the `Mem`'s footprint
and `TABLE`'s memory), none the runtime's after (`MemCallPost.of_keep` for a set). -/
theorem MemCallPost.of_keepW (P : MemCallPre rt S σ ma hm x tb m) {W : BitVec 64 → Prop}
    {eb : List Region} {ret : MemHdrs → MachineData → Prop}
    (hout : ∀ p, W p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p)
    (hF : KeccakGkr.Frame rt σ σ' (scratch m S) W m m') (hsv : Saved m m')
    (hdf : m'.df = false) (hno : ∀ p, W p → ¬ σ'.own p) (hswap : LiveSwap σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) (hret : ret hm m') :
    MemCallPost rt S σ ma hm x tb x W eb ret m m' := by
  have H := P.held
  have hsc : ∀ p, scratch m S p → scratchRet m S p := fun p hp ↦ by
    unfold scratch scratchRet InRange at *
    omega
  have hkeep : ∀ p, memFoot ma hm x p ∨ TableMem tb p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨ho, hs, hm'⟩ := P.foot_ok hp
    refine hF.get_eq ho (fun h ↦ hs (hsc p h)) (fun h ↦ ?_) hm'
    rcases hp with hp | hp
    · exact (hout p h).1 hp
    · exact (hout p h).2 hp
  have hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p ho ↦ by
    rcases hF.2.2.2.2.1 p ho with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ho (hno p h)
  have hlive : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inl ⟨hb, by simp⟩)
  -- A new block was the runtime's or unmapped: none of the `Mem`'s bytes, mapped and not the
  -- runtime's.
  have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p := by
    intro b hb hb0 p hp hpm
    have heb : b ∈ eb := by
      rcases (hswap b).1 hb with ⟨h, -⟩ | h
      · exact absurd h hb0
      · exact h
    obtain ⟨-, -, h3⟩ := hhand b heb
    have hpq := (h3 (p - b.1).toNat hp).1
    rw [add_sub_toNat'] at hpq
    have hok := P.foot_ok (p := p) (.inl (.inl ⟨_, List.mem_cons_self, hpm⟩))
    rcases hpq with h | h | h
    · exact hok.1 h
    · exact not_isNone_of_isSome hok.2.2 h
    · exact h
  refine ⟨hdf, σ', hm, tb, ?_, ?_, fun p ho ↦ (hown p ho).elim .inl fun h ↦ .inr (.inl h),
    H.frame hF.1 hkeep (fun b hb ↦ hlive b (H.live b hb).1) (fun g hg b hb ↦ by
      have ht := H.table
      subst hg
      exact hlive b (ht.2.2.2.2.2.2.2.1 b hb).1) hnew (G := fun _ ↦ False) (fun p ho ↦ (hown p ho).elim .inl
      fun h ↦ .inr (.inl h)) (fun _ h ↦ h.elim), fun _ ↦ rfl, fun h ↦ ⟨h, rfl⟩, ?_, ?_,
    by simp [tableNew_self], hret⟩
  · exact KeccakGkr.RtPost.of_frame hsv.1 (hF.mono (fun _ h ↦ h) fun _ h ↦ .inr (.inl h)) fun _ h ↦ h
  · intro i hi
    exact hkeep _ (.inl (.inl ⟨_, List.mem_cons_self, by
      show (ma + BitVec.ofNat 64 i - ma).toNat < memBytes
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      unfold memBytes
      rcases hi with h | h | h <;> omega⟩))
  · intro b
    rw [hswap b, tableNew_self]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, List.append_nil, List.mem_append]
    constructor
    · rintro (h | h)
      · by_cases hb : b ∈ hm.blocks x
        · exact .inr (.inl hb)
        · exact .inl ⟨h, hb⟩
      · exact .inr (.inr h)
    · rintro (⟨h, -⟩ | h | h)
      · exact .inl h
      · exact .inl (H.live b h).1
      · exact .inr h
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl hb
    · obtain ⟨h1, h2, h3⟩ := hhand b hb
      exact .inr ⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).1.imp_right (Or.imp_right False.elim),
        (h3 i hi).2⟩⟩

end

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **The loop after a call that writes only the frame bytes `W`** (`On.of_frameCall` for a set). -/
theorem On.of_frameCallW {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {W : BitVec 64 → Prop}
    (hout : ∀ p, W p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {σ' : RtState} (hrp : RtPost c.rt c.S s.σ σ' W m m') (hdf' : m'.df = false)
    (hno : ∀ p, W p → ¬ σ'.own p) {eb : List Region} (hswap : LiveSwap s.σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed c.S s.σ σ' (fun _ ↦ False) m m' b.1 b.2) (hpos : ∀ b ∈ eb, 0 < b.2)
    (hrsp' : rspOf m' = c.R) (hbaby : BabyBlocksPos) :
    ∃ (σ'' : RtState) (tb' : Option GPowHdr),
      On c { s with σ := σ'', tb := tb' } L m' ∧ Step c s { s with σ := σ'', tb := tb' } eb m0 m' ∧
      (∀ b ∈ eb, b ∉ s.blocks) ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ W p →
        m'.dmem.get? p = m.dmem.get? p := by
  have P := h.memCallPre hrsp hdf hk0 hs0 fun p hp ↦ ⟨(hW0 p hp).1, (hW0 p hp).2.1⟩
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2.1 hp
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hFr : c.frameReg ∈ s.regions c := by rw [regions_cons]; exact List.mem_cons_self
  -- `out` is in the frame: off the `Mem`'s footprint and `TABLE`'s memory.
  have hfoot : ∀ p, W p →
      ¬ memFoot c.ma s.hm s.mem p ∧ ¬ TableMem s.tb p := by
    intro p hp
    have hf := (hout p hp).1
    refine ⟨?_, ?_⟩
    · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpc⟩)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact not_inRange_of_apart
            (h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide)
              rfl rfl) hnwF (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])) hf hpr
        · exact H1.frame_not_block hf ⟨r, LS.mem_blocks.1 hr, hpr⟩
      · have hmask : WordAt m.dmem (c.ma + 704#64) 8 0 := by
          have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hm := H1.mem.mem.links.hdr.mask
          rwa [e, h0] at hm
        have hE := H1.empty.1 _ H1.mem.mem.links.hdr.ptr hmask
        exact not_inRange_of_apart (hE.2.2.2.2 _ hFr) hE.1 hnwF hpc hf
    · rintro (hT | ⟨x, hx, b, hb, hpb⟩)
      · exact not_inRange_of_apart (H1.offTable _ hFr).1 hnwF H1.table.2.1 hf hT
      · have ht := H1.table
        unfold Hints.DlogTableAt at ht
        rw [hx] at ht
        exact not_inRange_of_apart ((H1.offTable _ hFr).2 x hx b hb) hnwF
          (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)) hf hpb
  have hmc := MemCallPost.of_keepW P (W := W) (eb := eb)
    (ret := fun hm' _ ↦ hm' = s.hm) hfoot (KeccakGkr.Frame.of_post hrp) hrp.1 hdf' hno hswap hhand rfl
  -- A frame byte off `out` is kept: not the runtime's, mapped, above the callee's stack.
  have hkeep : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ W p →
      m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hno'
    obtain ⟨hmap, hnown⟩ := H1.frame_mapped hp
    obtain ⟨hS, hR⟩ := h.stackN
    have hfb : frameBytes = 2696 := rfl
    have hN2 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    refine hrp.2.2.2.1 p fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · exact hnown h'
    · unfold scratch at h'
      rw [hrsp] at h'
      have hN3 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
        rw [KeccakGkr.toNat_sub_of_le (by rw [hN2]; omega), hN2]
      rw [KeccakGkr.inRange_num hN3 (by omega)] at h'
      rw [KeccakGkr.inRange_num (n := frameBytes) hN2 (by omega)] at hp
      omega
    · exact hno' h'
    · exact not_isNone_of_isSome hmap h'
  -- The error's block is new: its bytes were the runtime's or unmapped, none of a block's.
  have hfresh : ∀ b ∈ eb, b ∉ s.blocks := by
    intro b hb hbs
    have hpos := hpos b hb
    have h0 := Hints.inRange_off0 (b := b.1) hpos
    rcases ((hhand b hb).2.2 0 hpos).1 with ho | hu | hf
    · exact H1.notOwned _ ⟨b, List.mem_append_right _ hbs, h0⟩ ho
    · exact not_isNone_of_isSome ((H1.live b hbs).2.1 0 hpos) hu
    · exact hf
  obtain ⟨σ'', hm', tb', hon, hstep, rfl, -⟩ :=
    h.of_memCall hrsp hk0 hs0 hW0 hmc (fun p hp ↦ hout p hp) hrsp' hbaby
  exact ⟨σ'', tb', hon, hstep, hfresh, hkeep⟩

end

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.MemCallPost.of_keepW
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.On.of_frameCallW

end ProverX64V3Clmul.Execute.WalkMem
