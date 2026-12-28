module

public import ProverAsm.Witness.X64.Tramp.Fc.Alloc
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: the input state sliced

`c150_step`: at the slice's start (`c150`), `FcSliceSpec`'s precondition holds; its run reaches
`c653` with the state the task's inputs sliced and `u` zeros (`RoundSt … 0`, round `0` of `states`),
or a stop entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverAsm.Model.KeccakGkr.Witness (states sliceIn)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The state (ghost `33`) and `u` (`34`) after round `r` of the task's block (`states`). -/
def RoundSt (x : Ctx) (g : Nat → BitVec 64) (r : Nat) (d : DataMem) : Prop :=
  BufIs d (g 33) 12800 (states (inputsOf x (g 25).toNat) r).1 ∧
    BufIs d (g 34) 12800 (states (inputsOf x (g 25).toNat) r).2

/-- A block task's facts: the task's, the state and `u` allocated, the three blocks live. -/
def PB [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT x g d ∧ g 33 ≠ 0 ∧ Mapped d.dmem (g 33) 102400 ∧ NoWrap (g 33) 102400 ∧
    g 34 ≠ 0 ∧ Mapped d.dmem (g 34) 102400 ∧ NoWrap (g 34) 102400 ∧
    x.Held [(g 34, 102400), (g 33, 102400), (g 32, 102400)]

/-- After the slice (`c653`): the state the inputs sliced, `u` zeros. -/
def P653 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ RoundSt x g 0 d.dmem

/-- The slice's frame ranges, as ranges of the frame's region. -/
abbrev sliceL : List (Nat × Nat) := [(104, 168), (200, 1416)]

theorem sliceL_ok : ∀ q ∈ sliceL, q.1 < q.2 ∧ q.2 ≤ 1416 := by decide

theorem c150_words : ∀ w ∈ c150.words, symAvoids [] w.v = true ∧ w.r < 9 ∧
    w.off + w.n ≤ sizeAt c150.toCut w.r ∧
    (w.r = 4 → ∀ q ∈ sliceL, w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) := by decide

section
variable [Host] {k : Nat} {x : Ctx}

/-- A frame pointer of the cuts from the head on: region `4`'s offset `o + 8`. -/
theorem ptr4 {c : Cut2} (hrs : c.rs.take 9 = rs9) {g : Nat → BitVec 64} (h20 : g 20 = x.fr - 8#64)
    {d : MachineData} (o : Nat) :
    (c.envAt k g d).base 4 + BitVec.ofNat 64 (o + 8) = x.fr + BitVec.ofNat 64 o := by
  rw [Env.base_eq (region4At hrs), h20, fr_add]

/-- **The slice by its contract**: from `c150`, `FcSliceSpec` reaches `c653` with the state the
task's inputs sliced, or a stop entry. -/
theorem c150_step (hx : Ok x) (hspec : FcSliceSpec x.rt k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c150 (P150 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ At2 k x.m0 48 x.Out (Hh x) c653 (P653 x) g st' (rtRel x.Oth) ∨ AtStop st') st := by
  obtain ⟨hT, h33, hmap33, hnw33, h34, hmap34, hnw34, hz, hrt⟩ := hA.p
  obtain ⟨hb, ht, hext, hdf, hslot, h32, hmap, hnw, hinp⟩ := hT
  have f20 := hb.1.1
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  have hH : ∀ a, Hh x g a → InRange x.ext (extBytes x) a := fun a h ↦ hx.exts_in h
  have hrsp : rspOf st.data = x.fr := rspAt hA rfl rfl f20
  have hfr := hx.fr_toNat
  have hrlt := x.rsp0.isLt
  have blk : ∀ b ∈ [(g 34, 102400), (g 33, 102400), (g 32, 102400)], ∀ p, InRange b.1 b.2 p →
      x.Oth p := fun b hb p hp ↦ hrt.block hb hp
  obtain ⟨a43, a42, a32⟩ := held_apart3 hrt
  have frS : ∀ i < 1408, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [← fr_add]; exact (hx.frameByte (i := i + 8) (by omega)).2.1
  have frIn : ∀ p, InRange x.fr 1408 p → scratchRet x.m0 x.S p := fun p hp ↦ by
    obtain ⟨j, hj, e⟩ := Tramp.eq_add_of_inRange hp
    rw [e]; exact frS j hj
  have fw : ∀ {o : Nat} {j : Nat}, (⟨4, o + 8, 8, .var j⟩ : Write) ∈ c150.words →
      fcPtr st.data o = g j := fun hw ↦ by
    have h := frameWordAt hA rfl f20 hw
    unfold fcPtr frameWord
    rw [hrsp, h.2]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have e40 : fcPtr st.data 40 = g 33 := fw (o := 40) (by simp [c150, base, blockWords, taskWords])
  have e32 : fcPtr st.data 32 = g 32 := fw (o := 32) (by simp [c150, base, blockWords, taskWords])
  have htab := hx.tablesAt hA rfl rfl f20 hH
  have tabNot : ∀ p, ProverAsm.Witness.X64.Lanes.InTables fcRdTables p →
      ¬ InRange (g 33) 102400 p ∧ ¬ InRange x.fr 1408 p := fun p hp ↦
    ⟨fun hin ↦ hx.tableNotBlock hp (blk (g 33, 102400) (by simp) p hin),
      fun hin ↦ (hx.tabOff p hp).1 (frIn p hin)⟩
  have hpre : FcSlicePre st.data := by
    refine ⟨⟨by rw [hrsp]; exact hfr.1, by
        rw [hrsp]; exact fun i hi ↦ (hx.stackAt hA (frS i hi)),
        by rw [hrsp]; unfold NoWrap fcFrameBytes; simp only [Ctx.rsp0] at *; omega⟩,
      ⟨?_, ?_, ?_⟩, by rw [e40]; exact hmap33, by rw [e40]; exact hnw33, by rw [e32]; exact hmap,
      by rw [e32]; exact hnw, ?_, by rw [e40, e32]; exact a32.symm, ?_,
      fun t ht' ↦ htab t (List.mem_append_left _ (List.mem_append_left _ ht')), fun p hp ↦ ?_⟩
    · rw [show NativeRustcX64.reg st.data .r15 = _ from hA.m.regs .r15 (.ptr 4 1000) rfl, hrsp]
      show (c150.envAt k g st.data).base 4 + BitVec.ofInt 64 1000 = _
      rw [show BitVec.ofInt 64 1000 = BitVec.ofNat 64 (992 + 8) by decide, ptr4 rfl f20]
    · rw [show NativeRustcX64.reg st.data .r12 = _ from hA.m.regs .r12 (.ptr 4 936) rfl, hrsp]
      show (c150.envAt k g st.data).base 4 + BitVec.ofInt 64 936 = _
      rw [show BitVec.ofInt 64 936 = BitVec.ofNat 64 (928 + 8) by decide, ptr4 rfl f20]
    · rw [show NativeRustcX64.reg st.data .r13 = _ from hA.m.regs .r13 (.ptr 4 904) rfl, hrsp]
      show (c150.envAt k g st.data).base 4 + BitVec.ofInt 64 904 = _
      rw [show BitVec.ofInt 64 904 = BitVec.ofNat 64 (896 + 8) by decide, ptr4 rfl f20]
    · rw [e40, hrsp]
      exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
        (hx.blockOff (blk (g 33, 102400) (by simp) _ (Run.inRange_add hi))).2.2.2 (e ▸ frS j hj)
    · rw [e32, hrsp]
      exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
        (hx.blockOff (blk (g 32, 102400) (by simp) _ (Run.inRange_add hi))).2.2.2 (e ▸ frS j hj)
    · obtain ⟨t, ht', hin⟩ := hp
      rw [e40, hrsp]
      exact tabNot p ⟨t, List.mem_append_left _ (List.mem_append_left _ ht'), hin⟩
  have hin : FcSliceIn (AllocRd x.S x.R x.W x.m0 (blks g)) (AllocWr x.S x.W x.m0 (blks g)) st.data := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun q ⟨t, ht', hq⟩ ↦
      .inl (hx.tabOff q ⟨t, List.mem_append_left _ (List.mem_append_left _ ht'), hq⟩).2.1⟩
    · rw [hrsp]; exact ownStk (hx.frS hi)
    · rw [e40]; exact ownBlk (b := (g 33, 102400)) (by simp) (Run.inRange_add hi)
    · rw [e32]; exact (ownBlk (b := (g 32, 102400)) (by simp) (Run.inRange_add hi)).1
  -- the slice's writes
  have hWW : ∀ p, (InRange (g 33) stateBytes p ∨ InRange (x.fr + 96#64) 64 p ∨
      InRange (x.fr + 192#64) (fcFrameBytes - 192) p) →
      x.Out p ∨ Unm x.m0 p ∨ ∃ q ∈ sliceL, InRange (g 20 + BitVec.ofNat 64 q.1) (q.2 - q.1) p := by
    intro p h
    rcases h with h | h | h
    · exact .inl (.inr (blk (g 33, 102400) (by simp) p h))
    · refine .inr (.inr ⟨(104, 168), by simp, ?_⟩)
      rw [f20, show BitVec.ofNat 64 (104 : Nat) = BitVec.ofNat 64 (96 + 8) from rfl, fr_add]
      exact h
    · refine .inr (.inr ⟨(200, 1416), by simp, ?_⟩)
      rw [f20, show BitVec.ofNat 64 (200 : Nat) = BitVec.ofNat 64 (192 + 8) from rfl, fr_add]
      exact h
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc hrsp e40 e32
  subst hpc
  refine (hspec _ _ d hin hpre).monoR fun st' h ↦ ?_
  rcases h with ⟨hpc', hrsp', hrbp', hrbx', hr10', hdf', hbuf, hsame, hkept⟩ | h
  · rw [hrsp, e40] at hsame
    have hs' : SameOutside d.dmem st'.data.dmem (fun p ↦ InRange (g 33) stateBytes p ∨
        InRange (x.fr + 96#64) 64 p ∨ InRange (x.fr + 192#64) (fcFrameBytes - 192) p) := hsame
    have frR : ∀ p, InRange (x.fr + 96#64) 64 p ∨ InRange (x.fr + 192#64) (fcFrameBytes - 192) p →
        scratchRet x.m0 x.S p := fun p h ↦ by
      rcases h with h | h
      · exact frIn p (by
          unfold InRange at h ⊢; rw [BitVec.toNat_sub] at h ⊢
          rw [toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega)] at h; omega)
      · exact frIn p (by
          unfold InRange at h ⊢; rw [BitVec.toNat_sub] at h ⊢
          rw [toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega)] at h
          simp only [fcFrameBytes] at h; omega)
    have notW : ∀ p, x.Oth p → ¬ InRange (g 33) stateBytes p →
        ¬ (InRange (g 33) stateBytes p ∨ InRange (x.fr + 96#64) 64 p ∨
          InRange (x.fr + 192#64) (fcFrameBytes - 192) p) := fun p hb hs h ↦ by
      rcases h with h | h
      · exact hs h
      · exact (hx.blockOff hb).2.2.2 (frR p h)
    refine .inl (hA.ofPiece (B := c653) hpc' rfl rfl rfl (fun _ h ↦ h) (fun _ h ↦ h) hkept hs'
      (fun a h ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ ⟨hw, eval_avoids (env := c653.envAt k g st'.data)
        (env' := c150.envAt k g d) (fun _ _ ↦ rfl) _ (c150_words w hw).1, ?_⟩) (by decide)
      (base_aliases_bounds (k := k) (d := st'.data) (B := c653) hx (by rfl) rfl rfl hb
        fun q hq ↦ by cases hq).1
      (base_aliases_bounds (k := k) (d := st'.data) (B := c653) hx (by rfl) rfl rfl hb
        fun q hq ↦ by cases hq).2 rfl ⟨⟨⟨hb, ht, ?_, hdf'.trans hdf, hslot, h32,
          fun j hj ↦ hkept _ (hmap j hj), hnw, ?_⟩, h33, fun j hj ↦ hkept _ (hmap33 j hj), hnw33,
          h34, fun j hj ↦ hkept _ (hmap34 j hj), hnw34, ?_⟩, ?_, ?_⟩)
    · rcases hWW a h with h | h | ⟨q, hq, h⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · exact .inl (inLimFrame (c := c653) (by rfl) (by simp [c653, base])
          (by rw [f20]; exact hx.frameNoWrap) (sliceL_ok q hq).1 (sliceL_ok q hq).2 h)
    · simp only [c653, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hrsp'.trans ((hA.m.regs .rsp (.ptr 4 8) rfl).trans (ptr_eval rfl))
      · exact hrbp'.trans ((hA.m.regs .rbp (.ptr 0 40) rfl).trans (ptr_eval rfl))
      · exact hrbx'.trans e40
      · rw [show st'.data.regs.get64 .r10 = _ from hr10',
          show NativeRustcX64.reg d .rbx = g 25 from hA.m.regs .rbx (.var 25) rfl]
        simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
        rfl
    · obtain ⟨-, hr9, hfit, h4⟩ := c150_words w hw
      exact hx.wordsAvoid hA (by rfl) rfl rfl (by decide) hb (L := sliceL) (by decide)
        (X := fun _ ↦ False) (fun _ h ↦ h.elim)
        (fun p h ↦ (hWW p h).imp_right fun h ↦ h.imp_right .inr) hr9 hfit h4
    · exact hext.frame hx (Nat.le_of_lt ht.2.1) hs' fun a h hin ↦ by
        rcases hWW a h with h' | h' | ⟨q, hq, h'⟩
        · rcases h' with h' | h'
          · exact (hx.mineOff hin).1 (hx.outLow h')
          · exact (hx.mineOff hin).2 h'
        · exact hx.mineUnm hin h'
        · have := inLimFrame (c := c150) (k := k) (g := g) (d := d) (by rfl)
            (by simp [c150, base]) (by rw [f20]; exact hx.frameNoWrap) (sliceL_ok q hq).1
            (sliceL_ok q hq).2 h'
          exact (hx.mineOff hin).1 (hx.dirtyIn hA (by rfl) rfl f20 this)
    · exact hinp.of_same fun i hi ↦ hs' _ (notW _ (blk (g 32, 102400) (by simp) _ (Run.inRange_add hi))
        fun hin ↦ not_both a32.symm hnw hnw33 (Run.inRange_add hi) hin)
    · exact hrt
    · show BufIs st'.data.dmem (g 33) 12800 (sliceIn (inputsOf x (g 25).toNat))
      have hinp' : decodeInputs (g 32) 512 d.dmem = inputsOf x (g 25).toNat := hinp
      rw [e40, e32, hinp'] at hbuf
      exact hbuf
    · show BufIs st'.data.dmem (g 34) 12800 (fun _ ↦ 0)
      exact fun j hj ↦ (hz j hj).of_sameOutside hs' fun i hi hm hin ↦ by
        have hu : InRange (g 34) 102400 (g 34 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Run.inRange_add (by omega)
        exact notW _ (blk (g 34, 102400) (by simp) _ hu) (fun hs ↦ not_both a43 hnw34 hnw33 hu hs) hin
  · exact .inr h

end

end

end ProverAsm.Witness.X64.Tramp.Fc
