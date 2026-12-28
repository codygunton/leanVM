module

public import ProverAsm.Witness.X64.Tramp.Fc.Round
public import ProverAsm.Witness.X64.Tramp.Fc.RoundCopy
public import ProverAsm.Model.KeccakGkr.Witness.Rounds

/-!
# `from_committed`'s trampoline: a round's pieces

A round `r` of the round loop, from its start (`c725`, `P725`), by the pieces' contracts:

- `c725_step`: `linear` (`FcLinearSpec`) makes `u` round `r`'s (`P730`);
- `c730_step`: the round copy (`roundCopy_spec`) stores `u` into the slot's round `r`, the next
  round a new ghost (`46`), so the slot's rounds up to `r` are done (`P774`);
- `c774_step`: χ and ι (`FcChiSpec`) make the state round `r`'s, the quotient and the remainder of
  `r` by `depth` new ghosts (`47`, `48`) for the round's end (`P853`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverAsm.Model.KeccakGkr.Witness (states)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- After `linear` (`c730`), round `r = g 38`: `u` round `r`'s, the state still round `r - 1`'s. -/
def P730 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ RoundG x g ∧
    BufIs d.dmem (g 33) 12800 (states (inputsOf x (g 25).toNat) ((g 38).toNat - 1)).1 ∧
    BufIs d.dmem (g 34) 12800 (states (inputsOf x (g 25).toNat) (g 38).toNat).2 ∧
    SlotDone x (g 25).toNat (g 38).toNat d.dmem

/-- After the round copy (`c774`): the next round (ghost `46`), the slot's rounds up to `r` done. -/
def P774 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ RoundG x g ∧ g 46 = g 38 + 1#64 ∧
    BufIs d.dmem (g 33) 12800 (states (inputsOf x (g 25).toNat) ((g 38).toNat - 1)).1 ∧
    BufIs d.dmem (g 34) 12800 (states (inputsOf x (g 25).toNat) (g 38).toNat).2 ∧
    SlotDone x (g 25).toNat ((g 38).toNat + 1) d.dmem

/-- After ι (`c853`): the state and `u` round `r`'s; the quotient (`47`) and the remainder (`48`)
of the round by `depth` (`37`), as the round's end divides. -/
def P853 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ RoundG x g ∧ g 46 = g 38 + 1#64 ∧ RoundSt x g (g 38).toNat d.dmem ∧
    SlotDone x (g 25).toNat ((g 38).toNat + 1) d.dmem ∧
    g 47 = udivW .W64 (g 38) (g 37) ∧ g 48 = umodW .W64 (g 38) (g 37)

/-- A buffer's words, as `bufOf` reads them, from `BufIs`. -/
theorem bufOf_of_bufIs {d : DataMem} {a : BitVec 64} {n : Nat}
    {f : ProverAsm.Model.KeccakGkr.Witness.Buf} (h : BufIs d a n f) :
    ∀ k < n, bufOf d a k = f k := fun k hk ↦ by
  unfold bufOf
  rw [(h k hk).2]
  exact UInt64.ofNat_toNat

section
variable [Kraken.Labels] {x : Ctx}

/-- **A byte from the claim's stack's bottom to the entry's return address** is on the claim's
stack. -/
theorem Ok.stackOf' (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat + 8) : scratchRet x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  show (a - x.lo).toNat < x.S + 8
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  simp only [Ctx.rsp0] at *
  omega

/-- **Below the frame**: the `m` bytes from `n` below the frame, `n` at most a callee's stack and
return address and `m` at most those and the frame, are on the claim's stack, from `fr - n`. -/
theorem Ok.belowIn (hx : Ok x) {n m : Nat} (hn : n ≤ x.S' + 16) (hm : m ≤ n + 1408)
    {p : BitVec 64} (h : InRange (x.fr - BitVec.ofNat 64 n) m p) :
    scratchRet x.m0 x.S p ∧ x.fr.toNat - n ≤ p.toNat ∧ p.toNat < x.fr.toNat - n + m := by
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have e : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.fr.isLt; omega)]
  have hnw : (x.fr - BitVec.ofNat 64 n).toNat + m ≤ 2 ^ 64 := by
    rw [e]; simp only [Ctx.rsp0] at *; omega
  rw [inRange_iff hnw, e] at h
  exact ⟨hx.stackOf' (by omega) (by omega), h.1, h.2⟩

/-- **A byte of a callee's stack and return address**, up to `n ≤ S' + 8` bytes below the frame:
the outer memory, or the first `8` bytes of the frame's region. -/
theorem Ok.belowOut (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) n p) :
    x.Out p ∨ InRange (x.fr - 8#64 + BitVec.ofNat 64 0) (8 - 0) p := by
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  obtain ⟨-, hp1, hp2⟩ := hx.belowIn (by omega) (by omega) h
  have e8 : (x.fr - 8#64).toNat = x.fr.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  by_cases hp : p.toNat < x.fr.toNat - 8
  · refine .inl (.inl ?_)
    have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e8]; omega), e8]
    rw [inRange_iff (by rw [e]; have := x.fr.isLt; omega), e]
    omega
  · refine .inr ?_
    rw [BitVec.add_zero, inRange_iff (by rw [e8]; have := x.fr.isLt; omega), e8]
    omega

end

/-! ## The slot's rounds in the extent -/

/-- Byte `i` of slot `t`'s round `r`, from the extent. -/
theorem slotRound_add (x : Ctx) (t r i : Nat) :
    slotRound x t r + BitVec.ofNat 64 i = x.ext + BitVec.ofNat 64 (8 * ((r * x.written + t) * 12800) + i) := by
  unfold slotRound; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Slot `t`'s round `r` ends within the extent. -/
theorem slot_le {w t r : Nat} (ht : t < w) (hr : r < 25) :
    8 * ((r * w + t) * 12800) + 102400 ≤ 8 * (25 * (12800 * w)) := by
  have h1 : r * w + t + 1 ≤ 25 * w := by
    have := Nat.mul_le_mul_right w (show r + 1 ≤ 25 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h2 := Nat.mul_le_mul_right 102400 h1
  rw [Nat.mul_comm 12800 w, ← Nat.mul_assoc]
  generalize r * w + t = A at *
  omega

section
variable [Kraken.Labels] {x : Ctx}

/-- Slot `t`'s round `r` (`102400` bytes) does not wrap, its address `8·((r·w + t)·12800)` bytes
into the extent. -/
theorem Ok.slotRound_toNat (hx : Ok x) {t r : Nat} (ht : t < x.written) (hr : r < 25) :
    (slotRound x t r).toNat = x.ext.toNat + 8 * ((r * x.written + t) * 12800) ∧
      (slotRound x t r).toNat + 102400 ≤ 2 ^ 64 := by
  have hnw := hx.extNoWrap
  unfold NoWrap at hnw
  have hle := slot_le ht hr
  have e : (slotRound x t r).toNat = x.ext.toNat + 8 * ((r * x.written + t) * 12800) :=
    toNat_add_ofNat _ _ (by omega)
  exact ⟨e, by omega⟩

/-- **A byte of slot `t`'s round `r`** is one of the extent's blocks of the tasks `[a, b)`, `t` one of them. -/
theorem Ok.slotIn_exts (hx : Ok x) {a b t r i : Nat} (ha : a ≤ t) (hb : t < b) (ht : t < x.written) (hr : r < 25)
    (hi : i < 102400) : x.Exts a b (slotRound x t r + BitVec.ofNat 64 i) := by
  rw [slotRound_add]
  exact hx.exts_byte ha hb ht hr hi

/-- **Different words of the extent's blocks**: the extent's word `(r'·w + t')·12800 + k` misses
slot `t`'s round `r` when `r'·w + t' ≠ r·w + t`. -/
theorem Ok.extWord_not_slot (hx : Ok x) {t r t' r' k j : Nat} (ht : t < x.written) (hr : r < 25)
    (ht' : t' < x.written) (hr' : r' < 25) (hk : k < 12800) (hj : j < 8)
    (hne : r' * x.written + t' ≠ r * x.written + t) :
    ¬ InRange (slotRound x t r) 102400
      (x.ext + BitVec.ofNat 64 (8 * ((r' * x.written + t') * 12800 + k)) + BitVec.ofNat 64 j) := by
  obtain ⟨e, hnw⟩ := hx.slotRound_toNat ht hr
  have hnw0 := hx.extNoWrap
  unfold NoWrap at hnw0
  have hle := slot_le ht' hr'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff hnw, e,
    toNat_add_ofNat _ _ (by omega)]
  generalize r' * x.written + t' = A at *
  generalize r * x.written + t = B at *
  intro h
  have : A = B := by omega
  exact hne this

omit [Kraken.Labels] in
/-- Two of the extent's blocks of different tasks, or of different rounds, are different. -/
theorem ext_index_ne {w t r t' r' : Nat} (ht : t < w) (ht' : t' < w) (h : t' ≠ t ∨ r' < r) :
    r' * w + t' ≠ r * w + t := by
  intro he
  rcases h with h | h
  · have h1 : (r' * w + t') % w = t' := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht']
    have h2 : (r * w + t) % w = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
    rw [he] at h1
    exact h (h1.symm.trans h2)
  · have := Nat.mul_le_mul_right w (show r' + 1 ≤ r by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- **The finished blocks stay** under writes off the claim's blocks of the extent or in the task's slot's rounds. -/
theorem ExtDone.frameSlot (hx : Ok x) {g : Nat → BitVec 64} (ht : TaskG x g) {d d' : DataMem}
    (h : ExtDone x x.start (g 25).toNat d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ x.Mine p ∨ ∃ r < 25, InRange (slotRound x (g 25).toNat r) 102400 p) :
    ExtDone x x.start (g 25).toNat d' :=
  fun t' h1 h2 r' hr' k hk ↦ WordAt.of_sameOutside (h t' h1 h2 r' hr' k hk) hs fun j hj _ hw ↦ by
    have htw : (g 25).toNat < x.written := Nat.lt_of_lt_of_le ht.2.1 hx.inside
    rcases hW _ hw with h' | ⟨r, hr, hin⟩
    · exact h' (hx.extWord_exts h1 (Nat.lt_trans h2 ht.2.1) (by omega) hr' hk hj)
    · exact hx.extWord_not_slot htw hr (by omega) hr' hk hj
        (ext_index_ne htw (by omega) (.inl (by omega))) hin

/-- **Slot `t`'s round `r` added**: its done rounds below `r` stay under writes off the
claim's blocks of the extent or in its round `r`, which holds the model's words. -/
theorem SlotDone.step (hx : Ok x) {t r : Nat} (h1 : x.start ≤ t) (h2 : t < x.stop) (hr : r < 25)
    {d d' : DataMem} (h : SlotDone x t r d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ x.Mine p ∨ InRange (slotRound x t r) 102400 p)
    (hnew : ∀ k < 12800, WordAt d' (slotRound x t r + BitVec.ofNat 64 (8 * k)) 8
      (fcVal x ((r * x.written + t) * 12800 + k)).toNat) : SlotDone x t (r + 1) d' := by
  have htw : t < x.written := Nat.lt_of_lt_of_le h2 hx.inside
  intro r' hr' k hk
  by_cases hrr : r' = r
  · subst hrr
    have e : slotRound x t r' + BitVec.ofNat 64 (8 * k) =
        x.ext + BitVec.ofNat 64 (8 * ((r' * x.written + t) * 12800 + k)) := by
      rw [slotRound_add, Nat.mul_add]
    rw [← e]; exact hnew k hk
  · refine WordAt.of_sameOutside (h r' (by omega) k hk) hs fun j hj _ hw ↦ ?_
    rcases hW _ hw with h' | hin
    · exact h' (hx.extWord_exts h1 h2 htw (by omega) hk hj)
    · exact hx.extWord_not_slot htw hr htw (by omega) hk hj
        (ext_index_ne htw htw (.inr (by omega))) hin

omit [Kraken.Labels] in
/-- A word of `n` bytes copied to another address. -/
theorem WordAt.shift {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v :=
  ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, (wordOf_shift he).trans h.2⟩

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A block task's facts survive writes on the claim's stack, the state, `u` and the task's
slot.** -/
theorem PB.frameB (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : PB x g d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.S p ∨ InRange (g 33) 102400 p ∨ InRange (g 34) 102400 p ∨
      ∃ r < 25, InRange (slotRound x (g 25).toNat r) 102400 p)
    (hdf : d'.df = false) : PB x g d' := by
  obtain ⟨⟨hb, ht, hext, -, hslot, h32, hmap, hnw, hinp⟩, h33, hmap33, hnw33, h34, hmap34, hnw34,
    hrt⟩ := h
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  obtain ⟨-, a42, a32⟩ := held_apart3 hrt
  have blk : ∀ b ∈ [(g 34, 102400), (g 33, 102400), (g 32, 102400)], ∀ p, InRange b.1 b.2 p →
      x.Oth p := fun b hb p hp ↦ hrt.block hb hp
  have slotOff : ∀ p r, r < 25 → InRange (slotRound x (g 25).toNat r) 102400 p →
      x.Mine p := fun p r hr hp ↦ by
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hp
    exact hx.slotIn_exts ht.1 ht.2.1 htw hr hj
  refine ⟨⟨hb, ht, hext.frameSlot hx ht hs fun a h ↦ ?_, hdf, hslot, h32,
    fun j hj ↦ hk _ (hmap j hj), hnw, hinp.of_same fun i hi ↦ hs _ fun hw ↦ ?_⟩, h33,
    fun j hj ↦ hk _ (hmap33 j hj), hnw33, h34, fun j hj ↦ hk _ (hmap34 j hj), hnw34, hrt⟩
  · rcases hW a h with h | h | h | h
    · exact .inl fun hin ↦ (hx.mineOff hin).1 h
    · exact .inl (hx.blockOff (blk (g 33, 102400) (by simp) a h)).2.2.1
    · exact .inl (hx.blockOff (blk (g 34, 102400) (by simp) a h)).2.2.1
    · exact .inr h
  · have hin := Run.inRange_add (a := g 32) hi
    rcases hW _ hw with h | h | h | ⟨r, hr, h⟩
    · exact (hx.blockOff (blk (g 32, 102400) (by simp) _ hin)).2.2.2 h
    · exact not_both a32.symm hnw hnw33 hin h
    · exact not_both a42.symm hnw hnw34 hin h
    · exact (hx.blockOff (blk (g 32, 102400) (by simp) _ hin)).2.2.1 (slotOff _ r hr h)

omit [Host] in
/-- A buffer of `12800` words at `a` stays under writes off its `102400` bytes. -/
theorem BufIs.frame {d d' : DataMem} {a : BitVec 64} {f : ProverAsm.Model.KeccakGkr.Witness.Buf}
    (h : BufIs d a 12800 f) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ InRange a 102400 p) : BufIs d' a 12800 f :=
  fun j hj ↦ (h j hj).of_sameOutside hs fun i hi _ hw ↦
    hW _ hw (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Run.inRange_add (by omega))

omit [Host] in
theorem c730_words : ∀ w ∈ c730.words, w ∈ c725.words ∧ pureLt 46 w.v = true ∧ w.r < 9 ∧
    w.off + w.n ≤ sizeAt c725.toCut w.r ∧
    (w.r = 4 → ∀ q ∈ [((0 : Nat), (8 : Nat))], w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) := by decide

/-- **`linear` by its contract**: from a round's start (`c725`), `FcLinearSpec` reaches `c730` with
`u` round `r`'s, or a stop entry. -/
theorem c725_step (hx : Ok x) (hspec : FcLinearSpec x.rt k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c725 (P725 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ At2 k x.m0 48 x.Out (Hb x) c730 (P730 x) g st' (rtRel x.Oth) ∨ AtStop st') st := by
  obtain ⟨hB, hG, hst, hsl⟩ := hA.p
  have hB' := hB
  have hb := hB.1.1
  have f20 := hb.1.1
  have hdf := hB.1.2.2.2.1
  have htw : (g 25).toNat < x.written := by have := hB.1.2.1.2.1; have := hx.inside; omega
  have hH : ∀ a, Hb x g a → InRange x.ext (extBytes x) a := fun a h ↦ hx.exts_in h
  have hrsp : rspOf st.data = x.fr := rspAt hA rfl rfl f20
  have hfr := hx.fr_toNat
  have hrlt := x.rsp0.isLt
  have hS := hx.linStack
  obtain ⟨-, h33, hmap33, hnw33, h34, hmap34, hnw34, hrt⟩ := hB
  obtain ⟨a43, -, -⟩ := held_apart3 hrt
  have blk : ∀ b ∈ [(g 34, 102400), (g 33, 102400), (g 32, 102400)], ∀ p, InRange b.1 b.2 p →
      x.Oth p := fun b hb p hp ↦ hrt.block hb hp
  have fw : ∀ {o : Nat} {j : Nat}, (⟨4, o + 8, 8, .var j⟩ : Write) ∈ c725.words →
      fcPtr st.data o = g j := fun hw ↦ by
    have h := frameWordAt hA rfl f20 hw
    unfold fcPtr frameWord
    rw [hrsp, h.2]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have e40 : fcPtr st.data 40 = g 33 :=
    fw (o := 40) (by simp [c725, base, roundWords, copyWords, blockWords, taskWords])
  have e24 : fcPtr st.data 24 = g 34 :=
    fw (o := 24) (by simp [c725, base, roundWords, copyWords, blockWords, taskWords])
  have htab := hx.tablesAt hA rfl rfl f20 hH
  have frS : ∀ i < 1408, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [← fr_add]; exact (hx.frameByte (i := i + 8) (by omega)).2.1
  have fab : ∀ p, FcFrameAndBelow st.data roundStack p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold FcFrameAndBelow at hp
    rw [hrsp] at hp
    exact (hx.belowIn (by unfold roundStack; omega) (Nat.le_of_eq rfl) hp).1
  have notSt : ∀ p, scratchRet x.m0 x.S p → ¬ InRange (g 33) stateBytes p ∧
      ¬ InRange (g 34) stateBytes p := fun p hs ↦
    ⟨fun h ↦ (hx.blockOff (blk (g 33, 102400) (by simp) p h)).2.2.2 hs,
      fun h ↦ (hx.blockOff (blk (g 34, 102400) (by simp) p h)).2.2.2 hs⟩
  have hpre : FcLinearPre st.data := by
    refine ⟨⟨by rw [hrsp]; exact hfr.1, by
        rw [hrsp]; exact fun i hi ↦ (hx.stackAt hA (frS i hi)),
        by rw [hrsp]; unfold NoWrap fcFrameBytes; simp only [Ctx.rsp0] at *; omega⟩,
      ⟨by rw [hrsp]; unfold roundStack; omega, fun i hi ↦ ?_⟩,
      by rw [e40]; exact hA.m.regs .rbx (.var 33) rfl,
      ⟨by rw [e40]; exact hmap33, by rw [e40]; exact hnw33, by rw [e24]; exact hmap34,
        by rw [e24]; exact hnw34, by rw [e40, e24]; exact a43.symm,
        fun p hp ↦ by rw [e40, e24]; exact notSt p (fab p hp)⟩,
      fun t ht ↦ ?_, hdf⟩
    · rw [hrsp]
      refine (hx.stackAt hA (hx.belowIn (n := roundStack) (m := roundStack)
        (by unfold roundStack; omega) (by omega) ?_).1)
      exact Run.inRange_add hi
    · have hmem : (t.1, t.2, ProverAsm.Statement.tableAlign t.1) ∈ fcRdTables :=
        List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_append_left _ ht, rfl⟩)
      obtain ⟨hby, hnw, hal⟩ := htab _ hmem
      refine ⟨hby, hnw, hal, fun i hi hw ↦ ?_⟩
      have hin : ProverAsm.Witness.X64.Lanes.InTables fcRdTables
          ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := ⟨_, hmem, Run.inRange_add hi⟩
      rcases hw with h | h | h
      · rw [e40] at h; exact hx.tableNotBlock hin (blk (g 33, 102400) (by simp) _ h)
      · rw [e24] at h; exact hx.tableNotBlock hin (blk (g 34, 102400) (by simp) _ h)
      · exact (hx.tabOff _ hin).1 (fab _ h)
  have hin : FcLinearIn (AllocRd x.S x.R x.W x.m0 (blks g)) (AllocWr x.S x.W x.m0 (blks g)) st.data :=
    ⟨fun q hq ↦ (ownBlk (b := (g 33, 102400)) (by simp) (e40 ▸ hq)).1, fun q hq ↦ ownBlk (b := (g 34, 102400)) (by simp) (e24 ▸ hq),
      fun q hq ↦ ownStk (fab q hq), fun t ht q hq ↦ .inl (hx.tabOff q ⟨(t.1, t.2, ProverAsm.Statement.tableAlign t.1),
        List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_append_left _ ht, rfl⟩), hq⟩).2.1⟩
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc hrsp e40 e24
  subst hpc
  refine (hspec _ _ d hin hpre).monoR fun st' h ↦ ?_
  rcases h with ⟨hpc', hrsp', hregs', hdf', hbuf, hsame, hkept⟩ | h
  · rw [hrsp, e24] at hsame
    rw [e40, e24] at hbuf
    have hs' : SameOutside d.dmem st'.data.dmem (fun p ↦ InRange (g 34) stateBytes p ∨
        InRange (x.fr - BitVec.ofNat 64 roundStack) roundStack p) := hsame
    have hbelow : ∀ p, InRange (x.fr - BitVec.ofNat 64 roundStack) roundStack p →
        scratchRet x.m0 x.S p := fun p hp ↦
      (hx.belowIn (by unfold roundStack; omega) (by omega) hp).1
    have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
        st'.data.regs.get64 r = d.regs.get64 r := hregs'
    refine .inl (hx.piece hA (B := c730) (g' := g) (n := 46) (by decide) (fun _ _ ↦ rfl) rfl rfl
      rfl (by decide) rfl hb rfl rfl rfl rfl rfl rfl rfl rfl hpc' (fun _ h ↦ h)
      (fun a h ↦ hx.exts_in h) hkept hs' (L := [(0, 8)]) (by decide) (fun p h ↦ ?_)
      (fun p hp ↦ ?_) (fun w hw ↦ .inl (c730_words w hw)) ⟨?_, hG, ?_, ?_, ?_⟩)
    · rcases h with h | h
      · exact .inl (.inr (blk (g 34, 102400) (by simp) p h))
      · rcases hx.belowOut (by unfold roundStack; omega) h with h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inr ⟨(0, 8), by simp, by rw [f20]; exact h'⟩))
    · simp only [c730, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hrsp'.trans ((hA.m.regs .rsp (.ptr 4 8) rfl).trans (ptr_eval rfl))
      · exact (hreg .rbp (by simp)).trans ((hA.m.regs .rbp (.ptr 0 40) rfl).trans (ptr_eval rfl))
      · exact (hreg .rbx (by simp)).trans (hA.m.regs .rbx (.var 33) rfl)
      · exact (hreg .r14 (by simp)).trans (hA.m.regs .r14 (.var 38) rfl)
    · exact hB'.frameB hx hkept hs' (fun p h ↦ by
        rcases h with h | h
        · exact .inr (.inr (.inl h))
        · exact .inl (hbelow p h)) hdf'
    · exact BufIs.frame hst.1 hs' fun p h hin ↦ by
        rcases h with h | h
        · exact not_both a43.symm hnw33 hnw34 hin h
        · exact (notSt p (hbelow p h)).1 hin
    · intro j hj
      have e := bufOf_of_bufIs hst.1
      have e' := bufOf_of_bufIs hst.2
      have hr := hG.1
      obtain ⟨r', hr'⟩ : ∃ r', (g 38).toNat = r' + 1 := ⟨(g 38).toNat - 1, by omega⟩
      rw [hr'] at e e' ⊢
      rw [show r' + 1 - 1 = r' by omega] at e e'
      show WordAt _ _ 8 (ProverAsm.Model.KeccakGkr.Witness.linearB (states _ r').1 (states _ r').2 j).toNat
      rw [← ProverAsm.Model.KeccakGkr.Witness.linearB_congr e _ _ hj]
      exact hbuf j hj
    · exact hsl.frame hx hB'.1.2.1 (by have := hG.2.1; omega) hs' fun p h hin ↦ by
        rcases h with h | h
        · exact (hx.blockOff (blk (g 34, 102400) (by simp) p h)).2.2.1 hin
        · exact (hx.mineOff hin).1 (hbelow p h)
  · exact .inr h

/-- The ghosts after the round copy: the next round (`46`). -/
def gNext (g : Nat → BitVec 64) : Nat → BitVec 64 := fun j ↦ if j = 46 then g 38 + 1#64 else g j

omit [Host] in
theorem c774_words : ∀ w ∈ c774.words, (w ∈ c730.words ∧ pureLt 46 w.v = true ∧ w.r < 9 ∧
    w.off + w.n ≤ sizeAt c730.toCut w.r ∧ (w.r = 4 → ∀ q ∈ [((0 : Nat), (8 : Nat)), (264, 336)],
      w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off)) ∨ w = ⟨4, 264, 8, .var 46⟩ := by decide

/-- **The round copy by its contract**: from `c730`, `roundCopy_spec` stores `u` into the slot's
round `r` and reaches `c774`, the next round the ghost `46`. -/
theorem c730_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c730 (P730 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ At2 k x.m0 48 x.Out (Hb x) c774 (P774 x) (gNext g) st' (rtRel x.Oth)) st := by
  obtain ⟨hB, hG, hst, hu, hsl⟩ := hA.p
  have hB' := hB
  have hb := hB.1.1
  have f20 := hb.1.1
  have hdf := hB.1.2.2.2.1
  have ht := hB.1.2.1
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  obtain ⟨s35, s36, -⟩ := hB.1.2.2.2.2.1
  have hrsp : rspOf st.data = x.fr := rspAt hA rfl rfl f20
  have hfr := hx.fr_toNat
  have hrlt := x.rsp0.isLt
  have hst0 := hx.stack
  unfold StackOk at hst0
  have hG' := hG
  obtain ⟨hr1, hr24, h40, h41, -, -, -, -⟩ := hG
  have hr : (g 38).toNat < 25 := by omega
  obtain ⟨-, h33, hmap33, hnw33, h34, hmap34, hnw34, hrt⟩ := hB
  obtain ⟨a43, -, -⟩ := held_apart3 hrt
  have blk : ∀ b ∈ [(g 34, 102400), (g 33, 102400), (g 32, 102400)], ∀ p, InRange b.1 b.2 p →
      x.Oth p := fun b hb p hp ↦ hrt.block hb hp
  have fw : ∀ {o : Nat} {j : Nat}, (⟨4, o + 8, 8, .var j⟩ : Write) ∈ c730.words →
      WordAt st.data.dmem (x.fr + BitVec.ofNat 64 o) 8 (g j).toNat := fun hw ↦
    frameWordAt hA rfl f20 hw
  have frS : ∀ i < 1408, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [← fr_add]; exact (hx.frameByte (i := i + 8) (by omega)).2.1
  have frIn : ∀ p, InRange x.fr 1408 p → scratchRet x.m0 x.S p := fun p hp ↦ by
    obtain ⟨j, hj, e⟩ := Tramp.eq_add_of_inRange hp
    rw [e]; exact frS j hj
  have below : ∀ i < x.S' + 1416,
      scratchRet x.m0 x.S (x.fr - BitVec.ofNat 64 (x.S' + 8) + BitVec.ofNat 64 i) := fun i hi ↦
    (hx.belowIn (n := x.S' + 8) (m := x.S' + 1416) (by omega) (by omega)
      (Run.inRange_add hi)).1
  let D := slotRound x (g 25).toNat (g 38).toNat
  obtain ⟨eD, hDnw⟩ := hx.slotRound_toNat htw hr
  have slotB : ∀ j < 102400, x.Mine (D + BitVec.ofNat 64 j) := fun j hj ↦
    hx.slotIn_exts ht.1 ht.2.1 htw hr hj
  have hgot := hx.memcpyAt hA rfl rfl f20 fun a h ↦ hx.exts_in h
  have gotB : ∀ i < 8, ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
    fun i hi h ↦ hx.gotOffStack (by decide) hi h rfl
  have hRc : RcOk x.S' st.data x.fr (g 34) (g 35) D (g 36).toNat (g 38).toNat := by
    refine ⟨hrsp, by simp only [Ctx.rsp0] at *; omega, by simp only [Ctx.rsp0] at *; omega,
      fun i hi ↦ (hx.stackAt hA (below i hi)), ?_,
      fw (o := 24) (by simp [c730, base, roundWords, copyWords, blockWords, taskWords]),
      fw (o := 48) (by simp [c730, base, roundWords, copyWords, blockWords, taskWords]),
      fw (o := 80) (by simp [c730, base, roundWords, copyWords, blockWords, taskWords]), ?_, ?_, ?_,
      fun i hi ↦ hx.extAt hA (slotB i hi), hDnw, hmap34, hnw34,
      apart_of_ne (by omega) (by decide) fun i hi j hj e ↦
        (hx.mineOff (slotB j hj)).1 (e ▸ below i hi),
      apart_of_ne (by omega) (by decide) fun i hi j hj e ↦
        (hx.blockOff (blk (g 34, 102400) (by simp) _ (Run.inRange_add hj))).2.2.2 (e ▸ below i hi),
      apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
        (hx.blockOff (blk (g 34, 102400) (by simp) _ (Run.inRange_add hj))).2.2.1 (e ▸ slotB i hi),
      ⟨fun l hl ↦ ?_, by simp⟩, hdf⟩
    · rw [show st.data.regs.get64 .r14 = g 38 from hA.m.regs .r14 (.var 38) rfl,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have h := fw (o := 96) (j := 40) (by simp [c730, base, roundWords, copyWords])
      rwa [h40, BitVec.add_comm 63#64] at h
    · have h := fw (o := 192) (j := 41) (by simp [c730, base, roundWords, copyWords])
      rwa [h41] at h
    · rw [show BitVec.ofNat 64 (g 36).toNat = BitVec.ofNat 64 (x.written * 12800) by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, s36], s35]
      show slotRound x (g 25).toNat (g 38).toNat = _
      unfold Ctx.slotBase slotRound
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      have e1 : (g 38).toNat * (x.written * 12800) = (g 38).toNat * x.written * 12800 :=
        (Nat.mul_assoc _ _ _).symm
      omega
    · simp only [List.mem_singleton] at hl
      subst hl
      refine ⟨ProverAsm.Runtime.bytesAt_of_word hgot, (hx.got.1 "memcpy" (by decide)).2, ?_, fun a ha ↦ ?_⟩
      · rw [hrsp]
        exact apart_of_ne (by decide) (by omega) fun i hi j hj e ↦
          gotB i hi (e ▸ below j (by omega))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact apart_of_ne (by decide) (by simp) fun i hi j hj e ↦ gotB i hi (e ▸ frS j hj)
        · exact apart_of_ne (by decide) (by simp) fun i hi j hj e ↦
            hx.extGot _ (hx.exts_in (slotB j hj)) "memcpy" (by decide) i hi
              (Tramp.inRange_one.mpr e)
  have hin : CopyIn (AllocRd x.S x.R x.W x.m0 (blks g)) (AllocWr x.S x.W x.m0 (blks g)) x.S' x.fr (g 34) D :=
    ⟨fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := Tramp.eq_add_of_inRange hq
        exact ownStk (below i hi),
      fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := Tramp.eq_add_of_inRange hq
        exact hx.ownExt (slotB i hi), fun q hq ↦ (ownBlk (b := (g 34, 102400)) (by simp) hq).1, fun i hi ↦ ownMemcpy hi⟩
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc hrsp
  subst hpc
  refine (roundCopy_spec hp hx.budget hRc hin).monoR fun st' ⟨hpc', hpost⟩ ↦ ?_
  have hs : SameOutside d.dmem st'.data.dmem (RcW x.S' x.fr D) := hpost.same
  have hg : ∀ j < 46, gNext g j = g j := fun j hj ↦ by unfold gNext; split <;> first | omega | rfl
  -- what the copy writes
  have wr : ∀ p, RcW x.S' x.fr D p → InRange D 102400 p ∨ scratchRet x.m0 x.S p := by
    rintro p (h | h | h)
    · exact .inl h
    · exact .inr (hx.belowIn (by omega) (by omega) h).1
    · refine .inr (frIn p ?_)
      have e256 : (x.fr + BitVec.ofNat 64 256).toNat = x.fr.toNat + 256 :=
        toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega)
      have h' : InRange (x.fr + BitVec.ofNat 64 256) 72 p := h
      rw [inRange_iff (by rw [e256]; simp only [Ctx.rsp0] at *; omega), e256] at h'
      rw [inRange_iff (by simp only [Ctx.rsp0] at *; omega)]
      omega
  have notU : ∀ p, RcW x.S' x.fr D p → ¬ InRange (g 33) 102400 p ∧ ¬ InRange (g 34) 102400 p :=
    fun p h ↦ by
      rcases wr p h with h | h
      · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
        exact ⟨fun hin ↦ (hx.blockOff (blk (g 33, 102400) (by simp) _ hin)).2.2.1 (slotB j hj),
          fun hin ↦ (hx.blockOff (blk (g 34, 102400) (by simp) _ hin)).2.2.1 (slotB j hj)⟩
      · exact ⟨fun hin ↦ (hx.blockOff (blk (g 33, 102400) (by simp) _ hin)).2.2.2 h,
          fun hin ↦ (hx.blockOff (blk (g 34, 102400) (by simp) _ hin)).2.2.2 h⟩
  refine hx.piece (hA := hA) (B := c774) (g' := gNext g) (n := 46) (by decide) hg rfl rfl rfl
    (by decide) rfl hb rfl rfl rfl rfl rfl rfl rfl rfl hpc' (fun _ h ↦ h)
    (fun a h ↦ hx.exts_in h) hpost.kept hs (L := [(0, 8), (264, 336)]) (by decide)
    (fun p h ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ ?_) ⟨?_, hG', rfl, ?_, ?_, ?_⟩
  · rcases h with h | h | h
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      exact .inr (.inr (.inl (hx.slotIn_exts ht.1 (Nat.lt_succ_self _) htw hr hj)))
    · rcases hx.belowOut (Nat.le_refl _) h with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr ⟨(0, 8), by simp, by rw [f20]; exact h'⟩))
    · refine .inr (.inr (.inr ⟨(264, 336), by simp, ?_⟩))
      rw [f20, show (264 : Nat) = 256 + 8 from rfl, fr_add]
      exact h
  · simp only [c774, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hpost.rsp.trans (hrsp.symm.trans ((hA.m.regs .rsp (.ptr 4 8) rfl).trans (ptr_eval rfl)))
    · exact hpost.rbp.trans ((hA.m.regs .rbp (.ptr 0 40) rfl).trans (ptr_eval rfl))
    · exact hpost.r14.trans (hA.m.regs .r14 (.var 38) rfl)
  · rcases c774_words w hw with h | rfl
    · exact .inl h
    · refine .inr fun i hi ↦ ?_
      have h := hpost.f256
      rw [show d.regs.get64 .r14 = g 38 from hA.m.regs .r14 (.var 38) rfl,
        show (256#64 : BitVec 64) = BitVec.ofNat 64 256 from rfl, ← fr_add, ← f20] at h
      rw [show (c774.envAt k (gNext g) st'.data).base 4 = g 20 from
        Env.base_eq (region4At (c := c774) rfl)]
      exact Run.wordAt_known h i hi
  · exact PB.congr (fun j hj ↦ hg j (by omega)) (hB'.frameB hx hpost.kept hs (fun p h ↦ by
      rcases wr p h with h' | h'
      · exact .inr (.inr (.inr ⟨_, hr, h'⟩))
      · exact .inl h') hpost.df)
  · exact BufIs.frame hst hs fun p h ↦ (notU p h).1
  · exact BufIs.frame hu hs fun p h ↦ (notU p h).2
  · have hr0 : (g 38).toNat ≠ 0 := by omega
    refine SlotDone.step hx ht.1 ht.2.1 hr hsl hs (fun p h ↦ ?_) fun j hj ↦ ?_
    · rcases wr p h with h' | h'
      · exact .inr h'
      · exact .inl fun hin ↦ (hx.mineOff hin).1 h'
    · have e : fcVal x (((g 38).toNat * x.written + (g 25).toNat) * 12800 + j) =
          (states (inputsOf x (g 25).toNat) (g 38).toNat).2 j := by
        unfold fcVal
        rw [ProverAsm.Model.KeccakGkr.Witness.extVal_slot htw _ hj]
        simp only [ProverAsm.Model.KeccakGkr.Witness.image, hr0, ↓reduceIte]
        rfl
      rw [e]
      refine WordAt.shift (hu j hj) fun i hi ↦ ?_
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hpost.copied _ (by omega)

/-- The ghosts after χ and ι: the quotient (`47`) and the remainder (`48`) of the round by
`depth`. -/
def gDiv (g : Nat → BitVec 64) : Nat → BitVec 64 := fun j ↦
  if j = 47 then udivW .W64 (g 38) (g 37) else if j = 48 then umodW .W64 (g 38) (g 37) else g j

omit [Host] in
theorem c853_words : ∀ w ∈ c853.words, w ∈ c774.words ∧ pureLt 47 w.v = true ∧ w.r < 9 ∧
    w.off + w.n ≤ sizeAt c774.toCut w.r ∧
    (w.r = 4 → ∀ q ∈ ([] : List (Nat × Nat)), w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) := by decide

/-- **χ and ι by their contract**: from `c774`, `FcChiSpec` makes the state round `r`'s and reaches
`c853`, or a stop entry. -/
theorem c774_step (hx : Ok x) (hspec : FcChiSpec x.rt k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c774 (P774 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ At2 k x.m0 48 x.Out (Hb x) c853 (P853 x) (gDiv g) st' (rtRel x.Oth) ∨ AtStop st') st := by
  obtain ⟨hB, hG, h46, hst, hu, hsl⟩ := hA.p
  have hB' := hB
  have hb := hB.1.1
  have f20 := hb.1.1
  have hdf := hB.1.2.2.2.1
  have htw : (g 25).toNat < x.written := by have := hB.1.2.1.2.1; have := hx.inside; omega
  have hH : ∀ a, Hb x g a → InRange x.ext (extBytes x) a := fun a h ↦ hx.exts_in h
  have hrsp : rspOf st.data = x.fr := rspAt hA rfl rfl f20
  have hfr := hx.fr_toNat
  have hrlt := x.rsp0.isLt
  have hG' := hG
  obtain ⟨hr1, hr24, -, -, -, -, h44, h45⟩ := hG
  obtain ⟨-, h33, hmap33, hnw33, h34, hmap34, hnw34, hrt⟩ := hB
  obtain ⟨a43, -, -⟩ := held_apart3 hrt
  have blk : ∀ b ∈ [(g 34, 102400), (g 33, 102400), (g 32, 102400)], ∀ p, InRange b.1 b.2 p →
      x.Oth p := fun b hb p hp ↦ hrt.block hb hp
  have fwv : ∀ {o : Nat} {j : Nat}, (⟨4, o + 8, 8, .var j⟩ : Write) ∈ c774.words →
      frameWord st.data o = (g j).toNat := fun hw ↦ by
    have h := frameWordAt hA rfl f20 hw
    unfold frameWord
    rw [hrsp, h.2]
    rfl
  have fw : ∀ {o : Nat} {j : Nat}, (⟨4, o + 8, 8, .var j⟩ : Write) ∈ c774.words →
      fcPtr st.data o = g j := fun hw ↦ by
    unfold fcPtr
    rw [fwv hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e40 : fcPtr st.data 40 = g 33 :=
    fw (o := 40) (by simp [c774, base, chiWords, roundWords, copyWords, blockWords, taskWords])
  have e24 : fcPtr st.data 24 = g 34 :=
    fw (o := 24) (by simp [c774, base, chiWords, roundWords, copyWords, blockWords, taskWords])
  have htab := hx.tablesAt hA rfl rfl f20 hH
  have frS : ∀ i < 1408, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [← fr_add]; exact (hx.frameByte (i := i + 8) (by omega)).2.1
  have notSt : ∀ p, scratchRet x.m0 x.S p → ¬ InRange (g 33) stateBytes p ∧
      ¬ InRange (g 34) stateBytes p := fun p hs ↦
    ⟨fun h ↦ (hx.blockOff (blk (g 33, 102400) (by simp) p h)).2.2.2 hs,
      fun h ↦ (hx.blockOff (blk (g 34, 102400) (by simp) p h)).2.2.2 hs⟩
  have hr14 : st.data.regs.get64 .r14 = g 38 := hA.m.regs .r14 (.var 38) rfl
  have hpre : FcChiPre st.data := by
    refine ⟨⟨by rw [hrsp]; exact hfr.1, by
        rw [hrsp]; exact fun i hi ↦ (hx.stackAt hA (frS i hi)),
        by rw [hrsp]; unfold NoWrap fcFrameBytes; simp only [Ctx.rsp0] at *; omega⟩,
      by rw [show NativeRustcX64.reg st.data .r14 = g 38 from hr14]; exact hr1,
      by rw [show NativeRustcX64.reg st.data .r14 = g 38 from hr14]; exact hr24,
      by rw [fwv (o := 224) (j := 45) (by simp [c774, base, chiWords, roundWords]), e40, h45,
        BitVec.add_comm],
      by rw [fwv (o := 128) (j := 44) (by simp [c774, base, chiWords, roundWords]), e24, h44],
      ⟨by rw [e40]; exact hmap33, by rw [e40]; exact hnw33, by rw [e24]; exact hmap34,
        by rw [e24]; exact hnw34, by rw [e40, e24]; exact a43.symm,
        fun p hp ↦ by
          rw [e40, e24]
          unfold FcFrameAndBelow at hp
          rw [hrsp] at hp
          exact notSt p (hx.belowIn (n := 0) (m := 0 + fcFrameBytes) (by omega)
            (by unfold fcFrameBytes; omega) hp).1⟩, ?_, hdf⟩
    have hmem : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes,
        ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel) ∈ fcRdTables :=
      List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_append_right _
        (List.mem_singleton_self _), rfl⟩)
    obtain ⟨hby, hnw, hal⟩ := htab _ hmem
    refine ⟨hby, hnw, hal, fun i hi hw ↦ ?_⟩
    have hin : ProverAsm.Witness.X64.Lanes.InTables fcRdTables
        ((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec + BitVec.ofNat 64 i) :=
      ⟨_, hmem, Run.inRange_add hi⟩
    rw [e40] at hw
    exact hx.tableNotBlock hin (blk (g 33, 102400) (by simp) _ hw)
  have hin : FcChiIn (AllocRd x.S x.R x.W x.m0 (blks g)) (AllocWr x.S x.W x.m0 (blks g)) st.data :=
    ⟨fun q hq ↦ ownBlk (b := (g 33, 102400)) (by simp) (e40 ▸ hq), fun q hq ↦ (ownBlk (b := (g 34, 102400)) (by simp) (e24 ▸ hq)).1,
      fun i hi ↦ by rw [hrsp]; exact (ownStk (hx.frS hi)).1,
      fun q hq ↦ .inl (hx.tabOff q ⟨(ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes,
        ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel), List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_append_right _
        (List.mem_singleton_self _), rfl⟩), hq⟩).2.1⟩
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc hrsp e40 e24 hr14
  subst hpc
  refine (hspec _ _ d hin hpre).monoR fun st' h ↦ ?_
  rcases h with ⟨hpc', hrsp', hrbp', hr14', hrbx', hswap, hdf', hbuf, hsame, hkept⟩ | h
  · rw [e40] at hsame
    rw [e40, e24, show (NativeRustcX64.reg d .r14).toNat = (g 38).toNat by
      rw [show NativeRustcX64.reg d .r14 = g 38 from hr14]] at hbuf
    have hs : SameOutside d.dmem st'.data.dmem (InRange (g 33) stateBytes) := hsame
    have hg : ∀ j < 47, gDiv g j = g j := fun j hj ↦ by
      unfold gDiv; split
      · omega
      · split
        · omega
        · rfl
    have hrsp2 : rspOf st'.data = x.fr := hrsp'.trans hrsp
    obtain ⟨s15, s12, s13⟩ := hswap
    refine .inl (hx.piece (hA := hA) (B := c853) (g' := gDiv g) (n := 47) (by decide) hg rfl rfl rfl
      (by decide) rfl hb rfl rfl rfl rfl rfl rfl rfl rfl hpc' (fun _ h ↦ h)
      (fun a h ↦ hx.exts_in h) hkept hs (L := []) (by decide) (fun p h ↦ ?_) (fun p hp ↦ ?_)
      (fun w hw ↦ .inl (c853_words w hw)) ⟨?_, hG', h46, ⟨?_, ?_⟩, ?_, rfl, rfl⟩)
    · exact .inl (.inr (blk (g 33, 102400) (by simp) p h))
    · have b4 : (c853.envAt k (gDiv g) st'.data).base 4 = x.fr - 8#64 :=
        (Env.base_eq (region4At (c := c853) rfl)).trans f20
      simp only [c853, base, List.cons_append, List.nil_append, swapRegs, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrsp'.trans ((hA.m.regs .rsp (.ptr 4 8) rfl).trans (ptr_eval rfl))
      · exact hrbp'.trans ((hA.m.regs .rbp (.ptr 0 40) rfl).trans (ptr_eval rfl))
      · exact hrbx'.trans e40
      · exact hr14'.trans hr14
      · show NativeRustcX64.reg st'.data .r15 = (c853.envAt k (gDiv g) st'.data).base 4 + _
        rw [s15, hrsp2, b4, show BitVec.ofInt 64 1000 = BitVec.ofNat 64 (992 + 8) by decide, fr_add]
      · show NativeRustcX64.reg st'.data .r12 = (c853.envAt k (gDiv g) st'.data).base 4 + _
        rw [s12, hrsp2, b4, show BitVec.ofInt 64 936 = BitVec.ofNat 64 (928 + 8) by decide, fr_add]
      · show NativeRustcX64.reg st'.data .r13 = (c853.envAt k (gDiv g) st'.data).base 4 + _
        rw [s13, hrsp2, b4, show BitVec.ofInt 64 904 = BitVec.ofNat 64 (896 + 8) by decide, fr_add]
    · exact PB.congr (fun j hj ↦ hg j (by omega)) (hB'.frameB hx hkept hs
        (fun p h ↦ .inr (.inl h)) hdf')
    · show BufIs st'.data.dmem (g 33) 12800 (states (inputsOf x (g 25).toNat) (g 38).toNat).1
      intro j hj
      have e := bufOf_of_bufIs hst
      have e' := bufOf_of_bufIs hu
      obtain ⟨r', hr'⟩ : ∃ r', (g 38).toNat = r' + 1 := ⟨(g 38).toNat - 1, by omega⟩
      rw [hr'] at e e' hbuf ⊢
      rw [show r' + 1 - 1 = r' by omega] at e
      show WordAt _ _ 8 (ProverAsm.Model.KeccakGkr.Witness.iota (r' + 1)
        (ProverAsm.Model.KeccakGkr.Witness.chi (states _ (r' + 1)).2 (states _ r').1) j).toNat
      rw [← ProverAsm.Model.KeccakGkr.Witness.iota_congr
        (fun k hk ↦ ProverAsm.Model.KeccakGkr.Witness.chi_congr e' _ _ hk) (r' + 1) hj]
      exact hbuf j hj
    · exact BufIs.frame hu hs fun p h hin ↦ not_both a43 hnw34 hnw33 hin h
    · exact hsl.frame hx hB'.1.2.1 (by omega) hs fun p h hin ↦
        (hx.blockOff (blk (g 33, 102400) (by simp) p h)).2.2.1 hin
  · exact .inr h

end

end

end ProverAsm.Witness.X64.Tramp.Fc
