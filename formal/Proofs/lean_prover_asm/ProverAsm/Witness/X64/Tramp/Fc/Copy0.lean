module

public import ProverAsm.Witness.X64.Tramp.Fc.Copy0Spec
public import ProverAsm.Witness.X64.Tramp.Fc.Round

/-!
# `from_committed`'s trampoline: round `0`'s copy

`c654_step`: from `c654`, after the slice, the trampoline copies the state into the slot's round `0`
(`copy0_spec`) and reaches `c694` with the slot's round `0` done (`P694`).

- `Ok.z0Ok`: at `c654`, `copy0_spec`'s precondition holds, with the callee's stack `x.S'`, the frame,
  the state as the source and the slot's base as the destination;
- `slot0_ranges`: the slot's round `0` is in the heap part of the next cuts (`Hb`);
- `ExtDone.frame0`, `PB.frame0`: the finished blocks and the block's facts survive the copy, which
  writes the slot's round `0` and the stack below the frame.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_add)
open ProverAsm.Model.KeccakGkr.Witness (states)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The values of a cut's words that read only ghosts, literals and labels, and sums of them. -/
def pureB : Sym → Bool
  | .var _ => true
  | .lit _ => true
  | .label _ => true
  | .bin _ _ a b => pureB a && pureB b
  | _ => false

end

public section

theorem eval_pureB [Kraken.Labels] {E E' : Env} (hv : E.vars = E'.vars) :
    ∀ v : Sym, pureB v = true → v.eval E = v.eval E'
  | .var j, _ => by simp only [Sym.eval, hv]
  | .lit _, _ => rfl
  | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [pureB, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_pureB hv a h.1, eval_pureB hv b h.2]

/-- `c654`'s words: pure, in the first nine regions, the frame's clear of its first 8 bytes (the
return address of the copy's calls). -/
theorem c654_words : ∀ w ∈ c654.words, pureB w.v = true ∧ w.r < 9 ∧
    w.off + w.n ≤ sizeAt c654.toCut w.r ∧
    (w.r = 4 → ∀ q ∈ ([(0, 8)] : List (Nat × Nat)), w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) := by
  decide

/-- The slot's base, as a natural number: `8·12800·t` bytes into the extent. -/
theorem slotBase_toNat {x : Ctx} {t : Nat} (ht : t < x.written)
    (hnw : x.ext.toNat + 8 * (25 * (12800 * x.written)) ≤ 2 ^ 64) :
    (x.slotBase t).toNat = x.ext.toNat + 8 * 12800 * t := by
  unfold Ctx.slotBase
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- An extent word's byte, as a natural number. -/
theorem extWord_toNat {x : Ctx} {t r k j : Nat} (ht : t < x.written) (hr : r < 25) (hk : k < 12800)
    (hj : j < 8) (hnw : x.ext.toNat + 8 * (25 * (12800 * x.written)) ≤ 2 ^ 64) :
    (x.ext + BitVec.ofNat 64 (8 * ((r * x.written + t) * 12800 + k)) + BitVec.ofNat 64 j).toNat =
      x.ext.toNat + 8 * ((r * x.written + t) * 12800 + k) + j := by
  have hle : 8 * ((r * x.written + t) * 12800 + k) + j < 8 * (25 * (12800 * x.written)) := by
    have h1 : r * x.written + t + 1 ≤ 25 * x.written := by
      have := Nat.mul_le_mul_right x.written (show r + 1 ≤ 25 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have h2 := Nat.mul_le_mul_right 12800 h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [Nat.mul_comm 12800 x.written, ← Nat.mul_assoc]
    omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A byte of slot `t`'s round `0` is the extent's. -/
theorem slot0_in {x : Ctx} {t i : Nat} (ht : t < x.written) (hi : i < 102400) :
    InRange x.ext (extBytes x) (x.slotBase t + BitVec.ofNat 64 i) := by
  unfold Ctx.slotBase
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by simp only [extBytes]; omega)

/-- A byte of slot `t`'s round `0` is the extent's (as a range). -/
theorem slot0_sub {x : Ctx} {t : Nat} (ht : t < x.written) {p : BitVec 64}
    (hp : InRange (x.slotBase t) 102400 p) : InRange x.ext (extBytes x) p := by
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hp
  exact slot0_in ht hj

/-- **The slot's round `0` is in the heap part from the copy on**: block `t`'s range of round `0`. -/
theorem slot0_ranges {x : Ctx} {t : Nat} (ht : t < x.written)
    (hnw : x.ext.toNat + 8 * (25 * (12800 * x.written)) ≤ 2 ^ 64) {p : BitVec 64}
    (hp : InRange (x.slotBase t) 102400 p) : InRanges ((extBuf x.ext x.written).ranges t) p := by
  have hb := slotBase_toNat ht hnw
  rw [inRange_iff (by omega), hb] at hp
  simp only [Buf.ranges, extBuf, ht, ↓reduceIte]
  refine (inRanges_stride rfl ht hnw).2 ⟨0, by decide, p.toNat - (x.ext.toNat + 8 * 12800 * t),
    by omega, ?_⟩
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

/-- **The finished blocks survive the copy**, which writes in the extent only slot `t`'s round
`0`. -/
theorem ExtDone.frame0 [Kraken.Labels] {x : Ctx} (hx : Ok x) {g : Nat → BitVec 64} (htg : TaskG x g) {d d' : DataMem}
    (h : ExtDone x x.start (g 25).toNat d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → x.Mine p → InRange (x.slotBase (g 25).toNat) 102400 p) :
    ExtDone x x.start (g 25).toNat d' :=
  fun t' h1 h2 r hr k hk ↦ WordAt.of_sameOutside (h t' h1 h2 r hr k hk) hs fun j hj _ hw ↦ by
    have ht : (g 25).toNat < x.written := Nat.lt_of_lt_of_le htg.2.1 hx.inside
    have hnw : x.ext.toNat + 8 * (25 * (12800 * x.written)) ≤ 2 ^ 64 := hx.extNoWrap
    have hD := hW _ hw (hx.extWord_exts h1 (Nat.lt_trans h2 htg.2.1) (by omega) hr hk hj)
    generalize (g 25).toNat = t at *
    rw [inRange_iff (by rw [slotBase_toNat ht hnw]; omega), slotBase_toNat ht hnw,
      extWord_toNat (by omega) hr hk hj hnw] at hD
    have : t < r * x.written + t' ∨ r * x.written + t' < t := by
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · right; rw [Nat.zero_mul]; omega
      · left; have := Nat.le_mul_of_pos_left x.written hr0; omega
    omega

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte of the task's slot's round `0` is one of the claim's blocks'. -/
theorem Ok.slot0_mine (hx : Ok x) {g : Nat → BitVec 64} (ht : TaskG x g) {p : BitVec 64}
    (hp : InRange (x.slotBase (g 25).toNat) 102400 p) : x.Mine p :=
  ⟨_, ht.1, ht.2.1, slot0_ranges (Nat.lt_of_lt_of_le ht.2.1 hx.inside) hx.extNoWrap hp⟩

/-- **A block task's facts survive the copy**, which writes slot `t`'s round `0` and the claim's
stack. -/
theorem PB.frame0 (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : PB x g d)
    (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem
      (fun p ↦ InRange (x.slotBase (g 25).toNat) 102400 p ∨ scratchRet x.m0 x.S p))
    (hdf : d'.df = false) : PB x g d' := by
  obtain ⟨⟨hb, ht, hext, -, hslot, h32, hmap, hnw, hinp⟩, h33, hmap33, hnw33, h34, hmap34, hnw34,
    hrt⟩ := h
  refine ⟨⟨hb, ht, hext.frame0 hx ht hs fun p hw hin' ↦ hw.elim id fun hS ↦
      absurd hS (hx.mineOff hin').1, hdf, hslot, h32,
    fun j hj ↦ hk _ (hmap j hj), hnw, hinp.of_same fun i hi ↦ hs _ fun hw ↦ ?_⟩, h33,
    fun j hj ↦ hk _ (hmap33 j hj), hnw33, h34, fun j hj ↦ hk _ (hmap34 j hj), hnw34, hrt⟩
  have hbo := hx.blockOff (hrt.block (b := (g 32, 102400)) (by simp) (inRange_add hi))
  exact hw.elim (fun hD ↦ hbo.2.2.1 (hx.slot0_mine ht hD)) hbo.2.2.2

/-- The `S' + 1416` bytes from `8 + S'` below the frame are on the claim's stack. -/
theorem Ok.belowFr (hx : Ok x) {i : Nat} (hi : i < x.S' + 1416) :
    scratchRet x.m0 x.S (x.fr - BitVec.ofNat 64 (x.S' + 8) + BitVec.ofNat 64 i) := by
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hlt : x.rsp0.toNat < 2 ^ 64 := x.rsp0.isLt
  have e : (x.fr - BitVec.ofNat 64 (x.S' + 8) + BitVec.ofNat 64 i).toNat =
      x.fr.toNat - (x.S' + 8) + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  show (_ - x.lo).toNat < x.S + 8
  rw [BitVec.toNat_sub, hlo, e]
  simp only [Ctx.rsp0] at *
  omega

/-- A byte of the stack below the frame is outer memory or in the frame region's first 8 bytes. -/
theorem Ok.belowFr_split (hx : Ok x) {p : BitVec 64}
    (hp : InRange (x.fr - BitVec.ofNat 64 (x.S' + 8)) (x.S' + 8) p) :
    x.Out p ∨ InRange (x.fr - 8#64 + BitVec.ofNat 64 0) (8 - 0) p := by
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hlt : x.rsp0.toNat < 2 ^ 64 := x.rsp0.isLt
  simp only [Ctx.rsp0] at *
  have eb : (x.fr - BitVec.ofNat 64 (x.S' + 8)).toNat = x.fr.toNat - (x.S' + 8) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e8 : (x.fr - 8#64 + BitVec.ofNat 64 0).toNat = x.fr.toNat - 8 := by
    rw [BitVec.add_zero, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [inRange_iff (by omega), eb] at hp
  by_cases hlow : p.toNat < x.fr.toNat - 8
  · left; left
    have e1 : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    show (p - x.lo).toNat < _
    rw [e1, BitVec.toNat_sub]
    omega
  · right
    rw [inRange_iff (by omega), e8]
    omega

/-- **The copy's start**: at `c654`, `copy0_spec`'s precondition holds with the callee's stack, the
frame, the state as the source and the slot's base as the destination. -/
theorem Ok.z0Ok (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c654 (P653 x) g st (rtRel x.Oth)) :
    Z0Ok x.S' st.data x.fr (g 33) (g 35) := by
  obtain ⟨hB, -⟩ := hA.p
  obtain ⟨⟨hb, ht, -, hdf, hslot, -⟩, -, hmap33, hnw33, -, -, -, hrt⟩ := hB
  have f20 := hb.1.1
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  have hen : x.ext.toNat + 8 * (25 * (12800 * x.written)) ≤ 2 ^ 64 := hx.extNoWrap
  have hrsp : rspOf st.data = x.fr := rspAt hA rfl rfl f20
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hlt : x.rsp0.toNat < 2 ^ 64 := x.rsp0.isLt
  simp only [Ctx.rsp0] at h2 h4 hlo hlt
  have h35 : g 35 = x.slotBase (g 25).toNat := hslot.1
  have hDn := slotBase_toNat htw hen
  have hDin : ∀ i < 102400, x.Mine (g 35 + BitVec.ofNat 64 i) :=
    fun i hi ↦ hx.slot0_mine ht (h35 ▸ inRange_add hi)
  have hU : ∀ j < 102400, x.Oth (g 33 + BitVec.ofNat 64 j) :=
    fun j hj ↦ hrt.block (b := (g 33, 102400)) (by simp) (inRange_add hj)
  have hfrB : ∀ j < 1408, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [← fr_add]; exact (hx.frameByte (i := j + 8) (by omega)).2.1
  have hgot := hx.memcpyAt hA rfl rfl f20 fun a h ↦ hx.exts_in h
  have fw : ∀ {o : Nat} {j : Nat}, (⟨4, o + 8, 8, .var j⟩ : Write) ∈ c654.words →
      WordAt st.data.dmem (x.fr + BitVec.ofNat 64 o) 8 (g j).toNat :=
    fun hw ↦ frameWordAt hA rfl f20 hw
  refine ⟨hrsp, by omega, by omega, fun i hi ↦ (hx.stackAt hA (hx.belowFr hi)),
    hA.m.regs .rbx (.var 33) rfl,
    fw (o := 40) (j := 33) (by simp [c654, base, copyWords, blockWords, taskWords]),
    fw (o := 48) (j := 35) (by simp [c654, base, copyWords, blockWords, taskWords]),
    fun i hi ↦ hx.extAt hA (hDin i hi), by rw [h35, hDn]; omega, hmap33, hnw33,
    apart_of_ne (by omega) (by decide) fun i hi j hj e ↦
      (hx.mineOff (hDin j hj)).1 (e ▸ hx.belowFr hi),
    apart_of_ne (by omega) (by decide) fun i hi j hj e ↦
      (hx.blockOff (hU j hj)).2.2.2 (e ▸ hx.belowFr hi),
    apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
      (hx.blockOff (hU j hj)).2.2.1 (e ▸ hDin i hi),
    ⟨fun l hl ↦ ?_, by simp⟩, hdf, by have := hx.fr_toNat; omega⟩
  · simp only [List.mem_singleton] at hl
    subst hl
    refine ⟨bytesAt_of_word hgot, (hx.got.1 "memcpy" (by decide)).2, ?_, fun a ha ↦ ?_⟩
    · rw [hrsp]
      exact apart_of_ne (by decide) (by omega) fun i hi j hj e ↦
        hx.gotOffStack (by decide) hi (hx.belowFr (i := j) (by omega)) e.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact apart_of_ne (by decide) (show 0 < 1408 by decide) fun i hi j hj e ↦
          hx.gotOffStack (by decide) hi (hfrB j hj) e.symm
      · exact apart_of_ne (by decide) (show 0 < 102400 by decide) fun i hi j hj e ↦
          hx.extGot _ (hx.exts_in (hDin j hj)) "memcpy" (by decide) i hi (inRange_one.mpr e)

omit [Host] in
/-- **Slot `t`'s round `0` holds the model's words** once it holds the state's 102400 bytes, the
state the inputs sliced (round `0` of `states`). -/
theorem slotDone0 {g : Nat → BitVec 64} {d d' : DataMem} (htw : (g 25).toNat < x.written)
    (h35 : g 35 = x.slotBase (g 25).toNat) (hst : RoundSt x g 0 d)
    (hc : Copied d d' (g 35) (g 33) 102400) : SlotDone x (g 25).toNat 1 d' := by
  intro r hr j hj
  obtain rfl : r = 0 := by omega
  have ea : x.ext + BitVec.ofNat 64 (8 * ((0 * x.written + (g 25).toNat) * 12800 + j)) =
      g 35 + BitVec.ofNat 64 (8 * j) := by
    rw [h35, Ctx.slotBase, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_mul, Nat.zero_add]
    congr 2
    omega
  have hv : (fcVal x ((0 * x.written + (g 25).toNat) * 12800 + j)).toNat =
      ((states (inputsOf x (g 25).toNat) 0).1 j).toNat := by
    unfold fcVal
    rw [ProverAsm.Model.KeccakGkr.Witness.extVal_slot htw _ hj]
    rfl
  rw [ea, hv]
  have hw := hst.1 j hj
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [add_ofNat_add, hc _ (by omega), ← add_ofNat_add]
    exact hw.1 i hi
  · rw [← hw.2]
    exact wordOf_shift fun i hi ↦ by rw [add_ofNat_add, add_ofNat_add, hc _ (by omega)]

/-- **Round `0`'s copy**: from `c654`, the copy reaches `c694` with the
slot's round `0` the model's (`P694`); the heap part grows by the task's block (`Hb`). -/
theorem c654_step (hp : Placed code k) (hx : Ok x)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c654 (P653 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hb x) c694 (P694 x) g' st' (rtRel x.Oth) ∧ SameT g g') st := by
  have hz := hx.z0Ok hA
  obtain ⟨hB, hst⟩ := hA.p
  have hb := hB.1.1
  have f20 := hb.1.1
  have htw : (g 25).toNat < x.written := by have := hB.1.2.1.2.1; have := hx.inside; omega
  have hen : x.ext.toNat + 8 * (25 * (12800 * x.written)) ≤ 2 ^ 64 := hx.extNoWrap
  have h35 : g 35 = x.slotBase (g 25).toNat := hB.1.2.2.2.2.1.1
  have hrsp : rspOf st.data = x.fr := rspAt hA rfl rfl f20
  have hnw : NoWrap (g 20) 1416 := by rw [f20]; exact hx.frameNoWrap
  have ht := hB.1.2.1
  have hin : CopyIn (AllocRd x.S x.R x.W x.m0 (blks g)) (AllocWr x.S x.W x.m0 (blks g)) x.S' x.fr (g 33) (g 35) :=
    ⟨fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := Tramp.eq_add_of_inRange hq
        exact ownStk (hx.belowFr hi),
      fun q hq ↦ hx.ownExt (hx.slot0_mine ht (h35 ▸ hq)), fun q hq ↦ (ownBlk (b := (g 33, 102400)) (by simp) hq).1,
      fun i hi ↦ ownMemcpy hi⟩
  -- The copy's writes: the slot's round `0`, or the claim's stack below the frame.
  have hWs : ∀ p, Z0W x.S' x.fr (g 35) p →
      InRange (x.slotBase (g 25).toNat) 102400 p ∨ scratchRet x.m0 x.S p := fun p h ↦
    h.imp (fun h ↦ h35 ▸ h) fun h ↦ by
      obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      exact hx.belowFr (by omega)
  have hWo : ∀ p, Z0W x.S' x.fr (g 35) p → x.Out p ∨ Unm x.m0 p ∨ InRange (g 35) 102400 p ∨
      ∃ q ∈ ([(0, 8)] : List (Nat × Nat)), InRange (g 20 + BitVec.ofNat 64 q.1) (q.2 - q.1) p :=
    fun p h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦
      (hx.belowFr_split h).elim .inl fun h ↦ .inr (.inr (.inr ⟨(0, 8), by simp, by rw [f20]; exact h⟩))
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc hrsp hz hst
  subst hpc
  refine (copy0_spec hp hx.budget hz hin).monoR fun st' ⟨hpc', hpost⟩ ↦ ⟨g, ?_, rfl, rfl⟩
  have hs0 : SameOutside d.dmem st'.data.dmem
      (fun p ↦ InRange (x.slotBase (g 25).toNat) 102400 p ∨ scratchRet x.m0 x.S p) :=
    hpost.same.mono hWs
  refine hA.ofPiece (B := c694) hpc' rfl rfl rfl (fun _ h ↦ h)
    (fun a ⟨t, h1, h2, h3⟩ ↦ ⟨t, h1, by omega, h3⟩) hpost.kept hpost.same (fun a h ↦ ?_)
    (fun p hp ↦ ?_) (fun w hw ↦ ⟨hw, eval_pureB (E := c694.envAt k g st'.data) (E' := c654.envAt k g d) rfl _
      (c654_words w hw).1, ?_⟩) (by decide)
    (base_aliases_bounds (k := k) (d := st'.data) (B := c694) hx (by rfl) rfl rfl hb
      fun q hq ↦ by cases hq).1
    (base_aliases_bounds (k := k) (d := st'.data) (B := c694) hx (by rfl) rfl rfl hb
      fun q hq ↦ by cases hq).2 rfl
    ⟨hB.frame0 hx hpost.kept hs0 hpost.df,
      hst.frame hs0 (fun p hw hin ↦ ?_) (fun p hw hin ↦ ?_),
      slotDone0 htw h35 hst hpost.copied⟩
  · rcases hWo a h with h | h | h | ⟨q, hq, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · refine .inr (.inl ⟨(g 25).toNat, hB.1.2.1.1, by omega, slot0_ranges htw hen (h35 ▸ h)⟩)
    · simp only [List.mem_singleton] at hq
      subst hq
      exact .inl (inLimFrame (c := c694) (by rfl) (by simp [c694, base]) hnw (by decide)
        (by decide) h)
  · simp only [c694, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hpost.rsp.trans (hrsp.symm.trans
        ((hA.m.regs .rsp (.ptr 4 8) rfl).trans (ptr_eval rfl)))
    · exact hpost.rbp.trans ((hA.m.regs .rbp (.ptr 0 40) rfl).trans (ptr_eval rfl))
    · exact hpost.rbx
    · exact hpost.r15
  · obtain ⟨-, hr9, hfit, h4⟩ := c654_words w hw
    exact hx.wordsAvoid hA (by rfl) rfl rfl (by decide) hb (L := [(0, 8)]) (by decide)
      (X := fun p ↦ InRange (g 35) 102400 p)
      (fun p hp ↦ hx.extNotFixed (slot0_sub htw (h35 ▸ hp))) hWo hr9 hfit h4
  · rcases hw with hD | hS
    · exact (hx.blockOff (hB.2.2.2.2.2.2.2.block (b := (g 33, 102400)) (by simp) hin)).2.2.1
        (hx.slot0_mine ht hD)
    · exact (hx.blockOff (hB.2.2.2.2.2.2.2.block (b := (g 33, 102400)) (by simp) hin)).2.2.2 hS
  · rcases hw with hD | hS
    · exact (hx.blockOff (hB.2.2.2.2.2.2.2.block (b := (g 34, 102400)) (by simp) hin)).2.2.1
        (hx.slot0_mine ht hD)
    · exact (hx.blockOff (hB.2.2.2.2.2.2.2.block (b := (g 34, 102400)) (by simp) hin)).2.2.2 hS

end

end

end ProverAsm.Witness.X64.Tramp.Fc
