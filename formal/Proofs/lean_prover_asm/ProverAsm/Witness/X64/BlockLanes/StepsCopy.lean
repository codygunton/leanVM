module

public import ProverAsm.Witness.X64.BlockLanes.StepsFirst
public import ProverAsm.Witness.X64.BlockLanes.Slot.Copy0
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: the slot's round `0`

From the slice (`c372`) to the first `lanes` call. With a slot, `copy0_spec` stores the zero state in the slot's
round `0` (`c382_step`); without one the code goes to the call at once. `c372_step` is both.

What the copies of the rounds use too: the bytes below the frame, the slot's round `r` as an address range
(`Ok.slotRound`), the frame's known words (`frameWordAt`), `memcpy`'s GOT slot (`Ok.gotMemcpy`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs Copied)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)
open ProverAsm.Witness.X64.BlockLanes (BlLanesSpec)
open ProverAsm.Witness.X64.BlockLanes.Slot (Z0Ok Z0W copy0_spec)
open ProverAsm.Model.KeccakGkr.Witness (states image)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

theorem c382_words : ∀ w ∈ (c382 true).words, w.off + w.n ≤ sizeAt (c382 true).toCut w.r ∧
    (w.r = 6 → ∀ q ∈ [(0, 8)], w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) ∧ avoids [] w.v = true := by
  decide

/-- A word copied from `s` to `a`. -/
theorem wordAt_copied {d d' : DataMem} {a s : BitVec 64} {n o v : Nat} (h : Copied d d' a s n)
    (ho : o + 8 ≤ n) (hw : WordAt d (s + BitVec.ofNat 64 o) 8 v) :
    WordAt d' (a + BitVec.ofNat 64 o) 8 v := by
  have e : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (s + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (o + i) (by omega)
  refine ⟨fun i hi ↦ by rw [e i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [e i (List.mem_range.mp hi)]

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The frame and the `n ≤ S' + 8` bytes below it** are on the stack. -/
theorem Ok.fabS (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) (n + 1248) p) : scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  have e : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  have hnw : (x.fr - BitVec.ofNat 64 n).toNat + (n + 1248) ≤ 2 ^ 64 := by
    rw [e]; simp only [Ctx.rsp0] at *; omega
  rw [inRange_iff hnw, e] at h
  apply hx.stackOf <;> simp only [Ctx.rsp0] at * <;> omega

/-- **The `n ≤ S' + 8` bytes below the frame** are on the stack. -/
theorem Ok.belowS (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) n p) : scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have e1 : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hnw := hx.frNoWrap
  have hb0 : (x.fr - BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 64 := by rw [e1]; clear h; omega
  have h' := (inRange_iff hb0).mp h
  rw [e1] at h'
  refine hx.fabS hn ?_
  have hb : (x.fr - BitVec.ofNat 64 n).toNat + (n + 1248) ≤ 2 ^ 64 := by
    rw [e1]
    have h4 := hfr.2.2.2
    refine Nat.le_trans (Nat.le_of_eq ?_) hnw
    clear h h' e1 hfr hx hnw
    omega
  rw [inRange_iff hb, e1]
  clear h
  omega

/-- **The `n ≤ S' + 8` bytes below the frame**: the outer stack, or the frame region's first `8`
bytes. -/
theorem Ok.belowSplit (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) n p) :
    InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ InRange (x.fr - 8#64 + BitVec.ofNat 64 0) (8 - 0) p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e1 : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h' := (inRange_iff (by rw [e1]; omega)).mp h
  rw [e1] at h'
  have e2 : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : (x.fr - 8#64 + BitVec.ofNat 64 0).toNat = x.fr.toNat - 8 := by
    rw [BitVec.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  by_cases hlt : p.toNat < x.fr.toNat - 8
  · left
    rw [inRange_iff (by rw [e2]; have := x.lo.isLt; omega), e2]
    omega
  · right
    rw [inRange_iff (by rw [e3]; omega), e3]
    omega

/-- **The slot's round `r`**, with a slot at `b`: `102400` bytes from `b + 102400 r`, in the slot. -/
theorem Ok.slotRound (hx : Ok x) {b : BitVec 64} (hb : x.sl = some b) {r : Nat} (hr : r < 25) :
    b.toNat + 2560000 ≤ 2 ^ 64 ∧ (x.D r).toNat = b.toNat + 102400 * r ∧
      ∀ i < 102400, x.InSlot (x.D r + BitVec.ofNat 64 i) := by
  have hm : (b, 2560000) ∈ ProverAsm.Contract.KeccakGkr.slotRegions x.sl := by
    simp [ProverAsm.Contract.KeccakGkr.slotRegions, hb]
  have hnw : b.toNat + 2560000 ≤ 2 ^ 64 := (hx.regions.1 _ (List.mem_append_right _ hm)).1.1
  have e := (hx.slotSome hb).2.2.2.2 r
  refine ⟨hnw, by rw [e, toNat_add_ofNat _ _ (by omega)], fun i hi ↦ ⟨b, hb, ?_⟩⟩
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Tramp.Run.inRange_add (by omega)

/-- A byte of the slot's extent is data memory at a cut. -/
theorem Ok.slotIn (hx : Ok x) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) {p : BitVec 64} (hp : x.InSlot p) :
    (st.data.dmem.get? p).isSome := by
  have ho := (hx.slotOff hp).2.1
  refine hA.kept.off _ ho.1 ?_
  have := ho.2.1
  unfold Unm at this
  cases h : x.m0.dmem.get? p
  · rw [h] at this; exact absurd rfl this
  · rfl

/-- A frame word a cut knows, at frame offset `o`. -/
theorem frameWordAt {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs) (h21 : g 21 = x.fr - 8#64)
    {o : Nat} {v : Sym} (hw : fw o v ∈ c.words) :
    WordAt st.data.dmem (x.fr + BitVec.ofNat 64 o) 8 (v.eval (c.envAt k g st.data)).toNat := by
  have h := Tramp.Run.wordAt_of_known (d := st.data.dmem) fun i hi ↦ hA.m.known _ hw i hi
  simp only [fw] at h
  rw [(base_rs hrs).2.2.2.2.2.2, h21, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o),
    ← BitVec.add_assoc, BitVec.sub_add_cancel] at h
  exact h

/-- **`memcpy`'s GOT slot** at a call from the frame: apart from the frame, the slot's extent and the function's
blocks. -/
theorem Ok.gotMemcpy (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hrsp : rspOf d = x.fr)
    (hrt : Live x g d.dmem) {areas : List (BitVec 64 × Nat)}
    (ha : ∀ a ∈ areas, 0 < a.2 ∧ ∀ j < a.2, scratchRet x.m0 x.S (a.1 + BitVec.ofNat 64 j) ∨
      x.InSlot (a.1 + BitVec.ofNat 64 j) ∨
      ∃ c ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)],
        InRange c.1 c.2 (a.1 + BitVec.ofNat 64 j)) :
    GotAt d (x.S' + 8) areas ["memcpy"] := by
  obtain ⟨σ, hrtσ, -, hlive, -⟩ := id hrt
  have hm : "memcpy" ∈ runtimeSyms := by decide
  have hgot := hrtσ.2.2.1 "memcpy" hm
  refine ⟨fun l hl ↦ ?_, by simp⟩
  rw [List.mem_singleton.mp hl]
  refine ⟨bytesAt_of_word hgot.1, hgot.2.1, ?_, fun a haa ↦ ?_⟩
  · rw [hrsp]
    exact apart_of_ne (by decide) (by omega) fun i hi j hj e ↦
      hx.gotOffStack hm hi (hx.fabS (n := x.S' + 8) (Nat.le_refl _) (Tramp.Run.inRange_add (i := j) (by omega))) e.symm
  · obtain ⟨h0, h⟩ := ha a haa
    refine apart_of_ne (by decide) h0 fun i hi j hj e ↦ ?_
    rcases h j hj with h' | h' | ⟨c, hc, h'⟩
    · exact hx.gotOffStack hm hi h' e.symm
    · exact (hx.slotOff h').2.1.2.2.2.1 _ hm i hi (Tramp.inRange_one.mpr e)
    · exact hrtσ.2.2.2.1 c (by rw [hlive]; exact List.mem_append_left _ hc) _ hm i hi (e ▸ h')

/-- A byte of one of the function's blocks: not the slot's, not on the stack. -/
theorem Ok.blockApart (hx : Ok x) {g : Nat → BitVec 64} {d : DataMem} (hrt : Live x g d)
    {c : BitVec 64 × Nat} (hc : c ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)])
    {p : BitVec 64} (hp : InRange c.1 c.2 p) : ¬ x.InSlot p ∧ ¬ scratchRet x.m0 x.S p := by
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hp
  have h := hx.liveByte hrt hc hj
  exact ⟨fun hs ↦ h.1.elim (hx.slotOff hs).2.1.1 (hx.slotOff hs).2.1.2.1, h.2⟩

/-- The `S' + 1256` bytes from `S' + 8` below the frame are on the stack. -/
theorem Ok.belowFr (hx : Ok x) {i : Nat} (hi : i < x.S' + 1256) :
    scratchRet x.m0 x.S (x.fr - BitVec.ofNat 64 (x.S' + 8) + BitVec.ofNat 64 i) :=
  hx.fabS (n := x.S' + 8) (Nat.le_refl _) (Tramp.Run.inRange_add (by omega))

/-- The library's fixed bytes are in place, and none of them is in the slot, on the stack or in one of the function's blocks. -/
theorem Ok.dataOk (hx : Ok x) {g : Nat → BitVec 64} {d : DataMem} (hrt : Live x g d) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → x.InSlot p ∨ scratchRet x.m0 x.S p ∨ ∃ c ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)], InRange c.1 c.2 p) : x.rt.DataOk W d := by
  obtain ⟨σ, hrtσ, -, hlive, hown, -⟩ := id hrt
  refine .of_inv hrtσ.1 fun p hp ho ↦ ?_
  rcases hW p hp with h | h | ⟨c, hc, h⟩
  · exact (hown p ho).elim (hx.slotOff h).2.1.1 (hx.slotOff h).2.1.2.1
  · exact (hown p ho).elim (hx.stackOff h).1 (hx.stackOff h).2.1
  · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
    exact hrtσ.2.1.1 c (by rw [hlive]; exact List.mem_append_left _ hc) j hj ho

/-- **The first copy's start**: at `c382`, `copy0_spec`'s precondition. -/
theorem Ok.z0Ok (hx : Ok x) {b : BitVec 64} (hb : x.sl = some b) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c382 true) (P62 x) g st (rtRel x.σ0.own)) :
    Z0Ok x.S' st.data x.fr (g 23) (x.D 0) := by
  obtain ⟨⟨⟨⟨hB, -, hdf⟩, -⟩, -, -, -, hrt⟩, -⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨hstM, hstW, -⟩ := Ok.liveFacts hx hrt
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  obtain ⟨hbn, hDn, hDin⟩ := hx.slotRound hb (r := 0) (by decide)
  have hfr := hx.fr_toNat
  have hgh := hx.slotGhosts (t := true) hA rfl (fun _ h ↦ h) hB
    fun w hw ↦ List.mem_append_left _ (List.mem_append_right _ hw)
  have hD0 : g 28 = x.D 0 := by
    rw [hgh.1, (hx.slotSome hb).2.2.2.2 0, (hx.slotSome hb).2.2.1]; simp
  refine ⟨hrsp, by omega, hx.frNoWrap, fun i hi ↦ hx.stackAt hA (hx.belowFr hi),
    frameWordAt hA rfl h21 (o := 8) (v := .var 23) (by decide), ?_,
    fun i hi ↦ hx.slotIn hA (hDin i hi), by omega, hstM, hstW,
    apart_of_ne (by omega) (by decide) fun i hi j hj e ↦
      (hx.slotOff (hDin j hj)).1 (e ▸ hx.belowFr hi),
    apart_of_ne (by omega) (by decide) fun i hi j hj e ↦
      (hx.blockApart hrt st_mem (Tramp.Run.inRange_add hj)).2 (e ▸ hx.belowFr hi),
    apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
      (hx.blockApart hrt st_mem (Tramp.Run.inRange_add hj)).1 (e ▸ hDin i hi),
    hx.gotMemcpy hrsp hrt fun a ha ↦ ?_, hdf⟩
  · have := frameWordAt hA rfl h21 (o := 32) (v := .var 28) (by decide)
    rw [← hD0]; exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨show 0 < 1248 by decide, fun j hj ↦ .inl (hx.frS hj)⟩
    · exact ⟨show 0 < 102400 by decide, fun j hj ↦ .inr (.inl (hDin j hj))⟩

/-- What the first copy writes, as a cut allows it: the slot's extent, the outer stack and the frame region's
first `8` bytes. -/
theorem Ok.z0W (hx : Ok x) {b : BitVec 64} (hb : x.sl = some b) {g : Nat → BitVec 64}
    (h21 : g 21 = x.fr - 8#64) {p : BitVec 64} (h : Z0W x.S' x.fr (x.D 0) p) :
    x.Out p ∨ Unm x.m0 p ∨ x.InSlot p ∨
      ∃ q ∈ [(0, 8)], InRange (g 21 + BitVec.ofNat 64 q.1) (q.2 - q.1) p := by
  rcases h with h | h
  · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
    exact .inr (.inr (.inl ((hx.slotRound hb (by decide)).2.2 j hj)))
  · rcases hx.belowSplit (n := x.S' + 8) (Nat.le_refl _) h with h' | h'
    · exact .inl (.inl h')
    · rw [h21]; exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, h'⟩))

/-- A byte of the frame region's range `[lo, hi)` is in a cut's dirty range. -/
theorem inFrameLim (hx : Ok x) {c : Cut2} (hrs : c.rs = rs) (hd : (6, 0, 1256) ∈ c.dirty)
    {g : Nat → BitVec 64} (h21 : g 21 = x.fr - 8#64) {d : MachineData} {lo hi : Nat} (hlo : lo < hi)
    (hhi : hi ≤ 1256) {a : BitVec 64} (h : InRange (g 21 + BitVec.ofNat 64 lo) (hi - lo) a) :
    InLim (c.envAt k g d) c.dirty a := by
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  rw [← h21] at hnw
  have e := toNat_add_ofNat (g 21) lo (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at h
  refine ⟨(6, 0, 1256), hd, g 21, 1256, ?_, ?_, ?_⟩
  · show (c.regions g)[6]? = _
    rw [Cut.regions_get, hrs]; rfl
  · simp only; omega
  · simp only; omega

/-- **The copy into the slot's round `0`** by its contract. -/
theorem c382_step (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.rt x.S') {b : BitVec 64}
    (hb : x.sl = some b) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c382 true) (P62 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k x.m0 48 x.Out (Hs x) (c420 true) (P420 x) g st' (rtRel x.σ0.own)) st := by
  have hz := hx.z0Ok hb hA
  obtain ⟨⟨⟨⟨hB, h25, hdf⟩, h22, h8⟩, h23, h24, h27, hrt⟩, hstu⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  obtain ⟨-, -, hDin⟩ := hx.slotRound hb (r := 0) (by decide)
  have hst : st = ⟨st.data, Host.addrOf (k + Slot.z0At)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  refine (copy0_spec hp hcpy hz (by have := hx.fr_toNat; omega) (hx.dataOk hrt fun p hp ↦ hp.elim
    (fun h ↦ .inl (by obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h; exact hDin j hj)) fun h ↦ .inr (.inl (by
      obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h; exact hx.belowFr (by omega))))).mono fun st' ⟨hpc, h⟩ ↦ ?_
  have hsub : ∀ p, Z0W x.S' x.fr (x.D 0) p → x.InSlot p ∨ scratchRet x.m0 x.S p := by
    rintro p (h | h)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      exact .inl (hDin j hj)
    · exact .inr (hx.belowS (Nat.le_refl _) h)
  have keep : ∀ {c : BitVec 64}, (c, stateBytes) ∈
      [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] → ∀ {f},
      BufIs st.data.dmem c 12800 f → BufIs st'.data.dmem c 12800 f := fun hc f hf j hj ↦
    (hf j hj).of_sameOutside h.same fun i hi _ hw ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
      have ha := hx.blockApart hrt hc (Tramp.Run.inRange_add (n := stateBytes) (i := 8 * j + i)
        (by unfold stateBytes; omega))
      exact (hsub _ hw).elim ha.1 ha.2
  refine At2.ofPiece (B := c420 true) (H' := Hs x) (P' := P420 x) (W := Z0W x.S' x.fr (x.D 0)) hA hpc rfl
    rfl rfl (fun _ h ↦ h) (fun _ h ↦ h) h.kept h.same (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun w hw ↦ ⟨hw, eval_avoids2 (A := c382 true) (B := c420 true) (J := []) rfl (fun _ _ ↦ rfl) w.v
      (c382_words w hw).2.2, hx.wordsMiss hA rfl rfl (by decide) hB (by decide)
        (fun p hp ↦ hx.z0W hb h21 hp) (c382_words w hw).1 (c382_words w hw).2.1⟩)
    (fun p hp ↦ labs_lookup p hp) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21) rfl ?_
  · rcases hx.z0W hb h21 ha with h | h | h | ⟨q, hq, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · rw [List.mem_singleton.mp hq] at h
      exact .inl (inFrameLim hx rfl (by decide) h21 (by decide) (by decide) h)
  · simp only [c420, base, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf st'.data = _
      rw [h.rsp, ← hrsp]
      exact hA.m.regs .rsp _ rfl
    · exact h.rbp.trans (hA.m.regs .rbp _ rfl)
  · refine ⟨⟨⟨⟨⟨hB, h25, h.df⟩, h22, h8⟩, h23, h24, h27, hrt.keep h.kept h.same fun p hp ↦ ?_⟩,
      keep st_mem hstu.1, keep u_mem hstu.2⟩, fun b' hb' r hr j hj ↦ ?_⟩
    · exact (hsub p hp).elim (fun h ↦ (hx.slotOff h).2.1) hx.stackOff
    · obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
      obtain rfl : r = 0 := by omega
      have hw := wordAt_copied h.copied (o := 8 * j) (by omega) (hstu.1 j hj)
      rw [(hx.slotSome hb).2.2.2.2 0, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero] at hw
      rw [Nat.zero_mul, Nat.zero_add]
      exact hw

/-- **From the slice to the first `lanes` call's return**: the slot's round `0`, then segment `0`. -/
theorem c372_step (hp : Placed code k) (hx : Ok x) (hls : BlLanesSpec x.S')
    (hcpy : x.tag = true → MemcpySpec x.rt x.S') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c372 x.tag) (P62 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c429 x.tag) (P429 x) g' st' (rtRel x.σ0.own)) st := by
  cases ht : x.tag with
  | false =>
    rw [ht] at hA
    obtain ⟨S0, hw, chk⟩ := walk_372N
    exact first_lanes hp hx hls rfl rfl (fun _ h ↦ h) hw (fun _ _ ↦ rfl) rfl chk
      { hA with p := ⟨hA.p, fun b hb ↦ by simp [Ctx.tag, hb] at ht⟩ }
  | true =>
    rw [ht] at hA
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨S0, hw, chk⟩ := walk_372S
    obtain ⟨⟨⟨⟨hB, h25, hdf⟩, h22, h8⟩, h23, h24, h27, hrt⟩, hstu⟩ := hA.p
    have h21 := hB.2.2.2.2.2.2
    refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨hrt1, hstu1, -, -⟩ := hx.leafKeep hA rfl hB hrt hm chk.1
    have h382 := hA.next hm hpc (B := c382 true) (H' := Hs x) (P' := P62 x) (σ := []) (p := 7) (lim := L6')
      chk.2 (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
      ⟨⟨⟨⟨hB, h25, hm.df.trans hdf⟩, h22, h8⟩, h23, h24, h27, hrt1⟩, hstu1 hstu⟩
    refine (c382_step hp hx (hcpy ht) hb h382).bind fun st2 h420 ↦ ?_
    obtain ⟨S0, hw, chk⟩ := walk_420
    exact first_lanes hp hx hls rfl rfl (fun _ h ↦ h) hw (fun _ _ ↦ rfl) rfl chk h420

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
