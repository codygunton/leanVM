module

public import ProverAsm.Witness.X64.BlockLanes.StepsCalloc
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: the slice and the first `lanes` call

- `c62_step`: the slice by its contract (`BlSliceSpec`), the state still zeros (`c372`);
- `c372_step`: the first `lanes` call commits segment `0` (`c429`);
- the segments: `segDone_of_post` (a `lanes` call's words are the model's commit), `SegDone.keep`
  (a write elsewhere keeps the committed segments).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)
open ProverAsm.Witness.X64.Tramp.Round (not_inRange_apart)
open ProverAsm.Witness.X64.Lanes (TablesIn InTables tableAddr)
open ProverAsm.Witness.X64.BlockLanes (blDst BlDsts dstBytes BlLanesPre BlLanesPost BlLanesSpec
  blLanesLabel blTables commitRows_of_bits)
open ProverAsm.Model.KeccakGkr.Witness (states commitRows)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-! ## The segments -/

/-- A word of a buffer, as a bit vector. -/
theorem bufWord {d : DataMem} {a : BitVec 64} {f : ProverAsm.Model.KeccakGkr.Witness.Buf}
    (h : BufIs d a 12800 f) {j : Nat} (hj : j < 12800) :
    BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (8 * j)) 8) = (f j).toBitVec := by
  rw [(h j hj).2]
  show BitVec.ofNat 64 (f j).toBitVec.toNat = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A `lanes` call's words are the model's commit**: with the state after `depth · mm` rounds,
the words the closure leaves are segment `mm`'s. -/
theorem segDone_of_post {x : Ctx} {d d' : DataMem} {buf st : BitVec 64} {mm : Nat}
    (hst : BufIs d st 12800 (states #[] (x.depth * mm)).1)
    (hpost : ∀ l < 25, ∀ w < 8, ∀ z < 64, ∃ v : BitVec 64,
      WordAt d' (blDst buf mm l w z) 8 v.toNat ∧ ∀ c < 64, v.getLsbD c = (BitVec.ofNat 64
        (wordOf d (st + BitVec.ofNat 64 (8 * (8 * (64 * l + c) + w))) 8)).getLsbD z) :
    ∀ l < 25, ∀ w < 8, ∀ z < 64,
      WordAt d' (blDst buf mm l w z) 8 (commitRows x.depth #[] mm l w z).toNat := by
  intro l hl w hw z hz
  obtain ⟨v, hv, hb⟩ := hpost l hl w hw z hz
  have e := commitRows_of_bits (depth := x.depth) (mm := mm) (l := l) (w := w) (z := z) (v := v)
    fun c hc ↦ by rw [hb c hc, bufWord hst (by omega)]
  have e' : (commitRows x.depth #[] mm l w z).toNat = v.toNat := by rw [e]; rfl
  rw [e']
  exact hv

/-- **The committed segments survive** a write that misses their words. -/
theorem SegDone.keep {x : Ctx} {buf : BitVec 64} {M : Nat} {d d' : DataMem}
    (h : SegDone x buf M d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ mm < M, ∀ l < 25, ∀ w < 8, ∀ z < 64, ∀ i < 8,
      ¬ W (blDst buf mm l w z + BitVec.ofNat 64 i)) : SegDone x buf M d' :=
  fun mm hmm l hl w hw z hz ↦ (h mm hmm l hl w hw z hz).of_sameOutside hs
    fun i hi _ ↦ hW mm hmm l hl w hw z hz i hi

/-- **A byte of segment `mm`'s words**: a byte of the buffer, in the segment's `102400` bytes. -/
theorem seg_off (buf : BitVec 64) {mm l w z i : Nat} (hl : l < 25) (hw : w < 8) (hz : z < 64)
    (hi : i < 8) : ∃ o, blDst buf mm l w z + BitVec.ofNat 64 i = buf + BitVec.ofNat 64 o ∧
      102400 * mm ≤ o ∧ o < 102400 * (mm + 1) := by
  refine ⟨8 * ((25 * mm + l) * 512 + 64 * w + z) + i, ?_, by omega, by omega⟩
  unfold blDst
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A byte of segment `mm`'s runs**: a byte of the buffer, in the segment's `102400` bytes. -/
theorem dsts_off {buf : BitVec 64} {mm : Nat} {p : BitVec 64} (h : BlDsts buf mm p) :
    ∃ o, p = buf + BitVec.ofNat 64 o ∧ 102400 * mm ≤ o ∧ o < 102400 * (mm + 1) := by
  obtain ⟨l, hl, w, hw, h⟩ := h
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
  refine ⟨8 * ((25 * mm + l) * 512 + 64 * w + 0) + j, ?_, by omega, by omega⟩
  unfold blDst
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A later segment's runs miss an earlier one's words.** -/
theorem dsts_miss {buf : BitVec 64} {n : Nat} (hnw : NoWrap buf n) {M : Nat}
    (hn : 102400 * (M + 1) ≤ n) {mm l w z i : Nat} (hmm : mm < M) (hl : l < 25)
    (hw : w < 8) (hz : z < 64) (hi : i < 8) :
    ¬ BlDsts buf M (blDst buf mm l w z + BitVec.ofNat 64 i) := by
  rintro ⟨l', hl', w', hw', h⟩
  obtain ⟨o1, e1, -, b1⟩ := seg_off buf hl hw hz hi
  have b2 : 102400 * M ≤ 8 * ((25 * M + l') * 512 + 64 * w' + 0) := by omega
  have b2' : 8 * ((25 * M + l') * 512 + 64 * w' + 0) + 512 ≤ 102400 * (M + 1) := by omega
  have e2 : blDst buf M l' w' 0 =
      buf + BitVec.ofNat 64 (8 * ((25 * M + l') * 512 + 64 * w' + 0)) := rfl
  generalize 8 * ((25 * M + l') * 512 + 64 * w' + 0) = o2 at b2 b2' e2
  rw [e1, e2] at h
  have hM : 102400 * (mm + 1) ≤ 102400 * M := Nat.mul_le_mul_left _ hmm
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

/-! ## The slice -/

section
variable [Host] {k : Nat} {x : Ctx}

/-- **Facts of the live blocks**: `u`, the state, the buffer, from the runtime now. -/
theorem Ok.liveFacts (_hx : Ok x) {g : Nat → BitVec 64} {d : DataMem} (hrt : Live x g d) :
    Mapped d (g 23) stateBytes ∧ NoWrap (g 23) stateBytes ∧
      Mapped d (g 24) stateBytes ∧ NoWrap (g 24) stateBytes ∧
      Mapped d (g 22) (8 * x.len) ∧ NoWrap (g 22) (8 * x.len) ∧
      Apart (g 24) stateBytes (g 23) stateBytes ∧ Apart (g 24) stateBytes (g 22) (8 * x.len) ∧
      Apart (g 23) stateBytes (g 22) (8 * x.len) := by
  obtain ⟨σ, hrtσ, -, hlive, -⟩ := hrt
  have hm : ∀ b ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)], b ∈ σ.live :=
    fun b hb ↦ by rw [hlive]; exact List.mem_append_left _ hb
  obtain ⟨h1, h2, -⟩ := hrtσ.2.1.2.2 _ (hm (g 24, stateBytes) (by simp))
  obtain ⟨h3, h4, -⟩ := hrtσ.2.1.2.2 _ (hm (g 23, stateBytes) (by simp))
  obtain ⟨h5, h6, -⟩ := hrtσ.2.1.2.2 _ (hm (g 22, 8 * x.len) (by simp))
  have hp := hrtσ.2.1.2.1
  unfold LiveDisjoint at hp
  rw [hlive, List.pairwise_append] at hp
  obtain ⟨hp, -, -⟩ := hp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hp
  exact ⟨h3, h4, h1, h2, h5, h6, hp.1.1, hp.1.2, hp.2.1⟩

/-- A byte of a live block: the runtime's at the entry or not data memory then, off the stack. -/
theorem Ok.liveByte (hx : Ok x) {g : Nat → BitVec 64} {d : DataMem} (hrt : Live x g d)
    {b : BitVec 64 × Nat} (hb : b ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)])
    {i : Nat} (hi : i < b.2) :
    (x.σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (b.1 + BitVec.ofNat 64 i)) ∧
      ¬ scratchRet x.m0 x.S (b.1 + BitVec.ofNat 64 i) :=
  hx.blockByte hrt hb (inRange_add hi)

omit [Host] in
theorem st_mem {g : Nat → BitVec 64} :
    (g 23, stateBytes) ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] := by simp
omit [Host] in
theorem u_mem {g : Nat → BitVec 64} :
    (g 24, stateBytes) ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] := by simp
omit [Host] in
theorem buf_mem {g : Nat → BitVec 64} :
    (g 22, 8 * x.len) ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] := by simp

/-- The frame doesn't wrap. -/
theorem Ok.frNoWrap (hx : Ok x) : x.fr.toNat + 1248 ≤ 2 ^ 64 := by
  have hfr := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [Ctx.rsp0] at *
  omega

omit [Host] in
theorem c62_words : ∀ t, ∀ w ∈ (c62 t).words, w.off + w.n ≤ sizeAt (c62 t).toCut w.r ∧
    (w.r = 6 → ∀ q ∈ [(136, 1256)], w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) ∧ avoids [] w.v = true := by
  decide

/-- **The slice by its contract**: from `c62`, `BlSliceSpec` reaches `c372`, the state zeros. -/
theorem c62_step (hx : Ok x) (hspec : BlSliceSpec k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c62 x.tag) (P62 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k x.m0 48 x.Out (Hs x) (c372 x.tag) (P62 x) g st' (rtRel x.σ0.own) ∨ AtStop st') st := by
  obtain ⟨⟨⟨⟨hB, h25, hdf⟩, h22, h8⟩, h23, h24, h27, hrt⟩, hstu⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  have hfr := hx.fr_toNat
  have hfnw := hx.frNoWrap
  obtain ⟨hstM, hstW, huM, huW, -, -, hsu, -, -⟩ := Ok.liveFacts hx hrt
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl h21
  have hrbx : reg st.data .rbx = g 23 := hA.m.regs .rbx (.var 23) rfl
  have stB := fun i (hi : i < stateBytes) ↦ hx.liveByte hrt st_mem hi
  have uB := fun i (hi : i < stateBytes) ↦ hx.liveByte hrt u_mem hi
  have e0 : (states #[] 0).1 = fun _ ↦ 0 := funext states_empty_zero
  have hpre : BlSlicePre (g 23) st.data := by
    have hfm : Mapped st.data.dmem x.fr blFrameBytes := fun i hi ↦
      hx.stackAt hA (hx.frS hi)
    refine ⟨⟨by rw [hrsp]; exact hfr.1, by rw [hrsp]; exact hfm,
        by rw [hrsp]; unfold NoWrap blFrameBytes; omega⟩,
      hrbx, hstM, hstW, ?_, by rw [← e0]; exact hstu.1, fun t ht ↦ ?_, hdf⟩
    · rw [hrsp]
      exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
        (stB i hi).2 (e ▸ hx.frS hj)
    · refine hx.tableOff hA rfl (fun _ h ↦ h) hB
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take ht))) fun p hp ↦ ?_
      rcases hp with h | h
      · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
        rcases (stB j hj).1 with h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
      · rw [hrsp] at h
        obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
        exact .inl (hx.frS hj)
  have hst : st = ⟨st.data, Host.addrOf (k + 62)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  refine (hspec (g 23) st.data hpre).mono fun st' h ↦ h.imp (fun ⟨hpc, hpost⟩ ↦ ?_) id
  obtain ⟨hrsp', hrbp', hdf', hbuf, hso, hkept⟩ := hpost
  rw [hrsp] at hso hrsp'
  let W : BitVec 64 → Prop := fun p ↦
    InRange (g 23) stateBytes p ∨ InRange (x.fr + 128#64) (blFrameBytes - 128) p
  have e136 : x.fr + 128#64 = g 21 + BitVec.ofNat 64 136 := by
    rw [h21, show (136 : Nat) = 8 + 128 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have hframeW : ∀ p, InRange (x.fr + 128#64) (blFrameBytes - 128) p →
      scratchRet x.m0 x.S p := fun p h ↦ by
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hx.frS (by simp only [blFrameBytes] at hj; omega)
  have hWsub : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ x.InSlot p ∨
      ∃ q ∈ [(136, 1256)], InRange (g 21 + BitVec.ofNat 64 q.1) (q.2 - q.1) p := by
    rintro p (h | h)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
      rcases (stB j hj).1 with h' | h'
      · exact .inl (.inr h')
      · exact .inr (.inl h')
    · rw [e136] at h; exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, h⟩))
  have hchk := c62_words x.tag
  -- `u` is not written
  have uNot : ∀ i < stateBytes, ¬ W (g 24 + BitVec.ofNat 64 i) := by
    rintro i hi (h | h)
    · exact not_inRange_apart hsu.symm hstW huW hi h
    · exact (uB i hi).2 (hframeW _ h)
  refine At2.ofPiece (B := c372 x.tag) (H' := Hs x) (P' := P62 x) (W := W) hA hpc rfl rfl rfl
    (fun _ h ↦ h) (fun _ h ↦ h) hkept hso (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun w hw ↦ ⟨hw, eval_avoids2 (A := c62 x.tag) (B := c372 x.tag) (J := []) rfl (fun _ _ ↦ rfl) w.v
      (hchk w hw).2.2,
      hx.wordsMiss hA rfl rfl (show 6 ∉ [2, 3, 4, 5] by decide) hB (by decide) hWsub (hchk w hw).1 (hchk w hw).2.1⟩)
    (fun p hp ↦ by
      simp only [c372, base, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl)
    (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21) rfl ?_
  · rcases hWsub a ha with h | h | h | ⟨q, hq, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · rw [List.mem_singleton.mp hq] at h
      refine .inl ⟨(6, 0, 1256), show _ ∈ [(0, 0, 48), (6, 0, 1256)] by decide, g 21, 1256, rfl, ?_, ?_⟩ <;>
      · have nw : (g 21).toNat + 1256 ≤ 2 ^ 64 := by
          have := hx.frameNoWrap; rw [h21]; exact this
        have := (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mp h
        rw [toNat_add_ofNat _ _ (by omega)] at this
        simp only; omega
  · simp only [c372, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf st'.data = _
      rw [hrsp', ← hrsp]
      exact hA.m.regs .rsp _ rfl
    · show reg st'.data .rbp = _
      rw [hrbp']
      exact hA.m.regs .rbp _ rfl
  · refine ⟨⟨⟨⟨hB, h25, hdf'⟩, h22, h8⟩, h23, h24, h27,
      hrt.keepBs hkept hso fun p hp ↦ ?_⟩, by rw [e0]; exact hbuf,
      fun j hj ↦ (hstu.2 j hj).of_sameOutside hso fun i hi _ ↦ ?_⟩
    · rcases hp with h | h
      · exact .inr ⟨(g 23, stateBytes), st_mem, h⟩
      · exact .inl (hx.stackOff (hframeW p h))
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact uNot _ (by unfold stateBytes; omega)

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
