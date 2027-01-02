module

public import ProverX64V3Clmul.KeccakGkr.Skip.AssemblyTail
public import ProverX64V3Clmul.KeccakGkr.Skip.Effect

/-!
# Closure1's claim on a slot in place (x86-64)

From `b43` with the worker's slot in place, full or just filled, the claim and the return
(`claim_tail`), its inputs from the contract's invariant.

- `SlotReady`: the slot at a placement, as the tasks need it: its blocks apart, off the job's bytes,
  the runtime's memory and the entry's stack; its words and its box's headers.
- `claim_run`: from `b43` to the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- **The bytes of a claim of worker `w`**: what the job reads, and the worker's slot. -/
def SlotJ [Kraken.Labels] (E : SkipEnv) (M : SkipModel) (WitFp Keep : BitVec 64 → Prop) (w : Nat) (p : BitVec 64) : Prop :=
  SkipRd E M WitFp Keep p ∨ InRange (slotAddr E w) 32 p

/-- **The worker `w`'s slot in place at `pl`** in `d`, the runtime at `σ`, from Closure1's entry
`m` with `S` bytes of stack: the blocks not wrapping around, pairwise apart, the box `32`-aligned,
each byte not the runtime's, off the entry's stack and the job's bytes, off the GOT slots and
mapped; the job's bytes not the runtime's; the slot's words (the box, the totals, `65`), mapped; the
box's vector headers (the weight vectors, `1600`). -/
structure SlotReady [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (E : SkipEnv)
    (M : SkipModel) (WitFp Keep : BitVec 64 → Prop) (w : Nat) (pl : Place) (d : DataMem) :
    Prop where
  noWrap : ∀ b ∈ pl.blocks, NoWrap b.1 b.2
  apart : pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
  boxAl : pl.box.toNat % 32 = 0
  blk : ∀ b ∈ pl.blocks, ∀ p, InRange b.1 b.2 p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
    ¬ SlotJ E M WitFp Keep w p ∧ GotApart p 1 ∧ (d.get? p).isSome
  jOwn : ∀ p, SlotJ E M WitFp Keep w p → ¬ σ.own p
  s0 : WordAt d (slotAddr E w) 8 pl.box.toNat
  s16 : WordAt d (slotAddr E w + 16#64) 8 pl.buf.toNat
  s24 : WordAt d (slotAddr E w + 24#64) 8 65
  slotM : Mapped d (slotAddr E w) 32
  hdr : ∀ c < 3, WordAt d (hdrAddr pl.box c 1) 8 (pl.wb c).toNat ∧
    WordAt d (hdrAddr pl.box c 2) 8 1600

end

public section

theorem mem_blocks_box (pl : Place) : (pl.box, 30112) ∈ pl.blocks := by simp [Place.blocks]
theorem mem_blocks_buf (pl : Place) : (pl.buf, 3640) ∈ pl.blocks := by simp [Place.blocks]
theorem mem_blocks_wb (pl : Place) {c : Nat} (hc : c < 3) : (pl.wb c, 12800) ∈ pl.blocks := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> simp [Place.blocks]

/-- The placement's blocks, pairwise apart: the box from the vectors and the totals, the vectors
from the totals. -/
theorem Place.apart_of {pl : Place} (h : pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)) :
    (∀ c < 3, Apart pl.box 30112 (pl.wb c) 12800) ∧ Apart pl.box 30112 pl.buf 3640 ∧
      ∀ c < 3, Apart (pl.wb c) 12800 pl.buf 3640 := by
  simp only [Place.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at h
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := h
  refine ⟨fun c hc ↦ ?_, h04, fun c hc ↦ ?_⟩
  · rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    exacts [h01, h02, h03]
  · rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    exacts [h14, h24, h34]

/-- Bytes apart from the GOT slots one by one, a range apart from them. -/
theorem gotApart_of_bytes [Kraken.Labels] {a : BitVec 64} {n : Nat}
    (h : ∀ p, InRange a n p → GotApart p 1) : GotApart a n := fun l hl i hi hin ↦
  h _ hin l hl i hi (by unfold InRange; simp)

/-- A word of `d0` in a memory `d`, mapped there, that agrees with `d0` on its bytes. -/
theorem wordAt_of_agree {d d0 : DataMem} {a : BitVec 64} (hm : Mapped d a 8)
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = d0.get? (a + BitVec.ofNat 64 i)) :
    WordAt d a 8 (wordAt d0 a).toNat := by
  rw [← wordAt_eq_of_agree h]
  exact wordAt_wordAt hm

/-- Header word `t` of vector `c`: word `3 c + t` of the nine from the box's byte `30016`. -/
theorem hdrAddr_eq (b : BitVec 64) (c t : Nat) :
    hdrAddr b c t = b + 30016#64 + BitVec.ofNat 64 (8 * (3 * c + t)) := by
  rw [hdrAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
    show hdrOff + 24 * c + 8 * t = 30016 + 8 * (3 * c + t) by simp only [hdrOff]; omega]

/-- The byte `q` of the one byte at `p` is `p`. -/
theorem eq_of_inRange_one {p q : BitVec 64} (h : InRange p 1 q) : q = p := by
  unfold InRange at h
  bv_omega

/-- **A full slot's state** in `d`: its weights and totals as its words point (`slotAbs`'s). -/
@[expose] def slotVal (d : DataMem) (E : SkipEnv) (i : Nat) : SlotVal :=
  let pl := slotPlace d E i
  ⟨fun k j ↦ if k < 3 ∧ j < 1600 then wordAt d (pl.wb k + BitVec.ofNat 64 (8 * j)) else 0,
    fun i t ↦ if i < 65 ∧ t < 7 then wordAt d (pl.buf + BitVec.ofNat 64 (56 * i + 8 * t)) else 0⟩

theorem slotAbs_full {d : DataMem} {E : SkipEnv} {i : Nat} (h : SlotFull d E i) :
    slotAbs d E i = some (slotVal d E i) := by
  simp only [slotAbs, h, ↓reduceIte]
  rfl

theorem slotAbs_empty {d : DataMem} {E : SkipEnv} {i : Nat} (h : ¬ SlotFull d E i) :
    slotAbs d E i = none := by
  simp only [slotAbs, h, ↓reduceIte]

/-- **A full slot in place**: worker `w`'s full slot at its placement in the entry's memory
`m.dmem`, in a memory `d` that kept `m.dmem`'s mapped bytes but the runtime's at `σ0`, and changed none that the runtime did
not own at `σ0` off the entry's stack; the slot's blocks not the runtime's at `σ0`, apart from the
GOT slots and off the stack (the job's heap, `HeapPre`); the job's bytes not the runtime's at `σ0`
and off the stack; the runtime at `σ` owning only what it owned at `σ0` or what was unmapped. -/
theorem slotReady_full [Kraken.Labels] {σ0 σ : RtState} {m : MachineData} {S : Nat} {E : SkipEnv}
    {M : SkipModel} {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop} {w : Nat}
    {d : DataMem} (hI : SkipInv E M WitInv WitFp Keep m.dmem) (hw : w < M.T)
    (hfull : SlotFull m.dmem E w)
    (hH : ∀ b ∈ (slotPlace m.dmem E w).blocks, ∀ p, InRange b.1 b.2 p →
      ¬ σ0.own p ∧ GotApart p 1 ∧ ¬ scratchRet m S p)
    (hJ : ∀ p, SkipJ E M WitFp Keep p → ¬ σ0.own p ∧ ¬ scratchRet m S p)
    (hown : ∀ p, σ.own p → σ0.own p ∨ (m.dmem.get? p).isNone)
    (hk : ∀ p, ¬ σ0.own p → (m.dmem.get? p).isSome → (d.get? p).isSome)
    (hag : ∀ p, ¬ σ0.own p → ¬ scratchRet m S p → (m.dmem.get? p).isSome →
      d.get? p = m.dmem.get? p) :
    SlotReady σ m S E M WitFp Keep w (slotPlace m.dmem E w) d := by
  obtain ⟨-, h24, hhdr, hap, hbl, hal⟩ := hI.slotsWf w hw hfull
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hNs, -⟩ := hI.noWrap
  set pl := slotPlace m.dmem E w with hpl
  have hJm : ∀ p, SkipJ E M WitFp Keep p → (m.dmem.get? p).isSome := fun p h ↦
    h.elim (hI.mapped p) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hI.slotsMapped i hi
  have hnown : ∀ p, ¬ σ0.own p → (m.dmem.get? p).isSome → ¬ σ.own p := fun p h1 h2 h3 ↦ by
    rcases hown p h3 with h | h
    · exact h1 h
    · exact not_isNone_of_isSome h2 h
  have hsl : ∀ p, InRange (slotAddr E w) 32 p → SkipJ E M WitFp Keep p := fun p h ↦
    .inr (inRange_mono hNs (o := 128 * w) (l := 32) (by omega) (by decide) h)
  -- The slot's words and the box's, as in `m.dmem`.
  have hslW : ∀ o, o + 8 ≤ 32 → WordAt d (slotAddr E w + BitVec.ofNat 64 o) 8
      (wordAt m.dmem (slotAddr E w + BitVec.ofNat 64 o)).toNat := fun o ho ↦ by
    have hR : ∀ i < 8, SkipJ E M WitFp Keep (slotAddr E w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun i hi ↦ hsl _ (inRange_off (by omega) (by decide))
    exact wordAt_of_agree (fun i hi ↦ hk _ (hJ _ (hR i hi)).1 (hJm _ (hR i hi))) fun i hi ↦
      hag _ (hJ _ (hR i hi)).1 (hJ _ (hR i hi)).2 (hJm _ (hR i hi))
  have hboxW : ∀ o, o + 8 ≤ 30112 → WordAt d (pl.box + BitVec.ofNat 64 o) 8
      (wordAt m.dmem (pl.box + BitVec.ofNat 64 o)).toNat := fun o ho ↦ by
    have hR : ∀ i < 8, InRange pl.box 30112 (pl.box + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun i hi ↦ inRange_off (by omega) (by decide)
    have hM : ∀ i < 8, (m.dmem.get? (pl.box + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hbl _ (mem_blocks_box pl)).2.1 _ (by omega)
    exact wordAt_of_agree (fun i hi ↦ hk _ (hH _ (mem_blocks_box pl) _ (hR i hi)).1 (hM i hi)) fun i hi ↦
      hag _ (hH _ (mem_blocks_box pl) _ (hR i hi)).1 (hH _ (mem_blocks_box pl) _ (hR i hi)).2.2 (hM i hi)
  have hSJ : ∀ p, SlotJ E M WitFp Keep w p → SkipJ E M WitFp Keep p := fun p h ↦ h.elim .inl (hsl p)
  refine ⟨fun b hb ↦ (hbl b hb).2.2.1, hap, hal, fun b hb p hp ↦ ?_,
    fun p h ↦ hnown p (hJ p (hSJ p h)).1 (hJm p (hSJ p h)), ?_, hslW 16 (by decide), ?_,
    fun i hi ↦ (fun h ↦ hk _ (hJ _ h).1 (hJm _ h)) (hsl _ (inRange_ofNat hi (by decide))), fun c hc ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    have hm := (hbl b hb).2.1 i hi
    obtain ⟨ho, hg, hs⟩ := hH b hb _ hp
    exact ⟨hnown _ ho hm, hs, fun h ↦ (hbl b hb).2.2.2 i hi (hSJ _ h), hg, hk _ ho hm⟩
  · have := hslW 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · have := hslW 24 (by decide)
    rw [h24] at this
    exact this
  · have h1 : WordAt d (hdrAddr pl.box c 1) 8 (wordAt m.dmem (hdrAddr pl.box c 1)).toNat :=
      hboxW _ (by simp only [hdrOff]; omega)
    have h2 : WordAt d (hdrAddr pl.box c 2) 8 (wordAt m.dmem (hdrAddr pl.box c 2)).toNat :=
      hboxW _ (by simp only [hdrOff]; omega)
    rw [(hhdr c hc).2] at h2
    exact ⟨h1, h2⟩

/-- **A new slot's blocks**: none wraps around; each byte was the runtime's or unmapped before, is
not the runtime's after, and is data memory. -/
theorem NewSlot.blocks [Kraken.Labels] {σ0 σ : RtState} {m0 : MachineData} {S : Nat} {W slot : BitVec 64}
    {pl : Place} {d : DataMem} (hN : NewSlot σ0 σ m0 S W slot pl d) :
    ∀ b ∈ pl.blocks, NoWrap b.1 b.2 ∧ ∀ i < b.2,
      (σ0.own (b.1 + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
      ¬ σ.own (b.1 + BitVec.ofNat 64 i) ∧ (d.get? (b.1 + BitVec.ofNat 64 i)).isSome := by
  intro b hb
  simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hN.boxN, fun i hi ↦ ⟨(hN.boxFresh i hi).1, (hN.boxFresh i hi).2, hN.boxM i hi⟩⟩
  · exact ⟨(hN.vec 0 (by decide)).noWrap, fun i hi ↦ ⟨(hN.vec 0 (by decide)).fresh i hi,
      (hN.vec 0 (by decide)).notOwn i hi, (hN.vec 0 (by decide)).mapped i hi⟩⟩
  · exact ⟨(hN.vec 1 (by decide)).noWrap, fun i hi ↦ ⟨(hN.vec 1 (by decide)).fresh i hi,
      (hN.vec 1 (by decide)).notOwn i hi, (hN.vec 1 (by decide)).mapped i hi⟩⟩
  · exact ⟨(hN.vec 2 (by decide)).noWrap, fun i hi ↦ ⟨(hN.vec 2 (by decide)).fresh i hi,
      (hN.vec 2 (by decide)).notOwn i hi, (hN.vec 2 (by decide)).mapped i hi⟩⟩
  · exact ⟨hN.bufN, fun i hi ↦ ⟨(hN.bufFresh i hi).1, (hN.bufFresh i hi).2, hN.bufM i hi⟩⟩

/-- **A new slot in place**: the new blocks of `empty_run` (`NewSlot`) at `pl`, the runtime at
`σ1` before it; a byte the runtime owned at `σ1` or unmapped then is off the entry's stack and the
job's bytes, and apart from the GOT slots; the job's bytes not the runtime's at `σ2`; the slot
mapped. -/
theorem slotReady_new [Kraken.Labels] {σ1 σ2 : RtState} {m m0 : MachineData} {S S0 : Nat}
    {E : SkipEnv} {M : SkipModel} {WitFp Keep : BitVec 64 → Prop} {w : Nat} {W : BitVec 64}
    {pl : Place} {d : DataMem} (hN : NewSlot σ1 σ2 m0 S0 W (slotAddr E w) pl d)
    (hfr : ∀ p, σ1.own p ∨ (m0.dmem.get? p).isNone →
      ¬ scratchRet m S p ∧ ¬ SlotJ E M WitFp Keep w p ∧ GotApart p 1)
    (hJ : ∀ p, SlotJ E M WitFp Keep w p → ¬ σ2.own p) (hslM : Mapped d (slotAddr E w) 32) :
    SlotReady σ2 m S E M WitFp Keep w pl d := by
  have hbl := hN.blocks
  have hhdr : ∀ c < 3, ∀ t < 3, WordAt d (hdrAddr pl.box c t) 8
      ([1600#64, pl.wb 0, 1600#64, 1600#64, pl.wb 1, 1600#64, 1600#64, pl.wb 2, 1600#64].getD
        (3 * c + t) 0).toNat := fun c hc t ht ↦ by
    rw [hdrAddr_eq]
    exact hN.box.2 _ (by omega)
  refine ⟨fun b hb ↦ (hbl b hb).1, hN.apart, hN.boxAl, fun b hb p hp ↦ ?_, hJ, ?_, ?_, ?_, hslM,
    fun c hc ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    obtain ⟨hf, hno, hm⟩ := (hbl b hb).2 i hi
    obtain ⟨h1, h2, h3⟩ := hfr _ hf
    exact ⟨hno, h1, h2, h3, hm⟩
  · have := hN.slotW 0 (by decide)
    rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  · exact hN.slotW 2 (by decide)
  · exact hN.slotW 3 (by decide)
  · rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · exact ⟨hhdr 0 (by decide) 1 (by decide), hhdr 0 (by decide) 2 (by decide)⟩
    · exact ⟨hhdr 1 (by decide) 1 (by decide), hhdr 1 (by decide) 2 (by decide)⟩
    · exact ⟨hhdr 2 (by decide) 1 (by decide), hhdr 2 (by decide) 2 (by decide)⟩

variable [Host] {C : Conf} {k : Nat}

/-- **The claim, from `b43` with the slot in place, to the return**: `claim_tail`, its inputs from
the invariant at the entry `m`, the slot in place (`SlotReady`), and the caller's state `m0` below
the entry's pushes. -/
theorem claim_run (hp : Placed code k) {rt : Runtime} {S S' : Nat}
    (hms : MemsetC C rt S') (hS : closure1Frame + S' ≤ S) {E : SkipEnv} {M : SkipModel}
    {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop}
    {Has : ℕ → ℕ → Prop} (hlay : LayerHasW C S' E.wit WitInv WitFp Has M.blocks)
    (hhas : ∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, Has ((M.W.rounds M.step).getD s 0) g) (hwfr : WitFrame WitInv WitFp)
    (hstg : StageSpecW C k) {m : MachineData} {c : Claim} (hst : StackOk m S)
    (hal16 : (rspOf m).toNat % 16 = 8) (hcl : ClaimOf M.T M.tasks c)
    {d0 : DataMem} (hI : SkipInv E M WitInv WitFp Keep d0)
    (hsJ : ∀ p, scratchRet m S p → ¬ SlotJ E M WitFp Keep c.worker p)
    {σ1 σ : RtState} {d1 : DataMem} (h0 : RtPre rt (S - 56) σ1 (belowPushes m d1))
    {W : BitVec 64 → Prop} {st : MachineState}
    (hf : Frame rt σ1 σ W (fun _ ↦ False) (belowPushes m d1) st.data)
    (hpc : st.pc = Host.addrOf (k + b43Offset)) (hrsp : rspOf st.data = frm m)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 c.start) (hr12 : reg st.data .r12 = slotAddr E c.worker)
    (hr13 : reg st.data .r13 = E.fold) (hrbp : reg st.data .rbp = rspOf m - 8#64)
    (hdf : st.data.df = false) (hstop : WordAt st.data.dmem (frm m + 248#64) 8 c.stop)
    (hsv : Saves m st.data.dmem)
    (hstk : ∀ p, scratchRet m S p → ¬ σ.own p ∧ (st.data.dmem.get? p).isSome)
    (hret : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hag : ∀ p, SkipRd E M WitFp Keep p → st.data.dmem.get? p = d0.get? p) {pl : Place}
    (hR : SlotReady σ m S E M WitFp Keep c.worker pl st.data.dmem)
    {mst : SkipBlock × (ℕ → ℕ → BitVec 64)}
    (hws : ∀ c < 3, ∀ j < 1600, WordAt st.data.dmem (pl.wb c + BitVec.ofNat 64 (8 * j)) 8
      ((mst.1.weights c).getD j 0).toNat)
    (htot : ∀ i < 65, TotAt st.data.dmem pl.buf i (mst.2 i))
    (hCs : ∀ p, scratchRet m S p → C.Rd p ∧ C.Wr p) (hCb : ∀ b ∈ pl.blocks, ∀ p, InRange b.1 b.2 p → C.Rd p ∧ C.Wr p)
    (hCJ : ∀ p, SlotJ E M WitFp Keep c.worker p → C.Rd p) (hCG : ∀ p, InRange (gotAddr "memset") 8 p → C.Rd p) :
    Eventually C.tr (fun st' ↦
      st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧ st'.data.df = false ∧
      Frame rt σ σ (fun p ↦ scratchRet (belowPushes m d1) (S - 56) p ∨ InRange pl.box 30016 p ∨
        InRange pl.buf 3640 p) (fun _ ↦ False) st.data st'.data ∧
      ∀ i < 65, TotAt st'.data.dmem pl.buf i
        (((List.range' c.start (c.stop - c.start)).foldl
          (skipTask M.W M.step M.blocks M.gs) mst).2 i)) st := by
  obtain ⟨hstart, hstopT, hwT⟩ := hcl
  have hS' : 33968 + S' ≤ S := hS
  have hS0 := hst.1
  have htop := hst.2.1
  obtain ⟨hF32, hF1, hF2⟩ := frm_toNat (m := m) (by omega) hal16
  set m0 := belowPushes m d1 with hm0
  set F := frm m with hFdef
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := by bv_omega
  have hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64 := by omega
  have hm0r : (rspOf m0).toNat = (rspOf m).toNat - 56 := by
    rw [rspOf_belowPushes]; bv_omega
  have hsc0 : ∀ {p : BitVec 64}, scratchRet m0 (S - 56) p ↔
      (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 48 :=
    scratchRet_belowPushes (by omega) hS0
  have hscS : ∀ {p : BitVec 64}, scratchRet m S p ↔
      (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := scratchRet_iff hS0 htop
  have hsc0S : ∀ {p : BitVec 64}, scratchRet m0 (S - 56) p → scratchRet m S p := fun h ↦ by
    rw [hsc0] at h; rw [hscS]; omega
  have hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 (S - 56) p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfrN] at h
    rw [hsc0]
    omega
  -- The invariant's facts.
  obtain ⟨hNenv, hNview, hNrun, hNinitS, hNfold, hNwp, hNnbp, hNlay, hNgv, hNtls, hNw, hNrnds,
    hNgp, hNslots, hNcell⟩ := hI.noWrap
  have hJS : ∀ p, SlotJ E M WitFp Keep c.worker p → ¬ scratchRet m S p := fun p hJ hs ↦ hsJ p hs hJ
  have hblk := hR.blk
  obtain ⟨hbW, hbb, hwb⟩ := Place.apart_of hR.apart
  have hbN : NoWrap pl.box 30112 := hR.noWrap _ (mem_blocks_box pl)
  have hbufN : NoWrap pl.buf 3640 := hR.noWrap _ (mem_blocks_buf pl)
  have hbJ : ∀ p, InRange pl.box 30112 p → ¬ SlotJ E M WitFp Keep c.worker p := fun p h ↦
    (hblk _ (mem_blocks_box pl) p h).2.2.1
  have hbufJ : ∀ p, InRange pl.buf 3640 p → ¬ SlotJ E M WitFp Keep c.worker p := fun p h ↦
    (hblk _ (mem_blocks_buf pl) p h).2.2.1
  have hbox30 : ∀ {p : BitVec 64}, InRange pl.box 30016 p → InRange pl.box 30112 p := fun h ↦ by
    unfold InRange at h ⊢; omega
  have hTask : ∀ p, TaskFp (taskAddrs E c.worker pl) (M.W.rounds M.step).length M.nGroups WitFp p →
      ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange pl.box 30016 p ∧ ¬ InRange pl.buf 3640 p := by
    intro p hp
    have hJ : ∀ p, SlotJ E M WitFp Keep c.worker p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
        ¬ InRange pl.box 30016 p ∧ ¬ InRange pl.buf 3640 p := fun p hJ ↦
      ⟨hR.jOwn p hJ, hJS p hJ, fun h ↦ hbJ p (hbox30 h) hJ, fun h ↦ hbufJ p h hJ⟩
    have hRd : ∀ p, SkipRd E M WitFp Keep p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
        ¬ InRange pl.box 30016 p ∧ ¬ InRange pl.buf 3640 p := fun p h ↦ hJ p (.inl h)
    simp only [TaskFp, taskAddrs] at hp
    rcases hp with h | h | h | h | h | h | h | ⟨c', hc', h⟩ | h | h | h | h
    · exact hRd p (.fold h)
    · exact hRd p (.writtenP h)
    · exact hRd p (.nbP h)
    · exact hRd p (.layer h)
    · exact hRd p (.rounds h)
    · exact hJ p (.inr h)
    · have hin : InRange pl.box 30112 p := inRange_mono hbN (o := 30016) (by decide) (by decide) h
      have hb := hblk _ (mem_blocks_box pl) p hin
      refine ⟨hb.1, hb.2.1, fun h' ↦ ?_, not_inRange_of_apart' hbN hbufN hbb hin⟩
      have hbN' := hbN
      unfold NoWrap at hbN'
      have e : (pl.box + 30016#64).toNat = pl.box.toNat + 30016 := toNat_add_ofNat _ _ (by omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h'
      omega
    · have hb := hblk _ (mem_blocks_wb pl hc') p h
      have hwN : NoWrap (pl.wb c') 12800 := hR.noWrap _ (mem_blocks_wb pl hc')
      refine ⟨hb.1, hb.2.1, fun h' ↦ ?_, not_inRange_of_apart' hwN hbufN (hwb c' hc') h⟩
      exact not_inRange_of_apart' hwN hbN (by have := hbW c' hc'; unfold Apart at this ⊢; omega) h
        (hbox30 h')
    · exact hRd p (.groupsV h)
    · exact hRd p (.groups h)
    · exact hRd p (.consts h)
    · exact hRd p (.wit h)
  -- The tasks' memory.
  have hE := taskEnv_of hI hwfr hag (ws := mst.1.weights) hR.s0 hR.s16 hR.s24 hR.slotM hR.hdr hws
    fun c hc i hi ↦ (hblk _ (mem_blocks_wb pl hc) _ (inRange_add (n := 12800) (by decide) hi)).2.2.2.2
  have hw := taskWrap_of hI hwT hbN hbufN fun c hc ↦ hR.noWrap _ (mem_blocks_wb pl hc)
  -- The pushes and the return address.
  have hpush : ∀ p, InRange (rspOf m - 48#64) 56 p → scratchRet m S p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by bv_omega)] at h
    rw [hscS]
    have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
    omega
  refine (claim_tail (j := (rspOf m0).toNat - (F - 8#64).toNat) hp hms hlay hhas hwfr hstg h0 hf
    hpc hrsp (by omega) (by omega) hfr hfrN hF32 hE hw
    (fun p hp ↦ let h := hTask p hp; ⟨h.1, fun h' ↦ h.2.1 (hsc0S h'), h.2.2⟩)
    (fun p h ↦ by
      have hb : ∃ b ∈ pl.blocks, InRange b.1 b.2 p :=
        h.elim (fun h ↦ ⟨_, mem_blocks_box pl, h⟩) fun h ↦ ⟨_, mem_blocks_buf pl, h⟩
      obtain ⟨b, hbm, hin⟩ := hb
      have := hblk b hbm p hin
      exact ⟨this.1, fun h' ↦ this.2.1 (hsc0S h'), fun h' ↦ this.2.2.1 (.inl (.wit h'))⟩)
    hbW (fun p hc hb ↦ hbJ p hb (.inl (.consts hc))) hbb hR.boxAl
    (gotApart_of_bytes fun p h ↦ (hblk _ (mem_blocks_box pl) p h).2.2.2.1)
    (gotApart_of_bytes fun p h ↦ (hblk _ (mem_blocks_buf pl) p h).2.2.2.1)
    (fun i hi ↦ (hblk _ (mem_blocks_box pl) _ (inRange_add (n := 30112) (by decide) hi)).2.2.2.2)
    (fun i hi ↦ (hblk _ (mem_blocks_buf pl) _ (inRange_add (n := 3640) (by decide) hi)).2.2.2.2)
    hstart hstopT (hstop.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8)
    (fun t ht ↦ taskRow_fit (by unfold SkipModel.tasks at hstopT; omega) hI.writtenLe hI.rowsIn) rfl htot hrdi
    hr12 hr13 hdf hstop (StackOk.mono hst (by omega)) hrbp hsv hret
    (fun p h ↦ by
      have hs := hpush p h
      refine ⟨(hstk p hs).1, fun h' ↦ ?_, fun h' ↦ (hblk _ (mem_blocks_box pl) p (hbox30 h')).2.1 hs,
        fun h' ↦ (hblk _ (mem_blocks_buf pl) p h').2.1 hs⟩
      rw [hsc0] at h'
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by bv_omega)] at h
      have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
      omega)
    (fun i hi ↦ (hstk _ (hpush _ (inRange_add (by decide) hi))).2) (fun p h ↦ hCs p (hsc0S h))
    (fun p h ↦ hCb _ (mem_blocks_box pl) p h) (fun p h ↦ hCb _ (mem_blocks_buf pl) p h)
    (fun p hp ↦ by
      simp only [TaskFp, taskAddrs] at hp
      rcases hp with h | h | h | h | h | h | h | ⟨c', hc', h⟩ | h | h | h | h
      · exact hCJ p (.inl (.fold h))
      · exact hCJ p (.inl (.writtenP h))
      · exact hCJ p (.inl (.nbP h))
      · exact hCJ p (.inl (.layer h))
      · exact hCJ p (.inl (.rounds h))
      · exact hCJ p (.inr h)
      · have h' : InRange pl.box 30112 p := inRange_mono hbN (o := 30016) (by decide) (by decide) h
        exact (hCb _ (mem_blocks_box pl) p h').1
      · exact (hCb _ (mem_blocks_wb pl hc') p h).1
      · exact hCJ p (.inl (.groupsV h))
      · exact hCJ p (.inl (.groups h))
      · exact hCJ p (.inl (.consts h))
      · exact hCJ p (.inl (.wit h))) hCG fun p h ↦ hCs p (hpush p h)).monoR fun st' h ↦ ?_
  exact h

end

end ProverX64V3Clmul.KeccakGkr.Skip
