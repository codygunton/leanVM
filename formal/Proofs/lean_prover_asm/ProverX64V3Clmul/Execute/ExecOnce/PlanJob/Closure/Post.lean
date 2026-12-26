module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Facts
public import ProverAsm.Runtime.Bytes
public import Common.ByteArray

/-!
# `Plan::new::{closure#0}` (x86-64): the state across tasks kept, and the return

- `PartIn.of_agree`: a part survives a change of memory that keeps its slot, its blocks and its
  names' bytes;
- `Done.keep`: the state across tasks survives a step that keeps those bytes of every part done,
  with the runtime and the hole;
- `Done.post`: at the return after the last task, `PlanClaimPost`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

@[expose] public section

variable [Kraken.Labels]

/-- The bytes a part done depends on: its slot, its blocks, what the callees read. -/
def PartBytes (c : CC) (hs : Nat → PartHdr) (t : Nat) (q : BitVec 64) : Prop :=
  (∃ t', c.start ≤ t' ∧ t' < t ∧ (InRange (c.e.slot t') 56 q ∨ InRegions (hs t').blocks q)) ∨ c.Rd q

end

public section

/-- An offset below `n` lies in the `n` bytes from the base. -/
theorem inRange_add {a : BitVec 64} {n o : Nat} (h : o < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 o) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

theorem addr_add' (b : BitVec 64) (o i : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- A `&str` survives a change of memory that keeps its 16 bytes and its string's bytes. -/
theorem NameIn.of_agree {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {s : String}
    (h : NameIn R d a s) (h16 : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hR : ∀ q, R q → d'.get? q = d.get? q) : NameIn R d' a s := by
  obtain ⟨⟨p, hp, hl, hb, hnw⟩, p', hp', hr⟩ := h
  have hp8 : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun i hi => h16 i (by omega)
  have hpp : p' = p := by
    apply BitVec.eq_of_toNat_eq; rw [← hp'.2, hp.2]
  subst hpp
  refine ⟨⟨p', hp.of_agree hp8, hl.of_agree fun i hi => ?_, fun i hi => ?_, hnw⟩,
    p', hp'.of_agree hp8, hr⟩
  · have := h16 (8 + i) (by omega)
    rwa [← addr_add'] at this
  · rw [hR _ (hr i (by rw [← String.length_toList_toUTF8]; exact hi))]; exact hb i hi

theorem mem_block {h : VecHdr} {size : Nat} (hc : h.cap ≠ 0#64) :
    (h.ptr, size * h.cap.toNat) ∈ h.block size := by
  simp [VecHdr.block, hc]

/-- **A part survives a change of memory** that keeps its slot, its blocks and its names'
bytes. -/
theorem PartIn.of_agree [Kraken.Labels] {c : CC} {d d' : DataMem} {a : BitVec 64} {h : PartHdr}
    {part : List (String × Nat) × List Nat × Bool} (hp : PartIn c d a h part)
    (hk : ∀ q, InRange a 56 q ∨ InRegions h.blocks q ∨ c.Rd q → d'.get? q = d.get? q) :
    PartIn c d' a h part := by
  obtain ⟨⟨hv, hc, hnm, hI, hic, hiv, hpr⟩, hnames⟩ := hp
  have sl : ∀ o n, o + n ≤ 56 → ∀ i < n,
      d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n hon i hi => by rw [addr_add']; exact hk _ (.inl (inRange_add (by omega) (by omega)))
  have sl0 : ∀ n, n ≤ 56 → ∀ i < n,
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun n hn i hi => hk _ (.inl (inRange_add (by omega) (by omega)))
  -- a byte of the names' entries is in their block
  have nb : ∀ i, i < part.1.length → ∀ j < 24, d'.get? (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) =
      d.get? (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := fun i hi j hj => by
    have hcap : part.1.length ≤ h.names.cap.toNat := hv.2.2.2
    have hc0 : h.names.cap ≠ 0#64 := fun h0 => by
      have : h.names.cap.toNat = 0 := by rw [h0]; rfl
      omega
    rw [addr_add']
    refine hk _ (.inr (.inl ⟨_, List.mem_append_left _ (mem_block hc0), inRange_add (by omega) (by omega)⟩))
  have ib : ∀ i, i < part.2.1.length → ∀ j < 4, d'.get? (h.ids.ptr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      d.get? (h.ids.ptr + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := fun i hi j hj => by
    have hcap : part.2.1.length ≤ h.ids.cap.toNat := hI.2.2.2
    have hc0 : h.ids.cap ≠ 0#64 := fun h0 => by
      have : h.ids.cap.toNat = 0 := by rw [h0]; rfl
      omega
    rw [addr_add']
    refine hk _ (.inr (.inl ⟨_, List.mem_append_right _ (mem_block hc0), inRange_add (by omega) (by omega)⟩))
  have e32 : a + 24#64 + 8#64 = a + BitVec.ofNat 64 32 := by rw [BitVec.add_assoc]; rfl
  have e40 : a + 24#64 + 16#64 = a + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
  have hI1 := hI.2.1
  have hI2 := hI.2.2.1
  rw [e32] at hI1
  rw [e40] at hI2
  refine ⟨⟨⟨hv.1.of_agree (sl0 8 (by omega)), hv.2.1.of_agree (sl 8 8 (by omega)),
      hv.2.2.1.of_agree (sl 16 8 (by omega)), hv.2.2.2⟩, hc, fun i hi' => ⟨?_, ?_⟩,
    ⟨hI.1.of_agree (sl 24 8 (by omega)), by rw [e32]; exact hI1.of_agree (sl 32 8 (by omega)),
      by rw [e40]; exact hI2.of_agree (sl 40 8 (by omega)), hI.2.2.2⟩, hic,
    fun i hi' => (hiv i hi').of_agree (ib i hi'), hpr.of_agree (sl 48 1 (by omega))⟩,
    fun i hi' => NameIn.of_agree (hnames i hi') (fun j hj => nb i hi' j (by omega))
      fun q hq => hk q (.inr (.inr hq.reads))⟩
  · exact (NameIn.of_agree (hnames i hi') (fun j hj => nb i hi' j (by omega))
      fun q hq => hk q (.inr (.inr hq.reads))).1
  · exact (hnm i hi').2.of_agree fun j hj => by rw [addr_add']; exact nb i hi' (16 + j) (by omega)

/-! ## The state across tasks kept -/

section
variable [Kraken.Labels] {c : CC}

/-- **The state across tasks after a step** that keeps every part's bytes, with the runtime at
`σ''` and the current blocks `cur'`. -/
theorem Done.keep {d d' : MachineData} {t : Nat} {σ' σ'' : RtState} {hs : Nat → PartHdr}
    {cur cur' : List Region} (hd : Done c d t σ' hs cur)
    (hrt : RtNow c.call σ'' (prevBlocks c hs t ++ cur') d')
    (hdisj : Disjoint (prevBlocks c hs t ++ cur'))
    (hk : ∀ q, PartBytes c hs t q → d'.dmem.get? q = d.dmem.get? q) (hh : HoleKept c.m0 d') :
    Done c d' t σ'' hs cur' :=
  ⟨hrt, hdisj, fun t' h1 h2 => (hd.parts t' h1 h2).of_agree fun q hq => hk q (by
    rcases hq with h | h | h
    · exact .inl ⟨t', h1, h2, .inl h⟩
    · exact .inl ⟨t', h1, h2, .inr h⟩
    · exact .inr h), hh⟩

omit [Kraken.Labels] in
theorem mem_prevBlocks {hs : Nat → PartHdr} {t : Nat} {b : Region} :
    b ∈ prevBlocks c hs t ↔ ∃ t', c.start ≤ t' ∧ t' < t ∧ b ∈ (hs t').blocks := by
  simp only [prevBlocks, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨t', ⟨h1, h2⟩, h⟩; exact ⟨t', h1, by omega, h⟩
  · rintro ⟨t', h1, h2, h⟩; exact ⟨t', ⟨h1, by omega⟩, h⟩

omit [Kraken.Labels] in
/-- A byte of a range is an offset from its base. -/
theorem inRange_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- A byte of task `t`'s slot is a slot's byte. -/
theorem slot_sub (he : c.Entry) {t : Nat} (h1 : c.start ≤ t) (h2 : t < c.stop) {q : BitVec 64}
    (hq : InRange (c.e.slot t) 56 q) : c.Slots q := by
  have hp := CC.pre he
  have hnw := hp.snw
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  have hst : c.e.slot t = c.e.slot c.start + BitVec.ofNat 64 (56 * (t - c.start)) := by
    simp only [PlanEnv.slot]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  show InRange _ _ _
  rw [hst, addr_add']
  exact inRange_add (by omega) (by omega)

/-- **A part's bytes are off the closure's stack.** -/
theorem part_not_stack (he : c.Entry) {d : MachineData} {t : Nat} (ht : t ≤ c.stop) {σ' : RtState}
    {hs : Nat → PartHdr} {cur : List Region} (hd : Done c d t σ' hs cur) {q : BitVec 64}
    (hq : PartBytes c hs t q) : ¬ scratchRet c.m0 (c.S + frameSize) q := by
  have hp := CC.pre he
  rcases hq with ⟨t', h1, h2, hs' | ⟨b, hb, hin⟩⟩ | hr
  · exact (hp.apart q (.inl (slot_sub he h1 (by omega) hs'))).2.1
  · obtain ⟨i, hi, rfl⟩ := inRange_off hin
    have hb' : b ∈ prevBlocks c hs t ++ cur :=
      List.mem_append_left _ (mem_prevBlocks.mpr ⟨t', h1, h2, hb⟩)
    exact (CC.kit he).not_scratchRet_of_heapish (Kit.RtNow.heapish hd.rt hb' i hi)
  · exact (hp.apart q (.inr (.inl hr))).2.1

omit [Kraken.Labels] in
/-- A frame's byte is on the call's stack. -/
theorem frame_stack' [Kraken.Labels] {cc : Kit.Call} (he : Kit.Entry cc) {i : Nat} (hi : i < cc.F + 8) :
    scratchRet cc.m0 (cc.S + cc.F) (cc.base + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  unfold scratchRet
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), h3, h4]
  omega

/-- **The frame is on the closure's stack.** -/
theorem frame_stack (he : c.Entry) {q : BitVec 64} (hq : InRange c.base (frameSize + 8) q) :
    scratchRet c.m0 (c.S + frameSize) q := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  exact frame_stack' (CC.kit he) hi

/-- **The state across tasks after a step** that changes memory only in the frame (`R`), keeps
the runtime at `σ'` and the current blocks, and the data memory. -/
theorem Done.frame (he : c.Entry) {d d' : MachineData} {t : Nat} (ht : t ≤ c.stop) {σ' : RtState}
    {hs : Nat → PartHdr} {cur : List Region} (hd : Done c d t σ' hs cur)
    (hrt : RtNow c.call σ' (prevBlocks c hs t ++ cur) d') {R : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem R) (hR : ∀ q, R q → InRange c.base (frameSize + 8) q ∧
      (d.dmem.get? q).isSome) : Done c d' t σ' hs cur :=
  hd.keep hrt hd.disj (fun q hq => hso q fun hr =>
      part_not_stack he ht hd hq (frame_stack he (hR q hr).1))
    (hd.hole.trans (HoleKept.of_sameOutside hso fun q hr => (hR q hr).2))

omit [Kraken.Labels] in
/-- A handed-out block, the gift none. -/
theorem Handed.nil {S : Nat} {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64} {n : Nat}
    (h : Handed S σ σ' (Kit.InBlocks []) m m' p n) : Handed S σ σ' (fun _ => False) m m' p n :=
  ⟨h.1, h.2.1, fun i hi => ⟨(h.2.2 i hi).1.imp_right (Or.imp_right fun h => not_inBlocks_nil h),
    (h.2.2 i hi).2⟩⟩

/-- **At the return after the last task**: `PlanClaimPost`. -/
theorem Done.post (he : c.Entry) {d : MachineData} {σ' : RtState} {hs : Nat → PartHdr}
    (hd : Done c d c.stop σ' hs []) (hsv : Saved c.m0 d) (hdf : d.df = false)
    (hso : SameOutside c.m0.dmem d.dmem
      (fun q => scratch c.m0 (c.S + frameSize) q ∨ Heapish c.call q ∨ c.Slots q)) :
    PlanClaimPost c.rt (c.S + frameSize) c.σ c.e c.ls c.hp c.start c.stop c.m0 d := by
  have hp := CC.pre he
  have hrt := hd.rt
  rw [List.append_nil] at hrt
  have hown : ∀ q, σ'.own q → c.σ.own q ∨ (c.m0.dmem.get? q).isNone := fun q hq => by
    rcases hrt.own q hq with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h not_inBlocks_nil
  refine ⟨σ', hs, ⟨hsv, hrt.at'.1, hrt.at'.2.1, ?_, fun q hq => (hown q hq).elim .inl fun h => .inr (.inl h),
      hrt.at'.2.2, hrt.threads⟩, hdf, hd.hole, ?_, fun t h1 h2 => ⟨(hd.parts t h1 h2).at',
      fun i hi => ((hd.parts t h1 h2).names i hi).2⟩, ?_, ?_, ?_⟩
  · refine hso.mono fun q h => ?_
    rcases h with h | (h | h | h) | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact absurd h not_inBlocks_nil
    · exact .inr (.inr (.inl h))
  · rintro q ⟨r, hr, hin⟩ ho
    simp only [List.mem_singleton] at hr
    subst hr
    have hs' : c.Slots q := hin
    rcases hown q ho with h | h
    · exact (hp.apart q (.inl hs')).1 h
    · obtain ⟨i, hi, rfl⟩ := inRange_off hin
      have := hp.smap i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · intro b
    rw [hrt.live b]
    simp [CC.call, prevBlocks]
  · intro b hb
    rcases hrt.cur b hb with h | h
    · cases h
    · exact Handed.nil h
  · simpa [prevBlocks] using hd.disj

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
