module

public import ProverX64V3Clmul.Execute.GrowCall

/-!
# `Mem::grow`'s steps on what the run keeps (x86-64)

How each step of the loop changes `Carry` (`GrowRun.lean`), RSP at the frame's base at a call:

- `Carry.push`: a call's return address, pushed below the frame;
- `Carry.calloc`: a page handed out by `calloc`, added to the pages;
- `Carry.regrow`: the page table's block grown by `grow_one`;
- `Carry.store`: the page stored in the table, its length one more.
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.of_post toNat_add_of_lt
  scratchRet_iff scratch_iff isNone_of_kept not_isNone_of_isSome)

public section

/-- The scratch stack is in the scratch stack and its return address. -/
theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- **A copy's prefix**: a copy of the `N` bytes at `a` holds the bytes `a` held, up to `N`. -/
theorem bytesAt_of_copy {d d' : DataMem} {a a' : BitVec 64} {N : Nat} {bs : List UInt8}
    (hc : BytesAt d' a' (NativeRustcX64.bytesOf d a N)) (hb : BytesAt d a bs) (hle : bs.length ≤ N) :
    BytesAt d' a' bs := fun i hi ↦ by
  rw [hc i (by simp [NativeRustcX64.bytesOf]; omega)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hb i hi, Option.getD_some]

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData} {n : Nat} {σ σ' : RtState} {hv : VecHdr} {ps : List (BitVec 64)}
  {d d' : MachineData}

/-- The frame's lowest 8 bytes, a call's return address, are on the entry's stack. -/
theorem GrowPre.retSlot_scratch (h : GrowPre rt S σ0 h0 len0 m0) {p : BitVec 64}
    (hp : InRange (stackBelow m0 growFrame) 8 p) : scratch m0 (S + growFrame) p := by
  have hT := h.T'
  have hfr := h.frame
  rw [inRange_iff (by rw [hfr]; have := h.top; omega), hfr] at hp
  rw [scratch_iff h.T]
  unfold growFrame
  omega

/-- **A call's return address pushed**: below the frame, so the run keeps what it kept. -/
theorem Carry.push (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    (hr : rspOf d' = stackBelow m0 growFrame) (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (InRange (stackBelow m0 growFrame) 8)) :
    Carry rt S σ0 h0 len0 m0 n σ hv ps d' := by
  have hT := h.T'
  have hfr := h.frame
  have fr := (Frame.then_writes c.fr hk hso
    (fun p hp ho ↦ h.gg_off (c.own_fresh ho).gg (scratchRet_of_scratch (h.retSlot_scratch hp)))
    (fun l hl i hi hp ↦ h.rt.2.2.2.2.2 l hl i hi (scratchRet_of_scratch (h.retSlot_scratch hp)))).mono
    (fun p hp ↦ hp.elim id fun hp ↦ .inl (h.retSlot_scratch hp)) (fun p hp ↦ hp.elim id False.elim)
  refine c.extend h fr hk (fun q hq ↦ hso q fun hin ↦ (c.tracked_off h hr hq).2.2 ?_)
    (fun i hi ↦ ⟨hi, rfl⟩) le_rfl (fun i hi hle ↦ absurd hi (by omega)) (fun b hb ↦ hb) c.liveIff
    c.fresh (fun i hi hle ↦ absurd hi (by omega)) (fun i hi hle ↦ absurd hi (by omega)) c.memOwn
    c.memLive c.nodup
  rw [inRange_iff (by rw [hfr]; have := h.top; omega), hfr] at hin
  rw [scratchRet_iff (by rw [hr, hfr]; omega) (by rw [hr, hfr]; have := h.top; omega), hr, hfr]
  omega

/-- **A call's effect**, from RSP at the frame's base, giving the runtime `G`, part of what the run
gave it: a `Frame` from the entry. -/
theorem Carry.call_frame (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    (hr : rspOf d = stackBelow m0 growFrame) {G : BitVec 64 → Prop}
    (hpost : RtPost rt S σ σ' G d d') (hG : ∀ q, G q → Gg σ0 h0 m0 q) :
    Frame rt σ0 σ' (Ww S σ0 h0 m0) (Gg σ0 h0 m0) m0 d' :=
  (c.fr.trans (Frame.of_post hpost)).mono (fun _ hp ↦ hp.elim id fun hs ↦ .inl (h.scratch_sub hr hs))
    (fun q hq ↦ hq.elim id (hG q))

/-- **A tracked byte across a call** that does not give it to the runtime keeps its value. -/
theorem Carry.call_same (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    (hr : rspOf d = stackBelow m0 growFrame) {G : BitVec 64 → Prop}
    (hpost : RtPost rt S σ σ' G d d') {q : BitVec 64} (hq : Tracked m0 hv ps q) (hg : ¬ G q) :
    d'.dmem.get? q = d.dmem.get? q := by
  obtain ⟨ho, hm, hs⟩ := c.tracked_off h hr hq
  refine hpost.2.2.2.1 q fun h' ↦ ?_
  rcases h' with h' | h' | h' | h'
  · exact ho h'
  · exact hs (scratchRet_of_scratch h')
  · exact hg h'
  · exact not_isNone_of_isSome hm h'

/-- The `Mem`'s bytes are data memory in the run's state. -/
theorem Carry.mem_mapped (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    {q : BitVec 64} (hq : InRange (reg m0 .rdi) memBytes q) : (d.dmem.get? q).isSome :=
  c.fr.1 _ (isSome_of_mapped h.mem hq)

/-- **A page from `calloc`**: `p`, zeroed, handed out by a call that gave the runtime nothing, now
live; the run keeps it as its last page. -/
theorem Carry.calloc (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    (hr : rspOf d = stackBelow m0 growFrame) (hpost : RtPost rt S σ σ' (fun _ ↦ False) d d')
    {p : BitVec 64} (hh : Handed S σ σ' (fun _ ↦ False) d d' p pageBytes)
    (hl : σ'.live = (p, pageBytes) :: σ.live) (hz : BytesAt d'.dmem p (List.replicate pageBytes 0)) :
    Carry rt S σ0 h0 len0 m0 n σ' hv (ps ++ [p]) d' := by
  -- A byte of the page was the runtime's or unmapped, before the call.
  have hpb : ∀ i < pageBytes, σ.own (p + BitVec.ofNat 64 i) ∨
      (d.dmem.get? (p + BitVec.ofNat 64 i)).isNone := fun i hi ↦
    ((hh.2.2 i hi).1).elim .inl fun h' ↦ h'.elim .inr False.elim
  have hpf : ∀ i < pageBytes, FreshB σ0 h0 m0 (p + BitVec.ofNat 64 i) := fun i hi ↦
    (hpb i hi).elim c.own_fresh c.none_fresh
  have hpm : ∀ i < pageBytes, ¬ InRange (reg m0 .rdi) memBytes (p + BitVec.ofNat 64 i) :=
    fun i hi hin ↦ (hpb i hi).elim (c.mem_not_own hin) (not_isNone_of_isSome (c.mem_mapped h hin))
  have hlast : ∀ i (hi : i < (ps ++ [p]).length), ps.length ≤ i → (ps ++ [p])[i] = p :=
    fun i hi hle ↦ by
      simp only [List.length_append, List.length_singleton] at hi
      rw [List.getElem_append_right hle]
      simp
  refine c.extend h (c.call_frame h hr hpost fun _ ↦ False.elim) hpost.1.2
    (fun q hq ↦ c.call_same h hr hpost hq id) (fun i hi ↦ ⟨by simp; omega, by simp [hi]⟩)
    (by simp) (fun i hi hle ↦ ?_) (fun b hb ↦ by rw [hl]; exact List.mem_cons_of_mem _ hb)
    (fun b ↦ ?_) (fun b hb hb0 i hi ↦ ?_) (fun i hi hle j hj ↦ by rw [hlast i hi hle]; exact hpf j hj)
    (fun i hi hle hb ↦ ?_) (fun q hq ho ↦ ?_) (fun b hb ↦ ?_)
    (List.nodup_append.2 ⟨c.nodup, List.nodup_singleton p, fun a ha b hb hab ↦ ?_⟩)
  · rw [hlast i hi hle, hl]
    exact ⟨List.mem_cons_self .., hz⟩
  · rw [hl, List.mem_cons, c.liveIff, List.map_append, List.mem_append]
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    tauto
  · rw [hl, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hpf i hi
    · exact c.fresh b hb hb0 i hi
  · rw [hlast i hi hle] at hb
    obtain ⟨hlv, hmap, -⟩ := c.live _ hb
    rcases hpb 0 (by decide) with h' | h'
    · exact c.fr.2.2.1.1 _ hlv 0 (by show 0 < pageBytes; decide) h'
    · exact not_isNone_of_isSome (hmap 0 (by show 0 < pageBytes; decide)) h'
  · obtain ⟨r, hr', hq⟩ := hq
    rw [List.mem_singleton] at hr'
    subst hr'
    rcases hpost.2.2.2.2.1 q ho with h' | h' | h'
    · exact c.mem_not_own hq h'
    · exact not_isNone_of_isSome (c.mem_mapped h hq) h'
    · exact h'
  · rw [hl, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have hmnw := h.memNoWrap
      unfold NoWrap memBytes at hmnw
      exact fun _ ↦ apart_of_not_mem (by show 0 < pageBytes; decide) (by decide) hh.2.1 fun i hi hin ↦
        hpm i hi ((inRange_iff (by unfold memBytes; omega)).2 hin)
    · exact c.memLive b hb
  · -- The new page is live beside the old ones, so apart from each.
    rw [List.mem_singleton] at hb
    subst hab hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hd := hpost.2.2.1.2.1
    unfold LiveDisjoint at hd
    rw [hl, List.pairwise_cons] at hd
    have := hd.1 _ (c.pages i hi).1
    unfold Apart pageBytes at this
    omega

/-! ## The bytes a step changes, and those it keeps -/

/-- A byte of the frame's pushes or of the return address: tracked, and on the entry's stack. -/
theorem GrowPre.top_byte (h : GrowPre rt S σ0 h0 len0 m0) {q : BitVec 64}
    (hq : (rspOf m0).toNat - 40 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8) :
    InRange (rspOf m0 - 40#64) 48 q ∧ scratchRet m0 (S + growFrame) q := by
  have hT := h.T'
  have htop := h.top
  have h40 : (rspOf m0 - 40#64).toNat = (rspOf m0).toNat - 40 :=
    KeccakGkr.toNat_sub_of_le (S := 40) (by omega)
  refine ⟨(inRange_iff (by rw [h40]; omega)).2 (by rw [h40]; omega), ?_⟩
  rw [scratchRet_iff h.T htop]
  unfold growFrame
  omega

/-- The pushed registers' bytes, as numbers. -/
theorem GrowPre.saved_toNat (h : GrowPre rt S σ0 h0 len0 m0) {x : Nat × Reg64} (hx : x ∈ saved)
    {i : Nat} (hi : i < 8) :
    (stackBelow m0 growFrame + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 48 + x.1 + i := by
  have hT := h.T'
  have htop := h.top
  have hfr := h.frame
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hx' : 8 ≤ x.1 ∧ x.1 ≤ 40 := by rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of_lt (by rw [hfr]; omega), hfr]
  omega

/-- The return address's bytes, as numbers. -/
theorem GrowPre.ret_toNat (h : GrowPre rt S σ0 h0 len0 m0) {j : Nat} (hj : j < 8) :
    (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j :=
  toNat_add_of_lt (by have := h.top; omega)

/-- The `Mem`'s bytes, as numbers. -/
theorem GrowPre.mem_toNat (h : GrowPre rt S σ0 h0 len0 m0) {o i : Nat} (hi : o + i < memBytes) :
    (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + o + i := by
  have hmnw := h.memNoWrap
  unfold NoWrap memBytes at hmnw
  unfold memBytes at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of_lt (by omega)]
  omega

/-- A byte of the `Mem`, by its offset. -/
theorem GrowPre.mem_inRange (h : GrowPre rt S σ0 h0 len0 m0) {o i : Nat} (hi : o + i < memBytes) :
    InRange (reg m0 .rdi) memBytes (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hmnw := h.memNoWrap
  unfold NoWrap memBytes at hmnw
  rw [inRange_iff (by unfold memBytes; omega), h.mem_toNat hi]
  unfold memBytes at hi ⊢
  omega

/-- A byte of the entry's stack is not the `Mem`'s. -/
theorem GrowPre.stack_not_mem (h : GrowPre rt S σ0 h0 len0 m0) {q : BitVec 64}
    (hq : scratchRet m0 (S + growFrame) q) : ¬ InRange (reg m0 .rdi) memBytes q := fun hm ↦ by
  have hms := h.memStack
  have hmnw := h.memNoWrap
  unfold Apart at hms
  unfold NoWrap memBytes at hmnw
  rw [KeccakGkr.toNat_sub_of_le h.T] at hms
  rw [inRange_iff (by unfold memBytes; omega)] at hm
  rw [scratchRet_iff h.T h.top] at hq
  unfold memBytes at *
  omega

/-- A byte of the entry's stack is not in the table's block. -/
theorem Carry.stack_not_blk (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    {q : BitVec 64} (hq : scratchRet m0 (S + growFrame) q) : ¬ InRegions (hv.block 8) q :=
  fun hb ↦ h.fresh_off (c.blk q hb) hq

/-- A byte of a page is not the `Mem`'s. -/
theorem Carry.page_not_mem (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    {i : Nat} (hi : i < ps.length) {q : BitVec 64} (hq : InRange ps[i] pageBytes q) :
    ¬ InRange (reg m0 .rdi) memBytes q := fun hm ↦
  not_apart_of_inRange (c.fr.2.2.1.2.2 _ (c.pages i hi).1).2.1 h.memNoWrap hq hm
    (c.memLive _ (c.pages i hi).1 (by show 0 < pageBytes; decide))

/-- A byte of a page is not in the table's block. -/
theorem Carry.page_not_blk (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {i : Nat} (hi : i < ps.length)
    {q : BitVec 64} (hq : InRange ps[i] pageBytes q) : ¬ InRegions (hv.block 8) q :=
  fun ⟨b, hb, hq'⟩ ↦ have hla := c.fr.2.2.1
    not_apart_of_inRange (hla.2.2 _ (c.pages i hi).1).2.1 (hla.2.2 _ (c.live b hb).1).2.1 hq hq'
      (apart_of_live hla.2.1 (c.pages i hi).1 (c.live b hb).1 fun e ↦ c.pageNe i hi (e ▸ hb))

/-- A byte of the table's block, by its offset. -/
theorem Carry.blk_toNat (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {j : Nat}
    (hj : j < 8 * hv.cap.toNat) :
    (hv.ptr + BitVec.ofNat 64 j).toNat = hv.ptr.toNat + j ∧ InRegions (hv.block 8) (hv.ptr + BitVec.ofNat 64 j) := by
  have hc : hv.cap ≠ 0 := fun hc ↦ by rw [hc] at hj; simp at hj
  have hb : (hv.ptr, 8 * hv.cap.toNat) ∈ hv.block 8 := by
    simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
  have hnw := (c.live _ hb).2.2
  unfold NoWrap at hnw
  exact ⟨toNat_add_of_lt (by dsimp only at hnw; omega), inBlock hc c.cap hj⟩

/-- A byte the runtime gave out in a block grown from the table's block, or the table's block
itself: given to the runtime during the run. -/
theorem Carry.moved_fresh (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {h' : VecHdr}
    (hmv : Moved S σ σ' d d' (hv.block 8) (h'.block 8)) {q : BitVec 64}
    (hq : InRegions (h'.block 8) q) : FreshB σ0 h0 m0 q := by
  rcases hmv with he | hmv
  · rw [he] at hq
    exact c.blk q hq
  · obtain ⟨b, hb, hq⟩ := hq
    obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    rcases ((hmv b hb).2.2 i hi).1 with h' | h' | h'
    · exact c.own_fresh h'
    · exact c.none_fresh h'
    · exact c.blk _ h'

/-- **Apart from the `Mem` and the entry's stack**: a block of bytes given to the runtime during the
run. -/
theorem GrowPre.apart_of_fresh (h : GrowPre rt S σ0 h0 len0 m0) {b : BitVec 64 × Nat}
    (hpos : 0 < b.2) (hnw : NoWrap b.1 b.2) (hb : ∀ i < b.2, FreshB σ0 h0 m0 (b.1 + BitVec.ofNat 64 i)) :
    Apart b.1 b.2 (reg m0 .rdi) memBytes ∧
      Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 (S + growFrame)) (S + growFrame + 8) := by
  have hmnw := h.memNoWrap
  have hT := h.T
  have htop := h.top
  unfold NoWrap memBytes at hmnw
  refine ⟨apart_of_not_mem hpos (by decide) hnw fun i hi hin ↦
    h.mem_not_fresh ((inRange_iff (by unfold memBytes; omega)).2 hin) (hb i hi),
    apart_of_not_mem hpos (by omega) hnw fun i hi hin ↦ h.fresh_off (hb i hi) ?_⟩
  rw [scratchRet_iff hT htop]
  rw [KeccakGkr.toNat_sub_of_le hT] at hin
  omega

/-! ## `grow_one` -/

/-- **The table's block grown by `grow_one`**, called with RSP at the frame's base: its contract's
postcondition (`GrownPost`, for the `RawVecInner` at RDI, the `Mem`), unpacked. The run keeps what
it kept, with the new table. -/
theorem Carry.regrow (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    (hr : rspOf d = stackBelow m0 growFrame) {h' : VecHdr}
    (hpost : RtPost rt S σ σ' (fun p ↦ InRange (reg m0 .rdi) 16 p ∨ InRegions (hv.block 8) p) d d')
    (hhdr : RawVecAt d'.dmem (reg m0 .rdi) h') (hcap' : hv.cap.toNat ≤ h'.cap.toNat)
    (hcap : 8 * h'.cap.toNat < 2 ^ 63) (hlive : BlocksLive σ' d'.dmem (h'.block 8))
    (hcopy : BytesAt d'.dmem h'.ptr (NativeRustcX64.bytesOf d.dmem hv.ptr (8 * hv.cap.toNat)))
    (hl : σ'.live = h'.block 8 ++ (hv.block 8).foldl List.erase σ.live)
    (hmv : Moved S σ σ' d d' (hv.block 8) (h'.block 8))
    (hown : NotOwned σ' [(reg m0 .rdi, 16)]) :
    Carry rt S σ0 h0 len0 m0 n σ' h' ps d' := by
  have hT := h.T'
  have hmnw := h.memNoWrap
  unfold NoWrap memBytes at hmnw
  have hpw := c.fr.2.2.1.2.1
  -- What the call gave the runtime, and the bytes it keeps.
  have hGg : ∀ q, (InRange (reg m0 .rdi) 16 q ∨ InRegions (hv.block 8) q) → Gg σ0 h0 m0 q :=
    fun q hq ↦ hq.elim .inl fun hb ↦ (c.blk q hb).gg
  have same := fun q (hq : Tracked m0 hv ps q) hg ↦ c.call_same h hr hpost hq hg
  have hstack : ∀ q, scratchRet m0 (S + growFrame) q →
      ¬ (InRange (reg m0 .rdi) 16 q ∨ InRegions (hv.block 8) q) :=
    fun q hs hg ↦ h.gg_off (hGg q hg) hs
  have hmem : ∀ o v, 16 ≤ o → o + 8 ≤ memBytes → WordAt d.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
      (∀ i < 8, Tracked m0 hv ps (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) →
      WordAt d'.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v := fun o v ho ho' hw ht ↦
    WordAt.of_agree hw fun i hi ↦ same _ (ht i hi) fun hg ↦ hg.elim (fun hg ↦ by
      rw [inRange_iff (by omega), h.mem_toNat (by omega)] at hg
      omega) (c.mem_not_blk h (h.mem_inRange (by omega)))
  have hblk' := fun q (hq : InRegions (h'.block 8) q) ↦ c.moved_fresh hmv hq
  have hfresh' : ∀ b ∈ h'.block 8, ∀ i < b.2, FreshB σ0 h0 m0 (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ hblk' _ ⟨b, hb, ProverX64V3Clmul.Runtime.inRange_add (by
      have := (hpost.2.2.1.2.2 b (hlive b hb).1).2.2.2; omega) hi⟩
  have hap := fun b (hb : b ∈ h'.block 8) ↦
    h.apart_of_fresh (block_pos hb) (hlive b hb).2.2 (hfresh' b hb)
  have hnotblk : ∀ b ∈ σ0.live, b ∉ h0.block 8 → b ∉ hv.block 8 := fun b hb hb0 hbv ↦
    h.not_old hb hb0 (block_pos hbv) (by
      have := c.blk _ ⟨b, hbv, inRange_self (block_pos hbv)⟩
      exact this)
  refine
    { fr := c.call_frame h hr hpost hGg
      saves := fun x hx ↦ WordAt.of_agree (c.saves x hx) fun i hi ↦ by
        have hb := h.top_byte (q := stackBelow m0 growFrame + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 i)
          (by rw [h.saved_toNat hx hi]; simp only [saved, List.mem_cons, List.not_mem_nil,
            or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
        exact same _ (.inl hb.1) (hstack _ hb.2)
      ret := fun j hj ↦ by
        have hb := h.top_byte (q := rspOf m0 + BitVec.ofNat 64 j) (by rw [h.ret_toNat hj]; omega)
        exact (same _ (.inl hb.1) (hstack _ hb.2)).trans (c.ret j hj)
      used := hmem 736 _ (by decide) (by decide) c.used fun i hi ↦
        .inr (.inr (.inl (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi)))
      hdr := hhdr
      lenW := hmem 16 _ (by decide) (by decide) c.lenW fun i hi ↦ .inr (.inl (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact ProverX64V3Clmul.Runtime.inRange_add (by omega) (by omega)))
      le := le_trans c.le hcap'
      cap := hcap
      live := hlive
      old := bytesAt_of_copy hcopy c.old (by simp [NativeRustcX64.bytesOf]; have := c.le; omega)
      nle := c.nle
      ents := fun i hi hn ↦ wordAt_of_copy hcopy (c.ents i hi hn) (by have := c.le; omega)
      pages := fun i hi ↦ ⟨by
          rw [hl]
          exact List.mem_append_right _ ((mem_foldl_erase hpw).2 ⟨(c.pages i hi).1, c.pageNe i hi⟩),
        fun j hj ↦ by
          have hq : InRange ps[i] pageBytes (ps[i] + BitVec.ofNat 64 j) :=
            ProverX64V3Clmul.Runtime.inRange_add (by unfold pageBytes; omega) (by simpa using hj)
          refine (same _ (.inr (.inr (.inr (.inr ⟨i, hi, hq⟩)))) fun hg ↦ ?_).trans
            ((c.pages i hi).2 j hj)
          rcases hg with hg | hg
          · exact c.page_not_mem h hi hq (by
              rw [inRange_iff (by omega)] at hg
              rw [inRange_iff (by unfold memBytes; omega)]
              unfold memBytes
              omega)
          · exact c.page_not_blk hi hq hg⟩
      liveIff := fun b ↦ by
        rw [hl, List.mem_append, mem_foldl_erase hpw, c.liveIff]
        constructor
        · rintro (hb | ⟨hb | hb | hb, hbv⟩)
          · exact .inr (.inl hb)
          · exact .inl hb
          · exact absurd hb hbv
          · exact .inr (.inr hb)
        · rintro (hb | hb | hb)
          · exact .inr ⟨.inl hb, hnotblk b hb.1 hb.2⟩
          · exact .inl hb
          · refine .inr ⟨.inr (.inr hb), ?_⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
            exact c.pageNe i hi
      fresh := fun b hb hb0 ↦ by
        rw [hl, List.mem_append, mem_foldl_erase hpw] at hb
        rcases hb with hb | hb
        · exact hfresh' b hb
        · exact c.fresh b hb.1 hb0
      pagesFresh := c.pagesFresh
      memOwn := fun q ⟨r, hr', hq⟩ ho ↦ by
        rw [List.mem_singleton] at hr'
        subst hr'
        rcases hpost.2.2.2.2.1 q ho with h' | h' | h' | h'
        · exact c.mem_not_own hq h'
        · exact not_isNone_of_isSome (c.mem_mapped h hq) h'
        · exact hown q ⟨_, List.mem_singleton_self _, h'⟩ ho
        · exact c.mem_not_blk h hq h'
      memLive := fun b hb ↦ by
        rw [hl, List.mem_append, mem_foldl_erase hpw] at hb
        rcases hb with hb | hb
        · exact fun _ ↦ (hap b hb).1
        · exact c.memLive b hb.1
      blockStack := fun b hb ↦ (hap b hb).2
      blk := hblk'
      pageNe := fun i hi hb ↦ ?_
      nodup := c.nodup }
  -- A page is no block grown from the table's.
  have hla := c.fr.2.2.1
  rcases hmv with he | hmv
  · rw [he] at hb
    exact c.pageNe i hi hb
  · have h0' := ((hmv _ hb).2.2 0 (by show 0 < pageBytes; decide)).1
    rw [BitVec.add_zero] at h0'
    rcases h0' with h' | h' | h'
    · exact hla.1 _ (c.pages i hi).1 0 (by show 0 < pageBytes; decide) (by rwa [BitVec.add_zero])
    · have hm0 := (hla.2.2 _ (c.pages i hi).1).1 0 (by show 0 < pageBytes; decide)
      rw [BitVec.add_zero] at hm0
      exact not_isNone_of_isSome hm0 h'
    · exact c.page_not_blk hi (inRange_self (by show 0 < pageBytes; decide)) h'

/-! ## The store -/

/-- **A page stored**: the `n`th page `ps[n]` written to the table's slot `len0 + n`, with room for
it, and the length one more. -/
theorem Carry.store (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    (hn : n < ps.length) (hroom : len0 + n < hv.cap.toNat) (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (fun q ↦ InRange (reg m0 .rdi + 16#64) 8 q ∨
      InRange (hv.ptr + BitVec.ofNat 64 (8 * (len0 + n))) 8 q))
    (hlenW : WordAt d'.dmem (reg m0 .rdi + 16#64) 8 (len0 + (n + 1)))
    (hslot : WordAt d'.dmem (hv.ptr + BitVec.ofNat 64 (8 * (len0 + n))) 8 ps[n].toNat) :
    Carry rt S σ0 h0 len0 m0 (n + 1) σ hv ps d' := by
  have hT := h.T'
  have hmnw := h.memNoWrap
  unfold NoWrap memBytes at hmnw
  have hla := c.fr.2.2.1
  have hc : hv.cap ≠ 0 := fun hc ↦ by rw [hc] at hroom; simp at hroom
  have hbm : (hv.ptr, 8 * hv.cap.toNat) ∈ hv.block 8 := by
    simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
  have hbnw := (c.live _ hbm).2.2
  unfold NoWrap at hbnw
  dsimp only at hbnw
  have h16 : (reg m0 .rdi + 16#64).toNat = (reg m0 .rdi).toNat + 16 := toNat_add_of_lt (i := 16) (by omega)
  have hsl : (hv.ptr + BitVec.ofNat 64 (8 * (len0 + n))).toNat = hv.ptr.toNat + 8 * (len0 + n) :=
    toNat_add_of_lt (by omega)
  -- The two writes, as numbers.
  have hW : ∀ q, (InRange (reg m0 .rdi + 16#64) 8 q ∨
      InRange (hv.ptr + BitVec.ofNat 64 (8 * (len0 + n))) 8 q) →
      (InRange (reg m0 .rdi) memBytes q ∧ (reg m0 .rdi).toNat + 16 ≤ q.toNat ∧
        q.toNat < (reg m0 .rdi).toNat + 24) ∨
      (InRegions (hv.block 8) q ∧ hv.ptr.toNat + 8 * (len0 + n) ≤ q.toNat ∧
        q.toNat < hv.ptr.toNat + 8 * (len0 + n) + 8) := fun q hq ↦ by
    rcases hq with hq | hq
    · rw [inRange_iff (by omega), h16] at hq
      exact .inl ⟨(inRange_iff (by unfold memBytes; omega)).2 (by unfold memBytes; omega), hq⟩
    · rw [inRange_iff (by omega), hsl] at hq
      refine .inr ⟨⟨_, hbm, (inRange_iff hbnw).2 (by omega)⟩, hq⟩
  have fr := (Frame.then_writes c.fr hk hso
    (fun q hq ho ↦ (hW q hq).elim (fun h' ↦ c.mem_not_own h'.1 ho) fun ⟨⟨b, hb, hq⟩, _⟩ ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact hla.1 b (c.live b hb).1 i hi ho)
    (fun l hl i hi hq ↦ (hW _ hq).elim (fun h' ↦ h.memGot l hl i hi h'.1) fun ⟨⟨b, hb, hq⟩, _⟩ ↦
      c.fr.2.2.2.2.2.1.2.1 b (c.live b hb).1 l hl i hi hq)).mono
    (fun q hq ↦ hq.elim id fun hq ↦ (hW q hq).elim (fun h' ↦ .inr (.inl (by
        rw [inRange_iff (by omega)]; omega))) fun h' ↦ .inr (.inr (.inr (c.blk q h'.1).gg)))
    (fun q hq ↦ hq.elim id False.elim)
  -- A byte that neither write covers keeps its value.
  have same : ∀ q, (¬ InRange (reg m0 .rdi) memBytes q ∨ q.toNat < (reg m0 .rdi).toNat + 16 ∨
      (reg m0 .rdi).toNat + 24 ≤ q.toNat) →
      (¬ InRegions (hv.block 8) q ∨ q.toNat < hv.ptr.toNat + 8 * (len0 + n) ∨
        hv.ptr.toNat + 8 * (len0 + n) + 8 ≤ q.toNat) → d'.dmem.get? q = d.dmem.get? q :=
    fun q h1 h2 ↦ hso q fun hq ↦ by
      rcases hW q hq with ⟨hm, ha, hb⟩ | ⟨hm, ha, hb⟩
      · rcases h1 with h1 | h1 | h1
        · exact h1 hm
        all_goals omega
      · rcases h2 with h2 | h2 | h2
        · exact h2 hm
        all_goals omega
  -- The `Mem`'s word at `o` outside `[16, 24)`.
  have hmem : ∀ o v, (o + 8 ≤ 16 ∨ 24 ≤ o) → o + 8 ≤ memBytes →
      WordAt d.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v := fun o v ho ho' hw ↦
    WordAt.of_agree hw fun i hi ↦ same _ (.inr (by rw [h.mem_toNat (by omega)]; omega))
      (.inl (c.mem_not_blk h (h.mem_inRange (by omega))))
  -- A byte of the entry's stack.
  have hstack : ∀ q, scratchRet m0 (S + growFrame) q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq ↦ same q (.inl (h.stack_not_mem hq)) (.inl (c.stack_not_blk h hq))
  -- A byte of the table's block below the slot.
  have hblk : ∀ j, j + 8 ≤ 8 * (len0 + n) →  ∀ i < 8,
      d'.dmem.get? (hv.ptr + BitVec.ofNat 64 j + BitVec.ofNat 64 i) =
        d.dmem.get? (hv.ptr + BitVec.ofNat 64 j + BitVec.ofNat 64 i) := fun j hj i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨he, hb⟩ := c.blk_toNat (j := j + i) (by omega)
    exact same _ (.inl (c.mem_not_blk h · hb)) (.inr (.inl (by rw [he]; omega)))
  refine
    { fr := fr
      saves := fun x hx ↦ WordAt.of_agree (c.saves x hx) fun i hi ↦ hstack _ (h.top_byte (by
        rw [h.saved_toNat hx hi]; simp only [saved, List.mem_cons, List.not_mem_nil,
          or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).2
      ret := fun j hj ↦ (hstack _ (h.top_byte (by rw [h.ret_toNat hj]; omega)).2).trans (c.ret j hj)
      used := hmem 736 _ (by decide) (by decide) c.used
      hdr := ⟨by simpa using hmem 0 _ (by decide) (by decide) (by simpa using c.hdr.1),
        hmem 8 _ (by decide) (by decide) c.hdr.2⟩
      lenW := hlenW
      le := by omega
      cap := c.cap
      live := fun b hb ↦ ⟨(c.live b hb).1, fun i hi ↦ hk _ ((c.live b hb).2.1 i hi), (c.live b hb).2.2⟩
      old := fun i hi ↦ by
        simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
        obtain ⟨he, hb⟩ := c.blk_toNat (j := i) (by have := c.le; omega)
        rw [same _ (.inl (c.mem_not_blk h · hb)) (.inr (.inl (by rw [he]; omega)))]
        exact c.old i (by simpa [NativeRustcX64.bytesOf] using hi)
      nle := hn
      ents := fun i hi hin ↦ by
        by_cases hin' : i < n
        · exact WordAt.of_agree (c.ents i hi hin') (hblk _ (by omega))
        · obtain rfl : i = n := by omega
          exact hslot
      pages := fun i hi ↦ ⟨(c.pages i hi).1, fun j hj ↦ by
        have hq : InRange ps[i] pageBytes (ps[i] + BitVec.ofNat 64 j) :=
          ProverX64V3Clmul.Runtime.inRange_add (by unfold pageBytes; omega) (by simpa using hj)
        exact (same _ (.inl (c.page_not_mem h hi hq)) (.inl (c.page_not_blk hi hq))).trans
          ((c.pages i hi).2 j hj)⟩
      liveIff := c.liveIff
      fresh := c.fresh
      pagesFresh := c.pagesFresh
      memOwn := c.memOwn
      memLive := c.memLive
      blockStack := c.blockStack
      blk := c.blk
      pageNe := c.pageNe
      nodup := c.nodup }

end

end ProverX64V3Clmul.Execute.Grow
