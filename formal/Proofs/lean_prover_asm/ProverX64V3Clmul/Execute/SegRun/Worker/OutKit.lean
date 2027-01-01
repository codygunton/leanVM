module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ArgsStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.SegStep
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Runtime.X64.CallRule
import Elf.X64.Sym.Cfg.RtPost

/-!
# The segment worker (x86-64): the output path's kit

The output path (nodes 31 to 46) writes the frame (the out's copies, a call's return address), the
callees' stack below it, output `c`'s slot, and gives blocks back to the runtime.

- the frame's bytes (`Call.fb`): their addresses, apart from the walk's blocks and the shared
  reads;
- `InSeg.frame`, `OutAt'.frame`, `Img.frame`: the segment's facts across writes to the frame and the
  callees' stack;
- `RtNow.take`, `RtNow.free`: the runtime after it took back some of the function's blocks;
- `copy_call`: a `memcpy` within the frame from a later cut.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region LiveSwap)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

@[expose] public section

variable {T : Type}

/-- Byte `o` of the frame. -/
abbrev Call.fb (c : Call T) (o : Nat) : BitVec 64 := c.fr.base + BitVec.ofNat 64 o

/-- The frame offset of byte `i` of an out made of the walk's objects (`Call.src`). -/
def srcOff (i : Nat) : Nat := if i < 288 then 496 + i else if i < 560 then 224 + (i - 288) else 96 + (i - 560)

end

public section

variable {T : Type}

theorem Call.src_eq (c : Call T) (i : Nat) : c.src i = c.fb (srcOff i) := by
  unfold Call.src srcOff
  split
  · exact addr_add _ _ _
  split
  · exact addr_add _ _ _
  · exact addr_add _ _ _

theorem srcOff_lt {i : Nat} (hi : i < outBytes) : 96 ≤ srcOff i ∧ srcOff i < 784 ∧
    (srcOff i < 120 ∨ 224 ≤ srcOff i) := by
  unfold srcOff outBytes at *
  split <;> [omega; split <;> omega]

section
variable [Kraken.Labels] {c : Call T}

namespace Call.Entry

variable (he : c.Entry)
include he

theorem fb_toNat {o : Nat} (ho : o < frameSize + 8) : (c.fb o).toNat = c.fr.base.toNat + o := by
  have h : c.fr.base.toNat + (2096 + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have ho' : o < 2096 + 8 := ho
  exact toNat_add_ofNat _ _ (by omega)

theorem fb_inj {o o' : Nat} (ho : o < frameSize + 8) (ho' : o' < frameSize + 8)
    (h : c.fb o = c.fb o') : o = o' := by
  have := congrArg BitVec.toNat h
  rw [he.fb_toNat ho, he.fb_toNat ho'] at this
  omega

theorem inRange_fb {t n o : Nat} (ht : t + n ≤ frameSize) (ho : o < frameSize + 8) :
    InRange (c.fb t) n (c.fb o) ↔ t ≤ o ∧ o < t + n := by
  have h : c.fr.base.toNat + (2096 + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have ht' : t + n ≤ 2096 := ht
  have ho' : o < 2096 + 8 := ho
  have e1 : (c.fb t).toNat = c.fr.base.toNat + t := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e1]; omega), e1, he.fb_toNat ho]
  omega

/-- A byte of the frame is on the worker's stack. -/
theorem fb_scratchRet {o : Nat} (ho : o < frameSize + 8) :
    scratchRet c.m0 (c.S + workerFrame) (c.fb o) :=
  he.ok.frame_scratch (inRange_of_lt _ ho)

/-- A byte of the frame's first `frameSize` is on the stack below the entry's RSP. -/
theorem frame_scratch' {q : BitVec 64} (h : InRange c.fr.base frameSize q) :
    scratch c.m0 (c.S + workerFrame) q := by
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  have h1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := h1
  have h3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := h3
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
  have e : workerFrame = frameSize := rfl
  rw [inRange_iff (by rw [h4']; omega), h4'] at h
  unfold scratch
  rw [inRange_iff (by rw [h3']; omega), h3']
  omega

/-- The callees' stack below the frame's base is on the worker's stack, or the runtime's. -/
theorem below_scratch {d : MachineData} (hd : rspOf d = c.fr.base) {q : BitVec 64}
    (h : scratch d c.S q) : c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  rcases he.ok.scratch_out hd h with ho | ho
  · exact .inl (.inl ho)
  · refine .inr ?_
    unfold scratch
    unfold InRange at ho ⊢
    exact Nat.lt_of_lt_of_le ho (Nat.le_add_right _ _)

/-- What the shared reads hold is off the worker's stack. -/
theorem reads_off {q : BitVec 64} (h : c.K.reads q) : ¬scratchRet c.m0 (c.S + workerFrame) q :=
  (he.rOk q (.inr (.inl h))).2.2

end Call.Entry

end

/-! ## Lists of apart blocks -/

/-- **A pairwise relation's element is erased once** when it is not related to itself. -/
theorem not_mem_erase_of_pairwise {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop} {a : α} :
    ∀ {l : List α}, l.Pairwise R → ¬R a a → a ∉ l.erase a
  | [], _, _, h => by cases h
  | x :: t, hp, hr, h => by
    rw [List.pairwise_cons] at hp
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head] at h
      exact hr (hp.1 x h)
    · rw [List.erase_cons_tail (by simpa using hx), List.mem_cons] at h
      rcases h with h | h
      · exact hx h.symm
      · exact not_mem_erase_of_pairwise hp.2 hr h

/-- A non-empty range that does not wrap is not apart from itself. -/
theorem not_apart_self {b : BitVec 64} {n : Nat} (hn : 0 < n) : ¬Apart b n b n := by
  unfold Apart; omega

/-! ## The runtime taking back blocks -/

section
variable [Kraken.Labels] {f : Fr}

/-- **The runtime after it took back blocks `bo`** of the function's (none empty, none of the
others `bl`), a call given `G` within them: `RtNow` with `bl`. -/
theorem Fr.RtNow.take (he : f.Ok) {σ' σ'' : RtState} {bo bl : List Region} {d1 d2 : MachineData}
    (hrt : f.RtNow σ' (bo ++ bl) d1) (hk : Kept f.m0.dmem d1.dmem) {S : Nat}
    {G : BitVec 64 → Prop} (hpost : RtPost f.rt S σ' σ'' G d1 d2) (hk2 : Kept d1.dmem d2.dmem)
    (hG : ∀ q, G q → InRegions bo q) (hsw : LiveSwap σ' σ'' bo [])
    (hpos : ∀ b ∈ bo, 0 < b.2) (hnot : ∀ b ∈ bl, b ∉ bo) (hh : HoleKept d1 d2) :
    f.RtNow σ'' bl d2 := by
  -- a block of `bo` is not one of the caller's
  have hσ : ∀ b ∈ bo, b ∉ f.σ.live := fun b hb hl ↦ by
    have hh := Fr.heapish_handed (hrt.handed b (List.mem_append_left _ hb)) 0 (hpos b hb)
    rcases hh with hh | hh
    · exact he.2.2.1.1 b hl 0 (hpos b hb) hh
    · have := (he.2.2.1.2.2 b hl).1 0 (hpos b hb)
      unfold Unm at hh
      rw [Option.isNone_iff_eq_none.mp hh] at this
      cases this
  have hlive : ∀ b, b ∈ σ''.live ↔ b ∈ bl ∨ b ∈ f.σ.live := fun b ↦ by
    rw [hsw b, hrt.live b, List.mem_append]
    simp only [List.not_mem_nil, or_false]
    constructor
    · rintro ⟨(h | h) | h, hn⟩
      · exact absurd h hn
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl (.inr h), hnot b h⟩
      · exact ⟨.inr h, fun hb ↦ hσ b hb h⟩
  refine ⟨hpost.rtAt, fun q hq ↦ ?_, hlive, fun b hb ↦ ?_,
    hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact .inr (unm_of_kept hk h)
    · obtain ⟨b, hb, hin⟩ := hG q h
      obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact Fr.heapish_handed (hrt.handed b (List.mem_append_left _ hb)) i hi
  · obtain ⟨h1, h2, h3⟩ := hrt.handed b (List.mem_append_right _ hb)
    refine ⟨mapped_kept hk2 h1, h2, fun i hi ↦ ⟨(h3 i hi).1, ?_, (h3 i hi).2.2⟩⟩
    exact hpost.2.2.1.1 b ((hlive b).mpr (.inl hb)) i hi

omit [Kraken.Labels] in
/-- `free`'s live blocks: the block erased, once. -/
theorem liveSwap_erase {σ' σ'' : RtState} {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hd : ProverAsm.Runtime.LiveDisjoint σ') (h : σ''.live = σ'.live.erase (p, n)) :
    LiveSwap σ' σ'' [(p, n)] [] := fun b ↦ by
  rw [h]
  simp only [List.mem_singleton, List.not_mem_nil, or_false]
  constructor
  · intro hb
    refine ⟨List.mem_of_mem_erase hb, fun he ↦ ?_⟩
    subst he
    exact not_mem_erase_of_pairwise hd (not_apart_self hn) hb
  · rintro ⟨hb, hne⟩
    exact (List.mem_erase_of_ne hne).mpr hb

end

/-! ## The segment's facts across writes to the frame and the callees' stack -/

section
variable [Kraken.Labels] {c : Call T}

/-- Writes the output path makes from `d`: the frame's first `frameSize` bytes, and the callees'
stack below the frame's base when `d` is at a call. -/
def FrameW (c : Call T) (d : MachineData) (q : BitVec 64) : Prop :=
  InRange c.fr.base frameSize q ∨ (rspOf d = c.fr.base ∧ scratch d c.S q)

/-- What a frame `memcpy` from `d` writes: the call's return address (frame `0` to `8`), the
destination's `n` bytes at frame `t`, the callees' stack. -/
def CopyW (c : Call T) (d : MachineData) (t n : Nat) (q : BitVec 64) : Prop :=
  InRange c.fr.base 8 q ∨ InRange (c.fb t) n q ∨ (rspOf d = c.fr.base ∧ scratch d c.S q)

/-- A frame `memcpy`'s writes are frame writes. -/
theorem CopyW.frame (he : c.Entry) {d : MachineData} {t n : Nat} (ht : t + n ≤ frameSize)
    {q : BitVec 64} (h : CopyW c d t n q) : FrameW c d q := by
  have hfr : c.fr.base.toNat + (2096 + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have ht' : t + n ≤ 2096 := ht
  rcases h with h | h | h
  · left; rw [inRange_iff (by omega)] at h; rw [inRange_iff (by simp only [frameSize]; omega)]
    simp only [frameSize]; omega
  · left
    have e1 : (c.fb t).toNat = c.fr.base.toNat + t := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by omega), e1] at h; rw [inRange_iff (by simp only [frameSize]; omega)]
    simp only [frameSize]; omega
  · exact .inr h

/-- A byte of the frame at `o` (past the return address, off the destination) is not written by a
frame `memcpy`. -/
theorem CopyW.not_fb (he : c.Entry) {d : MachineData} {t n o : Nat} (ht : t + n ≤ frameSize)
    (ho8 : 8 ≤ o) (ho : o < frameSize) (hot : o < t ∨ t + n ≤ o) : ¬CopyW c d t n (c.fb o) := by
  have hfr : c.fr.base.toNat + (2096 + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have ht' : t + n ≤ 2096 := ht
  have ho' : o < 2096 := ho
  have eo : (c.fb o).toNat = c.fr.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  rintro (h | h | ⟨hd, h⟩)
  · rw [inRange_iff (by omega), eo] at h; omega
  · have e1 : (c.fb t).toNat = c.fr.base.toNat + t := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by omega), e1, eo] at h; omega
  · exact he.ok.not_scratch_clean hd he.ok.frame_clean (i := o) (by simp only [workerFrame]; omega) h

omit [Kraken.Labels] in
theorem FrameW.of_frame {d : MachineData} {q : BitVec 64} (h : InRange c.fr.base frameSize q) :
    FrameW c d q := .inl h

omit [Kraken.Labels] in
theorem FrameW.of_scratch {d : MachineData} {q : BitVec 64} (hd : rspOf d = c.fr.base)
    (h : scratch d c.S q) : FrameW c d q := .inr ⟨hd, h⟩

theorem FrameW.scratch (he : c.Entry) {d : MachineData} {q : BitVec 64} (h : FrameW c d q) :
    c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q :=
  h.elim (fun h ↦ .inr (he.frame_scratch' h)) fun ⟨hd, h⟩ ↦ he.below_scratch hd h

theorem FrameW.scratchRet (he : c.Entry) {d : MachineData} {q : BitVec 64} (h : FrameW c d q) :
    scratchRet c.m0 (c.S + workerFrame) q :=
  h.elim (fun h ↦ scratch_ret (he.frame_scratch' h)) fun ⟨hd, h⟩ ↦ he.ok.scratch_sub hd (scratch_ret h)

theorem FrameW.safe (he : c.Entry) {σ' : RtState} (hown : ∀ p, σ'.own p → c.fr.Heapish p)
    {d : MachineData} {q : BitVec 64} (h : FrameW c d q) : ByteSafe σ' q := by
  rcases h with h | ⟨hd, h⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_addr h
    exact he.ok.safe_frame hown (by simp only [frameSize] at hi; simp only [workerFrame]; omega)
  · exact he.ok.safe_scratch hown hd (scratch_ret h)

/-- A byte of the shared reads is not written by the output path's frame writes. -/
theorem FrameW.not_reads (he : c.Entry) {d : MachineData} {q : BitVec 64} (hq : c.K.reads q) :
    ¬FrameW c d q :=
  fun hw ↦ he.reads_off hq (hw.scratchRet he)

omit [Kraken.Labels] in
/-- **An out's image across writes** that miss it. -/
theorem Img.frame {d d' dw : DataMem} {o : BitVec 64} {lo hi : Nat} (h : Img c d dw o lo hi)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ i, lo ≤ i → i < hi → ¬W (o + BitVec.ofNat 64 i)) : Img c d' dw o lo hi :=
  fun i h1 h2 ↦ (hs _ (hW i h1 h2)).trans (h i h1 h2)

end

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- A byte of the segment's blocks is not written by the output path's frame writes. -/
theorem FrameW.not_xb (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Option (Nat → Cell)} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    {b : Region} (hb : b ∈ xb) {i : Nat} (hi : i < b.2) : ¬FrameW c d' (b.1 + BitVec.ofNat 64 i) :=
  fun hw ↦ ((h.rt.handed b (List.mem_append_left _ hb)).2.2 i hi).2.2 (hw.scratchRet he)

/-- **The segment's facts across frame writes** (`FrameW`), the ghosts of `keepIdx` kept. -/
theorem InSeg.frame (he : c.Entry) {g g' : Nat → BitVec 64} {cc : Nat} {xb : List Region}
    {F : Option (Nat → Cell)} {d d' d1 : MachineData} (h : InSeg c g cc xb F d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → FrameW c d1 q)
    (hdf : d'.df = false) (hg : ∀ j ∈ keepIdx, g' j = g j) : InSeg c g' cc xb F d' := by
  obtain ⟨h1, h2, hgh, -, σ', bl, hmid⟩ := h
  exact ⟨h1, h2, hgh.keep hg, hdf, σ', bl, hmid.keep he h1 h2 hk hs (fun q h ↦ (hW q h).scratch he)
    (fun q hq hf ↦ (foot_facts he h2.le hmid.rt hmid.kept hf).2.2 ((hW q hq).scratchRet he))
    (hmid.rt.keep hs hk (fun q h ↦ (hW q h).safe he hmid.rt.own)
      fun q h ↦ he.ok.mapped_scratchRet hmid.kept.toRel ((hW q h).scratchRet he)) hmid.xbFoot hmid.xbDisj⟩

/-- **The segment's facts across a leaf that writes nothing.** -/
theorem InSeg.same (he : c.Entry) {g g' : Nat → BitVec 64} {cc : Nat} {xb : List Region}
    {F : Option (Nat → Cell)} {d d' : MachineData} (h : InSeg c g cc xb F d) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = false) (hg : ∀ j ∈ keepIdx, g' j = g j) : InSeg c g' cc xb F d' :=
  h.frame he (d1 := d) (W := fun _ ↦ False) (fun p hp ↦ by rw [hd]; exact hp)
    (fun p _ ↦ by rw [hd]) (fun _ h ↦ h.elim) hdf hg

/-- **The output path's facts across frame writes** that miss the walk's objects in the frame. -/
theorem OutAt'.frame (he : c.Entry) {g g' : Nat → BitVec 64} {cc : Nat}
    {r : Except ProverAsm.Model.Execute.ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {bo eb xb : List Region} {dw : DataMem} {d d' d1 : MachineData}
    (h : OutAt' c g cc r y bo eb xb dw d) (hxb : ∀ b ∈ bo ++ eb, b ∈ xb)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → FrameW c d1 q)
    (hsrc : ∀ i < outBytes, ¬W (c.src i)) (hdf : d'.df = false)
    (hg : ∀ j ∈ keepIdx, g' j = g j) (hres : ResG g' r y eb) : OutAt' c g' cc r y bo eb xb dw d' := by
  obtain ⟨-, -, -, -, σ', bl, hmid⟩ := h.seg
  refine ⟨h.seg.frame he hk hs hW hdf hg,
    ⟨h.walked.walk, h.walked.objs, hres, h.walked.disj, h.walked.ro, h.walked.kept⟩,
    fun p hp ↦ ?_, fun i hi ↦ (hs _ (hsrc i hi)).trans (h.src i hi)⟩
  refine (hs p fun hw ↦ ?_).trans (h.keep p hp)
  rcases hp with ⟨b, hb, hin⟩ | hp
  · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact (hW _ hw).not_xb he hmid (hxb b hb) hi |>.elim
  · exact (hW _ hw).not_reads he hp |>.elim

end

end

public section

variable {T : Type}

/-! ## The later cuts' regions -/

section
variable [Kraken.Labels] {c : Call T}

/-- **A later cut's first sixteen regions are clean**: the head's and the page pointers' `Vec`. -/
theorem seg_clean16 (he : c.Entry) {g : Nat → BitVec 64} (hbg : BaseG c g) {cc : Nat}
    (hg : Ghosts c g cc) (hcc : cc < c.hi) {B : Cut2} (hrs : B.rs.take 16 = segRs) {r : Nat}
    (hr : r < 16) {b : BitVec 64} {n : Nat} (hbn : (B.regions g)[r]? = some (b, n)) :
    c.fr.Clean b n := by
  rcases Nat.lt_or_ge r 15 with h15 | h15
  · exact (seg_clean he hbg hg hcc (by rw [← seg_regions (segRs_take15 hrs) g h15]; exact hbn)).1
  · obtain rfl : r = 15 := by omega
    rw [segRs_get15 hrs] at hbn
    cases hbn
    rw [hg.pv]
    exact he.read_clean Call.pv_mem

end

/-! ## A leaf that writes nothing -/

/-- A leaf whose edge allows no writes writes nothing. -/
theorem mem_nil_of_edgeL [Kraken.Labels] {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat}
    {S : SState} (h : edgeL σ A B p S [] = true) : S.mem = [] := by
  simp only [edgeL, Bool.and_eq_true] at h
  have hw := edgeOk2_within h.1
  unfold writesWithin at hw
  cases hS : S.mem with
  | nil => rfl
  | cons w ws =>
    rw [hS] at hw
    simp at hw

/-! ## A leaf's edge past the walk -/

section
variable {c : Call T} [Host] {k : Nat}

/-- **A leaf's edge between two later cuts** past the walk: `seg_next` with the cursors' count
(ghost 39) alone. -/
theorem seg_nextN {A B : Cut2} {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeL σ A B 16 S lim = true)
    (hrs : B.rs = segRs) (hal : B.aliases = segAl) (hbd : B.bounds = segBd) {cc : Nat}
    (hg : Ghosts c (gOf σ (A.envAt k g st.data)) cc)
    (hn : gOf σ (A.envAt k g st.data) 39 = BitVec.ofNat 64 c.nn) (hnlt : c.nn < 2 ^ 60)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize c.Out (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeL, Bool.and_eq_true] at hok
  have hrs16 : B.rs.take 16 = segRs := by rw [hrs]; rfl
  refine hA.next hm hpc hok.1 (fresh2_none (by rw [hrs]; decide))
    (by rw [hal]; exact seg_aliases hg (segRs_get10 hrs16 _) (segRs_get15 hrs16 _) fun _ ↦ rfl)
    ?_ (covered_cov (fun _ _ ↦ rfl) hok.2 fun _ h ↦ h) hP
  rw [hbd]
  intro q hq
  simp only [segBd, List.mem_singleton] at hq
  subst hq
  show (gOf σ (A.envAt k g st.data) 39).toNat < _
  rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnlt (by decide))]
  exact hnlt

end

/-! ## A `memcpy` within the frame -/

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **A `memcpy` within the frame** from a later cut `A`: the leaf writes the call's return address
(`retLim`), `memcpy` copies `n` bytes from frame `s` to frame `t`, to the later cut `B` with the
ghosts `gC σ`. Its facts from memory written only in the frame and the callees' stack (`FrameW`),
the copy's bytes those of the source. -/
theorem copy_call (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {A B : Cut2} {j j' : Nat}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hArs : A.rs = segRs)
    (hAlab : A.labels = gotLs) (hBrs : B.rs = segRs) (hal : B.aliases = segAl)
    (hbd : B.bounds = segBd) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i))
    {σ : List (Nat × Sym)} {t s n : Nat}
    (hok : callL σ A B 16 S [] [] retLim [(0, t, t + n)] = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 (t : Int)))
    (hrsi : S.reg .rsi = some (.ptr 0 (s : Int))) (hrdx : S.reg .rdx = some (.lit n))
    (ht8 : 8 ≤ t) (ht : t + n ≤ frameSize) (hs8 : 8 ≤ s) (hs : s + n ≤ frameSize)
    (hap : t + n ≤ s ∨ s + n ≤ t) {cc : Nat} {xb : List Region} {F : Option (Nat → Cell)}
    (hseg : InSeg c g cc xb F st.data)
    (hgh : Ghosts c (gC σ [] [] (A.envAt k g st.data) st.data) cc)
    (hn : gC σ [] [] (A.envAt k g st.data) st.data 39 = BitVec.ofNat 64 c.nn)
    (hnlt : c.nn < 2 ^ 60)
    (hP : ∀ st2 : MachineState, Kept st.data.dmem st2.data.dmem →
      SameOutside st.data.dmem st2.data.dmem (CopyW c st1.data t n) →
      ProverAsm.Witness.X64.Tramp.Copied st.data.dmem st2.data.dmem (c.fb t) (c.fb s) n →
      st2.data.df = false → P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually ρ.tr (fun st2 ↦ At2 k c.m0 frameSize c.Out (heap c j') B P'
      (gC σ [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callL, Bool.and_eq_true] at hok
  obtain ⟨hok, hcv⟩ := hok
  set E := A.envAt k g st.data with hE
  obtain ⟨hlo, hhi, hg0, hdf, σ', bl, hmid⟩ := hseg
  have hA16 : A.rs.take 16 = segRs := by rw [hArs]; rfl
  have hB16 : B.rs.take 16 = segRs := by rw [hBrs]; rfl
  have hbg : BaseG c g := base_of (segRs_take7 hA16) hAlab he hA
  have h0 := region0 (segRs_take1 hA16) hA
  have hW1 : writesWithin S retLim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hs1 := hm.sameOutside_within hA.wf hW1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hfr : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := hA.wf.noWrap 0 _ _ h0
  have hF : ∀ {a}, InLim E retLim a → c.fr.base.toNat ≤ a.toNat ∧ a.toNat < c.fr.base.toNat + 8 :=
    fun {a} ha ↦ by
      obtain ⟨q, hq, b, sz, hb, q1, q2⟩ := ha
      simp only [retLim, List.mem_singleton] at hq
      subst hq
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simpa using q1, q2⟩
  have hF' : ∀ {a}, InLim E retLim a → InRange c.fr.base frameSize a := fun {a} ha ↦ by
    have := hF ha
    rw [inRange_iff (by omega)]
    simp only [frameSize] at *
    omega
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hdst : reg st1.data .rdi = c.fb t := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, eval_ptr h0]
  have hsrc : reg st1.data .rsi = c.fb s := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi, eval_ptr h0]
  have hn64 : n < 2 ^ 64 := by simp only [frameSize] at ht; omega
  have hlen : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have fbN : ∀ o, o < frameSize + 8 → (c.fb o).toNat = c.fr.base.toNat + o := fun o ho ↦
    he.fb_toNat ho
  have hmapF : Mapped st1.data.dmem c.fr.base (frameSize + 8) := fun i hi ↦
    hk1 _ (hA.wf.mapped 0 _ _ h0 i hi)
  have hmapO : ∀ o m, o + m ≤ frameSize + 8 → Mapped st1.data.dmem (c.fb o) m :=
    fun o m h i hi ↦ by rw [addr_add]; exact hmapF _ (by omega)
  have hrt1 : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) st1.data :=
    hmid.rt.keep hs1 hk1 (fun a ha ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_addr (hF' ha)
      exact he.ok.safe_frame hmid.rt.own
        (by simp only [frameSize] at hi; simp only [workerFrame]; omega))
      fun a ha ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_addr (hF' ha)
        exact hA.wf.mapped 0 _ _ h0 i (by omega)
  have hkm : Kept c.m0.dmem st1.data.dmem := hmid.kept.trans hk1
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm.toRel
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data c.S ∧ DataRule c.rt (CopyMem c.S st1.data) st1.data := by
    refine ⟨⟨⟨Nat.zero_le _, hpre.1.2.1, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre.1,
      .of_rt (.of (by rw [hrsp1]; exact he.base_al) (hm.df.trans hdf)) hpre fun q hq ↦ by
        rw [hdst, hlen] at hq
        obtain ⟨i, hi, rfl⟩ := inRange_addr hq
        rw [addr_add]
        exact (he.ok.safe_frame hrt1.own (by simp only [frameSize] at ht; simp only [workerFrame]; omega)).1⟩
    · rw [hrsp1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hmapF i (by simp only [frameSize]; omega)
    · rw [hdst, hlen]; exact hmapO t n (by omega)
    · rw [hsrc, hlen]; exact hmapO s n (by omega)
    · rw [hdst, hlen]; unfold NoWrap; rw [fbN t (by omega)]; omega
    · rw [hsrc, hlen]; unfold NoWrap; rw [fbN s (by omega)]; omega
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [fbN t (by omega), fbN s (by omega)]; omega
    · rw [hdst, hlen, hrsp1]; unfold Apart; rw [fbN t (by omega)]; omega
  have hpc' : Stop.Ok E k st1 (.call "memcpy" B.i) := hpc
  have hfrm : ∀ {o m}, o + m ≤ frameSize → ∀ q, InRange (c.fb o) m q → ρ.Rd st1.data.dmem q ∧ ρ.Wr st1.data.dmem q := fun ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr hq
    rw [addr_add]
    exact hρ.ok.stk _ _ (hρ.stk _ (he.fb_scratchRet (by omega)))
  refine At2.callR (B := B) (P' := P') (H' := heap c j') hA hm hpc' hρ.memcpy ⟨⟨hPc, fun q hq ↦ (hfrm hs q (by rwa [hsrc, hlen] at hq)).1,
    fun q hq ↦ (hfrm ht q (by rwa [hdst, hlen] at hq)).2⟩, hρ.onStk he hrsp1⟩ rfl (σ := σ)
    (res := []) (resM := []) (p := 16) (lim := retLim) (clim := [(0, t, t + n)]) (cp := [])
    (Rc := scratch st1.data c.S) hok fun st2 ⟨hup, hdf2⟩ ↦ ?_
  have hnsc : ∀ i < n, ¬scratch st1.data c.S (reg st1.data .rdi + BitVec.ofNat 64 i) := by
    intro i hi
    rw [hdst, addr_add]
    exact he.ok.not_scratch_clean hrsp1 he.ok.frame_clean
      (by simp only [frameSize] at ht; simp only [workerFrame]; omega)
  obtain ⟨hcop, hso, hkept, hsaved⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hup
    (by rw [hsrc, hlen]; exact hmapO s n (by omega)) (by rw [hlen]; exact hnsc)
  rw [hdst, hsrc, hlen] at hcop
  rw [hdst, hlen] at hso
  have hdstF : ∀ {a}, InRange (c.fb t) n a → InRange c.fr.base frameSize a ∧
      InLim E [(0, t, t + n)] a := fun {a} h ↦ by
    rw [inRange_iff (by rw [fbN t (by omega)]; omega), fbN t (by omega)] at h
    refine ⟨by rw [inRange_iff (by omega)]; simp only [frameSize] at *; omega,
      ⟨_, List.mem_singleton_self _, _, _, h0, by dsimp only; omega, by dsimp only; omega⟩⟩
  have hgg : gC σ [] [] E st2.data = gC σ [] [] E st.data := rfl
  refine ⟨⟨fun a ha ↦ hso a fun h ↦ ha (h.elim (fun h ↦ .inl (hdstF h).2) fun h ↦ .inr (.inl h)),
      fun a h ↦ .inl (.inl (he.ok.scratch_out hrsp1 h)), fun r b n' hr i hi h ↦ ?_, hkept,
      fun r hr ↦ hsaved r hr⟩,
    (fun x hx ↦ by cases hx), fresh2_none (by rw [hBrs]; decide), ?_, ?_, fun a h ↦ ?_, ?_⟩
  · have hr16 : r < 16 := by
      have := regions_lt (B := A.toCut) hr
      rw [show A.toCut.rs = A.rs from rfl, hArs] at this
      simpa [segRs, entryRs, envRs] using this
    exact he.ok.not_scratch_clean hrsp1 (seg_clean16 he hbg hg0 hhi hA16 hr16 hr) hi h
  · rw [hal, hgg]
    exact seg_aliases hgh (segRs_get10 hB16 _) (segRs_get15 hB16 _) fun _ ↦ rfl
  · rw [hbd]
    intro q hq
    simp only [segBd, List.mem_singleton] at hq
    subst hq
    show ((gC σ [] [] E st2.data) 39).toNat < _
    rw [hgg, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnlt (by decide))]
    exact hnlt
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv h)
    · exact .inr (.inl h)
  · refine hP st2 (hk1.trans hkept) (fun a ha ↦ ?_) (fun i hi ↦ ?_) hdf2
    · exact (hso a fun h ↦ ha (h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr ⟨hrsp1, h⟩))).trans
        (hs1 a fun h ↦ ha (.inl (by have := hF h; rw [inRange_iff (by omega)]; omega)))
    · rw [hcop i hi]
      refine hs1 _ fun h ↦ ?_
      have := (hF h).2
      rw [addr_add, fbN (s + i) (by omega)] at this
      omega

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
