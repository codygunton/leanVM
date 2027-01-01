module

public import ProverAsm.Whir.Open.Checks.Spec
public import ProverAsm.Whir.X64.Ring.Spec
public import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Bus.X64.LayoutTables.FormatOf
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The opening's ring switch: its premise (x86-64)

`ring_pre`: the state at directive 86 (`AtRing`) is one that the ring switch's contract asks (`RingPre`), for `openRingLoc`.

The ring switch reads the call's arguments where the caller has them, and the frame. So its regions are the `ProverState`, the `RingSwitchOpen`, the ring claim with its point and slices, all of them the
caller's, and two places of the frame. No code has written the caller's so far (`OpenQuiet`).
-/

namespace ProverAsm.Whir.Open.Ring

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Protocol

set_option Elab.async false

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {q : BitVec 64}

/-- The blocks that the call takes. -/
local notation "taken" => a.owned ++ a.psBufs.blocks

/-- The regions of the caller that the ring switch reads. -/
def ringArgs (a : OpenArgs) : List (BitVec 64 × Nat) :=
  [(a.ps, proverStateBytes), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes), (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)]

omit [Kraken.Labels] in
theorem es_mapped {d : DataMem} {p : BitVec 64} {xs : List E} (h : EsAt d p xs) : Mapped d p (24 * xs.length) := by
  have := ProverAsm.Transcript.X64Tier.BytesAt.mapped h.2
  rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at this

omit [Kraken.Labels] in
theorem ringArgs_sub : (ringArgs a).Sublist a.regions := by
  unfold OpenArgs.regions
  refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact .cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))))))

/-- **An argument's region** is off the stack and off all that the runtime and the pool use. -/
theorem arg_off (hE : OpenPre rt S σ T pool wp tb cell sc a m0) {r : BitVec 64 × Nat} (hr : r ∈ a.regions) : OffStack m0 S r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
    ¬ σ.own q ∧ ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q) ∧ (2 ≤ T → ¬ ThreadRo q) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -, ⟨-, -, -, hsh, hro, -⟩, -⟩ := hE
  have hm : r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := List.mem_append_left _ (List.mem_append_left _ hr)
  obtain ⟨h1, h2, h3⟩ := hreg.1 r hm
  refine ⟨h1, h3, fun q hq ↦ ⟨?_, fun hx ↦ (hsh q hx).2.2.2 ⟨r, List.mem_append_right _ hm, hq⟩, fun hT hx ↦ List.not_mem_nil ((hro hT q hx).2.2.2.2 r hm hq)⟩⟩
  have := h2 _ hq
  rwa [off, eq_add_off] at this

theorem ringArgs_pairwise (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : (ringArgs a).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := hE
  have h := hreg.2
  rw [List.append_assoc] at h
  exact ((List.pairwise_append.mp h).1).sublist ringArgs_sub

/-- The ring claim in the caller's memory. -/
theorem ring_at (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : RingOpenAt m0.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices ∧ a.slices.length = 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -, h', -⟩ := hE
  exact ⟨h, h'⟩

theorem ringArgs_mapped (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) : ∀ r ∈ ringArgs a, Mapped m0.dmem r.1 r.2 := fun r hr ↦ by
  obtain ⟨⟨-, -, h3, h4⟩, -⟩ := ring_at hE
  have hs := (Checks.entry_regs hE hI).1
  simp only [ringArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ps_mapped hE
  · exact (hs (a.ring, 32) (by simp)).map
  · exact (hs (a.ringBufs.claims, 48) (by simp)).map
  · exact es_mapped h3.2
  · exact es_mapped h4.2

omit [Kraken.Labels] in
theorem rcSize_eq : Keccak.rcBytes.length = TranscriptTier.rcSize := by decide +kernel

/-- The ring switch's read-only data is the opening's. -/
theorem rodata_sub : ∀ r ∈ ringRodata, r ∈ tableRegions (openTables ++ calleeTables) := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩
  · rw [List.mem_singleton.mp hr]
    refine List.mem_map.mpr ⟨(Keccak.rcLabel, Keccak.rcBytes), List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)), ?_⟩
    exact Prod.ext rfl rcSize_eq

/-- What `OpenPre` says of the tables. -/
theorem tables_at (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : TranscriptTier.RcAt m0.dmem ∧ TablesAt m0 S (openTables ++ calleeTables) ∧ ∀ r ∈ a.regions, ApartTables r.1 r.2 (openTables ++ calleeTables) := by
  obtain ⟨-, -, -, -, ⟨-, h1, h2, h3, -⟩, -⟩ := hE
  exact ⟨h1, h2, fun r hr ↦ h3 r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))⟩

section
variable (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (hS : openFrame + 8 ≤ S)
  (h : AtRing rt S σ T pool wp tb cell sc a m0 σ (a.owned ++ a.psBufs.blocks) m)

include H in
/-- An address in the frame. -/
theorem ofr_nat (hS : openFrame + 8 ≤ S) {o : Nat} (ho : o ≤ openFrame) : (ofr m0 o).toNat = (rspOf m0).toNat - openFrame + o := by
  have h1 := H.rsp
  have h2 := H.sub (n := openFrame) (by omega)
  unfold ofr
  rw [toNat_add_ofNat _ _ (by rw [h2]; omega), h2]

include H in
/-- A byte of the frame is on the call's stack, and no pushed register's. -/
theorem ofr_byte (hS : openFrame + 8 ≤ S) {o n : Nat} (ho : o + n ≤ openFrame) (hq : InRange (ofr m0 o) n q) :
    (rspOf m0).toNat - openFrame + o ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - openFrame + o + n := by
  have h1 := H.rsp
  have h2 := ofr_nat H hS (o := o) (by omega)
  have := (inRange_iff (by rw [h2]; omega)).mp hq
  omega

include H in
/-- What is off the call's stack is apart from the frame. -/
theorem off_frame (hS : openFrame + 8 ≤ S) {p : BitVec 64} {n o j : Nat} (hp : OffStack m0 S p n) (ho : o + j ≤ openFrame) : Apart p n (ofr m0 o) j := by
  have h1 := H.rsp
  have h2 := H.sub (n := S) le_rfl
  have h3 := ofr_nat H hS (o := o) (by omega)
  have h4 := hp.2
  unfold Apart at h4 ⊢
  rw [h2] at h4
  rw [h3]
  omega

include H h

theorem body_nat (hS : openFrame + 8 ≤ S) : (rspOf m).toNat = (rspOf m0).toNat - openFrame := by
  rw [h.base.kept.rsp, H.sub (by omega)]

/-- What is off the call's stack is off the ring switch's. -/
theorem off_down (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S) {p : BitVec 64} {n : Nat} (hp : OffStack m0 S p n) : OffStack m Sr p n := by
  have h1 := H.rsp
  have h2 := H.sub (n := S) le_rfl
  have h3 := body_nat H h hS
  refine ⟨hp.1, ?_⟩
  have h4 := hp.2
  unfold Apart at h4 ⊢
  rw [h2] at h4
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h3]
  omega

omit H in
theorem frameAt_eq (o : Nat) : frameAt m o = ofr m0 o := by
  unfold frameAt ofr off
  rw [h.base.kept.rsp]

omit H in
theorem frameWord_eq {o v : Nat} (hw : OfrWord m0 o v m) : frameWord m o = v := by
  have := frameAt_eq h o
  unfold frameAt at this
  unfold frameWord
  rw [this]
  exact hw.2

omit H in
theorem frameWord_bv {o : Nat} {v : BitVec 64} (hw : OfrWord m0 o v.toNat m) : BitVec.ofNat 64 (frameWord m o) = v := by
  rw [frameWord_eq h hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit H in
/-- **Where the ring switch's arguments and results are.** -/
theorem ring_locs : openRingLoc.ps m = a.ps ∧ openRingLoc.ring m = a.ring ∧ openRingLoc.states m = ofr m0 232 ∧ openRingLoc.weights m = ofr m0 5248 :=
  ⟨frameWord_bv h (h.base.words (280, a.ps.toNat) (by simp [openKept])), frameWord_bv h (h.base.words (18072, a.ring.toNat) (by simp [openKept])), frameAt_eq h 232, frameAt_eq h 5248⟩

include hE hI

/-- **The caller's memory has not changed.** -/
theorem arg_same {r : BitVec 64 × Nat} (hr : r ∈ ringArgs a) (hp : r ≠ (a.ps, proverStateBytes)) : Eqs m0.dmem m.dmem r.1 r.2 := fun i hi ↦ by
  have hq := inRange_lt' (a := r.1) hi
  have hm := ringArgs_mapped hE hI r hr i hi
  obtain ⟨h1, -, h3⟩ := arg_off hE (ringArgs_sub.subset hr)
  have hap : Apart a.ps proverStateBytes r.1 r.2 := by
    rcases List.mem_cons.mp hr with e | hr
    · exact absurd e hp
    · exact List.rel_of_pairwise_cons (ringArgs_pairwise hE) hr
  refine h.base.quiet _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact (h3 _ hq).1 hx
  · exact Fragment.not_scratchRet_of_offStack H.rt.1 h1 hq (stk_ret H hx)
  · exact not_none_of_some hm hx
  · exact not_both_of_apart hap (arg_off hE ps_region).1.1 h1.1 (Nat.lt_of_lt_of_le hx (by decide)) hq

/-- The ring claim now. -/
theorem ring_now : RingOpenAt m.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := ring_at hE
  have hne : ∀ r ∈ (ringArgs a).tail, r ∈ ringArgs a ∧ (r ≠ (a.ps, proverStateBytes) ∨ r.2 = 0) := fun r hr ↦ by
    refine ⟨List.mem_of_mem_tail hr, Classical.or_iff_not_imp_right.mpr fun h0 e ↦ ?_⟩
    have := List.rel_of_pairwise_cons (ringArgs_pairwise hE) hr
    have hw := (arg_off hE ps_region).1.1
    rw [e] at this
    unfold Apart at this
    have : proverStateBytes = 0 := by omega
    exact absurd this (by decide)
  have same : ∀ r ∈ (ringArgs a).tail, Eqs m0.dmem m.dmem r.1 r.2 := fun r hr ↦ by
    rcases (hne r hr).2 with h' | h'
    · exact arg_same H hE hI h (hne r hr).1 h'
    · intro i hi
      omega
  have e1 := same (a.ring, ringOpenBytes) (by simp [ringArgs])
  have e2 := same (a.ringBufs.claims, ringClaimBytes) (by simp [ringArgs])
  have e3 := same (a.ringBufs.point, 24 * a.point.length) (by simp [ringArgs])
  have e4 := same (a.ringBufs.slices, 24 * a.slices.length) (by simp [ringArgs])
  exact ⟨(e1.mono (show 24 ≤ 32 by decide)).vec h1, (e1.sub (o := 24) (k := 8) (show 24 + 8 ≤ 32 by decide)).usize h2, ⟨(e2.mono (show 24 ≤ 48 by decide)).vec h3.1, e3.es h3.2⟩,
    ⟨(e2.sub (o := 24) (k := 24) (show 24 + 24 ≤ 48 by decide)).vec h4.1, e4.es h4.2⟩⟩

omit H hE hI in
/-- The `ProverState` holds the call's sponge. -/
theorem state_now : Statement.Transcript.X64.StateAt m.dmem a.ps a.sponge := by
  obtain ⟨sp, bufs, hh, ⟨⟨bytes, ⟨hb, spare, hs, he⟩, hb'⟩, -⟩, -⟩ := h.transcript
  refine ⟨bytes, ⟨Nat.le_trans (Nat.le_of_eq hh.nPending) hb, spare, hs, ?_⟩, hb'⟩
  rw [he, ← hh.state, ← hh.nPending, ← hh.ground]
  rfl


omit hE hI

/-- The places of the two results in the frame: the `Vec` of states and the coordinate weights. -/
def results (m0 : MachineData) : List (BitVec 64 × Nat) := [(ofr m0 232, 24), (ofr m0 5248, coordinateWeightsBytes)]

omit [Kraken.Labels] H h in
theorem results_cases {r : BitVec 64 × Nat} (hr : r ∈ results m0) : ∃ o n, r = (ofr m0 o, n) ∧ 8 ≤ o ∧ o + n ≤ 18008 ∧ 0 < n := by
  simp only [results, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨232, 24, rfl, by decide, by decide, by decide⟩
  · exact ⟨5248, 4608, rfl, by decide, by decide, by decide⟩

/-- **A place in the frame** is the opening's own memory, above the ring switch's stack. -/
theorem frame_mine (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S) {o n : Nat} (h8 : 8 ≤ o) (ho : o + n ≤ 18008) :
    NoWrap (ofr m0 o) n ∧ ∀ q, InRange (ofr m0 o) n q → Mine S a.ps taken m0 q ∧ ¬ scratchRet m Sr q := by
  have hF : openFrame = 18056 := rfl
  have h1 := H.rsp
  have hb := body_nat H h hS
  have h2 := ofr_nat H hS (o := o) (by omega)
  refine ⟨by unfold NoWrap; rw [h2]; omega, fun q hq ↦ ?_⟩
  have hq := ofr_byte H hS (by omega) hq
  refine ⟨.inl ⟨H.stk.mpr (by omega), fun hp ↦ ?_⟩, fun hx ↦ ?_⟩
  · have := (H.pushes (by omega)).mp hp
    omega
  · have hs : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - Sr := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := (inRange_iff (by rw [hs]; omega)).mp hx
    omega

/-- **The places of the two results** are the opening's own memory, above the ring switch's stack. -/
theorem results_lent (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S) : Lent S Sr a.ps taken m0 m (results m0) := fun r hr ↦ by
  obtain ⟨o, n, rfl, h8, ho, -⟩ := results_cases hr
  exact frame_mine H h hS hSr h8 ho

/-- A byte of the frame with the return slot below it. -/
theorem frame_byte (hS : openFrame + 8 ≤ S) (hq : InRange (rspOf m - BitVec.ofNat 64 8) 18016 q) : scratchRet m0 S q := by
  have hF : openFrame = 18056 := rfl
  have h1 := H.rsp
  have hb := body_nat H h hS
  have hs : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := (inRange_iff (by rw [hs]; omega)).mp hq
  exact H.stkR.mpr (by omega)

include hE hI

omit hI in
/-- **The ring switch's regions.** -/
theorem ring_regions (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S) : Regions σ m Sr (ringArgs a ++ results m0) := by
  have hF : openFrame = 18056 := rfl
  have h1 := H.rsp
  have a1 := ofr_nat H hS (o := 232) (by decide)
  have a2 := ofr_nat H hS (o := 5248) (by decide)
  have hL : Regions σ m Sr (results m0) := by
    refine (results_lent H h hS hSr).regions H h.base.kept (by omega) (by decide) hSr (fun r hr h0 ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩)
    · obtain ⟨o, n, rfl, -, -, hn⟩ := results_cases hr
      exact absurd h0 (Nat.pos_iff_ne_zero.mp hn)
    · rw [List.mem_singleton.mp hr]
      exact .inl (by rw [a1, a2]; omega)
  refine ⟨fun r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ ?_) (hL.1 r), List.pairwise_append.mpr ⟨ringArgs_pairwise hE, hL.2, fun r hr r' hr' ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := arg_off hE (ringArgs_sub.subset hr)
    exact ⟨off_down H h hS hSr h1, fun i hi ↦ (h3 _ (inRange_lt' hi)).1, h2⟩
  · have ho := (arg_off hE (ringArgs_sub.subset hr)).1
    obtain ⟨o, n, rfl, -, hn, -⟩ := results_cases hr'
    exact off_frame H hS ho (by omega)

omit H h in
theorem ring_ro : RoAt S σ T pool wp tb cell sc taken a.ps m0 ringRodata :=
  (ro_of hE hI).sub fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ (rodata_sub r hr))

omit h in
/-- The read-only data is off the regions. -/
theorem ring_ro_apart (hS : openFrame + 8 ≤ S) {r : BitVec 64 × Nat} (hr : r ∈ ringRodata) :
    ∀ r' ∈ ringArgs a ++ results m0, Apart r.1 r.2 r'.1 r'.2 := fun r' hr' ↦ by
  rcases List.mem_append.mp hr' with hr' | hr'
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (rodata_sub r hr)
    have := (tables_at hE).2.2 r' (ringArgs_sub.subset hr') t ht
    exact this.symm
  · have hF : openFrame = 18056 := rfl
    have ho := ((ring_ro hE hI).off r hr).1
    obtain ⟨o, n, rfl, -, hn, -⟩ := results_cases hr'
    exact off_frame H hS ho (by omega)

/-- **The pool's memory and the statics** are off the ring switch's frame, regions and read-only data. -/
theorem ring_shared (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S) :
    SharedApart σ Sr pool wp T cell sc ((rspOf m - BitVec.ofNat 64 8, 18016) :: ((ringArgs a ++ results m0) ++ ringRodata)) m ringRodata := by
  have hF : openFrame = 18056 := rfl
  have hk := h.base.kept
  have h1 := H.rsp
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := Lent.sharedApart H hk (by omega) (by decide) hSr (rs := []) (fun _ hr ↦ absurd hr List.not_mem_nil) (ring_ro hE hI)
  have inst : ∀ {r : BitVec 64 × Nat} {q : BitVec 64}, r ∈ results m0 → InRange r.1 r.2 q → scratchRet m0 S q := fun hr hq ↦ by
    obtain ⟨o, n, rfl, -, hn, -⟩ := results_cases hr
    have := ofr_byte H hS (by omega) hq
    exact H.stkR.mpr (by omega)
  refine ⟨s1, s2, s3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, s6⟩
  · obtain ⟨b1, b2, b3, b4⟩ := s4 q hq
    have hb := hk.shared_back hq
    refine ⟨b1, b2, b3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact b4 ⟨r, List.mem_append_left _ hr, hin⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (H.shared q hb).1 (frame_byte H h hS hin)
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ((arg_off hE (ringArgs_sub.subset hr)).2.2 q hin).2.1 hb
      · exact (H.shared q hb).1 (inst hr hin)
    · exact b4 ⟨r, List.mem_append_right _ hr, hin⟩
  · obtain ⟨b1, b2, b3, b4, -⟩ := s5 hT q hq
    have hs := (H.threadRo hT q hq).1
    refine ⟨b1, b2, b3, b4, fun r hr hin ↦ ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd (frame_byte H h hS hin) hs
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact absurd hq (((arg_off hE (ringArgs_sub.subset hr)).2.2 q hin).2.2 hT)
      · exact absurd (inst hr hin) hs
    · exact hr

/-- **The ring switch's frame.** -/
theorem ring_frame (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S) : FragmentFrame σ pool wp cell T sc Sr 18008 ((ringArgs a ++ results m0) ++ ringRodata) m ringRodata := by
  have hF : openFrame = 18056 := rfl
  have hk := h.base.kept
  have h1 := H.rsp
  have hb := body_nat H h hS
  have hs : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have up : ∀ i < 18008, InRange (rspOf m - BitVec.ofNat 64 8) 18016 (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [inRange_iff (by rw [hs]; omega), hs, toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨by omega, by unfold NoWrap; omega, fun i hi ↦ hk.stk_map H (frame_byte H h hS (up i hi)), fun i hi ↦ ?_, ring_shared H hE hI h hS hSr, fun l hl i hi hx ↦ ?_,
    fun p hp hx ↦ hk.scr_stack H (by decide) hSr hx hp, fun b hb' ↦ ?_⟩
  · have hq := frame_byte H h hS (inRange_lt' (a := rspOf m - BitVec.ofNat 64 8) hi)
    exact ⟨H.rt.2.2.2.1 _ hq, fun hx ↦ H.scrStack _ hx hq⟩
  · exact H.rt.2.2.2.2.2 l hl i hi (frame_byte H h hS hx)
  · have := hI.live b hb'
    have h2 := H.sub (n := S) le_rfl
    unfold Apart at this ⊢
    rw [h2] at this
    rw [hs]
    omega

/-- **Directive 86 is a state that the ring switch's contract asks.** -/
theorem ring_pre (hS : openFrame + 8 ≤ S) (hSr : Sr + openFrame ≤ S) :
    RingPre rt Sr σ T pool wp cell (addrOf inTaskTlsIndexLabel) sc openRingLoc a.sponge a.ringBufs (ringBlock a.μ a.layout) a.point a.slices m := by
  have hF : openFrame = 18056 := rfl
  have hk := h.base.kept
  have h1 := H.rsp
  have hR := ro_of hE hI
  have hr := ring_ro hE hI
  obtain ⟨t1, t2, -⟩ := tables_at hE
  obtain ⟨eps, ering, est, ewt⟩ := ring_locs h
  have eargs : openRingLoc.args a.ringBufs a.point a.slices m = ringArgs a := by
    unfold RingLoc.args ringArgs
    rw [eps, ering]
  have eregs : openRingLoc.regions a.ringBufs a.point a.slices m = ringArgs a ++ results m0 := by
    unfold RingLoc.regions results
    rw [eargs, est, ewt]
  have hmap : ∀ r ∈ results m0, Mapped m.dmem r.1 r.2 := fun r hr i hi ↦ by
    obtain ⟨o, n, rfl, -, hn, -⟩ := results_cases hr
    have hi : i < n := hi
    have hq : scratchRet m0 S (ofr m0 o + BitVec.ofNat 64 i) := by
      have := ofr_byte H hS (by omega) (inRange_lt' (a := ofr m0 o) hi)
      exact H.stkR.mpr (by omega)
    exact hk.stk_map H hq
  have hm1 : (ofr m0 232, 24) ∈ results m0 := by simp [results]
  have hm2 : (ofr m0 5248, coordinateWeightsBytes) ∈ results m0 := by simp [results]
  have hnow := ring_now H hE hI h
  have hti : (addrOf inTaskTlsIndexLabel, 16) ∈ openReadOnly :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))
  refine ⟨hk.rtPre H (by decide) hSr, ?_, hk.df, fun i hi ↦ ?_, (hR.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ ?_)).tablesAt H hk (by decide) hSr fun t ht ↦ t2 t (List.mem_append_left _ ht),
    hr.rodataSafe H hk, by rw [eps]; exact state_now h, by rw [ering]; exact hnow, (ring_at hE).2, by rw [est]; exact hmap (ofr m0 232, 24) hm1,
    by rw [ewt]; exact hmap (ofr m0 5248, coordinateWeightsBytes) hm2, by rw [eregs]; exact ⟨ring_regions H hE h hS hSr, fun r hr' ↦ ⟨hr.offStack H hk (by decide) hSr hr', ring_ro_apart H hE hI hS hr'⟩⟩,
    by rw [eregs]; exact ring_frame H hE hI h hS hSr, ?_, ?_, fun i hi ↦ ((hR.now H hk ⟨_, hti, inRange_lt' hi⟩).2.1), (hR.off _ hti).1.1, fun i hi ↦ (hR.now H hk ⟨_, hti, inRange_lt' hi⟩).2.2.1⟩
  · rw [hk.rsp, H.sub (by omega)]
    have := H.align
    omega
  · exact ((hr.now H hk ⟨(TranscriptTier.rcAddr, TranscriptTier.rcSize), List.mem_append_right _ List.mem_cons_self, inRange_lt' (rcSize_eq ▸ hi)⟩).1).trans (t1 i hi)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩
  · rw [eargs]
    rintro q ⟨r, hr', hq⟩ ⟨r', hr2, hq'⟩
    rw [List.mem_singleton.mp hr'] at hq
    have hb := body_nat H h hS
    have hq : InRange (rspOf m) 18008 q := hq
    have := (inRange_iff (by omega)).mp hq
    have hsc : scratchRet m0 S q := H.stkR.mpr (by omega)
    rcases List.mem_append.mp hr2 with hr2 | hr2
    · exact Fragment.not_scratchRet_of_offStack H.rt.1 (arg_off hE (ringArgs_sub.subset hr2)).1 hq' hsc
    · exact Fragment.not_scratchRet_of_offStack H.rt.1 (hr.off r' hr2).1 hq' hsc
  · obtain ⟨⟨c, -, u1, u2, -⟩, -⟩ := hnow
    show frameWord m 104 = wordOf m.dmem (off (openRingLoc.ring m) 8) 8 ∧ (reg m .rbx).toNat = wordOf m.dmem (off (openRingLoc.ring m) 16) 8
    rw [ering, usize_word u1, usize_word u2, frameWord_eq h h.ringClaims, h.one]
    exact ⟨rfl, rfl⟩

end

end

end ProverAsm.Whir.Open.Ring

#guard_axioms ProverAsm.Whir.Open.Ring.ring_pre
