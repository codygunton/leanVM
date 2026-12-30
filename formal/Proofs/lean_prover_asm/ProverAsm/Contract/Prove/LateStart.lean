module

public import ProverAsm.Contract.Prove.BuildFrame
public import ProverAsm.Contract.Prove.LateImage
public import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Heavy

/-!
# `CommitPre` and `OodStart` at 2656, from what holds of each region

`commit_chain` starts at 2656 from `CommitPre … startLoc` and `OodStart`. Their clauses speak of the message, of slots
of
the frame, of the dispatcher's `IN_TASK` byte and of the image's read-only data. `RegOk` is what all of these have: data
memory that is none of the runtime's, off the stack, off what a dispatch or the pool's threads use, and in no scratch.

- `fixed_ok`, `slot_ok`, `LateState.msg_ok`: `RegOk` for the image's bytes, a slot of the frame, and the message;
- `LateState`: the facts at 2656 that the two preconditions need, each with one source;
- `LateState.commitPre`, `LateState.oodStart`: the two preconditions.

One premise is on the linked file and is not in `LinkOk`: `CommitLink`, that the commitment's read-only objects and two
vtables of the pool's threads are pairwise apart, but two tables may share bytes. It is a statement on addresses only.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (dispatchStatics threadStatics OffHeap)
open ProverAsm.Commit.X64.Ood (rcR ks_length leBytes_lane)
open ProverAsm.Commit.X64.Ood.Entry (shared_safe OodStart startLoc locWith frameLive commitConsts commitRo itR msgR
  frameR heldR
  oodRo)
open LeanVM.Parameters

@[expose] public section

/-- What a dispatch reads and what the pool's threads use. -/
abbrev Shared [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem)
    (q : BitVec 64) : Prop :=
  DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q

/-- **A region that the commitment's facts may speak of.** -/
structure RegOk [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m : MachineData) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  noWrap : NoWrap r.1 r.2
  got : GotApart r.1 r.2
  some : ∀ q, InRange r.1 r.2 q → (m.dmem.get? q).isSome
  own : ∀ q, InRange r.1 r.2 q → ¬ σ.own q
  stack : ∀ q, InRange r.1 r.2 q → ¬ scratchRet m S q
  shared : ∀ q, InRange r.1 r.2 q → ¬ Shared σ T pool wp cell sc m.dmem q
  scratch : ∀ q, InRange r.1 r.2 q → ¬ InRegions (sc.regions T) q

/-- The commitment's jobs' vtables, the round constants, and the two vtables that a pool's thread reads at its
start. -/
abbrev linkRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] ++
    [(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)]

/-- **The linked file's part**: `linkRo`'s regions are pairwise apart, and each of the commitment's tables is apart
from them. Two tables may share bytes: the linker merges equal constants. -/
def CommitLink [Kraken.Labels] : Prop :=
  linkRo.Pairwise (fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    ∀ t ∈ ProverAsm.Statement.tableRegions commitTables, ∀ r ∈ linkRo, Apart t.1 t.2 r.1 r.2

/-- All of them pairwise apart is enough. -/
theorem CommitLink.of_pairwise [Kraken.Labels]
    (h : (commitRo ++ [(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2) : CommitLink := by
  simp only [commitRo, commitConsts, List.append_assoc] at h
  unfold CommitLink linkRo
  simp only [List.append_assoc]
  exact (List.pairwise_append.mp h).2

/-- The commitment's read-only regions are apart from the two vtables of a thread's start. -/
theorem CommitLink.thread [Kraken.Labels] (h : CommitLink) {r v : BitVec 64 × Nat} (hr : r ∈ commitRo)
    (hv : v ∈ ([(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat))) :
    Apart r.1 r.2 v.1 v.2 := by
  simp only [commitRo, commitConsts, List.append_assoc] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h.2 r hr v (List.mem_append_right _ hv)
  · exact (List.pairwise_append.mp h.1).2.2 r hr v hv

section
variable {cold : Option Nat}
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σe : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {me m : MachineData} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {r r' : BitVec 64 × Nat}

theorem RegOk.offStack (h : RegOk S σ T pool wp cell sc m r) (hstk : StackOk m S) : OffStack m S r.1 r.2 := by
  refine ⟨h.noWrap, Fragment.apart_of_disjoint h.pos (Nat.succ_pos _) h.noWrap ?_ h.stack⟩
  have h0 := hstk.1
  have h1 := hstk.2.1
  unfold NoWrap
  rw [Fragment.sub_toNat h0]
  omega

theorem RegOk.apart (h : RegOk S σ T pool wp cell sc m r) (h' : RegOk S σ T pool wp cell sc m r')
    (hd : ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q) : Apart r.1 r.2 r'.1 r'.2 :=
  Fragment.apart_of_disjoint h.pos h'.pos h.noWrap h'.noWrap hd

/-! ## The image's bytes -/

omit [Kraken.Labels] in
/-- A byte that is not on the callees' stack and not in the frame with its return slot is off the call's stack. -/
theorem not_scratchRet_of (hstk : StackOk m S) (h8 : 8 ≤ (rspOf m).toNat) (hnw : NoWrap (rspOf m) 2888)
    {q : BitVec 64} (h1 : ¬ scratch m S q) (h2 : ¬ Fragment.InFrag m 2888 q) : ¬ scratchRet m S q := fun hx ↦ by
  have hS := hstk.1
  have e1 := Fragment.sub_toNat (x := rspOf m) (n := S) hS
  have e2 := Fragment.fragBase_toNat (m := m) h8
  unfold NoWrap at hnw
  unfold scratchRet at hx
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
  unfold scratch at h1
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at h1
  unfold Fragment.InFrag at h2
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at h2
  omega

theorem fixed_off_statics (hl : LinkOk proveImageAll) {q : BitVec 64} (hq : FixedByte q) :
    ¬ InRegions (dispatchStatics ++ threadStatics) q := fun ⟨s, hs, hx⟩ ↦ by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨w, hw, h1, h2⟩ := statics_in hs
  refine hl.off r hr w hw q hin ?_
  rw [h1]
  exact Nat.lt_of_lt_of_le hx h2

/-- **What the pool uses is none of the image's fixed bytes.** -/
theorem fixed_not_shared (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hR : HeldTo me S σ T sc m)
    (hP : PoolAtStart cold σ T pool wp cell sc m.dmem) {q : BitVec 64} (hq : FixedByte q) :
    ¬ Shared σ T pool wp cell sc m.dmem q := by
  have hD := fixed_off_dispatch h hR hP hq
  have hst := fixed_off_statics h.link hq
  have hT : 0 < T := hP.pos
  have hstat : ∀ {r : BitVec 64 × Nat}, r ∈ dispatchStatics → ¬ InRange r.1 r.2 q := fun hr hx ↦
    hst ⟨_, List.mem_append_left _ hr, hx⟩
  have hpool : ¬ PoolMem pool wp T m.dmem q := fun hx ↦ hD (.inr (.inr (.inr (.inl (.inl hx)))))
  have hlate : ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q) := fun hx ↦ hD (.inr (.inr (.inr (.inl (.inr hx)))))
  rintro ((hx | hx | hx | hx | hx) | ⟨i, hi, ⟨hT2, h0, hw, hx⟩ | hx⟩ | ⟨hT2, hx⟩)
  · exact hpool hx
  · exact hstat (r := (addrOf topologyLabel, topoBytes)) (by simp) hx
  · exact hstat (r := (addrOf poolLabel, poolStaticBytes)) (by simp) hx
  · exact hR.workers 0 hT q (.inr (.inl (hP.cellEq ▸ hx))) hq
  · exact hstat (r := (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)) (by simp) hx
  · rw [((hP.live hT2).2.2.2 i h0 hi).2.2 hw] at hx
    exact hlate ⟨hT2, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩
  · exact hR.workers i hi q (.inr (.inl hx)) hq
  · exact hlate ⟨hT2, .inl hx⟩

theorem fixed_not_scratch (hR : HeldTo me S σ T sc m) (hP : PoolAtStart cold σ T pool wp cell sc m.dmem) {q : BitVec 64}
    (hq : FixedByte q) : ¬ InRegions (sc.regions T) q := fun ⟨r, hr, hx⟩ ↦ by
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hR.workers i hi q (.inl hx) hq
  · obtain rfl := List.mem_singleton.mp hr
    by_cases h0 : 0 < (sc.lines i).2
    · exact (hR.heap q hq).2 _ ((hP.tls i hi).2.1 h0) hx
    · have : (lineBlock (sc.lines i)).2 = 0 := by
        show lineBytes * (sc.lines i).2 = 0
        rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero]
      unfold InRange at hx
      omega

/-- **A region that the image fixes.** -/
theorem fixed_ok (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hR : HeldTo me S σ T sc m)
    (hP : PoolAtStart cold σ T pool wp cell sc m.dmem) (hstk : StackOk m S) (h8 : 8 ≤ (rspOf m).toNat)
    (hnw : NoWrap (rspOf m) 2888) (hr : r ∈ proveImageAll.fixed)
    (hpos : 0 < r.2) : RegOk S σ T pool wp cell sc m r where
  pos := hpos
  noWrap := h.link.noWrap r (List.mem_append_left _ hr)
  got := h.link.got r (List.mem_append_left _ hr)
  some _ hq := hR.isSome h ⟨r, hr, hq⟩
  own q hq := (hR.heap q ⟨r, hr, hq⟩).1
  stack q hq := not_scratchRet_of hstk h8 hnw (hR.stack q ⟨r, hr, hq⟩).1 (hR.stack q ⟨r, hr, hq⟩).2
  shared _ hq := fixed_not_shared h hR hP ⟨r, hr, hq⟩
  scratch _ hq := fixed_not_scratch hR hP ⟨r, hr, hq⟩

/-- What the program only reads, but the loader's words. -/
theorem commitRo_readOnly (hr : r ∈ commitRo) : r ∈ proveImageAll.readOnly := by
  have ht : ∀ {t : Label × List UInt8}, t ∈ proveImageAll.tables →
      ((Kraken.label! t.1).toBitVec, t.2.length) ∈ proveImageAll.readOnly := fun ht ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
      exact ht (commitTables_mem h)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, vtable_mem (commitVtables_sub v hv), rfl⟩)))
  · obtain rfl := List.mem_singleton.mp hr
    have := ht rc_mem
    rwa [ProverAsm.Commit.X64.Keep.rcBytes_length] at this

theorem commitRo_fixed (hr : r ∈ commitRo) : r ∈ proveImageAll.fixed := List.mem_append_left _ (commitRo_readOnly hr)

omit [Kraken.Labels] in
theorem commitTables_pos : ∀ t ∈ commitTables, 0 < t.2.length := by decide +kernel

omit [Kraken.Labels] in
theorem oodTables_pos : ∀ t ∈ oodTables, 0 < t.2.length := by decide +kernel

theorem commitRo_pos (hr : r ∈ commitRo) : 0 < r.2 := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
      exact commitTables_pos t h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
      exact Nat.succ_pos _
  · obtain rfl := List.mem_singleton.mp hr
    exact show 0 < ProverAsm.Statement.TranscriptTier.rcSize by decide

theorem oodRo_pos (hr : r ∈ (oodRo : List (BitVec 64 × Nat))) : 0 < r.2 := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
        exact oodTables_pos t h
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
        exact Nat.succ_pos _
    · obtain rfl := List.mem_singleton.mp hr
      exact show 0 < ProverAsm.Statement.TranscriptTier.rcSize by decide
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
    exact Nat.succ_pos _

/-- **What the pool's threads only read is in none of the commitment's read-only objects.** -/
theorem threadRo_off (hl : LinkOk proveImageAll) (hc : CommitLink) {q : BitVec 64} (hq : ThreadRo q) :
    ¬ InRegions commitRo q := fun ⟨r, hr, hx⟩ ↦ by
  have hro := commitRo_readOnly hr
  have hnw : NoWrap r.1 r.2 := hl.noWrap r (List.mem_append_left _ (commitRo_fixed hr))
  have hnwf : ∀ {s : BitVec 64 × Nat}, s ∈ proveImageAll.fixed → NoWrap s.1 s.2 := fun hs ↦
    hl.noWrap _ (List.mem_append_left _ hs)
  rcases hq with (⟨l, hl', hq⟩ | hq | hq) | ⟨l, hl', hq⟩
  · exact Fragment.not_apart hnw (hnwf (got_fixed (threadSyms_mem l hl'))) hx hq
      (hl.gotOff r (List.mem_append_left _ hro) l (List.mem_append_left _ (threadSyms_mem l hl')))
  · exact Fragment.not_apart hnw (hnwf (read_fixed threadVtables_mem.1)) hx hq (hc.thread hr List.mem_cons_self)
  · exact Fragment.not_apart hnw (hnwf (read_fixed threadVtables_mem.2)) hx hq
      (hc.thread hr (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact Fragment.not_apart (hnwf (tls_fixed (threadIndex_mem l hl'))) hnw hq hx
      (hl.tlsOff l (threadIndex_mem l hl') r hro)

theorem threadRo_fixed {q : BitVec 64} (hq : ThreadRo q) : FixedByte q := by
  rcases hq with (⟨l, hl, hq⟩ | hq | hq) | ⟨l, hl, hq⟩
  · exact ⟨_, got_fixed (threadSyms_mem l hl), hq⟩
  · exact ⟨_, read_fixed threadVtables_mem.1, hq⟩
  · exact ⟨_, read_fixed threadVtables_mem.2, hq⟩
  · exact ⟨_, tls_fixed (threadIndex_mem l hl), hq⟩

/-! ## Slots of the frame -/

omit [Kraken.Labels] in
theorem slot_num (hnw : NoWrap (rspOf m) 2888) {o k : Nat} (ho : o + k ≤ 2888) (h0 : 0 < k) :
    (frameAt m o).toNat = (rspOf m).toNat + o ∧ NoWrap (frameAt m o) k := by
  unfold NoWrap at hnw ⊢
  have e : (frameAt m o).toNat = (rspOf m).toNat + o := by
    show (rspOf m + BitVec.ofNat 64 o).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨e, by omega⟩

omit [Kraken.Labels] in
/-- Two slots of the frame that do not overlap. -/
theorem slots_apart (hnw : NoWrap (rspOf m) 2888) {o k o' k' : Nat} (ho : o + k ≤ 2888) (ho' : o' + k' ≤ 2888)
    (h0 : 0 < k) (h0' : 0 < k') (hd : o + k ≤ o' ∨ o' + k' ≤ o) : Apart (frameAt m o) k (frameAt m o') k' := by
  unfold Apart
  rw [(slot_num hnw ho h0).1, (slot_num hnw ho' h0').1]
  omega

/-- **A slot of the frame above the callees' return address.** -/
theorem slot_ok (hF : FragmentFrame σ pool wp cell T sc S 2888 [] m) (hstk : StackOk m S) (hS : 8 ≤ S) {o k : Nat}
    (h8 : 8 ≤ o) (ho : o + k ≤ 2888) (h0 : 0 < k) : RegOk S σ T pool wp cell sc m (frameAt m o, k) := by
  have hin : ∀ q, InRange (frameAt m o) k q → Fragment.InFrag m 2888 q := fun q hq ↦ hF.inFrag_slot ho hq
  obtain ⟨e, hw⟩ := slot_num hF.2.1 ho h0
  refine ⟨h0, hw, Fragment.GotApart.sub hF.gotApart hin, fun q hq ↦ hF.isSome hstk hS (hin q hq),
    fun q hq ↦ (hF.byte (hin q hq)).1, fun q hq hx ↦ ?_, fun q hq hx ↦ ?_, fun q hq ↦ (hF.byte (hin q hq)).2⟩
  · have h1 := hstk.1
    have h2 := hstk.2.1
    have e1 := Fragment.sub_toNat h1
    unfold NoWrap at hw
    dsimp only at hq
    rw [NativeRustcX64.Sym.inRange_iff hw] at hq
    unfold scratchRet at hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
    omega
  · exact (hF.sharedApart.2.2.2.1 q hx).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hin q hq⟩

/-! ## The state at 2656 -/

/-- **The facts at 2656** that the commitment and `ood_sample` need, for Prove's entry `me` and the message `msg` in a
buffer of `cp` words:

- `rt` to `image`: the runtime, the pool, the frame and the image's bytes after the build;
- `inTask`, `itOk`: the dispatcher's `IN_TASK` byte is 0, off the frame and in no heap block;
- `live`, `rate`: slots that the code before wrote;
- `sizes` to `block`: the message, from the build's `Witness`;
- `off`: its buffer is off the stack, the pool's memory and the workers' scratches. -/
structure LateState (rt : Runtime) (me : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (cp : Nat) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  eight : 8 ≤ S
  df : m.df = false
  align : (rspOf m).toNat % 16 = 0
  ready : PoolReady σ T pool wp cell sc m.dmem
  frame : FragmentFrame σ pool wp cell T sc S 2888 [] m
  image : HeldTo me S σ T sc m
  hole : HoleUnmapped m.dmem
  inTask : ProverAsm.Runtime.WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
  itOk : RegOk S σ T pool wp cell sc m (itR sc) ∧ ∀ q, InRange (itR sc).1 1 q →
    ¬ Fragment.InFrag m 2888 q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  live : frameWord m 920 = 2 ^ 63 - 8
  rate : 1 ≤ frameWord m 136 ∧ frameWord m 136 ≤ 4
  sizes : CommitSizes msg m
  ks : KsAt m.dmem (proveCommitLoc.msg m) msg
  capLe : msg.length ≤ cp
  block : (proveCommitLoc.msg m, 8 * cp) ∈ σ.live
  off : ∀ q, InRange (proveCommitLoc.msg m) (8 * cp) q →
    ¬ scratchRet m S q ∧ ¬ Shared σ T pool wp cell sc m.dmem q ∧ ¬ InRegions (sc.regions T) q

variable {msg : List K} {cp : Nat}

theorem LateState.msg_block (H : LateState rt me S σ T pool wp cell sc msg cp m) {q : BitVec 64}
    (hq : InRange (proveCommitLoc.msg m) (8 * msg.length) q) : InRange (proveCommitLoc.msg m) (8 * cp) q :=
  Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 H.capLe)

theorem LateState.msg_pos (H : LateState rt me S σ T pool wp cell sc msg cp m) : 0 < msg.length := by
  rw [H.sizes.words]
  exact Nat.mul_pos H.sizes.lanesGe (Nat.two_pow_pos _)

/-- **The message's region.** -/
theorem LateState.msg_ok (H : LateState rt me S σ T pool wp cell sc msg cp m) :
    RegOk S σ T pool wp cell sc m (msgR m msg) where
  pos := Nat.mul_pos (by decide) H.msg_pos
  noWrap := H.ks.1
  got := Fragment.GotApart.sub (H.rt.2.2.2.2.1.2.1 _ H.block) fun _ hq ↦ H.msg_block hq
  some q hq := BarFix.mapped (H.rt.2.2.1.2.2 _ H.block).1 (H.msg_block hq)
  own q hq := by
    obtain ⟨i, hi, rfl⟩ := range_offset (H.msg_block hq)
    exact H.rt.2.2.1.1 _ H.block i hi
  stack q hq := (H.off q (H.msg_block hq)).1
  shared q hq := (H.off q (H.msg_block hq)).2.1
  scratch q hq := (H.off q (H.msg_block hq)).2.2

theorem LateState.msg_frame (H : LateState rt me S σ T pool wp cell sc msg cp m) {q : BitVec 64}
    (hq : InRange (proveCommitLoc.msg m) (8 * msg.length) q) : ¬ Fragment.InFrag m 2888 q := fun hx ↦
  Fragment.not_apart (H.rt.2.2.1.2.2 _ H.block).2.1 H.frame.noWrap (H.msg_block hq) hx
    (H.frame.stackOffLive _ H.block)

theorem LateState.msg_fixed (H : LateState rt me S σ T pool wp cell sc msg cp m) {q : BitVec 64}
    (hq : InRange (proveCommitLoc.msg m) (8 * msg.length) q) : ¬ FixedByte q := fun hx ↦
  (H.image.heap q hx).2 _ H.block (H.msg_block hq)

theorem LateState.fixed (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hr : r ∈ proveImageAll.fixed) (hpos : 0 < r.2) :
    RegOk S σ T pool wp cell sc m r := fixed_ok (cold := none) h H.image H.ready H.rt.1 H.frame.1 H.frame.2.1 hr hpos

/-- The slots of `CommitLoc.results`, and those of `CommitLoc.frame`. -/
def resSlots : List (Nat × Nat) := [(2688, 32), (2792, 48), (2720, 72), (2880, 8), (2840, 40)]

def frmSlots : List (Nat × Nat) :=
  [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8), (240, 40), (296, 8), (320, 72),
    (480, 328), (1264, 40), (1344, 328), (1712, 48)]

omit [Kraken.Labels] in
theorem resSlots_ok : (∀ s ∈ resSlots, 8 ≤ s.1 ∧ s.1 + s.2 ≤ 2888 ∧ 0 < s.2) ∧
    resSlots.Pairwise (fun s s' ↦ s.1 + s.2 ≤ s'.1 ∨ s'.1 + s'.2 ≤ s.1) ∧
    (∀ s ∈ frmSlots, s.1 + s.2 ≤ 2888 ∧ 0 < s.2) ∧
    ∀ s ∈ frmSlots, ∀ s' ∈ resSlots, s.1 + s.2 ≤ s'.1 ∨ s'.1 + s'.2 ≤ s.1 := by decide

omit [Kraken.Labels] in
theorem results_eq : startLoc.results m = resSlots.map fun s ↦ (frameAt m s.1, s.2) := rfl

omit [Kraken.Labels] in
theorem frame_eq : startLoc.frame m = frmSlots.map fun s ↦ (frameAt m s.1, s.2) := rfl

/-- The regions of `CommitPre`: the message, the results, the read-only objects. -/
theorem commitRs_eq : (startLoc.msg m, 8 * msg.length) :: startLoc.results m ++
    ProverAsm.Statement.tableRegions commitTables ++ ProverAsm.Statement.vtableRegions
      (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] =
    (msgR m msg :: startLoc.results m) ++ commitRo := by
  simp only [commitRo, commitConsts, List.append_assoc]
  rfl

theorem LateState.commit_ok (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me)
    (hr : r ∈ (msgR m msg :: startLoc.results m) ++ commitRo) : RegOk S σ T pool wp cell sc m r := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact H.msg_ok
    · rw [results_eq] at hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      obtain ⟨h1, h2, h3⟩ := resSlots_ok.1 s hs
      exact slot_ok H.frame H.rt.1 H.eight h1 h2 h3
  · exact H.fixed h (commitRo_fixed hr) (commitRo_pos hr)

/-- **The commitment's regions are `CommitPre`'s**: the tables may share bytes. -/
theorem LateState.commit_regions (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLink) :
    RegionsRo σ m S ((msgR m msg :: startLoc.results m) ++ ProverAsm.Statement.vtableRegions
      (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)])
      (ProverAsm.Statement.tableRegions commitTables) := by
  have ok := fun {r} hr ↦ H.commit_ok h (r := r) hr
  have hres : ∀ {r}, r ∈ startLoc.results m → ∀ q, InRange r.1 r.2 q → Fragment.InFrag m 2888 q := fun hr q hq ↦ by
    rw [results_eq] at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact H.frame.inFrag_slot (resSlots_ok.1 s hs).2.1 hq
  -- the message and the results are apart from the read-only regions
  have hX : ∀ r ∈ msgR m msg :: startLoc.results m, ∀ r' ∈ commitRo, Apart r.1 r.2 r'.1 r'.2 := fun r hr r' hr' ↦ by
    refine (ok (List.mem_append_left _ hr)).apart (ok (List.mem_append_right _ hr')) fun q hq hx ↦ ?_
    have hf : FixedByte q := ⟨r', commitRo_fixed hr', hx⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact H.msg_fixed hq hf
    · exact (H.image.stack q hf).2 (hres hr q hq)
  have item : ∀ r ∈ (msgR m msg :: startLoc.results m) ++ commitRo, OffStack m S r.1 r.2 ∧
      (∀ i < r.2, ¬ σ.own (Statement.Commit.off r.1 i)) ∧ GotApart r.1 r.2 := fun r hr ↦
    have hk := H.commit_ok h hr
    ⟨hk.offStack H.rt.1, fun i hi ↦ hk.own _ (inRange_offset hi), hk.got⟩
  have hro : ∀ r ∈ ProverAsm.Statement.vtableRegions
      (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)], r ∈ commitRo :=
    fun r hr ↦ by
      simp only [commitRo, commitConsts, List.append_assoc]
      exact List.mem_append_right _ hr
  have htab : ∀ t ∈ ProverAsm.Statement.tableRegions commitTables, t ∈ commitRo := fun t ht ↦
    List.mem_append_left _ (List.mem_append_left _ ht)
  rw [List.append_assoc]
  refine ⟨⟨fun r hr ↦ item r ((List.mem_append.mp hr).elim (List.mem_append_left _) fun hr ↦
    List.mem_append_right _ (hro r hr)), List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩,
    (List.pairwise_append.mp hc.1).1, fun r hr r' hr' ↦ hX r hr r' (hro r' hr')⟩⟩,
    fun t ht ↦ item t (List.mem_append_right _ (htab t ht)), fun t ht r hr ↦ (List.mem_append.mp hr).elim
      (fun hr ↦ ProverAsm.Commit.X64.Apart.symm (hX r hr t (htab t ht)))
      fun hr ↦ hc.2 t ht r (List.mem_append_left _ hr)⟩
  · exact (ok (List.mem_append_left _ List.mem_cons_self)).apart
      (ok (List.mem_append_left _ (List.mem_cons_of_mem _ hr))) fun q hq hx ↦ H.msg_frame hq (hres hr q hx)
  · rw [results_eq]
    refine List.pairwise_map.mpr (resSlots_ok.2.1.imp_of_mem fun {s s'} hs hs' hd ↦ ?_)
    obtain ⟨-, h2, h3⟩ := resSlots_ok.1 s hs
    obtain ⟨-, h2', h3'⟩ := resSlots_ok.1 s' hs'
    exact slots_apart H.frame.2.1 h2 h2' h3 h3' hd

theorem LateState.file (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) : FileAt proveImageAll m.dmem :=
  h.file.of_same fun r hr q hq ↦ H.image.same q ⟨r, hr, hq⟩

/-- The tables of the image at the state. -/
theorem LateState.tables (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) {ts : List (Label × List UInt8)}
    (hts : ∀ t ∈ ts, t ∈ proveImageAll.tables) (hpos : ∀ t ∈ ts, 0 < t.2.length) :
    ProverAsm.Statement.TablesAt m S ts :=
  tablesAt_of H.rt.1 (fun t ht ↦ (H.file h).table t (hts t ht))
    (fun t ht ↦ h.link.noWrap _ (List.mem_append_left _ (table_fixed (hts t ht)))) hpos
    fun t ht ↦ (H.fixed h (table_fixed (hts t ht)) (hpos t ht)).stack

/-- The vtables of the jobs, at the state. -/
theorem LateState.vtables (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) {vs : List (Label × Label)}
    (hs : ∀ v ∈ vs, (v.1, vtableCall, v.2) ∈ proveImageAll.slots)
    (hr : ∀ v ∈ vs, (v.1, vtableCall + 8) ∈ commitVtableReads) : VtablesAt m.dmem vs := fun v hv ↦
  have h1 := (H.file h).slot (v.1, vtableCall, v.2) (hs v hv)
  have h2 := h.link.noWrap (addrOf v.1, vtableCall + 8) (List.mem_append_left _ (read_fixed (vtable_mem (hr v hv))))
  ⟨h1, h2⟩

/-! ## The two preconditions -/

/-- What the threads only read is in none of the regions of `CommitPre`. -/
theorem LateState.commit_ro (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLink) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : ThreadRo q) (hr : r ∈ (msgR m msg :: startLoc.results m) ++ commitRo) (hx : InRange r.1 r.2 q) : False := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact H.msg_fixed hx (threadRo_fixed hq)
    · rw [results_eq] at hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact List.not_mem_nil ((H.frame.sharedApart.2.2.2.2.1 hT q hq).2.2.2.2 _ List.mem_cons_self
        (H.frame.inFrag_slot (resSlots_ok.1 s hs).2.1 hx))
  · exact threadRo_off h.link hc hq ⟨r, hr, hx⟩

theorem LateState.frm_in (H : LateState rt me S σ T pool wp cell sc msg cp m) (hr : r ∈ startLoc.frame m)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : Fragment.InFrag m 2888 q := by
  rw [frame_eq] at hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact H.frame.inFrag_slot (resSlots_ok.2.2.1 s hs).1 hq

theorem LateState.frag_shared (H : LateState rt me S σ T pool wp cell sc msg cp m) {q : BitVec 64}
    (hq : Fragment.InFrag m 2888 q) : ¬ Shared σ T pool wp cell sc m.dmem q := fun hx ↦
  (H.frame.sharedApart.2.2.2.1 q hx).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩

/-- A slot of `CommitLoc.frame` is off the regions of `CommitPre`. -/
theorem LateState.frm_off (H : LateState rt me S σ T pool wp cell sc msg cp m) {q : BitVec 64}
    (hq : InRegions (startLoc.frame m) q) : ¬ InRegions ((msgR m msg :: startLoc.results m) ++ commitRo) q := by
  obtain ⟨r, hr, hx⟩ := hq
  have hf := H.frm_in hr hx
  rintro ⟨r', hr', hx'⟩
  rcases List.mem_append.mp hr' with hr' | hr'
  · rcases List.mem_cons.mp hr' with rfl | hr'
    · exact H.msg_frame hx' hf
    · rw [frame_eq] at hr
      rw [results_eq] at hr'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hr'
      obtain ⟨h1, h2⟩ := resSlots_ok.2.2.1 s hs
      obtain ⟨-, h1', h2'⟩ := resSlots_ok.1 s' hs'
      exact Fragment.not_apart (slot_num H.frame.2.1 h1 h2).2 (slot_num H.frame.2.1 h1' h2').2 hx hx'
        (slots_apart H.frame.2.1 h1 h1' h2 h2' (resSlots_ok.2.2.2 s hs s' hs'))
  · exact (H.image.stack q ⟨r', commitRo_fixed hr', hx'⟩).2 hf

/-- The static `GLOBAL_PANIC_COUNT` is read by a dispatch. -/
theorem panic_shared {d : DataMem} {q : BitVec 64}
    (hq : InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q) : Shared σ T pool wp cell sc d q :=
  .inl (.inr (.inr (.inr (.inr hq))))

omit [Kraken.Labels] in
theorem commitSlots : ∀ v ∈ commitVtables ++ transformVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by
  intro v hv
  have hm : (v.1, vtableCall, v.2) ∈ callSlots commitVtables ∨ (v.1, vtableCall, v.2) ∈ callSlots transformVtables :=
    (List.mem_append.mp hv).imp (fun h ↦ List.mem_map.mpr ⟨v, h, rfl⟩) fun h ↦ List.mem_map.mpr ⟨v, h, rfl⟩
  refine List.mem_append_right _ ?_
  show _ ∈ proveOnlyAll.slots
  unfold proveOnlyAll
  simp only [List.mem_append]
  rcases hm with hm | hm <;> simp only [hm, true_or, or_true]

omit [Kraken.Labels] in
theorem oodSlots : ∀ v ∈ mleEvalVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by
  intro v hv
  have hm : (v.1, vtableCall, v.2) ∈ callSlots mleEvalVtables ∨ (v.1, vtableCall, v.2) ∈ callSlots fillEqVtables :=
    (List.mem_append.mp hv).imp (fun h ↦ List.mem_map.mpr ⟨v, h, rfl⟩) fun h ↦ List.mem_map.mpr ⟨v, h, rfl⟩
  refine List.mem_append_right _ ?_
  show _ ∈ proveOnlyAll.slots
  unfold proveOnlyAll
  simp only [List.mem_append]
  rcases hm with hm | hm <;> simp only [hm, true_or, or_true]

/-- The frame with the regions of `CommitPre` and the slots that the commitment writes. -/
theorem LateState.commit_frame (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLink) :
    FragmentFrame σ pool wp cell T sc S 2888 (((msgR m msg :: startLoc.results m) ++ commitRo) ++
      startLoc.frame m) m := by
  refine frame_with H.frame (fun q hq ⟨r, hr, hx⟩ ↦ ?_) fun hT q hq r hr hx ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact (H.commit_ok h hr).shared q hx hq
    · exact H.frag_shared (H.frm_in hr hx) hq
  · rcases List.mem_append.mp hr with hr | hr
    · exact (H.commit_ro h hc hT hq hr hx).elim
    · exact absurd ((H.frame.sharedApart.2.2.2.2.1 hT q hq).2.2.2.2 _ List.mem_cons_self (H.frm_in hr hx))
        List.not_mem_nil

/-- `GLOBAL_PANIC_COUNT` is off the stack and the commitment's regions. -/
theorem LateState.panic (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) :
    PanicFree S (((msgR m msg :: startLoc.results m) ++ commitRo) ++ startLoc.frame m ++ sc.regions T) m := by
  have hpnw : NoWrap ProverAsm.Statement.TranscriptTier.panicCountAddr 8 := by
    obtain ⟨w, hw, h1, h2⟩ := statics_in (List.mem_append_left threadStatics
      (show (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) ∈ dispatchStatics by simp))
    have := h.link.noWrap w (List.mem_append_right _ hw)
    unfold NoWrap at this ⊢
    rw [h1] at this
    exact Nat.le_trans (Nat.add_le_add_left h2 _) this
  refine ⟨⟨hpnw, Fragment.apart_of_disjoint (by decide) (Nat.succ_pos _) hpnw ?_ fun q hq hx ↦
      (H.frame.sharedApart.2.2.2.1 q (panic_shared (sc := sc) (σ := σ) hq)).1 hx⟩,
    fun q ⟨r, hr, hx⟩ ⟨r', hr', hx'⟩ ↦ ?_⟩
  · have h0 := H.rt.1.1
    have h1 := H.rt.1.2.1
    unfold NoWrap
    rw [Fragment.sub_toNat h0]
    omega
  · obtain rfl := List.mem_singleton.mp hr
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact (H.commit_ok h hr').shared q hx' (panic_shared hx)
      · exact H.frag_shared (H.frm_in hr' hx') (panic_shared hx)
    · exact (H.frame.sharedApart.2.2.2.1 q (panic_shared (sc := sc) (σ := σ) hx)).2.2.2
        ⟨r', List.mem_append_left _ hr', hx'⟩

/-- The commitment's constants and `GLOBAL_PANIC_COUNT` are none of the runtime's or the pool's. -/
theorem LateState.safe (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) :
    ProverAsm.Statement.RodataSafe σ pool wp T m.dmem (commitConsts ++
      [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), rcR]) := by
  have hsafe : ∀ {r}, r ∈ commitRo → Mapped m.dmem r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
      ¬ PoolMem pool wp T m.dmem (r.1 + BitVec.ofNat 64 i) := fun hr ↦
    have hk := H.commit_ok h (List.mem_append_right _ hr)
    ⟨fun i hi ↦ hk.some _ (inRange_offset hi), fun i hi ↦ ⟨hk.own _ (inRange_offset hi), fun hp ↦
      hk.shared _ (inRange_offset hi) (.inl (.inl hp))⟩⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hsafe (List.mem_append_left _ hr)
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · exact (shared_safe H.ready H.frame (panic_shared (inRange_offset hi))).1.1
      · have hs := inRange_offset (a := ProverAsm.Statement.TranscriptTier.panicCountAddr) hi
        exact ⟨(H.frame.sharedApart.2.2.2.1 _ (panic_shared (sc := sc) (σ := σ) hs)).2.1, fun hp ↦
          H.frame.sharedApart.1 _ hp (.inr (.inr (.inr hs)))⟩
    · exact hsafe (List.mem_append_right _ hr)

/-- **`CommitPre` at 2656.** -/
theorem LateState.commitPre (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLink)
    (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    CommitPre rt S σ T pool wp cell sc startLoc msg m := by
  obtain ⟨⟨z1, z2, z3, z4, z5⟩, z6⟩ := H.sizes.clauses H.rate.1 H.rate.2
  have e := commitRs_eq (m := m) (msg := msg)
  have hF := H.commit_frame h hc
  have hpan := H.panic h
  have hreg := H.commit_regions h hc
  have hfa : RegionsApart (startLoc.frame m) ((msgR m msg :: startLoc.results m) ++ commitRo) := fun q hq ↦ H.frm_off hq
  have hscr : ProverAsm.Statement.Commit.X64.ScratchPre T sc
      (((msgR m msg :: startLoc.results m) ++ commitRo) ++ startLoc.frame m) := fun q hq ⟨r, hr, hx⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · exact (H.commit_ok h hr).scratch q hx hq
    · exact (H.frame.byte (H.frm_in hr hx)).2 hq
  have hfm : ∀ r ∈ startLoc.frame m, Mapped m.dmem r.1 r.2 := fun r hr i hi ↦
    H.frame.isSome H.rt.1 H.eight (H.frm_in hr (inRange_offset hi))
  have hrm : ∀ r ∈ startLoc.results m, Mapped m.dmem r.1 r.2 := fun r hr i hi ↦
    (H.commit_ok h (List.mem_append_left _ (List.mem_cons_of_mem _ hr))).some _ (inRange_offset hi)
  have hcl := (H.file h).slot (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) claim_mem
  have hrc := ((H.file h).table _ rc_mem).1
  rw [← e] at hF hpan hfa hscr
  exact ⟨H.df, H.align, hF, H.rt, H.ready, ⟨H.live, z6⟩, H.tables h (fun t ht ↦ commitTables_mem ht) commitTables_pos,
    H.vtables h commitSlots commitVtables_sub, ⟨hcl, hw⟩, hrc, H.ks, z1, z2, z3, z4, z5, hreg, hrm, hfm, hfa, hscr,
    hpan, H.safe h, H.hole⟩

/-- The `IN_TASK` byte is none that the image fixes. -/
theorem it_fixed (h : CallImage proveImageAll σe tb off n unit R buf cap me) (ht : sc.tbs 0 = tb) {q : BitVec 64}
    (hq : InRange (itR sc).1 1 q) : ¬ FixedByte q := fun ⟨r, hr, hx⟩ ↦
  h.held.cellsOff r (List.mem_append_left _ hr) (tb + addrOf inTaskDtpoffLabel, 1)
    (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩) q hx (ht ▸ hq)

/-- **`OodStart` at 2656.** -/
theorem LateState.oodStart (H : LateState rt me S σ T pool wp cell sc msg cp m)
    (h : CallImage proveImageAll σe tb off n unit R buf cap me) (ht : sc.tbs 0 = tb) :
    OodStart S σ T pool wp cell sc msg m := by
  have hro : ∀ {r}, r ∈ (oodRo : List (BitVec 64 × Nat)) → r ∈ proveImageAll.fixed := fun hr ↦
    lateRo_fixed (List.mem_append_right _ hr)
  have ok : ∀ {r}, r ∈ (oodRo : List (BitVec 64 × Nat)) → RegOk S σ T pool wp cell sc m r := fun hr ↦
    H.fixed h (hro hr) (oodRo_pos hr)
  have hfr : RegOk S σ T pool wp cell sc m (frameR m) :=
    slot_ok H.frame H.rt.1 H.eight (by decide) (by decide) (by decide)
  have hfrI : ∀ q, InRange (frameAt m 8) 2880 q → Fragment.InFrag m 2888 q := fun q hq ↦
    H.frame.inFrag_slot (o := 8) (n := 2880) (by decide) hq
  have hidx : ∀ {l : Label}, l ∈ proveImageAll.tls → ProverAsm.Statement.TlsIndexAt m.dmem (addrOf l) := fun {l} hl ↦ by
    have hs := fun q (hq : InRange (addrOf l) 16 q) ↦ H.image.same q ⟨_, tls_fixed hl, hq⟩
    refine ⟨fun i hi ↦ H.image.isSome h ⟨_, tls_fixed hl, inRange_offset hi⟩,
      h.link.noWrap _ (List.mem_append_left _ (tls_fixed hl)), (h.loader.tls l hl).of_agree fun i hi ↦ ?_⟩
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact hs _ (inRange_offset (by omega))
  have held : ∀ {r}, r ∈ heldR sc m msg → RegOk S σ T pool wp cell sc m r := fun hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact H.msg_ok
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact H.itOk.1
      · exact ok hr
  have reg : ∀ {r}, RegOk S σ T pool wp cell sc m r → OffStack m S r.1 r.2 ∧
      (∀ i < r.2, ¬ σ.own (Statement.Commit.off r.1 i)) ∧ GotApart r.1 r.2 := fun hk ↦
    ⟨hk.offStack H.rt.1, fun i hi ↦ hk.own _ (inRange_offset hi), hk.got⟩
  exact {
    tables := H.tables h (fun t ht ↦ oodTables_mem ht) oodTables_pos
    vtables := H.vtables h oodSlots oodVtables_sub
    worker := hidx oodIndex_mem.2
    safe := fun r hr ↦ ⟨fun i hi ↦ (ok hr).some _ (inRange_offset hi), fun i hi ↦
      ⟨(ok hr).own _ (inRange_offset hi), fun hp ↦ (ok hr).shared _ (inRange_offset hi) (.inl (.inl hp))⟩⟩
    frame := frame_with H.frame (fun q hq ⟨r, hr, hx⟩ ↦ (held hr).shared q hx hq) fun hT q hq r hr hx ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact absurd (threadRo_fixed hq) (H.msg_fixed hx)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd (threadRo_fixed hq) (it_fixed h ht hx)
        · exact hr
    regs := by
      refine ⟨⟨fun r hr ↦ ?_, ?_⟩, fun t ht' ↦ reg (ok ht'), fun t ht' r hr ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact reg hfr
        · exact reg H.msg_ok
        · exact reg H.itOk.1
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          false_implies, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨hfr.apart H.msg_ok fun q hq hx ↦ H.msg_frame hx (hfrI q hq),
          hfr.apart H.itOk.1 fun q hq hx ↦ (H.itOk.2 q hx).1 (hfrI q hq)⟩,
          H.msg_ok.apart H.itOk.1 fun q hq hx ↦ (H.itOk.2 q hx).2 _ H.block (H.msg_block hq)⟩
      · have hf : ∀ q, InRange t.1 t.2 q → FixedByte q := fun q hq ↦ ⟨t, hro ht', hq⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact (ok ht').apart hfr fun q hq hx ↦ (H.image.stack q (hf q hq)).2 (hfrI q hx)
        · exact (ok ht').apart H.msg_ok fun q hq hx ↦ H.msg_fixed hx (hf q hq)
        · exact (ok ht').apart H.itOk.1 fun q hq hx ↦ it_fixed h ht hx (hf q hq)
    scratch := fun q hq ⟨r, hr, hx⟩ ↦ (held hr).scratch q hx hq
    inTask := ⟨(hidx oodIndex_mem.1).2.2, H.inTask⟩
    consts := fun r hr ↦ by
      have hr' : r ∈ commitRo := List.mem_append_left _ hr
      exact (H.fixed h (commitRo_fixed hr') (commitRo_pos hr')).apart hfr fun q hq hx ↦
        (H.image.stack q ⟨r, commitRo_fixed hr', hq⟩).2 (hfrI q hx)
    claim := fun q hq ↦ by
      have hk := H.fixed h (slot_fixed claim_mem) (show 0 < 8 by decide)
      exact ⟨hk.own q hq, hk.stack q hq, (H.image.stack q ⟨_, slot_fixed claim_mem, hq⟩).2⟩ }

end

end

#guard_axioms threadRo_off
#guard_axioms LateState.commit_regions
#guard_axioms LateState.commitPre
#guard_axioms LateState.oodStart

end ProverAsm.Contract.Prove.EntryImage
