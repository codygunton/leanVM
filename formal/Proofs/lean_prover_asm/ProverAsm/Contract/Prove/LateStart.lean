module

public import ProverAsm.Contract.Prove.LateImage
public import ProverAsm.Contract.Prove.HoldCommit
public import ProverAsm.Runtime.FragmentCall

/-!
# What holds of each region that a later stage reads

`RegOk` is what the image's read-only data and the slots of the frame have: data memory that is none of the runtime's,
off the stack, off what a dispatch or the pool's threads use (`Shared`), and in no scratch. `fixed_ok` and `slot_ok`
give it for the image's bytes and for a slot of the frame.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (dispatchStatics threadStatics)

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

variable {msg : List K} {cp : Nat}

/-! ## The two preconditions -/

/-- The static `GLOBAL_PANIC_COUNT` is read by a dispatch. -/
theorem panic_shared {d : DataMem} {q : BitVec 64}
    (hq : InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q) : Shared σ T pool wp cell sc d q :=
  .inl (.inr (.inr (.inr (.inr hq))))

end

end

end ProverAsm.Contract.Prove.EntryImage
