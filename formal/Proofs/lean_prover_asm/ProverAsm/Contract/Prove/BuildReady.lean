module

public import ProverAsm.Contract.Prove.HoldMore
public import ProverAsm.Contract.Prove.ImageConst
public import ProverAsm.Contract.Prove.LateStart
public import ProverAsm.Contract.Prove.LayoutCut

/-!
# The enclosing frame where `layout::build` starts

`FragmentFrame` asks that what a dispatch and the pool's threads use is off the frame, the stack, the runtime's memory
and the scratches, and that a worker's thread can start (`StartReady`). No dispatch gives it at 118, as none ran since
the warm state. `frame_of_warm` proves it from the warm set, which holds these bytes.

**Open: `PoolPlaced`**, on the warm state. `PoolReady` leaves out four facts about addresses, which hold since the
pool was set up: a scratch's line is none of the pool's own blocks; what a worker's start writes is off each
`WORKER_ID`; the other threads' storage is off `TABLES`; and `TABLES`' buffers are none of the pool's blocks and of
the scratches' lines. Its writer is the pool's set-up, and each dispatch keeps it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)

@[expose] public section

/-- **What `PoolReady` does not say of the pool's memory and its threads' storage**, in the memory `d` with the
runtime at `σ`. -/
structure PoolPlaced [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (d : DataMem) : Prop where
  scratch : ∀ q, Shared σ T pool wp cell sc d q → ¬ InRegions (sc.regions T) q
  starts : 2 ≤ T → StartApart σ T sc.tbs
  tables : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRange (addrOf gPowTablesLabel) 56 q
  buffers : ∀ q, InRegions (gPowBlocks d) q → ¬ Shared σ T pool wp cell sc d q ∧ ¬ InRegions (sc.regions T) q

theorem threadSlots_mem : (startVtableLabel, 24, startCallLabel) ∈ proveImageAll.slots ∧
    (handleVtableLabel, 32, handleClosureLabel) ∈ proveImageAll.slots := by decide +kernel

section
variable {cold : Option Nat}
variable [Host] {σ₀ σ σ1 : RtState} {m₀ mx m1 : MachineData} {tb pool wp cell buf : BitVec 64}
  {off n unit T S Sx cap : Nat} {R : BitVec 64 → Prop} {sc : Scratches} {d1 : DataMem} {q : BitVec 64}

theorem WarmBaseAt.pos (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) : 0 < T := W.poolReady.pos

/-- A byte of a static that the warm set has. -/
theorem warm_static {l : Label × Nat} (hl : l ∈ warmStatics) {k : Nat} (hk : k ≤ l.2)
    (hq : InRange (addrOf l.1) k q) : WarmFlat tb T sc q :=
  .inr (.inl ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, Nat.lt_of_lt_of_le hq hk⟩)

/-- **What a dispatch and the pool's threads use is held**, and is what they use at the warm state. -/
theorem shared_held (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 d1) (hq : Shared σ1 T pool wp cell sc d1 q) :
    (warmHold σ₀ tb T pool wp sc m₀.dmem).F q ∧ Shared σ₀ T pool wp cell sc m₀.dmem q := by
  have hP := W.poolReady
  have hthr : σ1.thr = σ₀.thr := h.threads.2
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d1.get? q = m₀.dmem.get? q := fun hT q hx ↦
    h.same q (.inr (.inr ⟨_, (hP.live hT).2.1, .inl ⟨hT, .inr (.inl rfl)⟩, hx⟩))
  have flat : ∀ {q}, WarmFlat tb T sc q → (warmHold σ₀ tb T pool wp sc m₀.dmem).F q := fun hx ↦ .inr (.inl hx)
  have tls : ∀ {i q}, i < T → TlsByte sc i q → (warmHold σ₀ tb T pool wp sc m₀.dmem).F q := fun hi hx ↦
    flat (.inr (.inr (.inr ⟨_, hi, hx⟩)))
  rcases hq with (hx | hx | hx | hx | hx) | (⟨i, hi, ⟨hT, h0, ho, hx⟩ | hx⟩ | ⟨hT, hx⟩)
  · exact ⟨warm_pool hP h (.inl hx), .inl (.inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of harr q).mp hx))⟩
  · exact ⟨flat (warm_static (l := (topologyLabel, 24)) (by simp [warmStatics]) (by decide) hx), .inl (.inr (.inl hx))⟩
  · exact ⟨flat (warm_static (l := (poolLabel, 16)) (by simp [warmStatics]) (by decide) hx),
      .inl (.inr (.inr (.inl hx)))⟩
  · refine ⟨tls W.pos (.inr (.inl ?_)), .inl (.inr (.inr (.inr (.inl hx))))⟩
    rw [← hP.cellEq]
    exact hx
  · exact ⟨flat (warm_static (l := (globalPanicCountLabel, 8)) (by simp [warmStatics]) (Nat.le_refl _) hx),
      .inl (.inr (.inr (.inr (.inr hx))))⟩
  · have hb : ∀ j < workerBytes, d1.get? (wp + BitVec.ofNat 64 (workerBytes * i + j)) =
        m₀.dmem.get? (wp + BitVec.ofNat 64 (workerBytes * i + j)) := fun j hj ↦ harr hT _ (inRange_offset (by
      have := Nat.mul_le_mul_left workerBytes (show i + 1 ≤ T from hi)
      rw [Nat.mul_succ] at this
      omega))
    have ho' : ProverAsm.Runtime.WordAt m₀.dmem (onceAddr wp i) 4 0 := ho.of_agree fun j hj ↦ by
      show m₀.dmem.get? (wp + BitVec.ofNat 64 (workerBytes * i + workerOnce) + BitVec.ofNat 64 j) =
        d1.get? (wp + BitVec.ofNat 64 (workerBytes * i + workerOnce) + BitVec.ofNat 64 j)
      rw [ProverAsm.Runtime.add_ofNat_add, Nat.add_assoc]
      exact (hb _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by decide))).symm
    have ht : threadOf d1 wp i = threadOf m₀.dmem wp i :=
      congrArg (BitVec.ofNat 64) (ProverAsm.Runtime.wordOf_congr fun j hj ↦ by
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact hb j (Nat.lt_of_lt_of_le hj (by decide)))
    rw [ht] at hx
    exact ⟨.inr (.inr ⟨_, ((hP.live hT).2.2.1 i hi ho').1,
      .inl ⟨hT, .inr (.inr (.inl ⟨i, hi, ho', rfl⟩))⟩, hx⟩), .inr (.inl ⟨i, hi, .inl ⟨hT, h0, ho', hx⟩⟩)⟩
  · exact ⟨tls hi (.inr (.inl hx)), .inr (.inl ⟨i, hi, .inr hx⟩)⟩
  · refine ⟨?_, .inr (.inr ⟨hT, ?_⟩)⟩
    · rcases hx with ⟨i, h0, hi, hx | ⟨l, hl, hx⟩⟩ | ⟨l, hl, hx⟩
      · rw [hthr] at hx
        exact .inr (.inr ⟨_, ((hP.live hT).2.2.2 i h0 hi).1,
          .inl ⟨hT, .inr (.inr (.inr ⟨i, h0, hi, rfl⟩))⟩, hx⟩)
      · exact tls hi (.inr (.inr ⟨h0, l, hl, hx⟩))
      · exact flat (warm_static (List.mem_append_right _ hl) (Nat.le_refl _) hx)
    · unfold StartMem at hx ⊢
      rwa [hthr] at hx

/-- **The scratches are held.** -/
theorem regions_held (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hq : InRegions (sc.regions T) q) :
    (warmHold σ₀ tb T pool wp sc m₀.dmem).F q := by
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inr (.inl (.inr (.inr (.inr ⟨i, hi, .inl hx⟩))))
  · obtain rfl := List.mem_singleton.mp hr
    exact .inr (.inr ⟨_, line_live W.poolReady hi hx, .inr (.inl ⟨i, hi, rfl⟩), hx⟩)

theorem threadRo_held (hq : ThreadRo q) : (warmHold σ₀ tb T pool wp sc m₀.dmem).F q :=
  .inr (.inl (.inl (threadRo_fixed hq)))

/-- **A held byte that is data memory at the warm state**: it is data memory now, none of the runtime's, off the stack
that the set is held off, and off the runtime's GOT slots. -/
theorem held_byte (hh : HoleUnmapped m₀.dmem) (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σ mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 d1)
    (hq : (warmHold σ₀ tb T pool wp sc m₀.dmem).F q) (hm : (m₀.dmem.get? q).isSome) :
    (d1.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ scratchRet mx Sx q ∧ GotApart q 1 := by
  refine ⟨by rw [h.same q hq]; exact hm, h.own q hq (hole_isSome hh hm), hx.stack q hq, fun l hl i hi hin ↦ ?_⟩
  have e := BarFix.one hin
  exact hx.got l hl i hi (by rwa [e])

/-- What a dispatch and the pool's threads use is data memory at the warm state. -/
theorem shared_isSome (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (hla : LiveApart σ₀ m₀.dmem)
    (hq : Shared σ₀ T pool wp cell sc m₀.dmem q) : (m₀.dmem.get? q).isSome := by
  have h := warmHold_held W.image hla W.poolReady W.hole
  have hP := W.poolReady
  have static : ∀ {l : Label × Nat} {k : Nat}, l ∈ warmStatics → k ≤ l.2 → InRange (addrOf l.1) k q →
      (m₀.dmem.get? q).isSome := fun hl hk hx ↦
    (warmFlat_off W.image hP (warm_static (tb := tb) (T := T) (sc := sc) hl hk hx)).1
  have tls : ∀ {i}, i < T → TlsByte sc i q → (m₀.dmem.get? q).isSome := fun hi hx ↦
    (warmFlat_off W.image hP (tb := tb) (.inr (.inr (.inr ⟨_, hi, hx⟩)))).1
  rcases hq with (hx | hx | hx | hx | hx) | (⟨i, hi, ⟨hT, h0, ho, hx⟩ | hx⟩ | ⟨hT, hx⟩)
  · obtain ⟨b, hb, hx⟩ := poolMem_live hP hx
    exact live_isSome hla hb hx
  · exact static (l := (topologyLabel, 24)) (by simp [warmStatics]) (by decide) hx
  · exact static (l := (poolLabel, 16)) (by simp [warmStatics]) (by decide) hx
  · refine tls W.pos (.inr (.inl ?_))
    rw [← hP.cellEq]
    exact hx
  · exact static (l := (globalPanicCountLabel, 8)) (by simp [warmStatics]) (Nat.le_refl _) hx
  · exact live_isSome hla ((hP.live hT).2.2.1 i hi ho).1 hx
  · exact tls hi (.inr (.inl hx))
  · rcases hx with ⟨i, h0, hi, hx | ⟨l, hl, hx⟩⟩ | ⟨l, hl, hx⟩
    · exact live_isSome hla ((hP.live hT).2.2.2 i h0 hi).1 hx
    · exact tls hi (.inr (.inr ⟨h0, l, hl, hx⟩))
    · exact static (List.mem_append_right _ hl) (Nat.le_refl _) hx

/-- **What a worker's start only reads** has its words in the image. -/
theorem threadImage_of (h : CallImage proveImageAll σ₀ tb off n unit R buf cap m₀) : ThreadImage m₀.dmem := by
  have h1 := h.file.slot (startVtableLabel, 24, startCallLabel) threadSlots_mem.1
  have h2 := h.file.slot (handleVtableLabel, 32, handleClosureLabel) threadSlots_mem.2
  dsimp only at h1 h2
  unfold ThreadImage
  exact ⟨fun l hl ↦ h.loader.got l (threadSyms_mem l hl), h1, h2, fun l hl ↦ h.loader.tls l (threadIndex_mem l hl)⟩

/-- **The enclosing frame at a state where the warm set is held** (`h`), since the function's entry `mx` with `Sx`
bytes of stack. `hs`: the callees' stack and the frame are bytes of the entry's stack; `hmem`: these are data memory,
none of the runtime's and off the GOT slots; `hlive`: the frame is off the live blocks. -/
theorem frame_of_warm (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (P : PoolPlaced σ₀ T pool wp cell sc m₀.dmem) (hla : LiveApart σ₀ m₀.dmem)
    (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σ mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem)
    (hP : PoolAtStart cold σ1 T pool wp cell sc m1.dmem) (h8 : 8 ≤ (rspOf m1).toNat) (hnw : NoWrap (rspOf m1) 2888)
    (hstk : StackOk m1 S) (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q)
    (hmem : ∀ q, Fragment.InFrag m1 2888 q → (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ GotApart q 1)
    (hlive : StackOffLive σ1 (Fragment.fragBase m1) (2888 + 8)) :
    FragmentFrame σ1 pool wp cell T sc S 2888 [] m1 := by
  have hret : ∀ q, scratchRet m1 S q → scratchRet mx Sx q := fun q hq ↦ hs q (by
    by_contra hn
    exact not_scratchRet_of hstk h8 hnw (fun hx ↦ hn (.inl hx)) (fun hx ↦ hn (.inr hx)) hq)
  have hoff : ∀ q, (warmHold σ₀ tb T pool wp sc m₀.dmem).F q → ¬ scratchRet mx Sx q := hx.stack
  have hstat : ∀ {l : Label × Nat}, l ∈ warmStatics → ∀ k ≤ l.2, NoWrap (addrOf l.1) k := fun hl k hk ↦
    Nat.le_trans (Nat.add_le_add_left hk _) (W.image.link.noWrap _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, warmStatics_prove _ hl, rfl⟩)))
  have hro : ∀ q, ThreadRo q → (m₀.dmem.get? q).isSome := fun q hq ↦ fixedByte_isSome W.image (threadRo_fixed hq)
  refine ⟨h8, hnw, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, fun l hl i hi hin ↦ ?_, fun q hq hr ↦ ?_, hlive⟩
  · have := (hmem _ (inFrag_slot (m := m1) (o := 0) (n := 2888) (Nat.le_refl _) hi)).1
    rwa [show frameAt m1 0 = rspOf m1 from BitVec.add_zero _] at this
  · have hin : Fragment.InFrag m1 2888 (Fragment.fragBase m1 + BitVec.ofNat 64 i) := inRange_offset hi
    exact ⟨(hmem _ hin).2.1, fun hr ↦ hoff _ (regions_held W hr) (hs _ (.inr hin))⟩
  · refine ⟨fun q hq ↦ ?_, hstat (l := (topologyLabel, 24)) (by simp [warmStatics]) _ (by decide),
      hstat (l := (poolLabel, 16)) (by simp [warmStatics]) _ (by decide), fun q hq ↦ ?_, fun hT q hq ↦ ?_, fun hT ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := (hP.pre hq.1).statics q hq
      rintro (hx | hx | hx | hx)
      · exact h1 (.inl hx)
      · exact h1 (.inr (.inl hx))
      · exact h1 (.inr (.inr hx))
      · exact h2 hx
    · obtain ⟨hF, hq0⟩ := shared_held W h hq
      obtain ⟨-, a2, a3, a4⟩ := held_byte W.hole hx h hF (shared_isSome W hla hq0)
      refine ⟨fun hx ↦ a3 (hret q hx), a2, a4, fun ⟨r, hr, hx⟩ ↦ ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact P.scratch q hq0 ⟨r, hr, hx⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact a3 (hs q (.inr hx))
    · have hF := threadRo_held (σ₀ := σ₀) (m₀ := m₀) (tb := tb) (T := T) (pool := pool) (wp := wp) (sc := sc) hq
      obtain ⟨-, a2, a3, a4⟩ := held_byte W.hole hx h hF (hro q hq)
      refine ⟨fun hx ↦ a3 (hret q hx), a2, a4, fun hr ↦ ?_, fun r hr hx ↦ ?_⟩
      · obtain ⟨r, hr, hx⟩ := hr
        obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        have hi := List.mem_range.mp hi
        rcases List.mem_cons.mp hr with rfl | hr
        · exact W.cells i hi q (.inl hx) (threadRo_fixed hq)
        · obtain rfl := List.mem_singleton.mp hr
          exact (warmFlat_off W.image W.poolReady (tb := tb) (.inl (threadRo_fixed hq))).2.2 _
            (line_live W.poolReady hi hx) hx
      · obtain rfl := List.mem_singleton.mp hr
        exact absurd (hs q (.inr hx)) a3
    · refine ⟨fun q hq ↦ ?_, ?_, ?_⟩
      · rcases hq with hq | hq
        · obtain ⟨hF, hq0⟩ := shared_held W h (.inr (.inr ⟨hT, hq⟩))
          exact (held_byte W.hole hx h hF (shared_isSome W hla hq0)).1
        · exact (held_byte W.hole hx h (threadRo_held hq) (hro q hq)).1
      · have := P.starts hT
        unfold StartApart StartMem at this ⊢
        rwa [show σ1.thr = σ₀.thr from h.threads.2]
      · exact ProverAsm.Commit.X64.Keep.threadImage_agree (fun q hq ↦ h.same q (threadRo_held hq))
          (threadImage_of W.image)
  · have := (hmem _ hin).2.2
    exact this l hl i hi (inRange_self (by decide))
  · exact hoff _ (regions_held W hr) (hret q hq)

end

end

#guard_axioms shared_held
#guard_axioms frame_of_warm

end ProverAsm.Contract.Prove.EntryImage
