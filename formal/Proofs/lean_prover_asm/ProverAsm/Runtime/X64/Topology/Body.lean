module

public import ProverAsm.Runtime.X64.Topology.Effect

/-!
# The state between two calls of a function that meets an `Eff`

`Body rt σ0 take W R m0 σ L m`: a function entered at `m0` with the runtime at `σ0`, which took the blocks `take` and
writes `W` besides, is at `m` with the runtime at `σ` and holds the live blocks `L`. `R` is the rest of the live
blocks at the entry, its caller's.

- `Body.start`: the entry.
- `Body.write`: the function's own writes, to `W` or to its blocks.
- `Body.call`: a call that takes some of its blocks and gives others.
- `Body.leak`: it forgets blocks.
- `Body.rtPre`, `Body.callerBytes`, `Body.blk`: a callee's precondition; `Body.stack`: the stack stays mapped.
- `Body.eff`: the return.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

@[expose] public section

/-- **The bytes `W` are the function's to write**: data memory at the entry, not of the runtime or of a block it
took, in no GOT slot of the runtime's. -/
def WrOk [Kraken.Labels] (σ0 : RtState) (take : List Blk) (m0 : MachineData) (W : BitVec 64 → Prop) : Prop :=
  (∀ p, W p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 take m0 p) ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)

/-- **A state of the function's body.** -/
structure Body [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (take : List Blk) (W : BitVec 64 → Prop) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (L : List Blk) (m : MachineData) : Prop where
  kept : KeptOff (Zone σ0 take m0) m0.dmem m.dmem
  at_ : RtAt rt σ m.dmem
  same : SameOutside m0.dmem m.dmem fun p ↦ Zone σ0 take m0 p ∨ W p
  own : ∀ p, σ.own p → Zone σ0 take m0 p
  live : ∃ K, σ.live.Perm (L ++ (K ++ R))
  zone : ∀ p, InBlks L p → Zone σ0 take m0 p
  hole : HoleKept m0 m
  thr : SameThreads σ0 σ
  new : ∀ b ∈ σ.live, b ∈ σ0.live ∨ ∀ p, InRange b.1 b.2 p → Zone σ0 take m0 p

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' j n : Nat} {σ0 σ σ' : RtState} {W G V : BitVec 64 → Prop}
  {take give tk gv L L' R : List Blk} {m0 m m' : MachineData} {a p : BitVec 64}

/-- The entry. -/
theorem Body.start (h : RtPre rt S σ0 m0) (hl : σ0.live.Perm (take ++ R)) : Body rt σ0 take W R m0 σ0 take m0 where
  kept := fun _ _ h ↦ h
  at_ := ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  same := fun _ _ ↦ rfl
  own := fun _ h ↦ .inl h
  live := ⟨[], hl⟩
  zone := fun _ h ↦ .inr (.inr h)
  hole := HoleKept.refl m0
  thr := ⟨rfl, rfl⟩
  new := fun _ h ↦ .inl h

/-- What a callee may find is what the function may. -/
theorem Body.up (h : Body rt σ0 take W R m0 σ L m) (ht : ∀ p, InBlks tk p → InBlks L p) (hz : Zone σ tk m p) :
    Zone σ0 take m0 p := by
  rcases hz with h' | h' | h'
  · exact h.own p h'
  · exact (isNone_of_keptOff h.kept h').elim id fun hn ↦ .inr (.inl hn)
  · exact h.zone p (ht p h')

/-- A live block of the function. -/
theorem Body.mem_live (h : Body rt σ0 take W R m0 σ L m) {b : Blk} (hb : b ∈ L) : b ∈ σ.live :=
  let ⟨_, hK⟩ := h.live
  hK.mem_iff.mpr (List.mem_append_left _ hb)

/-- The bytes of the function's blocks are data memory, not the runtime's. -/
theorem Body.blk_byte (h : Body rt σ0 take W R m0 σ L m) (hp : InBlks L p) :
    (m.dmem.get? p).isSome ∧ ¬ σ.own p := by
  obtain ⟨b, hb, hp⟩ := hp
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  have hl := h.mem_live hb
  exact ⟨(h.at_.2.1.2.2 b hl).1 i hi, h.at_.2.1.1 b hl i hi⟩

/-- **The function's own writes.** -/
theorem Body.write (h : Body rt σ0 take W R m0 σ L m) (hW : WrOk σ0 take m0 W) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem V) (hV : ∀ p, V p → W p ∨ InBlks L p) :
    Body rt σ0 take W R m0 σ L m' := by
  have hown : ∀ p, V p → (m.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ (hV p hp).elim
    (fun hw ↦ ⟨h.kept p (hW.1 p hw).2 (hW.1 p hw).1, fun ho ↦ (hW.1 p hw).2 (h.own p ho)⟩) h.blk_byte
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ V (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hv ↦
    (hV _ hv).elim (hW.2 l hl i hi) fun ⟨b, hb, hin⟩ ↦ h.at_.2.2.2.1 b (h.mem_live hb) l hl i hi hin
  exact {
    kept := fun p hz hp ↦ hk p (h.kept p hz hp)
    at_ := ⟨rt.inv_frame σ _ _ h.at_.1 fun p hp ↦ hs p fun hv ↦ (hown p hv).2 hp, LiveApart.of_kept h.at_.2.1 hk,
      GotSlots.of_sameOutside h.at_.2.2 hs hgot⟩
    same := fun p hp ↦ (hs p fun hv ↦ hp ((hV p hv).elim .inr fun hb ↦ .inl (h.zone p hb))).trans (h.same p hp)
    own := h.own
    live := h.live
    zone := h.zone
    hole := h.hole.trans (HoleKept.of_sameOutside hs fun p hp ↦ (hown p hp).1)
    thr := h.thr
    new := h.new }

/-- A state with the same memory. -/
theorem Body.congr (h : Body rt σ0 take W R m0 σ L m) (hd : m'.dmem = m.dmem) : Body rt σ0 take W R m0 σ L m' where
  kept := by rw [hd]; exact h.kept
  at_ := by rw [hd]; exact h.at_
  same := by rw [hd]; exact h.same
  own := h.own
  live := h.live
  zone := h.zone
  hole := fun p hp hn ↦ by rw [hd]; exact h.hole p hp hn
  thr := h.thr
  new := h.new

/-- **A call** that takes the blocks `tk` of `L` and gives `gv`; it writes what the function may write. -/
theorem Body.call (h : Body rt σ0 take W R m0 σ L m) (e : Eff rt S' σ σ' G tk gv m m') (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p ∨ scratch m S' p → W p ∨ InBlks L p) : Body rt σ0 take W R m0 σ' (gv ++ L') m' := by
  have ht : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  refine ⟨fun p hz hp ↦ e.post.1.2 p (fun h' ↦ hz (h'.elim (h.own p) fun hb ↦ h.zone p (ht p hb))) (h.kept p hz hp),
    ⟨e.post.2.1, e.post.2.2.1, e.post.got⟩, fun p hp ↦ ?_,
    fun p hp ↦ h.up ht (e.own p hp), ?_, fun p ⟨b, hb, hp⟩ ↦ ?_, h.hole.trans e.hole,
    ⟨e.post.threads.1.trans h.thr.1, e.post.threads.2.trans h.thr.2⟩,
    fun b hb ↦ (e.new b hb).elim (h.new b) fun hn ↦ .inr fun p hp ↦ h.up ht (hn p hp)⟩
  · refine (e.post.2.2.2.1 p fun h' ↦ hp ?_).trans (h.same p hp)
    have hgo : G p ∨ scratch m S' p → Zone σ0 take m0 p ∨ W p := fun hg ↦
      (hG p hg).elim .inr fun hb ↦ .inl (h.zone p hb)
    rcases h' with h' | h' | (h' | h') | h'
    · exact .inl (h.own p h')
    · exact hgo (.inr h')
    · exact hgo (.inl h')
    · exact .inl (h.zone p (ht p h'))
    · exact .inl (h.up ht (.inr (.inl h')))
  · obtain ⟨K, hK⟩ := h.live
    have h1 : σ.live.Perm (tk ++ (L' ++ (K ++ R))) := by
      rw [← List.append_assoc]
      exact hK.trans (hL.append_right _)
    obtain ⟨lk, hlk⟩ := e.live _ h1
    refine ⟨lk ++ K, hlk.trans ?_⟩
    rw [List.append_assoc, List.append_assoc]
    exact (List.perm_append_comm_assoc lk L' (K ++ R)).append_left gv
  · rcases List.mem_append.mp hb with hb | hb
    · exact h.up ht (e.fresh b hb p hp)
    · exact h.zone p ⟨b, hL.mem_iff.mpr (List.mem_append_right _ hb), hp⟩

/-- **The function forgets the blocks `tk`**: they stay live and are never touched again. -/
theorem Body.leak (h : Body rt σ0 take W R m0 σ L m) (hL : L.Perm (tk ++ L')) : Body rt σ0 take W R m0 σ L' m where
  kept := h.kept
  at_ := h.at_
  same := h.same
  own := h.own
  live := by
    obtain ⟨K, hK⟩ := h.live
    refine ⟨tk ++ K, (hK.trans (hL.append_right _)).trans ?_⟩
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm_assoc tk L' (K ++ R)
  zone := fun p ⟨b, hb, hp⟩ ↦ h.zone p ⟨b, hL.mem_iff.mpr (List.mem_append_right _ hb), hp⟩
  hole := h.hole
  thr := h.thr
  new := h.new

/-- **The bytes a function writes**: its stack and its out bytes `o`. -/
theorem WrOk.of (h0 : CallOk rt S σ0 take m0) (ho : OutOk σ0 S m0 a n)
    (ht : ∀ i < n, ¬ InBlks take (a + BitVec.ofNat 64 i)) :
    WrOk σ0 take m0 fun p ↦ scratch m0 S p ∨ InRange a n p := by
  obtain ⟨⟨h1, -, -⟩, -, h2⟩ := h0
  have h3 := h1.1.1
  have h4 := h1.1.2.1
  have hs : ∀ p, scratch m0 S p → scratchRet m0 S p := fun p hp ↦ by
    rw [scratch_iff h3] at hp
    rw [scratchRet_iff h3 h4]
    omega
  refine ⟨fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hp with hp | hp
    · exact ⟨stackOk_mapped h1.1 (hs p hp), zone_off_stack h1 h2 (hs p hp)⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      refine ⟨ho.1.1 i hi, fun h ↦ ?_⟩
      rcases h with h | h | h
      · exact (ho.1.2.2 i hi).1 h
      · exact not_isNone_of_isSome (ho.1.1 i hi) h
      · exact ht i hi h
  · rcases hp with hp | hp
    · exact h1.2.2.2.2.2 l hl i hi (hs _ hp)
    · exact ho.2 l hl i hi hp

/-! ## Memory -/

/-- **A word of the caller's through a call** that does not write it. -/
theorem Eff.word (e : Eff rt S' σ σ' G tk gv m m') (h0 : RtPre rt S' σ m) {v : Nat}
    (hc : CallerBytes σ S' m a n) (hG : ∀ i < n, ¬ G (a + BitVec.ofNat 64 i))
    (ht : ∀ i < n, ¬ InBlks tk (a + BitVec.ofNat 64 i)) (hw : WordAt m.dmem a n v) : WordAt m'.dmem a n v :=
  hw.of_agree fun i hi ↦ e.post.2.2.2.1 _ fun h ↦ by
    rcases h with h | h | (h | h) | h
    · exact (hc.2.2 i hi).1 h
    · refine (hc.2.2 i hi).2 ?_
      have h3 := h0.1.1
      have h4 := h0.1.2.1
      rw [scratch_iff h3] at h
      rw [scratchRet_iff h3 h4]
      omega
    · exact hG i hi h
    · exact ht i hi h
    · exact not_isNone_of_isSome (hc.1 i hi) h

/-- A byte the function neither may find nor writes. -/
theorem Body.get_eq (h : Body rt σ0 take W R m0 σ L m) (hz : ¬ Zone σ0 take m0 p) (hw : ¬ W p) :
    m.dmem.get? p = m0.dmem.get? p := h.same p fun h' ↦ h'.elim hz hw

omit [Kraken.Labels] in
/-- A byte of the caller's memory is not in the function's zone. -/
theorem not_zone (hc : CallerBytes σ0 S m0 a n) (ht : ∀ i < n, ¬ InBlks take (a + BitVec.ofNat 64 i)) :
    ∀ i < n, ¬ Zone σ0 take m0 (a + BitVec.ofNat 64 i) := fun i hi h ↦ by
  rcases h with h | h | h
  · exact (hc.2.2 i hi).1 h
  · exact not_isNone_of_isSome (hc.1 i hi) h
  · exact ht i hi h

/-- A word of the caller's memory that the function does not write. -/
theorem Body.word (h : Body rt σ0 take W R m0 σ L m) {v : Nat} (hw : WordAt m0.dmem a n v)
    (hz : ∀ i < n, ¬ Zone σ0 take m0 (a + BitVec.ofNat 64 i)) (hn : ∀ i < n, ¬ W (a + BitVec.ofNat 64 i)) :
    WordAt m.dmem a n v := hw.of_agree fun i hi ↦ h.get_eq (hz i hi) (hn i hi)

/-! ## A callee's entry -/

/-- The function's stack stays data memory. -/
theorem Body.stack (h : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0)
    (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) (p : BitVec 64) (hp : scratchRet m0 S p) :
    (m.dmem.get? p).isSome := h.kept p (zone_off_stack h0 ht hp) (stackOk_mapped h0.1 hp)

/-- **The runtime's precondition at a call**: RSP `j` bytes below the entry's, `S'` bytes of stack left. -/
theorem Body.rtPre (h : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0)
    (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) :
    RtPre rt S' σ m := by
  have h1 := h0.1.1
  have h2 := h0.1.2.1
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  have hdown : ∀ p, scratchRet m S' p → scratchRet m0 S p := fun p hp ↦ scratchRet_down h0.1 hr hj hp
  refine ⟨⟨by omega, by omega, fun i hi ↦ h.stack h0 ht _ (hdown _ ?_)⟩, h.at_.1, h.at_.2.1,
    fun p hp ho ↦ zone_off_stack h0 ht (hdown p hp) (h.own p ho), h.at_.2.2,
    fun l hl i hi hp ↦ h0.2.2.2.2.2 l hl i hi (hdown _ hp)⟩
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **A callee's entry**, with the blocks it takes. -/
theorem Body.callOk (h : Body rt σ0 take W R m0 σ L m) (h0 : CallOk rt S σ0 take m0)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) (h16 : j % 16 = 0) (hd : m.df = false)
    (hL : L.Perm (tk ++ L')) : CallOk rt S' σ tk m := by
  obtain ⟨⟨h1, -, h3⟩, -, h4⟩ := h0
  have h5 := h1.1.1
  refine ⟨⟨h.rtPre h1 h4 hr hj, hd, ?_⟩, ?_, fun p ⟨b, hb, hp⟩ hs ↦ ?_⟩
  · rw [hr, toNat_sub_of_le (by omega)]
    omega
  · obtain ⟨K, hK⟩ := h.live
    exact ⟨L' ++ (K ++ R), by rw [← List.append_assoc]; exact hK.trans (hL.append_right _)⟩
  · exact zone_off_stack h1 h4 (scratchRet_down h1.1 hr hj hs)
      (h.zone p ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩)

/-- **The caller's bytes at a callee's entry.** -/
theorem Body.callerBytes (h : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) (hc : CallerBytes σ0 S m0 a n)
    (ht : ∀ i < n, ¬ InBlks take (a + BitVec.ofNat 64 i)) : CallerBytes σ S' m a n :=
  ⟨fun i hi ↦ h.kept _ (not_zone hc ht i hi) (hc.1 i hi), hc.2.1, fun i hi ↦
    ⟨fun ho ↦ not_zone hc ht i hi (h.own _ ho), fun hs ↦ (hc.2.2 i hi).2 (scratchRet_down h0.1 hr hj hs)⟩⟩

/-- **The bytes of one of the function's blocks at a callee's entry.** -/
theorem Body.blk (h : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0)
    (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S)
    (hb : (a, n) ∈ L) : CallerBytes σ S' m a n := by
  have hl := h.at_.2.1.2.2 _ (h.mem_live hb)
  have hin : ∀ i < n, InBlks L (a + BitVec.ofNat 64 i) := fun i hi ↦ ⟨_, hb, inRange_at hl.2.1 hi⟩
  exact ⟨hl.1, hl.2.1, fun i hi ↦ ⟨(h.blk_byte (hin i hi)).2, fun hs ↦
    zone_off_stack h0 ht (scratchRet_down h0.1 hr hj hs) (h.zone _ (hin i hi))⟩⟩

/-- **Bytes of the function's frame at a callee's entry**: above the callee's return address. -/
theorem Body.frame (h : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0)
    (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S)
    (h1 : (rspOf m0).toNat - j + 8 ≤ a.toNat) (h2 : a.toNat + n ≤ (rspOf m0).toNat + 8) : CallerBytes σ S' m a n := by
  have h3 := h0.1.1
  have h4 := h0.1.2.1
  have hs : ∀ i < n, scratchRet m0 S (a + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h3 h4, toNat_add_of_lt (by omega)]
    omega
  refine ⟨fun i hi ↦ h.stack h0 ht _ (hs i hi), by unfold NoWrap; omega, fun i hi ↦
    ⟨fun ho ↦ zone_off_stack h0 ht (hs i hi) (h.own _ ho), fun hp ↦ ?_⟩⟩
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  rw [scratchRet_iff (by omega) (by omega), hn, toNat_add_of_lt (by omega)] at hp
  omega

/-! ## The return -/

/-- **The function's return**, giving its blocks. -/
theorem Body.eff (h : Body rt σ0 take W R m0 σ L m) (hl : σ0.live.Perm (take ++ R)) (hL : L.Perm give)
    (hW : ∀ p, W p → scratch m0 S p ∨ G p) (hs : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r)
    (hd : m.df = false) : Eff rt S σ0 σ G take give m0 m := by
  refine ⟨⟨⟨hs, fun p hp hm ↦ h.kept p (fun hz ↦ ?_) hm⟩, h.at_.1, h.at_.2.1, fun p hp ↦ h.same p fun h' ↦ hp ?_, fun p hp ↦ ?_, h.at_.2.2, h.thr⟩, h.own,
    fun R' hR ↦ ?_, fun b hb p hp ↦ h.zone p ⟨b, hL.mem_iff.mpr hb, hp⟩, h.hole, hd, h.new⟩
  · rcases hz with h' | h' | h'
    · exact hp (.inl h')
    · exact not_isNone_of_isSome hm h'
    · exact hp (.inr h')
  · rcases h' with (h' | h' | h') | h'
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl (.inr h')))
    · exact (hW p h').elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl (.inl h)))
  · exact (h.own p hp).imp id fun h' ↦ h'.imp id .inr
  · obtain ⟨K, hK⟩ := h.live
    have hRR : R.Perm R' := (List.perm_append_left_iff take).mp (hl.symm.trans hR)
    exact ⟨K, hK.trans ((hL.append_right _).trans ((hRR.append_left K).append_left give))⟩

end

end

end ProverAsm.Runtime.Topo
