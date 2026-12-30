module

public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverAsm.Runtime.Hole

/-!
# The runtime's state along `hashmap_random_keys`

`Run rt σ σ' W m m'`: a stretch of the code from `m` in the runtime's state `σ` to `m'` in `σ'`, whose writes are in
`W`: what `RtPost` says but for the registers, with nothing given to the runtime (`NoGift`), its live blocks
unchanged, the hole left alone, and `OS_FUNCTIONS` as it was or std's table (`OsStep`). A callee's return is one (`Run.of_post`), a walk is one (`Run.of_writes`), and
stretches chain (`Run.trans`). `Quiet` is a stretch that leaves the runtime's bytes. At a call a `Run` gives the
callee's precondition (`Run.rtPre`), at the function's return the function's `RtPost` (`Run.post`).
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome isNone_of_kept)

@[expose] public section

/-- The callee-saved registers of `m'` are those of `m`. -/
def Regs6 (m m' : MachineData) : Prop := ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r

/-- **A stretch of the code** from `m` in the runtime's state `σ` to `m'` in `σ'`, its writes in `W`. -/
structure Run [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (W : BitVec 64 → Prop) (m m' : MachineData) :
    Prop where
  keptOff : KeptOff σ.own m.dmem m'.dmem
  inv : rt.Inv σ' m'.dmem
  live : LiveApart σ' m'.dmem
  same : SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ W p ∨ (m.dmem.get? p).isNone)
  gift : NoGift σ σ' m
  got : GotSlots σ' m'.dmem
  liveEq : σ'.live = σ.live
  hole : HoleKept m m'
  thr : SameThreads σ σ'
  osf : OsStep m.dmem m'.dmem

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {σ σ' σ1 σ2 : RtState} {W W' G : BitVec 64 → Prop}
  {m m' m0 m1 m2 : MachineData} {S : Nat}

theorem Run.rtAt (h : Run rt σ σ' W m m') : RtAt rt σ' m'.dmem := ⟨h.inv, h.live, h.got⟩

/-- A byte that is not the runtime's stays data memory. -/
theorem Run.kept (h : Run rt σ σ' W m m') (p : BitVec 64) (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p) :
    (m'.dmem.get? p).isSome := h.keptOff p ho hm

/-- What is no data memory after a stretch was the runtime's, or none before it. -/
theorem Run.isNone (h : Run rt σ σ' W m m') {p : BitVec 64} (hn : (m'.dmem.get? p).isNone) :
    σ.own p ∨ (m.dmem.get? p).isNone := by
  by_cases ho : σ.own p
  · exact .inl ho
  · refine .inr (Classical.byContradiction fun hc ↦ ?_)
    have hs : (m.dmem.get? p).isSome := by
      cases hx : m.dmem.get? p with
      | none => rw [hx] at hc; exact absurd rfl hc
      | some _ => rfl
    exact not_isNone_of_isSome (h.keptOff p ho hs) hn

/-- No step. -/
theorem Run.refl (h : RtPre rt S σ m) : Run rt σ σ W m m :=
  ⟨fun _ _ h ↦ h, h.2.1, h.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h.2.2.2.2.1, rfl, HoleKept.refl m, ⟨rfl, rfl⟩, .refl⟩

/-- A callee's return. -/
theorem Run.of_post (h : RtPost rt S σ σ' G m m') (hg : NoGift σ σ' m) (hl : σ'.live = σ.live)
    (hh : HoleKept m m') (hW : ∀ p, scratch m S p ∨ G p → W p) (ho : OsStep m.dmem m'.dmem) : Run rt σ σ' W m m' where
  keptOff := fun p ho hp ↦ h.1.2 p (fun hx ↦ hx.elim ho id) hp
  inv := h.2.1
  live := h.2.2.1
  same := fun p hp ↦ h.2.2.2.1 p fun h' ↦ hp (by
    rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl (hW p (.inl h')))
    · exact .inr (.inl (hW p (.inr h')))
    · exact .inr (.inr h'))
  gift := hg
  got := h.2.2.2.2.2.1
  liveEq := hl
  hole := hh
  thr := h.2.2.2.2.2.2
  osf := ho

/-- The code's own writes, in data memory that is not the runtime's. -/
theorem Run.of_writes (h : RtAt rt σ m.dmem) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p) (hmap : ∀ p, W p → (m.dmem.get? p).isSome)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) (ho : OsStep m.dmem m'.dmem) : Run rt σ σ W m m' where
  keptOff := fun p _ hp ↦ hk p hp
  inv := rt.inv_frame σ _ _ h.1 fun p hp ↦ hw p fun h ↦ hown p h hp
  live := LiveApart.of_kept h.2.1 hk
  same := fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h))
  gift := fun _ hp ↦ .inl hp
  got := GotSlots.of_sameOutside h.2.2 hw hgot
  liveEq := rfl
  hole := HoleKept.of_sameOutside hw hmap
  thr := ⟨rfl, rfl⟩
  osf := ho

theorem Run.trans (h1 : Run rt σ σ1 W m m1) (h2 : Run rt σ1 σ2 W m1 m2) : Run rt σ σ2 W m m2 where
  keptOff := fun p ho hp ↦ h2.keptOff p (fun ho1 ↦ (h1.gift p ho1).elim ho (not_isNone_of_isSome hp))
    (h1.keptOff p ho hp)
  inv := h2.inv
  live := h2.live
  same := fun p hp ↦ (h2.same p fun h ↦ hp (by
    rcases h with h | h | h
    · exact (h1.gift p h).imp id .inr
    · exact .inr (.inl h)
    · exact (h1.isNone h).imp id .inr)).trans (h1.same p hp)
  gift := fun p hp ↦ (h2.gift p hp).elim (h1.gift p) h1.isNone
  got := h2.got
  liveEq := h2.liveEq.trans h1.liveEq
  hole := h1.hole.trans h2.hole
  thr := ⟨h2.thr.1.trans h1.thr.1, h2.thr.2.trans h1.thr.2⟩
  osf := h1.osf.trans h2.osf

theorem Run.mono (h : Run rt σ σ' W m m') (hW : ∀ p, W p → W' p) : Run rt σ σ' W' m m' :=
  { h with same := fun p hp ↦ h.same p fun h' ↦ hp (h'.imp id fun h' ↦ h'.imp (hW p) id) }

/-- A state with the same memory. -/
theorem Run.congr (h : Run rt σ σ' W m m1) (hd : m2.dmem = m1.dmem) : Run rt σ σ' W m m2 where
  keptOff := by rw [hd]; exact h.keptOff
  inv := by rw [hd]; exact h.inv
  live := by rw [hd]; exact h.live
  same := by rw [hd]; exact h.same
  gift := h.gift
  got := by rw [hd]; exact h.got
  liveEq := h.liveEq
  hole := fun p hp hn ↦ by rw [hd]; exact h.hole p hp hn
  thr := h.thr
  osf := by rw [hd]; exact h.osf

/-- A byte of the caller's that the run does not write. -/
theorem Run.get_eq (h : Run rt σ σ' W m m') {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hw : ¬ W p) : m'.dmem.get? p = m.dmem.get? p :=
  h.same p fun h' ↦ h'.elim ho fun h' ↦ h'.elim hw (not_isNone_of_isSome hm)

/-- A byte of the caller's stays the caller's. -/
theorem Run.not_own (h : Run rt σ σ' W m m') {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p) :
    ¬ σ'.own p := fun hp ↦ (h.gift p hp).elim ho (not_isNone_of_isSome hm)

/-- A word of the caller's that the run does not write. -/
theorem Run.word (h : Run rt σ σ' W m m') {a : BitVec 64} {n v : Nat} (hw : WordAt m.dmem a n v)
    (ho : ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)) (hn : ∀ i < n, ¬ W (a + BitVec.ofNat 64 i)) :
    WordAt m'.dmem a n v :=
  hw.of_agree fun i hi ↦ h.get_eq (hw.1 i hi) (ho i hi) (hn i hi)

/-- **The runtime's precondition at a call**: RSP `j` bytes below the entry's, `S'` bytes of stack left. -/
theorem Run.rtPre {j S' : Nat} (h0 : RtPre rt S σ m0) (h : Run rt σ σ' W m0 m)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) : RtPre rt S' σ' m := by
  have h1 := h0.1.1
  have h2 := h0.1.2.1
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  have hb : ∀ i < S' + 8, scratchRet m0 S (rspOf m - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine scratchRet_down h0.1 hr hj ?_
    unfold scratchRet InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  refine ⟨⟨by omega, by omega, fun i hi ↦ h.kept _ (stackOk_mapped h0.1 (hb i hi)) (h0.2.2.2.1 _ (hb i hi))⟩,
    h.inv, h.live, fun p hp ↦ ?_, h.got, fun l hl i hi hp ↦ h0.2.2.2.2.2 l hl i hi (scratchRet_down h0.1 hr hj hp)⟩
  have hp0 := scratchRet_down h0.1 hr hj hp
  exact h.not_own (stackOk_mapped h0.1 hp0) (h0.2.2.2.1 p hp0)

/-- **The function's return**: its writes on its scratch stack and in `G`. -/
theorem Run.post (h : Run rt σ σ' W m m') (hs : Regs6 m m') (hW : ∀ p, W p → scratch m S p ∨ G p) :
    RtPost rt S σ σ' G m m' :=
  ⟨⟨hs, fun p ho hp ↦ h.keptOff p (fun hx ↦ ho (.inl hx)) hp⟩, h.inv, h.live, fun p hp ↦ h.same p fun h' ↦ hp (by
    rcases h' with h' | h' | h'
    · exact .inl h'
    · exact (hW p h').elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h'))), fun p hp ↦ (h.gift p hp).imp id .inl, h.got, h.thr⟩

end

/-- **The runtime's own bytes unchanged**: a stretch with no call into the runtime but one that writes nothing of
it. A bound on the retried results (`Retries`) holds after it. -/
@[expose] def Quiet (σ : RtState) (m m' : MachineData) : Prop := ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p

theorem Quiet.trans {σ : RtState} {m m1 m2 : MachineData} (h1 : Quiet σ m m1) (h2 : Quiet σ m1 m2) : Quiet σ m m2 :=
  fun p hp ↦ (h2 p hp).trans (h1 p hp)

theorem Quiet.of_same {σ : RtState} {m m' : MachineData} {W : BitVec 64 → Prop} (h : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → ¬ σ.own p) : Quiet σ m m' := fun p hp ↦ h p fun hw ↦ hW p hw hp

theorem Quiet.left {rt : Runtime} {R : Retries rt} {σ : RtState} {m m' : MachineData} {n : Nat} (h : Quiet σ m m')
    (hl : R.Left σ m.dmem n) : R.Left σ m'.dmem n := R.frame _ _ _ _ hl h

/-- `errno`'s bytes are the runtime's. -/
theorem Quiet.errno {σ : RtState} {m m' : MachineData} {e : BitVec 64} (h : Quiet σ m m')
    (he : ∀ i < 4, σ.own (e + BitVec.ofNat 64 i)) : wordOf m'.dmem e 4 = wordOf m.dmem e 4 :=
  wordOf_congr fun i hi ↦ h _ (he i hi)

end

end ProverAsm.Runtime.Hrk
