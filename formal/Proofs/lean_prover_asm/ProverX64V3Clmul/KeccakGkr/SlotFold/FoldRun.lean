module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldContract
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Call

/-!
# `slot_sumcheck`'s `fold`: its effect on the runtime, from its entry

From its entry `m0` to each later state `d`, `fold` keeps `Run bl d`: a `Frame` from `m0` that
writes the stack below the entry's RSP and `out` (`W`), gives the runtime nothing, and holds the
heap blocks `bl` live, each block's bytes the runtime's or unmapped at the entry (`Born`).

- `Nums`: the precondition's ranges as numbers.
- `Area.not_born`, `stack_not_born`: a range of the precondition, the entry's stack, no block's.
- `Run.keep`: a range of the precondition other than `out` keeps its bytes.
- `Run.step`: a run of the function's own code, or of a callee that writes only there: the stack,
  `out` and the run's blocks.
- `Run.rt`: a runtime call's `RtPost`, its gifts the frame (taken back, not the runtime's after) or
  blocks of the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area)

@[expose] public section

/-- The entries `fold` returns: `64` per pair of slots. -/
abbrev N (tab : List E) : Nat := 64 * (tab.length / 128)

/-- The byte was the runtime's or not data memory at the entry: what an allocation hands out. -/
def Born (σ : RtState) (m0 : MachineData) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m0.dmem.get? p).isNone

/-- The function's outer memory: the runtime's and the callees' stack below the frame. -/
def Out (S : Nat) (σ : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 (S + 400)) S a

/-- The heap the cuts' frames name: what the run's blocks may hold. -/
def HB (σ : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a ↦ Born σ m0 a

/-- The memory the run may write (`FoldPost`'s): the stack below the entry's RSP and `out`. -/
def W (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 (S + 400) p ∨ InRange (reg m0 .rdi) 24 p

/-- **The run so far, to the runtime's state `σc`**: a `Frame` from the entry that writes `W` and gives nothing; the
entry's live blocks of positive size still live, the hole as at the entry. -/
structure RunTo [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (σc : RtState)
    (d : MachineData) : Prop where
  frame : Frame rt σ σc (W S m0) (fun _ ↦ False) m0 d
  live : ∀ b ∈ σ.live, 0 < b.2 → b ∈ σc.live
  hole : HoleKept m0 d

/-- **The run so far**, the blocks `bl` live, born and multiples of `8`, and no other new one live. -/
def Run [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (bl : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  ∃ σc : RtState, RunTo rt S σ m0 σc d ∧ (∀ b ∈ bl, b ∈ σc.live ∧ ∀ p, InRange b.1 b.2 p → Born σ m0 p) ∧
    (∀ b ∈ σc.live, b ∈ σ.live ∨ b ∈ bl) ∧ ∀ b ∈ bl, b.1.toNat % 8 = 0

/-- The precondition's ranges, as numbers: the stack's `S + 400` bytes and the return address
below the entry's RSP; `out`, the table, `c` and the reduction table off it and apart. -/
structure Nums (S : Nat) (m0 : MachineData) (T cp : BitVec 64) (tab : List E) [Kraken.Labels] :
    Prop where
  r0 : S + 400 ≤ (rspOf m0).toNat
  top : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  o : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 ∧ ((reg m0 .rdi).toNat + 24 ≤ (rspOf m0).toNat -
    (S + 400) ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat)
  t : T.toNat + 24 * tab.length ≤ 2 ^ 64 ∧ (T.toNat + 24 * tab.length ≤ (rspOf m0).toNat -
    (S + 400) ∨ (rspOf m0).toNat + 8 ≤ T.toNat)
  c : cp.toNat + 24 ≤ 2 ^ 64 ∧ (cp.toNat + 24 ≤ (rspOf m0).toNat - (S + 400) ∨
    (rspOf m0).toNat + 8 ≤ cp.toNat)
  b : (addrOf SlotFold.nextTable).toNat + 16 ≤ 2 ^ 64 ∧ ((addrOf SlotFold.nextTable).toNat + 16 ≤
    (rspOf m0).toNat - (S + 400) ∨ (rspOf m0).toNat + 8 ≤ (addrOf SlotFold.nextTable).toNat)
  ot : Apart (reg m0 .rdi) 24 T (24 * tab.length)
  oc : Apart (reg m0 .rdi) 24 cp 24
  ob : Apart (reg m0 .rdi) 24 (addrOf SlotFold.nextTable) 16
  tc : Apart T (24 * tab.length) cp 24
  tb : Apart T (24 * tab.length) (addrOf SlotFold.nextTable) 16
  cb : Apart cp 24 (addrOf SlotFold.nextTable) 16

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc σ2 : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 d d' : MachineData}

/-- An `Area` as numbers: not wrapping, off the stack. -/
theorem Area.nums (h0 : S + 400 ≤ (rspOf m0).toNat) {a : BitVec 64} {n : Nat}
    (h : Area S σ m0 a n) : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ (rspOf m0).toNat -
      (S + 400) ∨ (rspOf m0).toNat + 8 ≤ a.toNat) := by
  have hst := h.2.2.1
  unfold Apart at hst
  rw [toNat_sub_of_le h0] at hst
  exact ⟨h.2.1, by omega⟩

theorem _root_.ProverX64V3Clmul.KeccakGkr.SlotFold.FoldPre.nums (hpre : FoldPre rt S σ T cp tab c m0) : Nums S m0 T cp tab := by
  have h0 := hpre.rt.1.1
  have hap := hpre.apart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hap
  obtain ⟨⟨hot, hoc, hob⟩, ⟨htc, htb⟩, hcb⟩ := hap
  exact ⟨h0, hpre.rt.1.2.1, Area.nums h0 hpre.out, Area.nums h0 hpre.tabA, Area.nums h0 hpre.cA,
    Area.nums h0 hpre.tableA, hot, hoc, hob, htc, htb, hcb.1⟩

/-- **A byte of a range of the precondition is no block's.** -/
theorem Area.not_born {a : BitVec 64} {n : Nat} (h : Area S σ m0 a n) {p : BitVec 64}
    (hp : InRange a n p) : ¬ Born σ m0 p := by
  rw [inRange_eq hp]
  rintro (h' | h')
  · exact h.2.2.2.2 _ hp h'
  · exact not_isNone_of_isSome (h.1 _ hp) h'

/-- **A byte of the entry's stack is no block's.** -/
theorem stack_not_born (hpre : FoldPre rt S σ T cp tab c m0) {p : BitVec 64}
    (hp : scratchRet m0 (S + 400) p) : ¬ Born σ m0 p := by
  rintro (h' | h')
  · exact hpre.rt.2.2.2.1 p hp h'
  · have hm := hpre.rt.1.2.2
    unfold scratchRet InRange at hp
    have := hm _ hp
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact not_isNone_of_isSome this h'

/-- The stack below the entry's RSP is in its call's stack. -/
theorem scratchRet_of_scratch (hpre : FoldPre rt S σ T cp tab c m0) {p : BitVec 64}
    (hp : scratch m0 (S + 400) p) : scratchRet m0 (S + 400) p := by
  have h1 := hpre.rt.1.1
  have h2 := hpre.rt.1.2.1
  rw [scratch_iff h1] at hp
  rw [scratchRet_iff h1 h2]
  omega

/-- **A range of the precondition apart from `out`** keeps its bytes along the run. -/
theorem Run.keep (hpre : FoldPre rt S σ T cp tab c m0) {bl : List (BitVec 64 × Nat)}
    (h : Run rt S σ m0 bl d) {a : BitVec 64} {n : Nat} (hA : Area S σ m0 a n)
    (ho : Apart (reg m0 .rdi) 24 a n) {i : Nat} (hi : i < n) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨σc, ⟨hf, -, -⟩, -⟩ := h
  have hn := hpre.nums
  have ha := Area.nums hn.r0 hA
  have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_of_lt (by omega)
  refine hf.get_eq (hA.2.2.2.2 i hi) (fun hw ↦ ?_) id (hA.1 i hi)
  rcases hw with hw | hw
  · rw [scratch_iff hn.r0, hai] at hw
    omega
  · rw [inRange_num rfl hn.o.1, hai] at hw
    unfold Apart at ho
    omega

/-- **Mapped memory that the runtime did not own stays mapped** along the run. -/
theorem Run.mapped {bl : List (BitVec 64 × Nat)} (h : Run rt S σ m0 bl d) {p : BitVec 64} (hm : (m0.dmem.get? p).isSome)
    (ho : ¬ σ.own p) : (d.dmem.get? p).isSome := by
  obtain ⟨σc, ⟨hf, -, -⟩, -⟩ := h
  exact hf.1 p (fun h ↦ h.elim ho id) hm

/-- **A run that writes the stack, `out` and the run's blocks**: from `d` to `d'`, mapped memory
kept and memory changed only in `Wk`, the callee's or the function's own. -/
theorem Run.step (hpre : FoldPre rt S σ T cp tab c m0) {bl : List (BitVec 64 × Nat)}
    (h : Run rt S σ m0 bl d) (hk : Kept d.dmem d'.dmem) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → W S m0 p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) : Run rt S σ m0 bl d' := by
  obtain ⟨σc, ⟨hf, hlv, hh⟩, hb, hnew⟩ := h
  have hrt : RtAt rt σc d.dmem := hf.rtAt
  have hmap : ∀ p, W S m0 p → (m0.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ by
    rcases hp with hp | hp
    · have h1 := stack_not_born hpre (scratchRet_of_scratch hpre hp)
      refine ⟨?_, fun h ↦ h1 (.inl h)⟩
      cases hg : m0.dmem.get? p with
      | none => exact absurd (.inr (by rw [hg]; rfl)) h1
      | some _ => rfl
    · rw [inRange_eq hp]
      exact ⟨hpre.out.1 _ hp, hpre.out.2.2.2.2 _ hp⟩
  have hnot : ∀ p, W S m0 p → ¬ σc.own p := fun p hp ho ↦ by
    rcases hf.2.2.2.2.1 p ho with h' | h' | h'
    · exact (hmap p hp).2 h'
    · exact not_isNone_of_isSome (hmap p hp).1 h'
    · exact h'
  have hgot : ∀ p, W S m0 p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i :=
    fun p hp l hl i hi he ↦ by
      subst he
      rcases hp with hp | hp
      · exact hpre.rt.2.2.2.2.2 l hl i hi (scratchRet_of_scratch hpre hp)
      · exact hpre.out.2.2.2.1 l hl i hi hp
  have hmapd : ∀ p, Wk p → (d.dmem.get? p).isSome := fun p hp ↦ by
    rcases hW p hp with h | ⟨b, hbm, hin⟩
    · exact hf.1 p (fun h' ↦ h'.elim (hmap p h).2 id) (hmap p h).1
    · rw [inRange_eq hin]
      exact (hf.2.2.1.2.2 b (hb b hbm).1).1 _ hin
  have f2 : Frame rt σc σc Wk (fun _ ↦ False) d d' := by
    refine Frame.of_same hrt hk hs (fun p hp ↦ ?_) fun l hl i hi hp ↦ ?_
    · rcases hW p hp with h | ⟨b, hbm, hin⟩
      · exact hnot p h
      · exact (Frame.live_off hf (hb b hbm).1 hin).1
    · rcases hW _ hp with h | ⟨b, hbm, hin⟩
      · exact hgot _ h l hl i hi rfl
      · exact (Frame.live_off hf (hb b hbm).1 hin).2 l hl i hi rfl
  refine ⟨σc, ⟨Frame.drop_w (W' := fun p ↦ ∃ b ∈ bl, InRange b.1 b.2 p)
    ((hf.trans f2).mono (fun p hp ↦ ?_) fun _ h ↦ h.elim id id) fun p ⟨b, hbm, hin⟩ ↦
      (hb b hbm).2 p hin, hlv, hh.trans (HoleKept.of_sameOutside hs hmapd)⟩, hb, hnew⟩
  rcases hp with hp | hp
  · exact .inl hp
  · rcases hW p hp with h | h
    · exact .inl h
    · exact .inr h

/-- Gifts that were the runtime's or unmapped at the entry, or written bytes the runtime does not
own after that are still mapped, need not be named. -/
theorem Frame.drop_g' {W G : BitVec 64 → Prop} (hf : Frame rt σ σc W G m0 d)
    (h : ∀ p, G p → Born σ m0 p ∨ (W p ∧ ¬ σc.own p ∧ (d.dmem.get? p).isSome)) :
    Frame rt σ σc W (fun _ ↦ False) m0 d := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p hp hm ↦ ?_, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · by_cases hg : G p
    · rcases h p hg with (h'' | h'') | ⟨-, -, h''⟩
      · exact absurd (.inl h'') hp
      · exact absurd h'' (not_isNone_of_isSome hm)
      · exact h''
    · exact hk p (fun h' ↦ h'.elim (fun h' ↦ hp (.inl h')) hg) hm
  · rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases h p h' with (h'' | h'') | ⟨h'', -⟩
      · exact .inl h''
      · exact .inr (.inr (.inr h''))
      · exact .inr (.inl h'')
    · exact .inr (.inr (.inr h'))
  · rcases ho p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases h p h' with (h'' | h'') | ⟨-, h'', -⟩
      · exact .inl h''
      · exact .inr (.inl h'')
      · exact absurd hp h''

/-- The stack of a callee of at most `S` bytes below the frame, at a state with RSP the frame's base. -/
theorem scratch_callee (hpre : FoldPre rt S σ T cp tab c m0) {Sc : Nat} (hSc : Sc ≤ S)
    (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 400) {p : BitVec 64} (h : scratch d Sc p) :
    scratch m0 (S + 400) p ∧ InRange (rspOf m0 - BitVec.ofNat 64 (S + 400)) S p := by
  have hT := hpre.rt.1.1
  have hd : (rspOf d).toNat = (rspOf m0).toNat - 400 := by
    rw [hr, toNat_sub_of_le (by omega)]
  have hl := (rspOf m0).isLt
  rw [scratch_iff (by omega), hd] at h
  refine ⟨by rw [scratch_iff hT]; omega, ?_⟩
  rw [inRange_num (toNat_sub_of_le hT) (by omega)]
  omega

/-- **A runtime call** from `d` (RSP the frame's base) to `d'`, its gifts `G`, of which it may release `Gr`: each
gift born, or a byte of `W` the runtime does not own after, still mapped. The blocks `bl'` live after, each one
born; the entry's live blocks still live. -/
theorem Run.ofRt (hpre : FoldPre rt S σ T cp tab c m0) {bl' : List (BitVec 64 × Nat)} {Sc : Nat} (hSc : Sc ≤ S)
    (h : RunTo rt S σ m0 σc d) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 400)
    {G Gr : BitVec 64 → Prop} {σ2 : RtState} (hpost : RtPostRel rt Sc σc σ2 G Gr d d') (hGr : ∀ p, Gr p → G p)
    (hG : ∀ p, G p → Born σ m0 p ∨ (W S m0 p ∧ ¬ σ2.own p ∧ (d'.dmem.get? p).isSome))
    (hbl : ∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p → Born σ m0 p)
    (hlv : ∀ b ∈ σ.live, 0 < b.2 → b ∈ σc.live → b ∈ σ2.live) (hh : HoleKept d d')
    (hnew : ∀ b ∈ σ2.live, b ∈ σ.live ∨ b ∈ bl') (hal : ∀ b ∈ bl', b.1.toNat % 8 = 0) :
    Run rt S σ m0 bl' d' := by
  refine ⟨σ2, ⟨Frame.drop_g' ((h.frame.trans (Frame.of_postRel hpost hGr)).mono (fun p hp ↦ ?_) fun p hp ↦
    hp.elim False.elim id) hG, fun b hb h0 ↦ hlv b hb h0 (h.live b hb h0), h.hole.trans hh⟩, hbl, hnew, hal⟩
  rcases hp with hp | hp
  · exact hp
  · exact .inl (scratch_callee hpre hSc hr hp).1

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
