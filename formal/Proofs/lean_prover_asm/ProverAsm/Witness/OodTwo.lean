module

public import ProverAsm.Witness.CommitHost
public import ProverAsm.Commit.X64.Ood.Entry.Geo
public import ProverAsm.Contract.Prove.LateStart
import ProverAsm.Heavy

/-!
# `ood_sample`'s facts at the commitment's start with two threads

`ood_entry_two`: `OodEntry` holds in the state of `CommitTwo.lean`, for each stack of at most `65536` bytes. So one
state has all that the code from 3267 to 3748 asks of memory: `CommitPre`, `KeepTls`, `ImageSource` and `OodEntry`.

The `ProverState` at `960(%rsp)` is 288 zero bytes: a sponge whose state is zero and that waits for no scalar and for no
grind, an empty proof with no block, and no opening.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add bytE)
open ProverAsm.Witness.Commit (zs)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (VecHdr ProverStateAt)
open ProverAsm.Commit.X64.Ood.Entry
open LeanVM.Protocol.KeccakHash (wordBytes)
open LeanVM.Protocol.Compile (Sponge)

@[expose] public section

/-- The sponge whose bytes are zero. -/
def spongeZ : Sponge := ⟨Vector.replicate 25 0, [], none⟩

/-- The image's objects that `ood_sample` reads, as parts. -/
def partsO : List (Label × Nat × Nat) :=
  tabParts oodTables ++ (mleEvalVtables ++ fillEqVtables).map (fun v ↦ (v.1, 0, 48)) ++
    [(ProverAsm.Statement.Keccak.rcLabel, 0, 192)] ++ [(inTaskTlsIndexLabel, 0, 16), (workerIdTlsIndexLabel, 0, 16)]

end

public section

theorem ood_quiet : ∀ l ∈ partsO.map (·.1), ∀ s ∈ busyStatics, s.1 ≠ l := by decide +kernel

theorem ood_parts : ∀ p ∈ partsO, p.1 ∈ proveLabels ∧ p.2.1 + p.2.2 ≤ 0x4000 := fun p hp => by
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        have hs : t.2.length ≤ 0x4000 := prove_fits.tables t (oodTables_mem ht)
        exact ⟨table_label (oodTables_mem ht), by dsimp only; omega⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        exact ⟨slot_label (oodSlots v hv), show 0 + 48 ≤ 0x4000 by decide⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨table_label rc_table, by decide⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨tls_label oodIndex_mem.1, by decide⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨tls_label oodIndex_mem.2, by decide⟩

/-- 240 zero bytes are a state of `spongeZ`. -/
theorem state_zero : ProverAsm.Statement.Transcript.StateBytes (List.replicate 240 0) spongeZ :=
  ⟨by decide, List.replicate 24 0, by decide, by decide +kernel⟩

theorem words_zero : ∀ w ∈ LibcWitness.SetupRun.words, 0x201004E0 ≤ w.1 ∨ w.1 + 8 ≤ 0x201003C0 := by
  decide +kernel

/-- The model's bytes of the `ProverState` are zero. -/
theorem byte_zero {G C : Label → Nat} [Host] {i : Nat} (h1 : 0x201003C0 ≤ i) (h2 : i < 0x201004E0) :
    bytP G C i = 0 := by
  have hf : LibcWitness.SetupRun.words.find? (fun w => w.1 ≤ i && i < w.1 + 8) = none := by
    rw [List.find?_eq_none]
    intro w hw h
    have := words_zero w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  rw [bytP, ite_eq_right (by omega), ite_eq_right (by omega), bytE, ite_eq_right (by omega), ite_eq_right (by omega),
    LibcWitness.SetupRun.byt, ite_eq_right (by omega), ite_eq_right (by omega), hf]

theorem lay_zero : ∀ r ∈ layC, r.1.toNat + r.2 ≤ 0x201003C0 ∨ 0x201004E0 ≤ r.1.toNat := by decide +kernel

section
variable [Host] {G C : Label → Nat} {S : Nat}

theorem ood_image : oodRo = partsO.map partOf := by
  unfold oodRo ProverAsm.Commit.X64.Ood.argRo partsO
  rw [List.map_append, List.map_append, List.map_append, ← tab_parts, ← vt_parts]
  refine congrArg₂ _ (congrArg _ ?_) ?_
  · exact congrArg (fun x => [x]) (Prod.ext (BitVec.add_zero _).symm rfl)
  · exact congrArg₂ (fun x y => [x, y]) (Prod.ext (BitVec.add_zero _).symm rfl) (Prod.ext (BitVec.add_zero _).symm rfl)

/-- A read-only region is in the image's windows. -/
theorem ro_place (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ oodRo) :
    0x1000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x5000000 := by
  rw [ood_image] at hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨h1, h2⟩ := ood_parts p hp
  obtain ⟨e, h3, h4⟩ := part_at hF h1 h2
  dsimp only
  omega

variable [End]

omit [End] in
/-- A byte of a read-only region is none that a dispatch or a worker uses. -/
theorem ro_quiet (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ oodRo) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧ ¬ Busy q := by
  rw [ood_image] at hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨h1, h2⟩ := ood_parts p hp
  have hw := win_of hF h1 h2 hq
  have hl := win_low hF hw
  exact ⟨hl, busy_win (ood_quiet _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hw hl.2⟩

/-- The regions beside the frame: the message, `IN_TASK`'s byte, and the read-only ones. The proof has no block. -/
theorem start_cases {r : BitVec 64 × Nat} (hr : r ∈ startR (scW C) (mC G C) (zs 1024) ⟨0, 0⟩) :
    r = (0x20003000#64, 8192) ∨ r = (itT, 1) ∨ r ∈ oodRo := by
  have hr : r ∈ msgR (mC G C) (zs 1024) :: itR (scW C) :: oodRo := hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl (Prod.ext msg_commit (show 8 * (zs 1024).length = 8192 by
      rw [show (zs 1024).length = 1024 from List.length_replicate]))
  · exact .inr (List.mem_cons.mp hr)

omit [Host] [End] in
theorem msg_area {q : BitVec 64} (h : InRange 0x20003000#64 8192 q) : Area q := by
  have := rgN (A := 0x20003000) (n := 8192) h (by decide)
  unfold Area
  omega

omit [Host] [End] in
theorem frame_byte {q : BitVec 64} (h : InRange 0x20100008#64 2880 q) : Area q := by
  have := rgN (A := 0x20100008) (n := 2880) h (by decide)
  unfold Area
  omega

/-! ## The `ProverState` -/

theorem zero_get (hF : HostFacts G C) {q : BitVec 64} (h1 : 0x201003C0 ≤ q.toNat) (h2 : q.toNat < 0x201004E0) :
    (dT G C esC).get? q = some 0 := by
  have h : (dT G C esC).get? q = (dH G C).get? q := storeAll_off fun e he => by
    have ha := data_commit.area e he
    refine ⟨data_commit.len e he, by omega, ?_⟩
    have := lay_zero (e.1, e.2.1) (show _ ∈ esC.map (fun e ↦ (e.1, e.2.1)) from List.mem_map.mpr ⟨e, he, rfl⟩)
    dsimp only at this
    omega
  have h' : (dW G C).get? q = (dP G C).get? q := by
    have far : ∀ {t n : Nat}, n ≤ 0x4000 → t + 0x4000 ≤ 0x5000000 → t + n ≤ q.toNat := fun _ _ => by omega
    obtain ⟨⟨-, t⟩, ⟨-, p⟩, -⟩ := windows_at hF
    exact dW_off (.inr (by omega)) (.inr (far (by decide) t)) (.inr (far (by decide) p))
  have hq : q.toNat < 0x40001000 := by omega
  exact h.trans ((dH_off (by omega) (by omega)).trans (h'.trans ((dP_get q).trans ((ite_eq_left hq).trans
    (congrArg some (byte_zero h1 h2))))))

theorem zero_bytes (hF : HostFacts G C) {k n : Nat} (h1 : 960 ≤ k) (h2 : k + n ≤ 1248) :
    HoldsAt (dT G C esC) (off 0x20100000#64 k) (List.replicate n 0) := fun i hi => by
  have hi' : i < n := by rwa [List.length_replicate] at hi
  have e : (off 0x20100000#64 k + BitVec.ofNat 64 i).toNat = 0x20100000 + k + i := by
    rw [show off 0x20100000#64 k = BitVec.ofNat 64 (0x20100000 + k) from (BitVec.ofNat_add _ _).symm]
    exact nat_add (by omega)
  rw [zero_get hF (by omega) (by omega), List.getElem_replicate]

theorem zero_word (hF : HostFacts G C) {k : Nat} (h1 : 960 ≤ k) (h2 : k + 8 ≤ 1248) :
    ProverAsm.Runtime.WordAt (dT G C esC) (off 0x20100000#64 k) 8 0 :=
  ProverAsm.Witness.TranscriptTier.wordAt8 (w := 0) (by
    rw [show wordBytes 0 = List.replicate 8 0 by decide +kernel]
    exact zero_bytes hF h1 h2)

theorem ps_two (hF : HostFacts G C) :
    ProverStateAt sT (dT G C esC) (off 0x20100000#64 960) spongeZ [] [] ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩ := by
  have e : ∀ k j, off 0x20100000#64 k + BitVec.ofNat 64 j = off 0x20100000#64 (k + j) := fun k j => by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨_, state_zero, zero_bytes hF (Nat.le_refl _) (by decide)⟩, ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, ?_⟩,
    ⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, rfl, ?_, ?_⟩
  · rw [e]
    exact zero_word hF (by decide) (by decide)
  · rw [e, e]
    exact zero_word hF (by decide) (by decide)
  · rw [e, e]
    exact zero_word hF (by decide) (by decide)
  · exact fun b hb => absurd hb List.not_mem_nil
  · exact fun i hi => absurd hi (Nat.not_lt_zero i)
  · rw [e]
    exact zero_word hF (by decide) (by decide)
  · rw [e, e]
    exact zero_word hF (by decide) (by decide)
  · rw [e, e]
    exact zero_word hF (by decide) (by decide)
  · exact fun b hb => absurd hb List.not_mem_nil
  · exact fun i hi => absurd hi (Nat.not_lt_zero i)
  · show ProverAsm.Statement.TranscriptTier.Disjoint [(off 0x20100000#64 960, 288)]
    refine ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    unfold NoWrap
    decide

/-! ## The regions -/

/-- **The frame** beside the regions of `ood_sample`. -/
theorem ood_frame (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    FragmentFrame sT pE wE cellW 2 (scW C) S 2888 (startR (scW C) (mC G C) (zs 1024) ⟨0, 0⟩) (mC G C) oodRo := by
  have hD := data_commit
  have h := frame_commit (G := G) hF hT hS
  unfold FragmentFrame at h ⊢
  dsimp only at h ⊢
  obtain ⟨f1, f2, f3, f4, ⟨s1, s2, s3, s4, s5, s6⟩, f6, f7, f8⟩ := h
  refine ⟨f1, f2, f3, f4, ⟨s1, s2, s3, fun q hq => ?_, fun h2 q hq => ?_, s6⟩, f6, f7, f8⟩
  · obtain ⟨h1, h2, h3, h4⟩ := s4 q hq
    have hb := busy_at hF hT hD hq
    refine ⟨h1, h2, h3, fun ⟨r, hr, hin⟩ => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h4 ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩
    rcases start_cases hr with rfl | rfl | hr
    · exact free_busy hF (.inl (msg_area hin)) hb
    · obtain rfl : q = itT := byte_one hin
      exact it_used hF hT hD hq
    · exact (ro_quiet hF hr hin).2 hb
  · obtain ⟨h1, h2, h3, h4, h5⟩ := s5 h2 q hq
    obtain ⟨r0, hr0, hin0⟩ := ro_fixed hq
    have hlt := (fixed_off hF hr0 hin0).1
    refine ⟨h1, h2, h3, h4, fun r hr hin => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd (h5 _ List.mem_cons_self hin) List.not_mem_nil
    rcases start_cases hr with rfl | rfl | hr
    · have := msg_area hin
      unfold Area at this
      omega
    · obtain rfl : q = itT := byte_one hin
      have := it_at hT
      omega
    · exact hr

/-- **The regions** off the stack, none of the runtime's, and apart. -/
theorem ood_regs (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    RegionsRo sT (mC G C) S [(0x20100008#64, 2880), (0x20003000#64, 8192), (itT, 1)] oodRo := by
  have hs : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
  have hi := it_at hT
  have ho : ∀ {q : BitVec 64}, sT.own q → 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := fun h => (own_at h).1
  refine ⟨⟨fun r hr => ?_, ?_⟩, fun r hr => ?_, fun t ht r hr => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hs.off (by unfold NoWrap; decide) (by decide),
        fun _ h => free_own hF (.inl (frame_byte (ProverAsm.Runtime.inRange_add h))),
        got_free hF fun q hq => free_got hF (.inl (frame_byte hq))⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hs.off (by unfold NoWrap; decide) (by decide),
        fun _ h => free_own hF (.inl (msg_area (ProverAsm.Runtime.inRange_add h))),
        got_free hF fun q hq => free_got hF (.inl (msg_area hq))⟩
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨hs.off (by unfold NoWrap; dsimp only; omega) (.inr (by dsimp only; omega)), fun i h ho' => ?_,
      got_free hF fun q hq => ?_⟩
    · have e := byte_one (ProverAsm.Runtime.inRange_add (a := itT) h)
      have := ho ho'
      unfold off at this
      rw [e] at this
      omega
    · obtain rfl : q = itT := byte_one hq
      omega
  · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart
        decide
      · obtain rfl := List.mem_singleton.mp hr
        exact .inl (show (0x20100008#64).toNat + 2880 ≤ itT.toNat from Nat.le_trans (by decide) hi.1)
    · obtain rfl := List.mem_singleton.mp hr
      exact .inl (show (0x20003000#64).toNat + 8192 ≤ itT.toNat from Nat.le_trans (by decide) hi.1)
  · have hp := ro_place hF hr
    refine ⟨hs.low_off hp.2, fun i h ho' => ?_, got_free hF fun q hq => ?_⟩
    · have := (ro_quiet hF hr (ProverAsm.Runtime.inRange_add h)).1
      have := ho ho'
      unfold off at this
      omega
    · have := (ro_quiet hF hr hq).1
      omega
  · have hp := ro_place hF ht
    refine .inl (Nat.le_trans hp.2 ?_)
    rcases List.mem_cons.mp hr with rfl | hr
    · decide
    rcases List.mem_cons.mp hr with rfl | hr
    · decide
    obtain rfl := List.mem_singleton.mp hr
    exact Nat.le_trans (by decide) hi.1

/-- **`OodEntry`** with two threads and `S` bytes of stack. -/
theorem ood_entry_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    OodEntry S sT 2 pE wE cellW (scW C) (zs 1024) spongeZ [] ⟨0, 0⟩ 0 (mC G C) := by
  have hD := data_commit
  have hs : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
  exact {
    ps := ps_two hF
    ground := rfl
    tables := hs.tables hF hD rfl fun t ht => oodTables_mem ht
    vtables := fun v hv => vtables_at hF hD oodSlots hv
    worker := index_at hF hD oodIndex_mem.2
    safe := rodata_safe hD fun r hr q hq => by
      have := (ro_quiet hF hr hq).1
      omega
    frame := ood_frame hF hT hS
    regs := by
      have h := ood_regs (G := G) hF hT hS
      rw [show ((0x20003000#64, 8192) : BitVec 64 × Nat) = msgR (mC G C) (zs 1024) from
        Prod.ext msg_commit.symm (show 8192 = 8 * (zs 1024).length by
          rw [show (zs 1024).length = 1024 from List.length_replicate])] at h
      exact h
    scratch := fun q hq ⟨r, hr, hin⟩ => by
      rcases start_cases hr with rfl | rfl | hr
      · exact free_busy hF (.inl (msg_area hin)) (scratch_busy hT hq)
      · obtain rfl : q = itT := byte_one hin
        exact it_scratch hT hq
      · exact (ro_quiet hF hr hin).2 (scratch_busy hT hq)
    inTask := ⟨(index_at hF hD inTask_index).2.2, ProverAsm.Witness.TranscriptTier.wordAt1 (b := 0) fun i hi => by
      obtain rfl : i = 0 := by
        have : i < 1 := hi
        omega
      exact (congrArg _ (BitVec.add_zero itT)).trans (it_clear hF hT hD)⟩ }

end

end

#guard_axioms ood_entry_two

end ProverAsm.Witness.TwoState
