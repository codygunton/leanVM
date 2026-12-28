module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Posts
public import ProverX64V3Clmul.Pool.FinishCall.AppendCall

/-!
# The witness at `RowSet::append`'s entry: two outputs, two threads

`mEntry` is a machine at `RowSet::append`'s entry after the two passes on the witness's two outputs (`mem 2 2`, `L731`), as `finish` leaves it: `IN_TASK`
cleared, `steps`' header and a new block with the two outputs' lanes, and a new block with the parts' array.

`append_entry_holds`: `AppendCallSite` holds of it, with a ready pool of two threads and two parts of one `XOR` row each. So the premise of `append_start` and
of `AtStart.way` can hold, by the pool's branch and with work to do. This is a STATIC witness of the memory: it does not show that the code can be placed so,
or that a run reaches this state.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts AppendCallSite)

@[expose] public section

attribute [local instance] witLabels

/-! ## The memory -/

/-- `L731`'s memory, `IN_TASK` cleared. -/
def eD1 : DataMem := writeBytes (mem 2 2) 0x10348#64 (fun _ ↦ 0) 1

/-- The bytes of the words `V 0`, `V 1`, …, in order. -/
def dig (V : Nat → Nat) (i : Nat) : UInt8 := UInt8.ofNat (V (i / 8) / 256 ^ (i % 8))

/-- `steps`' header: capacity `2`, the block at `0x58600`, two states. -/
def hdrV (k : Nat) : Nat := if k = 1 then 0x58600 else 2

/-- The parts' array: each output's `RowSet`, offsets and their count. -/
def partV (k : Nat) : Nat :=
  if k % 3 = 0 then (outA 0x30000#64 (k / 3) + 48#64).toNat
  else if k % 3 = 1 then wordOf eD1 (outA 0x30000#64 (k / 3) + 32#64) 8 else wordOf eD1 (outA 0x30000#64 (k / 3) + 40#64) 8

/-- The outputs' lanes, one after the other. -/
def laneB (i : Nat) : UInt8 := (lanesBytes eD1 (F 2).ln (F 2).nl 2).getD i 0

/-- **The memory at the entry.** -/
def eD : DataMem :=
  writeBytes (writeBytes (writeBytes eD1 0x10F00#64 (dig hdrV) 24) 0x58600#64 laneB 400) 0x58800#64 (dig partV) 48

/-- The bytes of the two new blocks, by address. -/
def New (n : Nat) : Prop := (0x58600 ≤ n ∧ n < 0x58790) ∨ (0x58800 ≤ n ∧ n < 0x58830)

/-- **The runtime at the entry**: the two new blocks are handed out. -/
def eSig : RtState where
  own q := (sig 2 2).own q ∧ ¬ New q.toNat
  live := (0x58600#64, 400) :: (0x58800#64, 48) :: blocks 2 2
  tls := tls
  thr := thr
  arg _ := 0#64

/-- **The machine at the entry**: RSP the return slot below `run`'s frame, the `RowSet`, the parts and their count. -/
def mEntry : MachineData where
  regs := { rsp := 0x1FFF8, rdi := 0x10F40, rsi := 0x58800, rdx := 2, rbx := 0x58800 }
  dmem := eD

end

public section

attribute [local instance] witLabels

private theorem two65 : 0 < 2 ∧ 2 ≤ 65 := by decide

theorem dig_word {d : DataMem} {a : BitVec 64} {V : Nat → Nat} {N k : Nat} (h : ∀ i < 8 * N, d.get? (a + BitVec.ofNat 64 i) = some (dig V i))
    (hk : k < N) (hV : V k < 2 ^ 64) : WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 (V k) :=
  wordAt_of_digits hV fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (8 * k + i) (by omega), dig, show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]

theorem eD_parts {i : Nat} (hi : i < 48) : eD.get? (0x58800#64 + BitVec.ofNat 64 i) = some (dig partV i) := by
  have e : (0x58800#64 + BitVec.ofNat 64 i - 0x58800#64).toNat = i := by bv_omega
  rw [eD, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left hi]

theorem eD_steps {i : Nat} (hi : i < 400) : eD.get? (0x58600#64 + BitVec.ofNat 64 i) = some (laneB i) := by
  have e : (0x58600#64 + BitVec.ofNat 64 i - 0x58600#64).toNat = i := by bv_omega
  have e' : ¬ (0x58600#64 + BitVec.ofNat 64 i - 0x58800#64).toNat < 48 := by bv_omega
  rw [eD, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e', get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left hi]

theorem eD_hdr {i : Nat} (hi : i < 24) : eD.get? (0x10F00#64 + BitVec.ofNat 64 i) = some (dig hdrV i) := by
  have e : (0x10F00#64 + BitVec.ofNat 64 i - 0x10F00#64).toNat = i := by bv_omega
  have e1 : ¬ (0x10F00#64 + BitVec.ofNat 64 i - 0x58800#64).toNat < 48 := by bv_omega
  have e2 : ¬ (0x10F00#64 + BitVec.ofNat 64 i - 0x58600#64).toNat < 400 := by bv_omega
  rw [eD, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e1, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e2,
    get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left hi]

/-- Every other byte is as before the call. -/
theorem eD_same1 {q : BitVec 64} (h : ¬ New q.toNat) (h' : ¬ (0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18)) : eD.get? q = eD1.get? q := by
  unfold New at h
  have e1 : ¬ (q - 0x58800#64).toNat < 48 := by bv_omega
  have e2 : ¬ (q - 0x58600#64).toNat < 400 := by bv_omega
  have e3 : ¬ (q - 0x10F00#64).toNat < 24 := by bv_omega
  rw [eD, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e1, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e2,
    get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e3]

theorem eD1_same {q : BitVec 64} (h : q.toNat ≠ 0x10348) : eD1.get? q = (mem 2 2).get? q := by
  have e : ¬ (q - 0x10348#64).toNat < 1 := by bv_omega
  rw [eD1, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e]

theorem eD_same {q : BitVec 64} (h : ¬ New q.toNat) (h' : ¬ (0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18)) (h1 : q.toNat ≠ 0x10348) :
    eD.get? q = (mem 2 2).get? q := (eD_same1 h h').trans (eD1_same h1)

theorem eD1_kept : Kept (mem 2 2) eD1 := kept_writeBytes _ _ _ _

theorem eD_kept : Kept eD1 eD := fun q hq ↦
  kept_writeBytes _ _ _ _ q (kept_writeBytes _ _ _ _ q (kept_writeBytes _ _ _ _ q hq))

theorem eD_mapped {a : BitVec 64} {n : Nat} (h : 0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x60000) : Mapped eD a n := fun i hi ↦ by
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
  exact eD_kept _ (eD1_kept _ (mapped (by omega) (by omega)))

/-! ## The runtime -/

/-- A new block's byte was the runtime's. -/
theorem new_own {q : BitVec 64} (h : New q.toNat) : (sig 2 2).own q := by
  unfold New at h
  refine .inr ⟨by omega, by omega, fun ht ↦ ?_⟩
  unfold Taken at ht
  omega

/-- The places of the blocks that were live before. -/
theorem old_bound {b : BitVec 64 × Nat} (h : b ∈ blocks 2 2) : 0 < b.2 ∧ ((0x58000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x584C0) ∨
    (0x12000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x12430) ∨ (0x30000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x50400)) := by
  obtain ⟨h0, ⟨h1, -, h3⟩ | h2⟩ := block_bound two65 h
  · have := h3 (b.1.toNat + b.2 - 1) (by omega) (by omega)
    unfold Taken at this
    exact ⟨h0, .inl (by omega)⟩
  · exact ⟨h0, .inr h2⟩

theorem eSig_live {b : BitVec 64 × Nat} (h : b ∈ eSig.live) : b = (0x58600#64, 400) ∨ b = (0x58800#64, 48) ∨ b ∈ blocks 2 2 := by
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · exact .inr (List.mem_cons.1 h)

theorem eLiveApart : LiveApart eSig eD := by
  refine ⟨fun b hb i hi ho ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · rcases eSig_live hb with rfl | rfl | hb
    · refine ho.2 (.inl ?_)
      simp only at hi ⊢
      bv_omega
    · refine ho.2 (.inr ?_)
      simp only at hi ⊢
      bv_omega
    · exact (liveApart (L := 2) (s := 2) two65).1 b hb i hi ho.1
  · refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦ ?_, disjoint two65⟩⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact .inl (by decide)
      · have := (old_bound hb).2
        unfold Apart
        simp only [BitVec.toNat_ofNat]
        omega
    · have := (old_bound hb).2
      unfold Apart
      simp only [BitVec.toNat_ofNat]
      omega
  · rcases eSig_live hb with rfl | rfl | hb
    · exact ⟨eD_mapped (by decide), by unfold NoWrap; decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨eD_mapped (by decide), by unfold NoWrap; decide, by decide, by decide, by decide, by decide⟩
    · have h := (liveApart (L := 2) (s := 2) two65).2.2 b hb
      exact ⟨fun i hi ↦ eD_kept _ (eD1_kept _ (h.1 i hi)), h.2⟩

theorem eInv : rt.Inv eSig eD := by
  refine ⟨rfl, rfl, fun i h0 hn ↦ ?_⟩
  obtain rfl : i = 1 := Classical.byContradiction fun h1 ↦ hn (by
    show tls i = 0
    unfold tls; rw [ite_eq_right (by omega), ite_eq_right h1]; rfl)
  have e : eSig.tls 1 + 0x90#64 = 0x10490#64 := rfl
  have et : eSig.thr 1 = 0x12400#64 := rfl
  have hr : ∀ {q : BitVec 64}, InRange 0x10490#64 8 q → 0x10490 ≤ q.toNat ∧ q.toNat < 0x10498 := fun hq ↦ rg (a := 0x10490#64) (n := 8) hq (by decide)
  have hw : WordAt (mem 2 2) 0x10490#64 8 0x12410 := by w_at
  unfold ThreadRec
  rw [e, et]
  refine ⟨fun q hq ↦ ⟨.inl (hr hq), fun h ↦ ?_⟩, 0x12410, hw.of_agree fun i hi ↦ ?_, fun _ ↦ by decide, fun h ↦ absurd h (by decide)⟩
  · have := hr hq
    unfold New at h
    omega
  · have := hr (inRange_ofLt hi)
    exact eD_same (by unfold New; omega) (by omega) (by omega)

theorem eGot : GotSlots eSig eD := by
  obtain ⟨h1, h2, h3⟩ := gotSlots (L := 2) (s := 2) two65
  refine ⟨fun l hl ↦ ⟨(h1 l hl).1.of_agree fun i hi ↦ ?_, (h1 l hl).2.1, fun i hi ho ↦ (h1 l hl).2.2 i hi ho.1⟩, fun b hb ↦ ?_, h3⟩
  · have := gotAddr_add hl hi
    have := gotAddr_toNat hl
    have := (got_labels l hl).2
    exact eD_same (by unfold New; omega) (by omega) (by omega)
  · rcases eSig_live hb with rfl | rfl | hb
    · exact gotApart (by decide) (by decide)
    · exact gotApart (by decide) (by decide)
    · exact h2 b hb

theorem eRt : RtAt rt eSig eD := ⟨eInv, eLiveApart, eGot⟩

/-! ## The call -/

theorem steps_block : (⟨2#64, 0x58600#64⟩ : VecHdr).block 200 = [(0x58600#64, 400)] := by simp [VecHdr.block]

theorem steps_new {q : BitVec 64} (h : InRegions ((⟨2#64, 0x58600#64⟩ : VecHdr).block 200) q) : New q.toNat := by
  rw [steps_block] at h
  obtain ⟨r, hr, hin⟩ := h
  rw [List.mem_singleton] at hr
  subst hr
  exact .inl (rg (a := 0x58600#64) (n := 400) hin (by decide))

theorem part_new {i : Nat} (hi : i < 48) : New (0x58800#64 + BitVec.ofNat 64 i).toNat := .inr (by bv_omega)

/-- `finish`'s memory at the call site, after the steps loop. -/
theorem eSMem : SMem rt (((F 2).C (sig 2 2) (mem 2 2)).at eD1) (((F 2).C (sig 2 2) (mem 2 2)).at eD1).lenE
    (((F 2).C (sig 2 2) (mem 2 2)).at eD1).BE eSig ⟨2#64, 0x58600#64⟩ eD where
  rt := eRt
  own _ hq := .inl hq.1
  live _ hb _ := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  hdr := by
    have h := fun k (hk : k < 3) ↦ dig_word (d := eD) (a := 0x10F00#64) (V := hdrV) (N := 3) (fun i hi ↦ eD_hdr hi) hk
      (by unfold hdrV; split <;> decide)
    have h0 := h 0 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h0
    exact ⟨h0, h 1 (by decide), h 2 (by decide), by decide⟩
  blk b hb := by
    rw [steps_block, List.mem_singleton] at hb
    subst hb
    exact ⟨List.mem_cons_self, eD_mapped (by decide), by unfold NoWrap; decide⟩
  cap63 := by decide
  born _ hq := .inl (new_own (steps_new hq))
  bytes i hi := by
    have hl : i < (lanesBytes eD1 (F 2).ln (F 2).nl 2).length := hi
    have h4 : i < 400 := by
      rw [lanesBytes_length] at hl
      exact hl
    refine (eD_steps h4).trans ?_
    rw [laneB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    rfl
  blen := by
    show (lanesBytes eD1 (F 2).ln (F 2).nl 2).length ≤ _
    rw [lanesBytes_length]
    decide
  kept q _ hq := eD_kept q hq
  same q hq := eD_same1 (fun h ↦ hq (.inl (.inl (new_own h)))) fun h ↦ hq (.inr (.inl (by
    show (q - 0x10F00#64).toNat < 24
    bv_omega)))
  liveIn b hb := by
    rcases eSig_live hb with rfl | rfl | hb
    · refine .inr fun i hi ↦ .inl (new_own (.inl ?_))
      simp only at hi ⊢
      bv_omega
    · exact .inr fun i hi ↦ .inl (new_own (part_new hi))
    · exact .inl hb
  threads := ⟨rfl, rfl⟩
  al := .inr ⟨by decide, by decide⟩

theorem ePMem : PMem rt (((F 2).C (sig 2 2) (mem 2 2)).at eD1) eSig ⟨2#64, 0x58600#64⟩ 0x58800#64 2 eD where
  sm := eSMem
  live := List.mem_cons_of_mem _ List.mem_cons_self
  nw := by unfold NoWrap; decide
  born _ hi := .inl (new_own (part_new hi))
  own _ hi ho := ho.2 (part_new hi)
  notSteps i hi h := by
    obtain ⟨r, hr, hin⟩ := h
    rw [steps_block, List.mem_singleton] at hr
    subst hr
    have hi : i < 48 := hi
    have := rg (a := 0x58600#64) (n := 400) hin (by decide)
    bv_omega
  ok i hi := by
    have h := fun k (hk : k < 6) hV ↦ dig_word (d := eD) (a := 0x58800#64) (V := partV) (N := 6) (fun i hi ↦ eD_parts hi) hk hV
    have e0 : partV (3 * i) = (outA 0x30000#64 i + 48#64).toNat := by
      rw [partV, ite_eq_left (by omega), show 3 * i / 3 = i by omega]
    have e1 : partV (3 * i + 1) = wordOf eD1 (outA 0x30000#64 i + 32#64) 8 := by
      rw [partV, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * i + 1) / 3 = i by omega]
    have e2 : partV (3 * i + 2) = wordOf eD1 (outA 0x30000#64 i + 40#64) 8 := by
      rw [partV, ite_eq_right (by omega), ite_eq_right (by omega), show (3 * i + 2) / 3 = i by omega]
    have h0 := h (3 * i) (by omega) (by rw [e0]; exact BitVec.isLt _)
    have h1 := h (3 * i + 1) (by omega) (by rw [e1]; exact wordOf_lt_pow _ _ 8)
    have h2 := h (3 * i + 2) (by omega) (by rw [e2]; exact wordOf_lt_pow _ _ 8)
    rw [e0, show 8 * (3 * i) = 24 * i by omega] at h0
    rw [e1, show 8 * (3 * i + 1) = 24 * i + 8 by omega] at h1
    rw [e2, show 8 * (3 * i + 2) = 24 * i + 16 by omega] at h2
    exact ⟨h0, h1, h2⟩
  nw8 := by unfold NoWrap; decide

theorem eCallMem : CallMem rt ((F 2).C (sig 2 2) (mem 2 2)) (F 2).rows 0x58800#64 eD1 eSig ⟨2#64, 0x58600#64⟩ eD mEntry where
  rsp := by show (0x1FFF8#64 : BitVec 64) = 0x20000#64 - 8#64; decide
  rdi := rfl
  rsi := rfl
  rdx := rfl
  rbx := rfl
  df := rfl
  sm := eSMem
  parts _ := ePMem
  none h := absurd h (by decide)
  live q hq := by
    rintro ⟨b, hb, hin⟩
    have hs := stk_iff hq
    rcases eSig_live hb with rfl | rfl | hb
    · have := rg (a := 0x58600#64) (n := 400) hin (by decide)
      simp only [BitVec.toNat_ofNat] at this
      omega
    · have := rg (a := 0x58800#64) (n := 48) hin (by decide)
      simp only [BitVec.toNat_ofNat] at this
      omega
    · have h := (old_bound hb).2
      have := rg hin (by omega)
      omega
  kept _ hq := hq
  same _ _ := rfl

theorem eHere : (F 2).Here rt (sig 2 2) (lns 2) (mem 2 2) eD1 eD eSig ⟨2#64, 0x58600#64⟩ 0x58800#64 mEntry where
  after := .of_passes (finPre two65) (fixOut two65) (cntOut two65)
  k1 := eD1_kept
  s1 q hq := eD1_same fun h ↦ hq (by
    rw [it_eq]
    show (q - 0x10348#64).toNat < 1
    bv_omega)
  z1 := by
    rw [it_eq]
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [eD1, get?_writeBytes _ _ _ _ _ (by decide)]
    rfl
  cm := eCallMem

/-- **`AppendCallSite` holds at a state with two threads and two parts**, each of one `XOR` row, for one placement of the labels. -/
theorem append_entry_holds : AppendCallSite rt 336 0 208 ((F 2).callG (mem 2 2) (lns 2) eSig 0x58800#64) mEntry ∧
    2 ≤ ((F 2).callG (mem 2 2) (lns 2) eSig 0x58800#64).T ∧ ((F 2).callG (mem 2 2) (lns 2) eSig 0x58800#64).P = 2 ∧
    ((F 2).callG (mem 2 2) (lns 2) eSig 0x58800#64).nc .xor 0 = 1 :=
  ⟨eHere.callSite (pcs two65), by decide, rfl, rfl⟩

#guard_axioms append_entry_holds

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
