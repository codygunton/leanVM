module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Pre
import all ProverAsm.Runtime.Sites.Cpu

/-!
# The witness of `RowSet::append`'s call after both passes: the passes

`m1` is the memory when the fixups have joined (`L608`): each output's fixup is added to its row's first count (`4 + 3`
and `6 + 4`). `m2` is the memory when the count pass has joined (`L731`): the run's count `5` and the outputs' `2` and `3`
have become `10`, `5` and `7`; the buffer with the outputs' counts' addresses, and its words in the frame, are there.

`fixOut`, `cntOut`: both passes' posts hold of them. `rows_after`: in the rows that `RowSet::append` then writes, the
first count is `7` and `10` (a fixup's word), and `bytecode_read` is `1 + 5` and `2 + 7` (a count's word).
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.Witness (store get?_store_in get?_store_out isSome_store_iff wordAt_store_self wordAt_store_other)
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts rowVal)

@[expose] public section

attribute [local instance] witLabels

/-! ## The fixups -/

/-- The memory when the fixups have joined. -/
def m1 : DataMem := segFix F.fx 1 (segFix F.fx 0 mem)

theorem segFix0 (d : DataMem) : segFix F.fx 0 d = rmw32 0x11708#64 3 d := rfl
theorem segFix1 (d : DataMem) : segFix F.fx 1 d = rmw32 0x11748#64 4 d := rfl

theorem fix_in {a q : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) (h : a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n) :
    InRange a n q := (ProverX64V3Clmul.Runtime.inRange_iff hn).2 h

theorem rmw_out {a q : BitVec 64} {δ : Nat} {d : DataMem} (hn : a.toNat + 4 ≤ 2 ^ 64)
    (h : ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + 4)) : (rmw32 a δ d).get? q = d.get? q := by
  rw [get?_rmw32, ite_eq_right fun h' ↦ h (rg h' hn)]

theorem rmw_kept {a : BitVec 64} {δ : Nat} {d : DataMem} : Kept d (rmw32 a δ d) := fun q hq ↦ by
  rw [get?_rmw32]
  split
  · rfl
  · exact hq

/-- The fixups write the rows' first counts. -/
theorem m1_out {q : BitVec 64} (h0 : ¬ (0x11708 ≤ q.toNat ∧ q.toNat < 0x1170C))
    (h1 : ¬ (0x11748 ≤ q.toNat ∧ q.toNat < 0x1174C)) : m1.get? q = mem.get? q := by
  unfold m1
  rw [segFix1, segFix0, rmw_out (a := 0x11748#64) (by decide) h1, rmw_out (a := 0x11708#64) (by decide) h0]

theorem m1_kept : Kept mem m1 := fun q hq ↦ by
  unfold m1
  rw [segFix1, segFix0]
  exact rmw_kept q (rmw_kept q hq)

/-- A word that a read-modify-write leaves. -/
theorem rmw_word {a : BitVec 64} {δ v : Nat} {d : DataMem} (h : WordAt d a 4 v) (hv : v + δ < 256 ^ 4) :
    WordAt (rmw32 a δ d) a 4 (v + δ) := wordAt_of_digits hv fun i hi ↦ by
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
  rw [get?_rmw32, ite_eq_left (by unfold InRange; omega), e, h.2]
  rfl

theorem fix0 : WordAt m1 0x11708#64 4 7 := by
  have h : WordAt mem 0x11708#64 4 4 := by w_at
  have h7 : WordAt (rmw32 0x11708#64 3 mem) 0x11708#64 4 7 := rmw_word h (by decide)
  refine h7.of_agree fun i hi ↦ ?_
  unfold m1
  rw [segFix1, segFix0, rmw_out (by decide) (by simp only [BitVec.toNat_ofNat]; bv_omega)]

theorem fix1 : WordAt m1 0x11748#64 4 10 := by
  have h : WordAt mem 0x11748#64 4 6 := by w_at
  have h' : WordAt (segFix F.fx 0 mem) 0x11748#64 4 6 := h.of_agree fun i hi ↦ by
    rw [segFix0, rmw_out (by decide) (by simp only [BitVec.toNat_ofNat]; bv_omega)]
  have h10 : WordAt (rmw32 0x11748#64 4 (segFix F.fx 0 mem)) 0x11748#64 4 10 := rmw_word h' (by decide)
  unfold m1
  rw [segFix1]
  exact h10

theorem like1 : Like σ m1 where
  low _ _ hp := m1_out (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h)))
  map q hq := m1_kept q (m_low hq.1 hq.2)
  tlsEq := rfl
  thrEq := rfl
  cur := like.cur
  own := like.own
  live := like.live
  apart := like.apart
  free := like.free

/-- The pool's words are as at `L567` in a memory like it. -/
theorem idle {s : RtState} {d : DataMem} (h : Like s d) : PoolIdle 0x12000#64 0x12300#64 2 d :=
  (PoolIdle.of_pre (it := F.it) poolPre).of_agree fun i hi ↦ by
    unfold poolBytes at hi
    exact h.low _ (by bv_omega) (by unfold PassAt; bv_omega)

/-- The workers' array and its pointer are off the passes' words. -/
theorem pool_agree {s : RtState} {d : DataMem} (h : Like s d) {q : BitVec 64}
    (hq : InRange (0x12000#64 + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange 0x12300#64 (workerBytes * 2) q) :
    d.get? q = mem.get? q := by
  have : 0x12000 ≤ q.toNat ∧ q.toNat < 0x12330 := by
    rcases hq with hq | hq
    · have := rg (a := 0x12240#64) (n := 8) hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega
    · have := rg (a := 0x12300#64) (n := 48) hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  exact h.low q (by omega) (by unfold PassAt; omega)

theorem reach1 : RtReach 2 0x12000#64 0x12300#64 σ lines mem σ lines m1 where
  kept := fun q _ hq ↦ m1_kept q hq
  own _ h := .inl h
  newLines _ _ _ h := absurd h no_line
  newLive _ hb hn := absurd hb hn
  keep _ hb _ := hb
  threads := ⟨rfl, rfl⟩
  pool _ := ⟨.write m1_kept (by unfold NoWrap; decide) fun _ hq ↦ pool_agree like1 hq, idle like1⟩

/-- **The fixups' post holds** of `m1`. -/
theorem fixOut : F.FixOut rt σ lines m1 where
  reach := reach1
  rt := like1.rtAt
  tls := like1.tlsScratch
  frame o ho i hi := m1_out (by revert o; decide +revert) (by revert o; decide +revert)
  bytes q _ := by
    have hs := rmws_confined (fun q ↦ 0x11748 ≤ q.toNat ∧ q.toNat < 0x1174C) (F.fx 1) fun x hx p hp ↦ by
      rw [show F.fx 1 = [(0x11748#64, 4)] from rfl, List.mem_singleton] at hx
      subst hx
      exact rg (a := 0x11748#64) (n := 4) hp (by decide)
    refine ⟨fun k hk hq ↦ ?_, fun hn ↦ ?_⟩
    · rcases two hk with rfl | rfl
      · have := seg_iff hk hq
        unfold m1
        rw [segFix1, rmw_out (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]
        rfl
      · have := seg_iff hk hq
        refine hs.2 (segFix F.fx 0 mem) mem (fun p hp ↦ ?_) q (by omega)
        rw [segFix0, rmw_out (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]
    · refine m1_out (fun h ↦ hn 0 (by decide) ⟨_, List.mem_singleton_self _, fix_in (a := 0x11708#64) (by decide) h⟩)
        fun h ↦ hn 1 (by decide) ⟨_, List.mem_singleton_self _, fix_in (a := 0x11748#64) (by decide) h⟩

/-! ## The counts -/

/-- The memory when the count pass has joined. -/
def m2 : DataMem :=
  store (store (store (store (store (store (store m1 0x10E00#64 10 4) 0x11500#64 5 4) 0x11540#64 7 4) 0x20210#64 2 8)
    0x20218#64 0x13000 8) 0x13000#64 0x11500 8) 0x13008#64 0x11540 8

/-- The bytes that change between the passes: the counts, the buffer's words in the frame, the buffer. -/
def CntAt (n : Nat) : Prop :=
  (0x10E00 ≤ n ∧ n < 0x10E04) ∨ (0x11500 ≤ n ∧ n < 0x11504) ∨ (0x11540 ≤ n ∧ n < 0x11544) ∨
    (0x20210 ≤ n ∧ n < 0x20220) ∨ (0x13000 ≤ n ∧ n < 0x13010)

theorem m2_out {q : BitVec 64} (h : ¬ CntAt q.toNat) : m2.get? q = m1.get? q := by
  unfold CntAt at h
  unfold m2
  rw [get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
    get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
    get?_store_out (by decide) (by bv_omega), get?_store_out (by decide) (by bv_omega),
    get?_store_out (by decide) (by bv_omega)]

theorem m2_kept : Kept m1 m2 := fun q hq ↦ by
  unfold m2
  simp only [isSome_store_iff (show 8 ≤ 2 ^ 64 by decide), isSome_store_iff (show 4 ≤ 2 ^ 64 by decide)]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))

/-- A store of `m2` at `b` elsewhere than the word at `a`. -/
local macro "skip" : tactic => `(tactic| refine wordAt_store_other (by decide) (by intro i hi; bv_omega) ?_)

theorem cnt0 : WordAt m2 0x10E00#64 4 10 := by
  unfold m2; skip; skip; skip; skip; skip; skip
  exact wordAt_store_self _ _ (by decide) (by decide)
theorem cnt1 : WordAt m2 0x11500#64 4 5 := by
  unfold m2; skip; skip; skip; skip; skip
  exact wordAt_store_self _ _ (by decide) (by decide)
theorem cnt2 : WordAt m2 0x11540#64 4 7 := by
  unfold m2; skip; skip; skip; skip
  exact wordAt_store_self _ _ (by decide) (by decide)
theorem frm0 : WordAt m2 0x20210#64 8 2 := by
  unfold m2; skip; skip; skip
  exact wordAt_store_self _ _ (by decide) (by decide)
theorem frm1 : WordAt m2 0x20218#64 8 0x13000 := by
  unfold m2; skip; skip
  exact wordAt_store_self _ _ (by decide) (by decide)

/-- A word of `mem` that no pass writes, in `m1`. -/
theorem old1 {a : BitVec 64} {n v : Nat} (h : WordAt mem a n v) (h0 : a.toNat + n ≤ 2 ^ 64)
    (ha : a.toNat + n ≤ 0x11708 ∨ (0x1170C ≤ a.toNat ∧ a.toNat + n ≤ 0x11748) ∨ 0x1174C ≤ a.toNat) : WordAt m1 a n v :=
  h.of_agree fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
    exact m1_out (by omega) (by omega)

/-- **The serial counts**: `5, 2, 3` give `10, 5, 7`. -/
theorem serial : slotNew F.tot F.seg 2 0 m1 = [10, 5, 7] := by
  have h0 : WordAt m1 0x10E00#64 4 5 := old1 (by w_at) (by decide) (by decide)
  have h1 : WordAt m1 0x11500#64 4 2 := old1 (by w_at) (by decide) (by decide)
  have h2 : WordAt m1 0x11540#64 4 3 := old1 (by w_at) (by decide) (by decide)
  have e : countSlotVals F.tot F.seg 2 0 m1 = (5, [2, 3]) := by
    unfold countSlotVals
    rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, count0, count1, count2, h0.2, h1.2,
      h2.2]
  unfold slotNew
  rw [e]
  simp [scanCounts]

theorem like2 : Like σ2 m2 where
  low q hq hp := by
    rw [m2_out (by unfold CntAt; unfold PassAt at hp; omega)]
    exact like1.low q hq hp
  map q hq := m2_kept q (like1.map q hq)
  tlsEq := rfl
  thrEq := rfl
  cur _ h := .inl h
  own _ h := h.imp_right fun h ↦ ⟨by omega, h.2⟩
  live := by decide
  apart := by unfold LiveDisjoint σ2 blocks Apart; decide
  free b hb q hq ho := by
    have ho : _ ∨ _ := ho
    rcases List.mem_cons.1 hb with rfl | hb
    · have := rg hq (by decide)
      simp only [BitVec.toNat_ofNat] at this
      omega
    · have := live_iff ⟨b, hb, hq⟩
      omega

theorem reach2 : RtReach 2 0x12000#64 0x12300#64 σ lines m1 σ2 lines m2 where
  kept := fun q _ hq ↦ m2_kept q hq
  own _ h := .inl (h.imp_right fun h ↦ ⟨by omega, h.2⟩)
  newLines _ _ _ h := absurd h no_line
  newLive b hb hn q hq := by
    rcases List.mem_cons.1 hb with rfl | hb
    · have := rg hq (by decide)
      simp only [BitVec.toNat_ofNat] at this
      exact .inl (.inr (by omega))
    · exact absurd hb hn
  keep _ hb _ := List.mem_cons_of_mem _ hb
  threads := ⟨rfl, rfl⟩
  pool _ := ⟨.of_agree (fun q _ hq ↦ m2_kept q hq) (fun q h ↦ .inl (.inl (h.imp_right fun h ↦ ⟨by omega, h.2⟩)))
    (fun _ _ _ h ↦ absurd h no_line) ⟨rfl, rfl⟩ (by unfold NoWrap; decide) fun q hq ↦
      (pool_agree like2 hq).trans (pool_agree like1 hq).symm, idle like2⟩

/-- The count pass's words are the ones that `slotReg` names. -/
theorem slot_of {q : BitVec 64} (h : (0x10E00 ≤ q.toNat ∧ q.toNat < 0x10E04) ∨ (0x11500 ≤ q.toNat ∧ q.toNat < 0x11504) ∨
    (0x11540 ≤ q.toNat ∧ q.toNat < 0x11544)) : slotReg F.tot F.seg 2 0 q := by
  rcases h with h | h | h
  · refine ⟨0, by decide, by decide, by decide, ?_⟩
    show InRange (countAddr F.tot F.seg 0 0) 4 q
    rw [count0]; exact fix_in (by decide) h
  · refine ⟨1, by decide, by decide, by decide, ?_⟩
    show InRange (countAddr F.tot F.seg 0 1) 4 q
    rw [count1]; exact fix_in (by decide) h
  · refine ⟨2, by decide, by decide, by decide, ?_⟩
    show InRange (countAddr F.tot F.seg 0 2) 4 q
    rw [count2]; exact fix_in (by decide) h

/-- **The count pass's post holds** of `m2`, its buffer at `0x13000`. -/
theorem cntOut : F.CntOut rt σ lines m1 σ2 lines m2 0x13000#64 where
  reach := reach2
  rt := like2.rtAt
  tls := like2.tlsScratch
  frame o ho i hi := m2_out (by unfold CntAt; revert o; decide +revert)
  same q hq := m2_out fun h ↦ hq (by
    unfold CntAt at h
    by_cases hs : 0x20210 ≤ q.toNat
    · exact .inl (.inl (by unfold stk; exact fix_in (a := 0x1FDC0#64) (n := 3024) (by decide) (by
        simp only [BitVec.toNat_ofNat]; omega)))
    · by_cases hb : 0x13000 ≤ q.toNat
      · exact .inl (.inr (.inr (.inr (.inr (.inl (.inr (by omega)))))))
      · exact .inr ⟨0, by decide, slot_of (by omega)⟩)
  counts j hj q hq := by
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rw [show F.L = 2 from rfl, serial]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by have : q < 3 := hq; omega) with rfl | rfl | rfl
    · rw [count0]; exact cnt0
    · rw [count1]; exact cnt1
    · rw [count2]; exact cnt2
  bufCap := frm0
  buf := frm1
  bufLive _ := by
    refine ⟨List.mem_cons_self, fun i hi ↦ .inl (.inr ?_), fun i _ ↦ by decide +revert⟩
    have : i < 16 := hi
    bv_omega

/-! ## The rows after the passes -/

/-- **What `RowSet::append` writes for the two rows**: the first count with its fixup (`4 + 3`, `6 + 4`), and
`bytecode_read` with the serial count of its pc in its output (`1 + 5`, `2 + 7`). -/
theorem rows_after (s : RtState) (pp : BitVec 64) :
    (F.callG m2 lines s pp).bytes .xor 0 8 = 7 ∧ (F.callG m2 lines s pp).bytes .xor 0 20 = 6 ∧
    (F.callG m2 lines s pp).bytes .xor 1 8 = 10 ∧ (F.callG m2 lines s pp).bytes .xor 1 20 = 9 := by
  have key : ∀ j < 2, ∀ b, (F.callG m2 lines s pp).bytes .xor j b =
      rowVal .drow (F.A.Q F.base F.L pp .xor) (F.A.src .xor) m2 j 0 0 b := fun j hj b ↦ by
    have h := Parts.byRow_eq (F.A.Q F.base F.L pp .xor) (F.A.start .xor)
      (rowVal .drow (F.A.Q F.base F.L pp .xor) (F.A.src .xor) m2) (p := j) (c := 0) (j := 0) hj
      (show 0 < 1 by decide) (show 0 < 1 by decide) b
    have e : F.A.start .xor + (F.A.Q F.base F.L pp .xor).rowsBefore j 0 + 0 = j := by
      rcases two hj with rfl | rfl <;> rfl
    rw [e] at h
    exact h
  -- A word that both passes leave.
  have old : ∀ {a : BitVec 64} {v : Nat}, 0x1170C ≤ a.toNat ∧ a.toNat + 4 ≤ 0x11748 ∨ 0x1174C ≤ a.toNat ∧ a.toNat + 4 ≤ 0x12000 ∨
      0x11700 ≤ a.toNat ∧ a.toNat + 4 ≤ 0x11708 → WordAt mem a 4 v → WordAt m2 a 4 v := fun {a v} ha hw ↦
    (old1 hw (by omega) (by omega)).of_agree fun i hi ↦ m2_out (by unfold CntAt; bv_omega)
  have fixed : ∀ {a : BitVec 64} {v : Nat}, 0x11700 ≤ a.toNat ∧ a.toNat + 4 ≤ 0x12000 → WordAt m1 a 4 v → WordAt m2 a 4 v :=
    fun ha hw ↦ hw.of_agree fun i hi ↦ m2_out (by unfold CntAt; bv_omega)
  have f0 := (fixed (by decide) fix0).byte (i := 0) (by decide)
  have f1 := (fixed (by decide) fix1).byte (i := 0) (by decide)
  have p0 : WordAt m2 0x11700#64 4 0 := old (by decide) (by w_at)
  have p1 : WordAt m2 0x11740#64 4 0 := old (by decide) (by w_at)
  have b0 : WordAt m2 0x11714#64 4 1 := old (by decide) (by w_at)
  have b1 : WordAt m2 0x11754#64 4 2 := old (by decide) (by w_at)
  -- The count byte, and the sum's.
  have cnt : ∀ {j a : _}, F.A.src .xor j 0 + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 8 = a →
      rowVal .drow (F.A.Q F.base F.L pp .xor) (F.A.src .xor) m2 j 0 0 8 = (m2.get? a).getD 0 := fun {j a} e ↦ by
    subst e; rfl
  have sum : ∀ {j : Nat} {row o : BitVec 64} {br off : Nat}, F.A.src .xor j 0 = row → F.A.op j = o → WordAt m2 row 4 0 →
      WordAt m2 (row + 20#64) 4 br → WordAt m2 o 4 off →
      rowVal .drow (F.A.Q F.base F.L pp .xor) (F.A.src .xor) m2 j 0 0 20 = u32Byte ((br + off) % 2 ^ 32) 0 :=
    fun {j row o br off} e1 e2 h1 h2 h3 ↦ by
      have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
      unfold rowVal
      refine (ite_eq_left (show RowKind.drow.brOff ≤ 20 ∧ 20 < RowKind.drow.brOff + 4 by decide)).trans ?_
      show u32Byte ((wordOf m2 (F.A.src .xor j 0 + BitVec.ofNat 64 0 + BitVec.ofNat 64 20) 4 +
        wordOf m2 (F.A.op j + BitVec.ofNat 64 (4 * wordOf m2 (F.A.src .xor j 0 + BitVec.ofNat 64 0 + BitVec.ofNat 64 0) 4)) 4) %
          2 ^ 32) 0 = _
      rw [e1, e2, z, z, h1.2, Nat.mul_zero, z, h2.2, h3.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key 0 (by decide), cnt (a := 0x11708#64 + BitVec.ofNat 64 0) (by decide), f0]; rfl
  · rw [key 0 (by decide), sum (row := 0x11700#64) (o := 0x11500#64) rfl rfl p0 b0 cnt1]; rfl
  · rw [key 1 (by decide), cnt (a := 0x11748#64 + BitVec.ofNat 64 0) (by decide), f1]; rfl
  · rw [key 1 (by decide), sum (row := 0x11740#64) (o := 0x11540#64) rfl rfl p1 b1 cnt2]; rfl

/-! ## The witness -/

/-- The machine at `L731`: `m2`, RSP the frame, RAX `IN_TASK`'s address. -/
def m731 : MachineData where
  regs := { rsp := 0x20000, rax := 0x10348 }
  dmem := m2

/-- **The hypotheses of `append_call_of_passes` on the memory hold together**, for one placement of the labels, one
runtime and one memory at each of `L567`, `L608` and `L731`: two threads with a ready pool, two outputs with a row each, a
fixup on each row, and counts that the count pass makes serial. `RowSet::append` reads both (`fix_read`, `slot_read`,
`rows_after`). The labels are this witness's, not a linked program's, and the code's placement and the contracts of the
functions it calls are not among the claims. -/
theorem premises_hold : F.T = 2 ∧ F.L = 2 ∧ F.FinPre rt ∧ F.SrcPcs ∧ F.FixOut rt σ lines m1 ∧
    F.CntOut rt σ lines m1 σ2 lines m2 0x13000#64 ∧ reg m731 .rsp = F.R ∧ reg m731 .rax = F.it ∧ m731.df = false ∧
    m731.dmem = m2 :=
  ⟨rfl, rfl, finPre, pcs, fixOut, cntOut, rfl, it_eq.symm, rfl, rfl⟩

end

#guard_axioms premises_hold
#guard_axioms rows_after
#guard_axioms fix_read
#guard_axioms slot_read

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
