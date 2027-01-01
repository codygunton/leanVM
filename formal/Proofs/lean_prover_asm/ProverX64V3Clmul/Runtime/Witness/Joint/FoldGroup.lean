import ProverX64V3Clmul.Runtime.Witness.Joint.Got
import ProverAsm.Witness.CallState
import ProverAsm.Layout.FillJob.Tramp.Task
import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement32

/-!
# C9.10 on the joint host: a call of `fold_group::<32>`

The recorded runs do not reach this instance: an honest run meets it only if a challenge makes weights vanish. So its premises have a built state here (`fold32_joint`), for any 256 weights and any 256 committed words: the
`BitFold`'s words at `0x20002020` and its nibble tables at `0x20010000`, as `bitFoldNew ws` has them, the slots `0` to `3` at `0x20003000`, `n = 64`, `start = 0`, `out` at `0x20030000`, and RSP `0x20100008`.

The state is built: no run is shown to reach it. As `FoldGroupSpec` says, the call returns or stops.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness LeanVM.Parameters
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.EntryLoaded
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState
open ProverX64V3Clmul.KeccakGkr.FoldGroup
open ProverAsm.Statement.Commit (off UsizeAt KsAt)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The nibble tables' bytes for the weights `ws`. -/
def nibBytes (ws : List E) : List UInt8 := (List.range 49152).map fun i ↦ (ProverAsm.Mle.bitFoldNew ws.toArray).nibbles (i / 64) (i % 64 / 32) (i % 32)

theorem nibBytes_length (ws : List E) : (nibBytes ws).length = 49152 := by rw [nibBytes, List.length_map, List.length_range]

theorem ksBytes_length (cs : List K) : (cs.flatMap K.toBytes).length = 8 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, show (K.toBytes c).length = 8 from NativeRustc.length_wordBytes _]; omega

/-- The call's data: the `BitFold`'s words, the slots, the nibble tables, `committed`, and `out`'s address on the stack. -/
def esFold (ws : List E) (cs : List K) : List Commit.Ent :=
  [(0x20002020#64, 8, Commit.w 0x20010000), (0x20002028#64, 8, Commit.w 768), (0x20002030#64, 8, Commit.w 32),
    (0x20003000#64, 8, Commit.w 0), (0x20003008#64, 8, Commit.w 1), (0x20003010#64, 8, Commit.w 2), (0x20003018#64, 8, Commit.w 3),
    (0x20010000#64, 49152, nibBytes ws), (0x20020000#64, 2048, cs.flatMap K.toBytes), (0x20100010#64, 8, Commit.w 0x20030000)]

theorem data_fold (ws : List E) {cs : List K} (hc : cs.length = 256) : Data (esFold ws cs) where
  len := by
    simp only [esFold, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, nibBytes_length, ksBytes_length, hc, Commit.w, NativeRustc.length_wordBytes, true_and]
  lay := by
    show Commit.LayOk [(0x20002020#64, 8), (0x20002028#64, 8), (0x20002030#64, 8), (0x20003000#64, 8), (0x20003008#64, 8), (0x20003010#64, 8), (0x20003018#64, 8), (0x20010000#64, 49152), (0x20020000#64, 2048),
      (0x20100010#64, 8)]
    decide
  area := by
    simp only [esFold, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

section
variable [End]

/-- **The state at the entry of `fold_group::<32>`.** -/
def mFold (ws : List E) (cs : List K) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20002000, rsi := 0x20020000, rdx := 256, rcx := 64, r8 := 0x20003000, r9 := 0 }
  dmem := dT slotOf (startOf cellsAt) (esFold ws cs)

theorem mFold_stack (ws : List E) (cs : List K) {S : Nat} (hS : S ≤ 65536) : StackAt (mFold ws cs) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩

theorem fold_usize {ws : List E} {cs : List K} (hc : cs.length = 256) {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 64) (h : (a, 8, Commit.w v) ∈ esFold ws cs) : UsizeAt (mFold ws cs).dmem a v :=
  ⟨hv, fun i hi ↦ dT_holds (data_fold ws hc) _ h i hi⟩

/-- **The state meets `FoldGroupPre 32 S`**, for any weights and any committed words. -/
theorem fold32_pre {ws : List E} {cs : List K} (hw : ws.length = 256) (hc : cs.length = 256) {S : Nat} (hS : S ≤ 65536) :
    FoldGroupPre 32 S ws cs 64 [0, 1, 2, 3] 0 0x20030000#64 (mFold ws cs) := by
  have hD := data_fold ws hc
  have hs := mFold_stack ws cs hS
  have hr := hs.rtPre factsS hD rfl
  have hmask := hs.tables factsS hD rfl (ts := [(maskLabel 32, [15])]) (by decide +kernel) _ List.mem_cons_self
  have hmp : (addrOf (maskLabel 32)).toNat < 0x5000000 := by
    have h := part_at factsS (l := maskLabel 32) (table_label (t := (maskLabel 32, [15])) (by decide +kernel)) (o := 0) (n := 1) (by decide)
    rw [BitVec.add_zero] at h
    omega
  have hslot : SlotBound (mFold ws cs) "memset" := (hr.2.2.2.2.1.1 "memset" (by decide)).1
  obtain ⟨hg, -, hg2⟩ := factsS.slot "memset" (by decide +kernel)
  have low : ∀ p, DataFp 32 0x20002000#64 0x20010000#64 0x20020000#64 cs.length p →
      (0x20002020 ≤ p.toNat ∧ p.toNat < 0x20002038) ∨ (0x20010000 ≤ p.toNat ∧ p.toNat < 0x2001C000) ∨ (0x20020000 ≤ p.toNat ∧ p.toNat < 0x20020800) ∨ p.toNat < 0x5000000 := by
    intro p h
    rw [hc] at h
    rcases h with h | h | h | h | h
    · have := rgN (A := 0x20002020) (n := 24) h (by decide); omega
    · have := rgN (A := 0x20010000) (n := 49152) h (by decide); omega
    · have := rgN (A := 0x20020000) (n := 2048) h (by decide); omega
    · rw [h]; exact .inr (.inr (.inr hmp))
    · rw [hg] at h
      have := rgN h (by omega); omega
  have args : ∀ p, ArgsFp 32 (mFold ws cs) p → (0x20100010 ≤ p.toNat ∧ p.toNat < 0x20100020) ∨ (0x20003000 ≤ p.toNat ∧ p.toNat < 0x20003020) := by
    intro p h
    rcases h with h | ⟨-, h⟩
    · have := rgN (A := 0x20100010) (n := 16) h (by decide); omega
    · have := rgN (A := 0x20003000) (n := 32) h (by decide); omega
  have out : ∀ p, InRange 0x20030000#64 outBytes p → 0x20030000 ≤ p.toNat ∧ p.toNat < 0x20030600 := fun p h ↦ by
    have := rgN (A := 0x20030000) (n := 1536) h (by decide); omega
  have nw : ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ 2 ^ 64 → NoWrap a n := fun _ _ h ↦ h
  have u : ∀ (a : BitVec 64) (v : Nat), v < 2 ^ 64 → (a, 8, Commit.w v) ∈ esFold ws cs → UsizeAt (mFold ws cs).dmem a v := fun _ _ hv h ↦ fold_usize hc hv h
  refine ⟨0x20010000#64, hs.rtPre factsS hD rfl |>.1, ⟨by rw [show rspOf (mFold ws cs) = 0x20100008#64 from rfl]; decide, rfl⟩, by rw [hw], ⟨?_, ?_, ?_, nw 0x20002000#64 56 (by decide), nw 0x20010000#64 49152 (by decide), ?_⟩, ⟨?_, ?_⟩, by rw [hc]; rfl, rfl, ⟨rfl, show (0x20100008#64).toNat + 24 ≤ 2 ^ 64 by decide, ?_, ?_, rfl, ?_⟩,
    by decide, ?_, ?_, ?_, dT_mapped hD (A := 0x20030000) (by decide), by unfold NoWrap; decide, ?_, ?_, ?_, ?_⟩
  · exact u 0x20002020#64 0x20010000 (by decide) (by simp [esFold])
  · exact u 0x20002028#64 768 (by decide) (by simp [esFold])
  · exact u 0x20002030#64 32 (by decide) (by simp [esFold])
  · intro e he h hh i hi
    have hb := dT_holds (G := slotOf) (C := startOf cellsAt) hD (0x20010000#64, 49152, nibBytes ws) (by simp [esFold]) (64 * e + 32 * h + i) (by rw [nibBytes_length]; omega)
    refine hb.trans (congrArg some ?_)
    simp only [nibBytes, List.getElem_map, List.getElem_range]
    rw [show (64 * e + 32 * h + i) / 64 = e by omega, show (64 * e + 32 * h + i) % 64 / 32 = h by omega, show (64 * e + 32 * h + i) % 32 = i by omega]
  · rw [hc]; exact nw 0x20020000#64 2048 (by decide)
  · exact fun i hi ↦ dT_holds hD (0x20020000#64, 2048, cs.flatMap K.toBytes) (by simp [esFold]) i hi
  · exact nw 0x20003000#64 32 (by decide)
  · intro i hi
    have hi : i < 4 := hi
    interval_cases i
    · exact u 0x20003000#64 0 (by decide) (by simp [esFold])
    · exact u 0x20003008#64 1 (by decide) (by simp [esFold])
    · exact u 0x20003010#64 2 (by decide) (by simp [esFold])
    · exact u 0x20003018#64 3 (by decide) (by simp [esFold])
  · exact ProverAsm.Contract.Layout.FillTramp.wordAt_of_usizeAt (u 0x20100010#64 0x20030000 (by decide) (by simp [esFold]))
  · have h : (mFold ws cs).dmem.get? (addrOf (maskLabel 32) + BitVec.ofNat 64 0) = some 15 := hmask.1.1 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  · exact hslot
  · rw [hg]; unfold NoWrap; rw [nat_ofNat (by omega)]; omega
  · exact show Apart 0x20030000#64 1536 0x20100008#64 8 by unfold Apart; decide
  · intro p hp
    have h1 := hp.imp (low p) (args p)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := hs.inside h; omega
    · have := out p h; omega
  · intro p hp hd
    have h1 := args p hp
    have h2 := low p hd
    omega
  · intro p hp h
    have h1 := out p hp
    have h2 := hs.inside (q := p) (by unfold scratch at h; unfold scratchRet; exact Nat.lt_of_lt_of_le h (by omega))
    omega

/-- The C library's fixed bytes are in place there, and off what the call writes. -/
theorem fold32_data {ws : List E} {cs : List K} (hc : cs.length = 256) {S : Nat} (hS : S ≤ 65536) : (wrt 64).DataOk (FoldWr S 0x20030000#64 (mFold ws cs)) (mFold ws cs).dmem := by
  have hs := mFold_stack ws cs hS
  have hr := hs.rtPre (B := 64) factsS (data_fold ws hc) rfl
  refine (DataRule.of_rt ⟨by rw [show rspOf (mFold ws cs) = 0x20100008#64 from rfl]; decide, rfl⟩ hr fun q hq ↦ ?_).2
  rcases hq with ⟨h1, h2⟩ | h
  · rw [show rspOf (mFold ws cs) = 0x20100008#64 from rfl, show (0x20100008#64).toNat = 0x20100008 from rfl] at h1 h2
    by_cases h3 : q.toNat < 0x20100010
    · refine hr.2.2.2.1 q ?_
      unfold scratchRet InRange
      rw [show rspOf (mFold ws cs) = 0x20100008#64 from rfl]
      have e : (0x20100008#64 - BitVec.ofNat 64 S).toNat = 0x20100008 - S := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; show S % 2 ^ 64 ≤ 0x20100008; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; exact h1), e]
      omega
    · exact (area_off hs (A := 0x20100010) (n := 16) (by decide) (by decide) (by
        unfold InRange; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 0x20100010 ≤ q.toNat; omega)]; show q.toNat - 0x20100010 < 16; omega)).2
  · exact (area_off hs (A := 0x20030000) (n := 1536) (by decide) (by decide) h).2

end

/-- **C9.10, the instance `32`, on the joint host**: its code is placed, `memset` meets its contract, the stacks fit, and a state with any weights and any committed words meets `FoldGroupPre`, with the
C library's fixed bytes in place; so the call returns with the fold or stops. -/
theorem fold32_joint (ws : List E) (cs : List K) (hw : ws.length = 256) (hc : cs.length = 256) : ∃ (k : Nat) (m : MachineData),
    32 ∈ chunkCounts ∧ PlacedN 32 k ∧ frame 32 + 64 ≤ frame 64 + 64 ∧ MemsetSpec (wrt 64) 64 ∧
    FoldGroupPre 32 (frame 64 + 64) ws cs 64 [0, 1, 2, 3] 0 0x20030000#64 m ∧
    (wrt 64).DataOk (FoldWr (frame 64 + 64) 0x20030000#64 m) m.dmem ∧ FoldGroupSpec (wrt 64) 32 (frame 64 + 64) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS (f := Place.KeccakGkr1.fFoldGroup32) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[5]? = some Place.KeccakGkr1.fFoldGroup32 from rfl))) (by decide +kernel)
  exact ⟨k, mFold ws cs, by decide, hk, by decide, cj.memset, fold32_pre hw hc (by decide), fold32_data hc (by decide), foldGroupStatement32 k _ 64 (by decide) hk (by decide) cj.memset⟩

#guard_axioms fold32_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
