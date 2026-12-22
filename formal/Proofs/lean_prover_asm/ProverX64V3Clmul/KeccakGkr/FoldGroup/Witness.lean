module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadFacts

/-!
# `fold_group::<N>`'s precondition can hold

Checks of `formal-statements`' section 3 on `FoldGroupPre`: for each instance `N` of
`chunkCounts` and each stack size `S ≤ 64 KiB`, one entry state `entry N` meets
`FoldGroupPre N S` (`foldGroupPre`), so none of the four `FoldGroupStatement`s is vacuous.

The state: RSP at `0x100000` with the stack below it, the `BitFold` at `0x2000` for `8 N` zero
weights (its nibble entries at `0x10000`), `committed` 64 zero words at `0x3000`, `n = 0`, the
`N / 8` slots all `0`, `start = 0`, `out` at `0x5000`; for `N ≥ 16` the slots' array at `0x4000`;
the mask at `0x1000` and `memset`'s GOT slot at `0x1008`. The slots' words lie inside `committed`,
so the instance does not stop on them.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup.Witness

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit (off UsizeAt KsAt)

@[expose] public section

/-- `memset`'s GOT slot at `0x1008`, `memset` at `0x9100`, every other label at `0x1000`. -/
instance (priority := high) labels : Kraken.Labels where
  label? l := some <|
    if l = gotLabel "memset" then 0x1008 else if l = "memset" then 0x9100 else 0x1000

theorem got_memset : gotAddr "memset" = 0x1008#64 := rfl

theorem memset_toNat : (Kraken.label! "memset").toBitVec.toNat = 0x9100 := rfl

theorem addrOf_mask (N : Nat) : addrOf (maskLabel N) = 0x1000#64 := by
  unfold maskLabel
  split <;> rfl

/-! ## The memory -/

/-- A `usize`'s bytes. -/
def usz (v : Nat) : List UInt8 := LeanVM.Protocol.KeccakHash.wordBytes v.toUInt64

theorem len_usz (v : Nat) : (usz v).length = 8 := by
  simp [usz, LeanVM.Protocol.KeccakHash.wordBytes]

/-- The weights: `8 N` zeros. -/
def wsW (N : Nat) : List E := List.replicate (8 * N) 0

/-- `committed`: 64 zero words. -/
def csW : List K := List.replicate 64 0

/-- `committed`'s bytes. -/
def csBytes : List UInt8 := csW.flatMap K.toBytes

theorem len_csBytes : csBytes.length = 512 := by
  rw [csBytes, csW, List.length_flatMap]
  simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- The slots: `N / 8` zeros. -/
def slotsW (N : Nat) : List Nat := List.replicate (N / 8) 0

/-- `out`. -/
abbrev outW : BitVec 64 := 0x5000#64

/-- R8: the slot `0` for `N = 8`, else the slots' array at `0x4000`. -/
def r8W (N : Nat) : UInt64 := if N = 8 then 0 else 0x4000

/-- R9: the slots' count `8` for `N = 64`, else `start = 0`. -/
def r9W (N : Nat) : UInt64 := if N = 64 then 8 else 0

/-- The first stack argument: `start = 0` for `N = 64`, else `out`. -/
def arg1W (N : Nat) : Nat := if N = 64 then 0 else 0x5000

/-- The second stack argument: `out` for `N = 64`. -/
def arg2W (N : Nat) : Nat := if N = 64 then 0x5000 else 0

/-- Byte `j` of the nibble entries: entry `j / 64`, table `j % 64 / 32`, byte `j % 32`. -/
def nibByte (N j : Nat) : UInt8 :=
  (ProverAsm.Mle.bitFoldNew (wsW N).toArray).nibbles (j / 64) (j % 64 / 32) (j % 32)

/-- The byte at `a`: the mask, the GOT slot, the `BitFold`'s words, `committed`, the nibble entries,
the stack arguments (`start` and `out` for `N = 64`, `out` for the others), zero elsewhere. -/
def byte (N a : Nat) : UInt8 :=
  if a < 0x1000 then 0
  else if a < 0x1001 then 15
  else if a < 0x1008 then 0
  else if a < 0x1010 then (usz 0x9100).getD (a - 0x1008) 0
  else if a < 0x2020 then 0
  else if a < 0x2028 then (usz 0x10000).getD (a - 0x2020) 0
  else if a < 0x2030 then (usz (24 * N)).getD (a - 0x2028) 0
  else if a < 0x2038 then (usz N).getD (a - 0x2030) 0
  else if a < 0x3000 then 0
  else if a < 0x3200 then csBytes.getD (a - 0x3000) 0
  else if a < 0x10000 then 0
  else if a < 0x28000 then nibByte N (a - 0x10000)
  else if a < 0x100008 then 0
  else if a < 0x100010 then (usz (arg1W N)).getD (a - 0x100008) 0
  else (usz (arg2W N)).getD (a - 0x100010) 0

/-- The entry memory: `byte N a` at each `a` below `0x100018`, the stack arguments' end. -/
@[irreducible] def mem (N : Nat) : DataMem := writeBytes ∅ 0#64 (fun a ↦ byte N a) 0x100018

theorem get?_mem (N : Nat) (p : BitVec 64) :
    (mem N).get? p = if p.toNat < 0x100018 then some (byte N p.toNat) else none := by
  unfold mem
  rw [get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero]
  split
  · rfl
  · simp

theorem mapped_mem (N : Nat) {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 0x100018) :
    Mapped (mem N) a n := fun i hi ↦ by
  have hlt : (a + BitVec.ofNat 64 i).toNat < 0x100018 := by bv_omega
  rw [get?_mem, ite_eq_left hlt]
  rfl

/-- Bytes `bs` from `a` when `byte` has them there. -/
theorem bytesAt_mem {N : Nat} {a : BitVec 64} {b : Nat} {bs : List UInt8} (ha : a.toNat = b)
    (hb : b + bs.length ≤ 0x100018) (h : ∀ i < bs.length, byte N (b + i) = bs.getD i 0) :
    BytesAt (mem N) a bs := fun i hi ↦ by
  have e : (a + BitVec.ofNat 64 i).toNat = b + i := by bv_omega
  have hlt : b + i < 0x100018 := by omega
  rw [get?_mem, e, ite_eq_left hlt, h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- A `usize` `v` from `a` when `byte` has its bytes there. -/
theorem usizeAt_mem {N : Nat} {a : BitVec 64} {b v : Nat} (ha : a.toNat = b) (hb : b + 8 ≤ 0x100018)
    (hv : v < 2 ^ 64) (h : ∀ i < 8, byte N (b + i) = (usz v).getD i 0) : UsizeAt (mem N) a v :=
  ⟨hv, bytesAt_mem (bs := usz v) ha (by rw [len_usz]; exact hb) fun i hi ↦ h i (by rwa [len_usz] at hi)⟩

theorem ite_lt_of_lt {α : Type} {a c : Nat} {x y : α} (h : a < c) :
    (if a < c then x else y) = x := ite_eq_left h

theorem ite_lt_of_not_lt {α : Type} {a c : Nat} {x y : α} (h : ¬ a < c) :
    (if a < c then x else y) = y := ite_eq_right h

/-- Reads `byte` at an address the hypotheses bound: through its `if`s to the region's byte. -/
macro "byte_at" : tactic => `(tactic|
  simp (disch := omega) only [byte, ite_lt_of_lt, ite_lt_of_not_lt, Nat.add_sub_cancel_left])

/-- The `byte`s of a region: `byte` at `b + i` is the region's byte `i`. -/
macro "region" : tactic => `(tactic| (
  intro i hi
  try rw [len_csBytes] at hi
  byte_at))

theorem usz_zero : ∀ j < 8, (usz 0).getD j 0 = 0 := by unfold usz; decide

theorem slotsW_getD (N i : Nat) : (slotsW N).getD i 0 = 0 := by
  rw [slotsW, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem slotsW_length (N : Nat) : (slotsW N).length = N / 8 := List.length_replicate

/-! ## The entry state -/

/-- RSP at `0x100000`, the `BitFold` at `0x2000`, `committed` at `0x3000` (64 words), `n = 0`, the
slot `0` (`N = 8`) or the slots' array at `0x4000`, `start = 0` in R9 (`N ≤ 32`) or the slots'
count `8` (`N = 64`). -/
def entry (N : Nat) : MachineData where
  regs := { rsp := 0x100000, rdi := 0x2000, rsi := 0x3000, rdx := 64, rcx := 0, r8 := r8W N,
            r9 := r9W N }
  dmem := mem N

theorem dmem_entry (N : Nat) : (entry N).dmem = mem N := rfl

theorem rsp_entry (N : Nat) : rspOf (entry N) = 0x100000#64 := rfl
theorem rdi_entry (N : Nat) : reg (entry N) .rdi = 0x2000#64 := rfl
theorem rsi_entry (N : Nat) : reg (entry N) .rsi = 0x3000#64 := rfl
theorem r8_entry {N : Nat} (h : N ≠ 8) : reg (entry N) .r8 = 0x4000#64 := by
  show (r8W N).toBitVec = _
  rw [r8W, ite_eq_right h]
  rfl

/-- The nibble entries' address. -/
abbrev nibW : BitVec 64 := 0x10000#64

/-- The stack: `S ≤ 64 KiB` bytes below RSP and the return address, mapped. -/
theorem stackOk (N : Nat) {S : Nat} (hS : S ≤ 0x10000) : StackOk (entry N) S := by
  refine ⟨by rw [rsp_entry]; change S ≤ 0x100000; omega, by rw [rsp_entry]; decide, ?_⟩
  rw [dmem_entry]
  refine mapped_mem N ?_
  rw [rsp_entry]
  bv_omega

theorem bitFoldAt {N : Nat} (hN : N ≤ 64) :
    FoldBitFoldAt (entry N).dmem N (reg (entry N) .rdi) nibW (wsW N) := by
  rw [rdi_entry, dmem_entry]
  refine ⟨usizeAt_mem (b := 0x2020) rfl (by decide) (by decide) (by region; rfl),
    usizeAt_mem (b := 0x2028) rfl (by decide) (by omega) (by region),
    usizeAt_mem (b := 0x2030) rfl (by decide) (by omega) (by region),
    by unfold NoWrap; decide, by unfold NoWrap; change 0x10000 + _ ≤ _; omega,
    fun e he h hh i hi ↦ ?_⟩
  have e1 : (off nibW (64 * e + 32 * h + i)).toNat = 0x10000 + (64 * e + 32 * h + i) := by
    show (nibW + BitVec.ofNat 64 _).toNat = _
    bv_omega
  have hlt : 0x10000 + (64 * e + 32 * h + i) < 0x100018 := by omega
  rw [get?_mem, e1, ite_eq_left hlt]
  have hj : 64 * e + 32 * h + i < 64 * (24 * N) := by omega
  byte_at
  have h1 : (64 * e + 32 * h + i) / 64 = e := by omega
  have h2 : (64 * e + 32 * h + i) % 64 / 32 = h := by omega
  have h3 : (64 * e + 32 * h + i) % 32 = i := by omega
  rw [nibByte, h1, h2, h3]

theorem ksAt (N : Nat) : KsAt (entry N).dmem (reg (entry N) .rsi) csW := by
  rw [dmem_entry]
  exact ⟨by rw [rsi_entry]; unfold NoWrap; decide,
    bytesAt_mem (b := 0x3000) (bs := csBytes) rfl (by rw [len_csBytes]; decide) (by region)⟩

/-- A zero `usize` in the slots' array. -/
theorem slotAt {N i : Nat} (hN : N ≠ 8) (hi : i < 8) :
    UsizeAt (mem N) (off (reg (entry N) .r8) (8 * i)) 0 := by
  rw [r8_entry hN]
  refine usizeAt_mem (b := 0x4000 + 8 * i)
    (by show (0x4000#64 + BitVec.ofNat 64 _).toNat = _; bv_omega) (by omega) (by decide)
    fun j hj ↦ ?_
  rw [usz_zero j hj]
  byte_at

/-- The first stack argument, at RSP `+ 8`. -/
theorem arg1 (N : Nat) : WordAt (entry N).dmem (rspOf (entry N) + 8#64) 8 (arg1W N) := by
  rw [dmem_entry]
  exact UsizeAt.wordAt (usizeAt_mem (b := 0x100008) (by rw [rsp_entry]; rfl) (by decide)
    (by unfold arg1W; split <;> decide) (by region))

/-- The second stack argument, at RSP `+ 16`. -/
theorem arg2 (N : Nat) : WordAt (entry N).dmem (rspOf (entry N) + 16#64) 8 (arg2W N) := by
  rw [dmem_entry]
  exact UsizeAt.wordAt (usizeAt_mem (b := 0x100010) (by rw [rsp_entry]; rfl) (by decide)
    (by unfold arg2W; split <;> decide) (by region))

theorem foldArgs {N : Nat} (hN : N ∈ chunkCounts) :
    FoldArgs N (slotsW N) 0 outW (entry N) := by
  simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · exact ⟨slotsW_length 8, by decide, rfl, rfl, arg1 8⟩
  · refine ⟨slotsW_length 16, by decide, by rw [r8_entry (by decide)]; unfold NoWrap; decide,
      fun i hi ↦ ?_, rfl, arg1 16⟩
    rw [slotsW_getD, dmem_entry]
    exact slotAt (by decide) (by rw [slotsW_length] at hi; omega)
  · refine ⟨slotsW_length 32, by decide, by rw [r8_entry (by decide)]; unfold NoWrap; decide,
      fun i hi ↦ ?_, rfl, arg1 32⟩
    rw [slotsW_getD, dmem_entry]
    exact slotAt (by decide) (by rw [slotsW_length] at hi; omega)
  · refine ⟨slotsW_length 64, by decide, by rw [slotsW_length]; rfl,
      by rw [r8_entry (by decide)]; unfold NoWrap; decide, fun i hi ↦ ?_, arg1 64, arg2 64⟩
    rw [slotsW_getD, dmem_entry]
    exact slotAt (by decide) (by rw [slotsW_length] at hi; omega)

/-- The arguments' bytes: RSP `+ 8` to `+ 24`, and the slots' array. -/
theorem argsFp_iff {N : Nat} (hN : N ≤ 64) {p : BitVec 64} (h : ArgsFp N (entry N) p) :
    (0x100008 ≤ p.toNat ∧ p.toNat < 0x100018) ∨ (0x4000 ≤ p.toNat ∧ p.toNat < 0x4000 + N) := by
  rcases h with h | ⟨hN8, h⟩
  · have hk : (if N = 64 then 16 else 8) ≤ 16 := by split <;> omega
    generalize (if N = 64 then 16 else 8) = k at h hk
    unfold InRange at h
    rw [rsp_entry] at h
    left; bv_omega
  · rw [r8_entry hN8] at h
    unfold InRange at h
    right
    have : 8 * (N / 8) ≤ N := Nat.mul_div_le N 8
    bv_omega

/-- The data's bytes: the `BitFold`'s words, the nibble entries, `committed`, the mask and the GOT
slot. -/
theorem dataFp_iff {N : Nat} (hN : N ≤ 64) {p : BitVec 64}
    (h : DataFp N (reg (entry N) .rdi) nibW (reg (entry N) .rsi) csW.length p) :
    (0x1000 ≤ p.toNat ∧ p.toNat < 0x1010) ∨ (0x2020 ≤ p.toNat ∧ p.toNat < 0x2038) ∨
      (0x3000 ≤ p.toNat ∧ p.toNat < 0x3200) ∨ (0x10000 ≤ p.toNat ∧ p.toNat < 0x28000) := by
  rw [rdi_entry, rsi_entry] at h
  rcases h with h | h | h | h | h
  · simp only [InRange, off] at h; right; left; bv_omega
  · unfold InRange at h; right; right; right; bv_omega
  · unfold InRange at h; simp only [csW, List.length_replicate] at h; right; right; left; bv_omega
  · rw [addrOf_mask] at h; subst h; left; decide
  · unfold InRange at h; rw [got_memset] at h; left; bv_omega

/-! ## The precondition holds -/

/-- **`fold_group::<N>`'s precondition holds** on `entry N`, for each instance `N` and each stack
of at most 64 KiB. -/
theorem foldGroupPre {N S : Nat} (hN : N ∈ chunkCounts) (hS : S ≤ 0x10000) :
    FoldGroupPre N S (wsW N) csW 0 (slotsW N) 0 outW (entry N) := by
  have hN64 : N ≤ 64 := by
    simp only [chunkCounts, List.mem_cons, List.not_mem_nil, or_false] at hN; omega
  have hst := stackOk N hS
  have hscr : ∀ p : BitVec 64, scratchRet (entry N) S p →
      0x100000 - S ≤ p.toNat ∧ p.toNat < 0x100008 := fun p hp ↦ by
    rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1, rsp_entry] at hp
    exact hp
  have hout : ∀ p : BitVec 64, InRange outW outBytes p → 0x5000 ≤ p.toNat ∧ p.toNat < 0x5600 :=
    fun p hp ↦ by unfold InRange outBytes at hp; bv_omega
  refine ⟨nibW, hst, rfl, by rw [wsW, List.length_replicate], bitFoldAt hN64, ksAt N, rfl, rfl,
    foldArgs hN, fun s _ ↦ by omega, ?_, ?_, by rw [got_memset]; unfold NoWrap; decide,
    by rw [dmem_entry]; exact mapped_mem N (by decide), by unfold NoWrap; decide,
    by rw [rsp_entry]; unfold Apart; decide, fun p hp ↦ ⟨fun hs ↦ ?_, fun ho ↦ ?_⟩,
    fun p ha hd ↦ ?_, fun p ho hs ↦ ?_⟩
  · rw [addrOf_mask, dmem_entry, get?_mem]
    rfl
  · rw [got_memset, memset_toNat, dmem_entry]
    exact UsizeAt.wordAt (usizeAt_mem (b := 0x1008) rfl (by decide) (by decide) (by region))
  · have := hscr p hs
    rcases hp with hd | ha
    · rcases dataFp_iff hN64 hd with h | h | h | h <;> omega
    · rcases argsFp_iff hN64 ha with h | h <;> omega
  · have := hout p ho
    rcases hp with hd | ha
    · rcases dataFp_iff hN64 hd with h | h | h | h <;> omega
    · rcases argsFp_iff hN64 ha with h | h <;> omega
  · rcases argsFp_iff hN64 ha with h | h <;> rcases dataFp_iff hN64 hd with h' | h' | h' | h' <;> omega
  · have := hout p ho
    unfold scratch InRange at hs
    rw [rsp_entry] at hs
    bv_omega

/-- **No `FoldGroupStatement` is vacuous**: for each instance and each stack of at most 64 KiB,
some entry state meets `FoldGroupPre`. -/
theorem foldGroupPre_sat {N S : Nat} (hN : N ∈ chunkCounts) (hS : S ≤ 0x10000) :
    ∃ ws cs n slots start out m, FoldGroupPre N S ws cs n slots start out m :=
  ⟨_, _, _, _, _, _, _, foldGroupPre hN hS⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup.Witness
