import ProverX64V3Clmul.Runtime.Witness.Joint.JointC2
import ProverX64V3Clmul.Runtime.Witness.Joint.PreAbsorb

/-!
# The C2 calls on the two-thread memory

One memory for the calls of the Keccak functions: `TwoState.dT` with the data `esC2`, a pool of two threads, the runtime
`sT` with its live block `qT` and the heap bytes it owns. The stack is at RSP `0x20100008`, `0x200F0008` below it, in `Area`.
The data are apart, in `Area`, off the stack:

- `0x20001000`, 200 bytes: the lanes, the template of `first_nonce`, the starting state of `hash_many_from_state_uninit`;
- `0x20009000`: a `Direct` `LeafHasher` of rows of 8 bytes; `0x2000C000`, two rows; `0x2000D000`, two digests;
- `0x2000A000`: two inputs of 8 bytes; `0x2000B000`: two digests;
- `0x20020000`, `0x20040000`: the 1600 positions of `linear` and its output.

`keccakF_pre_T`, `firstNonce_pre_T`, `linear_pre_T`, `hashMany_pre_T`, `leafHash_pre_T` state that each call meets the
precondition of its function's contract, for each stack that the contract takes.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.TwoState
open ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 (Regions)
open ProverAsm.Witness.Commit (Ent w)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.ImageWindows

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The data -/

/-- The bytes `0` to `n - 1`, for inputs that are not zero. -/
abbrev iotaB (n : Nat) : List UInt8 := (List.range n).map UInt8.ofNat

/-- The call's data. -/
def esC2 : List Ent :=
  [(0x20001000#64, 200, List.replicate 200 0), (0x20009000#64, 224, w 0 ++ w 8 ++ List.replicate 208 0),
    (0x2000A000#64, 16, iotaB 16), (0x2000B000#64, 64, List.replicate 64 0), (0x2000C000#64, 16, iotaB 16),
    (0x2000D000#64, 64, List.replicate 64 0), (0x20020000#64, 102400, List.replicate 102400 0),
    (0x20040000#64, 102400, List.replicate 102400 0)]

theorem data_c2 : Data esC2 where
  len := by
    simp only [esC2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_replicate,
      List.length_append, NativeRustc.length_wordBytes, List.length_map, List.length_range]
    decide
  lay := by
    show Commit.LayOk [(0x20001000#64, 200), (0x20009000#64, 224), (0x2000A000#64, 16), (0x2000B000#64, 64),
      (0x2000C000#64, 16), (0x2000D000#64, 64), (0x20020000#64, 102400), (0x20040000#64, 102400)]
    decide
  area := by
    simp only [esC2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

/-! ## The calls -/

section
variable [End]

/-- The memory. It is irreducible: a comparison of it with `dT G C esC2` never unfolds the writes. -/
@[irreducible] def dC2 (G C : Label → Nat) : DataMem := dT G C esC2

theorem dC2_eq (G C : Label → Nat) : dC2 G C = dT G C esC2 := by
  unfold dC2
  rfl

/-- The call of `keccak_f`: the lanes at `0x20001000`. -/
def mKF (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000 }
  dmem := dC2 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The call of `first_nonce`: the zero template at `0x20001000`, position `0`, the nonces from `0` to `64`, the mask
`0xf`. -/
def mFN (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 0, rdx := 0, rcx := 64, r8 := 0xf }
  dmem := dC2 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The call of `linear`: the positions at `0x20020000`, the output at `0x20040000`. -/
def mLin (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20020000, rsi := 0x20040000 }
  dmem := dC2 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The call of `hash_many_from_state_uninit`: two inputs of 8 bytes, the zero state, two digests. -/
def mHM (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x2000A000, rsi := 16, rdx := 8, rcx := 0x20001000, r8 := 0x2000B000, r9 := 64 }
  dmem := dC2 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The call of `LeafHasher::hash`: the hasher, two rows of 8 bytes, two digests. -/
def mLH (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20009000, rsi := 0x2000C000, rdx := 16, rcx := 0x2000D000, r8 := 2 }
  dmem := dC2 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

/-! ## What the calls' preconditions share -/

section
variable [End] {G C : Label → Nat} {m : MachineData} {S : Nat}

omit [End] in
theorem stack_c2 (hr : rspOf m = 0x20100008#64) (hS : S ≤ 65536) :
    StackAt m S 0x200F0008 0x20100008 := ⟨hr, by omega, by decide, by decide⟩

/-- A region of `esC2`'s area off the stack and the image's tables. -/
theorem buf_c2 (hm : m.dmem = dT G C esC2) (hs : StackAt m S 0x200F0008 0x20100008) {A n : Nat}
    (_h0 : 0x20000000 ≤ A) (h1 : A + n ≤ 0x200F0008) : BufAt m S (BitVec.ofNat 64 A) n :=
  ⟨by rw [hm]; exact dT_mapped data_c2 (by omega), hs.off (by unfold NoWrap; rw [nat_ofNat (by omega)]; omega)
    (.inl (by rw [nat_ofNat (by omega)]; omega))⟩

omit [End] in
theorem apartTables_c2 (hF : HostFacts G C) {A n : Nat} (h0 : 0x5000000 ≤ A) (h1 : A + n < 2 ^ 64)
    {ts : List (Label × List UInt8)} (hsub : ∀ t ∈ ts, t ∈ proveImageAll.tables) :
    ApartTables (BitVec.ofNat 64 A) n ts := fun t ht => by
  obtain ⟨B, e, h2⟩ := region_at hF (List.mem_append_left _ (table_fixed (hsub t ht)))
  have e : addrOf t.1 = BitVec.ofNat 64 B := e
  have h2 : B + t.2.length ≤ 0x5000000 := h2
  show Apart (BitVec.ofNat 64 A) n (addrOf t.1) t.2.length
  unfold Apart
  rw [e, nat_ofNat (by omega), nat_ofNat (by omega)]
  omega

theorem dataRule_c2 (hF : HostFacts G C) (hm : m.dmem = dT G C esC2) (hs : StackAt m S 0x200F0008 0x20100008)
    (hdf : m.df = false) (hr16 : (rspOf m).toNat % 16 = 8) {A n : Nat} (h0 : 0x20000000 ≤ A)
    (h1 : A + n ≤ 0x28000000) :
    DataRule (wrt 64) (fun p ↦ scratchRet m S p ∨ InRange (BitVec.ofNat 64 A) n p) m :=
  DataRule.of_inv ⟨hr16, hdf⟩ (hs.rtPre hF data_c2 hm).2.1 fun p hp ↦ hp.elim (fun hp ↦ free_own hF (.inl (hs.area hp)))
    fun hp ↦ free_own hF (.inl (by
      have := (NativeRustcX64.Sym.inRange_iff (by rw [nat_ofNat (by omega)]; omega)).mp hp
      rw [nat_ofNat (by omega)] at this
      exact ⟨by omega, by omega⟩))

omit [End] in
theorem regions_c2 (hF : HostFacts G C) (hs : StackAt m S 0x200F0008 0x20100008) {A n : Nat}
    (h0 : 0x20000000 ≤ A) (h1 : A + n ≤ 0x200F0008) : Regions sT m S [(BitVec.ofNat 64 A, n)] :=
  (area_regs (rs := [(BitVec.ofNat 64 A, n)]) (fun r hr => by
    obtain rfl := List.mem_singleton.1 hr
    show 0x20000000 ≤ (BitVec.ofNat 64 A).toNat ∧ (BitVec.ofNat 64 A).toNat + n ≤ 0x28000000 ∧
      ((BitVec.ofNat 64 A).toNat + n ≤ 0x200F0008 ∨ 0x20100008 + 8 ≤ (BitVec.ofNat 64 A).toNat)
    rw [nat_ofNat (by omega)]
    omega) (List.pairwise_singleton _ _)).regions hF hs

/-- The GOT slots of `syms`, apart from the `n` bytes from `A`. -/
theorem gotAt_c2 (hF : HostFacts G C) (hs : StackAt m S 0x200F0008 0x20100008) (hm : m.dmem = dT G C esC2) {A n : Nat}
    (h0 : 0x20000000 ≤ A) (h1 : A + n ≤ 0x200F0008) (hn : 0 < n) {syms : List Label} (hsy : syms.Sublist runtimeSyms) :
    GotAt m S [(BitVec.ofNat 64 A, n)] syms := by
  have := (ProverAsm.Bus.X64.gotAt_of_regions (hs.rtPre hF data_c2 hm) (regions_c2 hF hs h0 h1) hsy).1
  rwa [List.filter_singleton, show (decide (0 < n)) = true from decide_eq_true hn, Bool.cond_true] at this

end

section
variable [End] {G C : Label → Nat}

set_option linter.unusedSimpArgs false

theorem keccakF_pre_T (hF : HostFacts G C) : Keccak.KeccakFPre (mKF G C) := by
  have hs : StackAt (mKF G C) Keccak.keccakFStack 0x200F0008 0x20100008 := stack_c2 rfl (by decide)
  exact ⟨rfl, (hs.rtPre hF data_c2 (dC2_eq G C)).1, hs.tables hF data_c2 (dC2_eq G C) fun t ht => keccakFTables_sub ht,
    buf_c2 (dC2_eq G C) hs (A := 0x20001000) (n := 200) (by decide) (by decide),
    apartTables_c2 hF (A := 0x20001000) (n := 200) (by decide) (by decide) fun t ht => keccakFTables_sub ht⟩

theorem firstNonce_pre_T (hF : HostFacts G C) : Keccak.FirstNoncePre (mFN G C) := by
  have hs : StackAt (mFN G C) Keccak.firstNonceStack 0x200F0008 0x20100008 := stack_c2 rfl (by decide)
  exact ⟨rfl, (hs.rtPre hF data_c2 (dC2_eq G C)).1, hs.tables hF data_c2 (dC2_eq G C) fun t ht => firstNonceTables_sub ht,
    buf_c2 (dC2_eq G C) hs (A := 0x20001000) (n := 200) (by decide) (by decide), by simp only [reg, mFN]; decide⟩

theorem linear_pre_T (hF : HostFacts G C) : Keccak.LinearPre (mLin G C) := by
  have hs : StackAt (mLin G C) Keccak.linearStack 0x200F0008 0x20100008 := stack_c2 rfl (by decide)
  exact ⟨rfl, (hs.rtPre hF data_c2 (dC2_eq G C)).1, hs.tables hF data_c2 (dC2_eq G C) fun t ht => linearTables_sub ht,
    buf_c2 (dC2_eq G C) hs (A := 0x20020000) (n := 102400) (by decide) (by decide),
    buf_c2 (dC2_eq G C) hs (A := 0x20040000) (n := 102400) (by decide) (by decide),
    Or.inr (by simp only [reg, mLin]; decide),
    apartTables_c2 hF (A := 0x20040000) (n := 102400) (by decide) (by decide) fun t ht => linearTables_sub ht⟩

theorem hashMany_pre_T (hF : HostFacts G C) : Keccak.HashManyPre (wrt 64) 64 (mHM G C) := by
  have hs : StackAt (mHM G C) (Keccak.hashManyStack 64) 0x200F0008 0x20100008 := stack_c2 rfl (by decide)
  exact ⟨dataRule_c2 hF (dC2_eq G C) hs rfl (by simp only [rspOf, reg, mHM]; decide) (A := 0x2000B000) (n := 64)
      (by decide) (by decide),
    (hs.rtPre hF data_c2 (dC2_eq G C)).1, hs.tables hF data_c2 (dC2_eq G C) fun t ht => hashManyTables_sub ht,
    by simp only [reg, mHM]; decide, by simp only [reg, mHM]; decide, by simp only [reg, mHM]; decide,
    buf_c2 (dC2_eq G C) hs (A := 0x2000A000) (n := 16) (by decide) (by decide),
    buf_c2 (dC2_eq G C) hs (A := 0x20001000) (n := 200) (by decide) (by decide),
    buf_c2 (dC2_eq G C) hs (A := 0x2000B000) (n := 64) (by decide) (by decide),
    Or.inr (by simp only [reg, mHM]; decide), Or.inr (by simp only [reg, mHM]; decide),
    apartTables_c2 hF (A := 0x2000B000) (n := 64) (by decide) (by decide) fun t ht => hashManyTables_sub ht,
    gotAt_c2 hF hs (dC2_eq G C) (A := 0x2000B000) (n := 64) (by decide) (by decide) (by decide) (by decide)⟩

omit [End] in
theorem length_hasher : (w 0 ++ w 8 ++ List.replicate 208 0).length = 224 := by
  simp only [List.length_append, NativeRustc.length_wordBytes, List.length_replicate, w]

/-- The hasher at `0x20009000`: `Direct`, rows of 8 bytes. -/
theorem hasher_c2 : Keccak.LeafHasherAt (dC2 G C) (BitVec.ofNat 64 0x20009000) false 8 0 := by
  rw [dC2_eq]
  have h := dT_holds (G := G) (C := C) data_c2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨?_, ?_, fun h ↦ absurd h (by decide)⟩
  · have := wordIn h 0 4 0 (by rw [length_hasher]; decide) (by decide) (by decide +kernel)
    rwa [BitVec.add_zero] at this
  · exact wordIn h 8 8 8 (by rw [length_hasher]; decide) (by decide) (by decide +kernel)

theorem leafHash_pre_T (hF : HostFacts G C) : Keccak.LeafHashPre (wrt 64) 64 (mLH G C) := by
  have hs : StackAt (mLH G C) (Keccak.leafHashStack 64) 0x200F0008 0x20100008 := stack_c2 rfl (by decide)
  have hg := gotAt_c2 hF hs (dC2_eq G C) (A := 0x2000D000) (n := 64) (by decide) (by decide) (by decide)
    (syms := ["memcpy", "memset"]) (by decide)
  refine ⟨dataRule_c2 hF (dC2_eq G C) hs rfl (by simp only [rspOf, reg, mLH]; decide) (A := 0x2000D000) (n := 64)
      (by decide) (by decide),
    (hs.rtPre hF data_c2 (dC2_eq G C)).1, hs.tables hF data_c2 (dC2_eq G C) fun t ht => hashManyTables_sub ht,
    ⟨false, 8, 0, hasher_c2, fun h ↦ absurd h (by decide), by simp only [reg, mLH]; decide⟩,
    by simp only [reg, mLH]; decide, by simp only [reg, mLH]; decide,
    buf_c2 (dC2_eq G C) hs (A := 0x20009000) (n := 224) (by decide) (by decide),
    buf_c2 (dC2_eq G C) hs (A := 0x2000C000) (n := 16) (by decide) (by decide),
    buf_c2 (dC2_eq G C) hs (A := 0x2000D000) (n := 64) (by decide) (by decide),
    Or.inr (by simp only [reg, mLH]; decide), Or.inr (by simp only [reg, mLH]; decide),
    apartTables_c2 hF (A := 0x2000D000) (n := 64) (by decide) (by decide) fun t ht => hashManyTables_sub ht,
    ⟨fun l hl ↦ hg.1 l ?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    exact hl.symm
  · have hp := (List.pairwise_pair (R := fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)).1 hg.2
    exact (List.pairwise_pair (R := fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)).2 (apart_comm hp)

end

end ProverX64V3Clmul.Runtime.Witness.Joint
