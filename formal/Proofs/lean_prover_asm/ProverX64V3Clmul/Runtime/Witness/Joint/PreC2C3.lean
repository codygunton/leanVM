import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Witness.ColdFill
import ProverAsm.Contract.Prove.ImageTables
import ProverAsm.Bus.X64.Kit
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The preconditions of the C2 and C3 rows hold at states on the joint host

A contract whose precondition no state meets says nothing. Here one entry state on `hostS` meets each precondition of
the contracts of `JointC2.lean` and `JointC3.lean`. Every state has the memory `dP` (`ColdFill.dC` at `hostS`'s
addresses: Prove's image, the runtime's heap with `TABLES`' two blocks, data memory below `0x40001000`), RSP at
`0x40000008`, and its arguments in the zero bytes from `0x200002C0` to `0x28000000`. The runtime is `wrt 64` at `σC`
(`ColdFill.rtPreC`).

- `keccakF_pre`: `KeccakFPre`, the state of zero lanes at `0x20001000`.
- `firstNonce_pre`: `FirstNoncePre`, the zero template, position `0`.
- `linear_pre`: `LinearPre`, the zero positions at `0x20100000`, the output at `0x20200000`.
- `hashMany_pre`: `HashManyPre 64`, one digest of an 8-byte input.
- `leafHash_pre`: `LeafHashPre 64`, a `Direct` hasher of rows of no bytes, one digest.
- `duplex_pre`, `observe_pre`: `DuplexPre`, `ObservePre` of the zero sponge `sponge0` (and the scalar `0`).
- `addScalar_pre`, `addRoot_pre`, `intoProof_pre`: a `ProverState` of `sponge0` with an empty proof and no openings
  at `0x20006000`, the runtime's precondition at the call's stack.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Witness ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All
open ProverAsm.Statement ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The memory -/

/-- Prove's image at the host's addresses, data memory below `0x40001000`. -/
abbrev dP : DataMem := ColdFill.dC slotOf (PlaceCells.startOf cellsAt)

/-- A state with RSP at `0x40000008` in `dP`. -/
structure AtP (m : MachineData) : Prop where
  rsp : rspOf m = 0x40000008#64
  dmem : m.dmem = dP

theorem sub_eq {n : Nat} (hn : n ≤ 0x40000008) :
    (0x40000008#64 - BitVec.ofNat 64 n) = BitVec.ofNat 64 (0x40000008 - n) := by
  rw [show (0x40000008#64 : BitVec 64) = BitVec.ofNat 64 (0x40000008 - n) + BitVec.ofNat 64 n by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hn], BitVec.add_sub_cancel]

theorem ofNat_toNat {A : Nat} (h : A < 2 ^ 64) : (BitVec.ofNat 64 A).toNat = A := by
  rw [BitVec.toNat_ofNat]
  omega

/-- The bytes `l` of zeros, in the arguments' zero bytes. -/
theorem zeroAt {A : Nat} {l : List UInt8} (h0 : 0x200002C0 ≤ A) (h1 : A + l.length ≤ 0x28000000)
    (hz : ∀ i < l.length, l.getD i 0 = 0) : BytesAt dP (BitVec.ofNat 64 A) l :=
  ColdFill.holds_of (by omega) fun i hi ↦ by
    rw [ColdFill.bytC_args (by omega), hz i hi]
    unfold ColdFill.bytA
    rw [ite_eq_right (show ¬ A + i < 0x20000060 by omega),
      ite_eq_right (show ¬ (0x20000100 ≤ A + i ∧ A + i < 0x200002C0) by omega)]

/-- A word `0` in the arguments' zero bytes. -/
theorem zeroWord {A n : Nat} (h0 : 0x200002C0 ≤ A) (h1 : A + n ≤ 0x28000000) :
    ProverAsm.Runtime.WordAt dP (BitVec.ofNat 64 A) n 0 :=
  ColdFill.word_of (by omega) (Nat.pow_pos (by decide)) fun i hi ↦ by
    rw [ColdFill.bytC_args (by omega)]
    unfold ColdFill.bytA
    rw [ite_eq_right (show ¬ A + i < 0x20000060 by omega),
      ite_eq_right (show ¬ (0x20000100 ≤ A + i ∧ A + i < 0x200002C0) by omega), Nat.zero_div]
    rfl

namespace AtP
variable {m : MachineData} (h : AtP m)
include h

theorem stack {n : Nat} (hn : n ≤ 0x1000000) : StackOk m n := by
  refine ⟨by rw [h.rsp, ofNat_toNat (by decide)]; omega, by rw [h.rsp]; decide, ?_⟩
  rw [h.rsp, h.dmem, sub_eq (by omega)]
  exact ColdFill.dX_mapped (by omega)

/-- The bytes of the call's stack, `n` bytes below RSP and the return address. -/
theorem stack_rg {n : Nat} (hn : n ≤ 0x1000000) {q : BitVec 64} (hq : scratchRet m n q) :
    0x40000008 - n ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  unfold scratchRet at hq
  rw [h.rsp, sub_eq (by omega)] at hq
  have := rgN hq (by omega)
  omega

theorem stackRegion_eq (n : Nat) (hn : n ≤ 0x1000000) :
    stackRegion m n = (BitVec.ofNat 64 (0x40000008 - n), n + 8) := by
  unfold stackRegion
  rw [h.rsp, sub_eq (by omega)]

theorem buf {S A n : Nat} (hS : S ≤ 0x1000000) (_h0 : 0x200002C0 ≤ A) (h1 : A + n ≤ 0x28000000) :
    BufAt m S (BitVec.ofNat 64 A) n := by
  refine ⟨by rw [h.dmem]; exact ColdFill.dX_mapped (by omega), by unfold NoWrap; rw [ofNat_toNat (by omega)]; omega,
    ?_⟩
  unfold Apart stackOf
  rw [h.rsp, sub_eq (by omega), ofNat_toNat (by omega), ofNat_toNat (by omega)]
  omega

theorem mapped {A n : Nat} (h1 : A + n ≤ 0x40001000) : Mapped m.dmem (BitVec.ofNat 64 A) n := by
  rw [h.dmem]
  exact ColdFill.dX_mapped h1

end AtP

/-! ## The image's tables -/

/-- A byte of a table of Prove's image is below `0x5000000` or in the thread block. -/
theorem tableByte {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) {q : BitVec 64}
    (hq : InRange (Kraken.label! t.1).toBitVec t.2.length q) :
    q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) :=
  ColdFill.imageC factsS ⟨_, fixed_region (table_fixed ht), hq⟩

theorem tableNoWrap {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) :
    NoWrap (Kraken.label! t.1).toBitVec t.2.length :=
  (ColdFill.linkC factsS).link.noWrap _ (List.mem_append_left _ (table_fixed ht))

theorem tableData {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) : TableDataAt dP t :=
  (ColdFill.fileC factsS).table t ht

/-- The `n` bytes from `A`, between the image and the thread block, are apart from a table. -/
theorem apartTable {A n : Nat} (h0 : 0x5000000 ≤ A) (h1 : A + n ≤ 0x30000000) (hn : 0 < n)
    {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) (hpos : 0 < t.2.length) :
    Apart (BitVec.ofNat 64 A) n (Kraken.label! t.1).toBitVec t.2.length :=
  apart_of_disjoint (by unfold NoWrap; rw [ofNat_toNat (by omega)]; omega) (tableNoWrap ht) hn hpos fun q hq hq' ↦ by
    have := rgN hq (by omega)
    have := tableByte ht hq'
    omega

/-- The `n` bytes from `A`, above the thread block, are apart from a table. -/
theorem apartTableHi {A n : Nat} (h0 : 0x300000A0 ≤ A) (h1 : A + n < 2 ^ 64) (hn : 0 < n)
    {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) (hpos : 0 < t.2.length) :
    Apart (BitVec.ofNat 64 A) n (Kraken.label! t.1).toBitVec t.2.length :=
  apart_of_disjoint (by unfold NoWrap; rw [ofNat_toNat (by omega)]; omega) (tableNoWrap ht) hn hpos fun q hq hq' ↦ by
    have := rgN hq (by omega)
    have := tableByte ht hq'
    omega

theorem apart_comm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := Or.comm.mp h

theorem apartTables {A n : Nat} (h0 : 0x5000000 ≤ A) (h1 : A + n ≤ 0x30000000) (hn : 0 < n)
    {ts : List (Label × List UInt8)} (hsub : ts ⊆ proveImageAll.tables) (hpos : ∀ t ∈ ts, 0 < t.2.length) :
    ApartTables (BitVec.ofNat 64 A) n ts := fun t ht ↦ apartTable h0 h1 hn (hsub ht) (hpos t ht)

theorem AtP.tables {m : MachineData} (h : AtP m) {S : Nat} (hS : S ≤ 0x1000000) {ts : List (Label × List UInt8)}
    (hsub : ts ⊆ proveImageAll.tables) (hpos : ∀ t ∈ ts, 0 < t.2.length) : TablesAt m S ts :=
  tablesAt_of (h.stack hS) (fun t ht ↦ by rw [h.dmem]; exact tableData (hsub ht)) (fun t ht ↦ tableNoWrap (hsub ht))
    hpos fun t ht q hq hx ↦ by
      have := tableByte (hsub ht) hq
      have := h.stack_rg hS hx
      omega

/-- The round constants. -/
theorem rc_mem : (Keccak.rcLabel, Keccak.rcBytes) ∈ proveImageAll.tables :=
  keccakFTables_sub (by unfold Keccak.keccakFTables; exact List.mem_singleton_self _)

theorem rcAt {m : MachineData} (h : AtP m) : RcAt m.dmem := by
  rw [h.dmem]
  exact (tableData rc_mem).1

/-! ## The runtime -/

theorem AtP.rtPre {m : MachineData} (h : AtP m) {B S : Nat} (hS : S ≤ 0x1000000) : RtPre (wrt B) S ColdFill.σC m := by
  have hc := ColdFill.rtPreC (B := B) (S := S) factsS hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h.stack hS, h.dmem ▸ h2, h.dmem ▸ h3, fun p hp ↦ h4 p ?_, h.dmem ▸ h5, fun l hl i hi hs ↦ h6 l hl i hi ?_⟩
  · unfold scratchRet at hp ⊢; rw [h.rsp] at hp; exact hp
  · unfold scratchRet at hs ⊢; rw [h.rsp] at hs; exact hs

/-- The runtime owns nothing from `0x20000000`. -/
theorem not_own {p : BitVec 64} (hp : 0x20000000 ≤ p.toNat) : ¬ ColdFill.σC.own p := fun ho ↦ by
  have := ColdFill.own_iff.1 ho
  omega

/-- The runtime owns no byte of a table. -/
theorem not_own_table {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) {p : BitVec 64}
    (hp : InRange (Kraken.label! t.1).toBitVec t.2.length p) : ¬ ColdFill.σC.own p := fun ho ↦ by
  have := ColdFill.own_iff.1 ho
  have := tableByte ht hp
  omega

/-- The `n` bytes from `A`, above the GOT slots, hold none of them. -/
theorem gotApart {A n : Nat} (h0 : 4744 ≤ A) (h1 : A + n < 2 ^ 64) : GotApart (BitVec.ofNat 64 A) n := by
  intro l hl i hi hin
  obtain ⟨e, -, h2⟩ := factsS.slot l (List.mem_append_right _ hl)
  have hp : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
    rw [e, EntryLoaded.nat_add (by omega)]
    omega
  have := rgN hin (by omega)
  omega

/-- A region of the arguments' zero bytes as `Regions` asks. -/
theorem regionsOne {m : MachineData} (h : AtP m) {S A n : Nat} (hS : S ≤ 0x1000000) (h0 : 0x200002C0 ≤ A)
    (h1 : A + n ≤ 0x28000000) : ProverAsm.Statement.Commit.X64.Regions ColdFill.σC m S [(BitVec.ofNat 64 A, n)] := by
  refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
  obtain rfl := List.mem_singleton.1 hr
  have hb := h.buf (S := S) hS h0 h1
  refine ⟨⟨hb.2.1, hb.2.2⟩, fun i hi ↦ not_own ?_, gotApart (by omega) (by omega)⟩
  show 0x20000000 ≤ (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat
  rw [EntryLoaded.nat_add (by omega)]
  omega

/-- The GOT slots of `syms`, from the runtime's precondition, apart from the `n` bytes from `A`. -/
theorem gotAtOne {m : MachineData} (h : AtP m) {S A n : Nat} (hS : S ≤ 0x1000000) (h0 : 0x200002C0 ≤ A)
    (h1 : A + n ≤ 0x28000000) (hn : 0 < n) {syms : List Label} (hs : syms.Sublist runtimeSyms) :
    GotAt m S [(BitVec.ofNat 64 A, n)] syms := by
  have := (ProverAsm.Bus.X64.gotAt_of_regions (h.rtPre (B := 64) hS) (regionsOne h hS h0 h1) hs).1
  rwa [List.filter_singleton, show (decide (0 < n)) = true from decide_eq_true hn, Bool.cond_true] at this

/-! ## `keccak_f`, `first_nonce`, `linear` -/

/-- A call of `keccak_f` on the zero lanes at `0x20001000`. -/
def mKeccakF : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20001000 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atKeccakF : AtP mKeccakF := ⟨rfl, rfl⟩

/-- **`mKeccakF` meets `keccak_f`'s precondition.** -/
theorem keccakF_pre : Keccak.KeccakFPre mKeccakF :=
  ⟨rfl, atKeccakF.stack (by decide), atKeccakF.tables (by decide) keccakFTables_sub keccakFTables_pos,
    atKeccakF.buf (by decide) (by decide) (by decide),
    apartTables (by decide) (by decide) (by decide) keccakFTables_sub keccakFTables_pos⟩

/-- A call of `first_nonce` on the zero template at `0x20001000`, position `0`, the nonces from `0` to `64`, the mask
`0xf`. -/
def mFirstNonce : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20001000, rsi := 0, rdx := 0, rcx := 64, r8 := 0xf }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atFirstNonce : AtP mFirstNonce := ⟨rfl, rfl⟩

/-- **`mFirstNonce` meets `first_nonce`'s precondition.** -/
theorem firstNonce_pre : Keccak.FirstNoncePre mFirstNonce :=
  ⟨rfl, atFirstNonce.stack (by decide), atFirstNonce.tables (by decide) firstNonceTables_sub firstNonceTables_pos,
    atFirstNonce.buf (by decide) (by decide) (by decide), by decide⟩

/-- A call of `linear` on the zero positions at `0x20100000`, the output at `0x20200000`. -/
def mLinear : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20100000, rsi := 0x20200000 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atLinear : AtP mLinear := ⟨rfl, rfl⟩

/-- **`mLinear` meets `linear`'s precondition.** -/
theorem linear_pre : Keccak.LinearPre mLinear :=
  ⟨rfl, atLinear.stack (by decide), atLinear.tables (by decide) linearTables_sub linearTables_pos,
    atLinear.buf (by decide) (by decide) (by decide), atLinear.buf (by decide) (by decide) (by decide),
    Or.inr (by decide), apartTables (by decide) (by decide) (by decide) linearTables_sub linearTables_pos⟩

/-! ## `hash_many_from_state_uninit` and `LeafHasher::hash` -/

/-- A call of `hash_many_from_state_uninit`: an input of 8 zero bytes at `0x2000A000`, the zero lanes at `0x20001000`,
one digest at `0x2000B000`. -/
def mHashMany : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x2000A000, rsi := 8, rdx := 8, rcx := 0x20001000, r8 := 0x2000B000,
            r9 := 32 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atHashMany : AtP mHashMany := ⟨rfl, rfl⟩

/-- **The rule on the library's data** at such a call, for the runtime `wrt 64`: the runtime owns no byte of the stack and none of the `n` bytes from `A`. -/
theorem AtP.dataRule {m : MachineData} (h : AtP m) (hdf : m.df = false) {S A n : Nat} (hS : S ≤ 0x1000000) (h0 : 0x200002C0 ≤ A)
    (h1 : A + n ≤ 0x28000000) : DataRule (wrt 64) (fun p ↦ scratchRet m S p ∨ InRange (BitVec.ofNat 64 A) n p) m :=
  .of_inv ⟨by rw [h.rsp]; decide, hdf⟩ (h.rtPre (B := 64) hS).2.1 fun p hp ↦ hp.elim ((h.rtPre (B := 64) hS).2.2.2.1 p) fun hp ↦
    not_own (by have := rgN hp (by omega); omega)

/-- **`mHashMany` meets `hash_many_from_state_uninit`'s precondition** with 64 bytes for `memcpy`. -/
theorem hashMany_pre : Keccak.HashManyPre (wrt 64) 64 mHashMany :=
  ⟨atHashMany.dataRule rfl (A := 0x2000B000) (n := 32) (by decide) (by decide) (by decide), atHashMany.stack (by decide), atHashMany.tables (by decide) hashManyTables_sub hashManyTables_pos,
    by decide, by decide, by decide, atHashMany.buf (by decide) (by decide) (by decide),
    atHashMany.buf (by decide) (by decide) (by decide), atHashMany.buf (by decide) (by decide) (by decide),
    Or.inr (by decide), Or.inr (by decide),
    apartTables (by decide) (by decide) (by decide) hashManyTables_sub hashManyTables_pos,
    gotAtOne atHashMany (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- A call of `LeafHasher::hash`: a `Direct` hasher of rows of no bytes at `0x20009000` (its 224 bytes zero), no row
bytes at `0x2000C000`, one digest at `0x2000D000`. -/
def mLeafHash : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20009000, rsi := 0x2000C000, rdx := 0, rcx := 0x2000D000, r8 := 1 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atLeafHash : AtP mLeafHash := ⟨rfl, rfl⟩

/-- The hasher at `0x20009000`: `Direct`, rows of no bytes. -/
theorem hasherAt : Keccak.LeafHasherAt dP (BitVec.ofNat 64 0x20009000) false 0 0 :=
  ⟨zeroWord (by decide) (by decide), by rw [← BitVec.ofNat_add]; exact zeroWord (by decide) (by decide),
    fun h ↦ absurd h (by decide)⟩

/-- **`mLeafHash` meets `LeafHasher::hash`'s precondition** with 64 bytes for `memset` and `memcpy`. -/
theorem leafHash_pre : Keccak.LeafHashPre (wrt 64) 64 mLeafHash := by
  have hg := gotAtOne atLeafHash (S := Keccak.leafHashStack 64) (A := 0x2000D000) (n := 32) (by decide) (by decide)
    (by decide) (by decide) (syms := ["memcpy", "memset"]) (by decide)
  refine ⟨atLeafHash.dataRule rfl (A := 0x2000D000) (n := 32) (by decide) (by decide) (by decide), atLeafHash.stack (by decide), atLeafHash.tables (by decide) hashManyTables_sub hashManyTables_pos,
    ⟨false, 0, 0, hasherAt, fun h ↦ absurd h (by decide), by decide⟩, by decide, by decide,
    atLeafHash.buf (by decide) (by decide) (by decide), atLeafHash.buf (by decide) (by decide) (by decide),
    atLeafHash.buf (by decide) (by decide) (by decide), Or.inr (by decide), Or.inr (by decide),
    apartTables (by decide) (by decide) (by decide) hashManyTables_sub hashManyTables_pos,
    ⟨fun l hl ↦ hg.1 l ?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    exact hl.symm
  · have hp := (List.pairwise_pair (R := fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)).1 hg.2
    exact (List.pairwise_pair (R := fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)).2 (apart_comm hp)

/-! ## `duplex` and `observe` -/

/-- The sponge: the zero state, nothing waiting. -/
def sponge0 : Sponge := ⟨Vector.replicate 25 0, [], none⟩

/-- A state of `sponge0`, its spare bytes zero. -/
def stateV : List UInt8 :=
  groundBytes sponge0.ground (List.replicate scalarSize 0) ++ lanesBytes (duplexInput sponge0) ++
    wordBytes sponge0.pending.length.toUInt64

theorem stateV_stateBytes : StateBytes stateV sponge0 :=
  ⟨Nat.zero_le _, List.replicate scalarSize 0, List.length_replicate, rfl⟩

theorem length_stateV : stateV.length = 240 :=
  NativeProver.Transcript.length_stateBytes stateV_stateBytes

theorem stateV_zero : ∀ i < stateV.length, stateV.getD i 0 = 0 := by heavy_decide

/-- The zero sponge's state at `A`. -/
theorem fsAt {A : Nat} (h0 : 0x200002C0 ≤ A) (h1 : A + 240 ≤ 0x28000000) : FsAt dP (BitVec.ofNat 64 A) sponge0 :=
  ⟨stateV, stateV_stateBytes, zeroAt h0 (by rw [length_stateV]; exact h1) stateV_zero⟩

/-- The scalar `0` at `A`. -/
theorem zeroE {A : Nat} (h0 : 0x200002C0 ≤ A) (h1 : A + 24 ≤ 0x28000000) :
    BytesAt dP (BitVec.ofNat 64 A) (0 : LeanVM.Parameters.E).toBytes :=
  zeroAt h0 (by rw [show (0 : LeanVM.Parameters.E).toBytes.length = 24 by decide]; exact h1) (by decide)

/-- The stack's region and a table are apart, for a stack of at most `0x1000000` bytes. -/
theorem stackTable {m : MachineData} (h : AtP m) {n : Nat} (hn : n ≤ 0x1000000) {t : Label × List UInt8}
    (ht : t ∈ proveImageAll.tables) (hpos : 0 < t.2.length) :
    Apart (stackRegion m n).1 (stackRegion m n).2 (Kraken.label! t.1).toBitVec t.2.length := by
  rw [h.stackRegion_eq n hn]
  exact apartTableHi (by omega) (by omega) (by omega) ht hpos

/-- Two numeric regions, the first above the other. -/
theorem apartLt {A n B k : Nat} (h : B + k ≤ A) (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) :
    Apart (BitVec.ofNat 64 A) n (BitVec.ofNat 64 B) k := by
  unfold Apart
  rw [ofNat_toNat hA, ofNat_toNat hB]
  omega

/-- The stack's region is above a region of the arguments' zero bytes. -/
theorem stackArg {m : MachineData} (h : AtP m) {n A k : Nat} (hn : n ≤ 0x1000000) (hA : A + k ≤ 0x28000000) :
    Apart (stackRegion m n).1 (stackRegion m n).2 (BitVec.ofNat 64 A) k := by
  rw [h.stackRegion_eq n hn]
  exact apartLt (by omega) (by omega) (by omega)

theorem rc_pos : 0 < Keccak.rcBytes.length :=
  keccakFTables_pos _ (by unfold Keccak.keccakFTables; exact List.mem_singleton_self _)

/-- The four regions of a call of `duplex` or `observe`: the stack, the round constants, two of the arguments'
zero bytes. -/
theorem disjoint4 {m : MachineData} (h : AtP m) {n A k B j : Nat} (hn : n ≤ 0x1000000) (hA0 : 0x200002C0 ≤ A)
    (hk : 0 < k) (hj : 0 < j) (hAB : A + k ≤ B) (hB : B + j ≤ 0x28000000) :
    Disjoint [stackRegion m n, (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (BitVec.ofNat 64 A, k), (BitVec.ofNat 64 B, j)] := by
  have hrc : Apart (BitVec.ofNat 64 A) k ProverAsm.Statement.TranscriptTier.rcAddr rcSize := apartTable (by omega) (by omega) hk rc_mem rc_pos
  have hrc' : Apart (BitVec.ofNat 64 B) j ProverAsm.Statement.TranscriptTier.rcAddr rcSize := apartTable (by omega) (by omega) hj rc_mem rc_pos
  refine ⟨?_, .cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ nomatch h) .nil)))⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [h.stackRegion_eq n hn]; unfold NoWrap; rw [ofNat_toNat (by omega)]; omega
    · exact tableNoWrap rc_mem
    · unfold NoWrap; rw [ofNat_toNat (by omega)]; omega
    · unfold NoWrap; rw [ofNat_toNat (by omega)]; omega
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact stackTable h hn rc_mem rc_pos
    · exact stackArg h hn (by omega)
    · exact stackArg h hn hB
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact apart_comm hrc
    · exact apart_comm hrc'
  · intro r hr
    obtain rfl := List.mem_singleton.1 hr
    exact apart_comm (apartLt hAB (by omega) (by omega))

/-- A call of `duplex`: the challenge's 24 bytes at `0x20005000`, the zero sponge's state at `0x20003000`. -/
def mDuplex : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20005000, rsi := 0x20003000 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atDuplex : AtP mDuplex := ⟨rfl, rfl⟩

/-- **`mDuplex` meets `duplex`'s precondition** for the zero sponge. -/
theorem duplex_pre : DuplexPre sponge0 mDuplex := by
  have hd := disjoint4 atDuplex (n := duplexStack) (A := 0x20003000) (k := stateSize) (B := 0x20005000)
    (j := scalarSize) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨rfl, atDuplex.stack (by decide), rcAt atDuplex, fsAt (by decide) (by decide),
    atDuplex.mapped (by decide), ?_⟩
  -- the regions in `DuplexPre`'s order: the stack, the constants, the state, the challenge
  exact hd

/-- A call of `observe`: the zero sponge's state at `0x20003000`, the scalar `0` at `0x20004000`. -/
def mObserve : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20003000, rsi := 0x20004000 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atObserve : AtP mObserve := ⟨rfl, rfl⟩

/-- **`mObserve` meets `observe`'s precondition** for the zero sponge and the scalar `0`. -/
theorem observe_pre : ObservePre sponge0 0 mObserve :=
  ⟨rfl, atObserve.stack (by decide), rcAt atObserve, fsAt (by decide) (by decide), rfl, zeroE (by decide) (by decide),
    disjoint4 atObserve (n := observeStack) (A := 0x20003000) (k := stateSize) (B := 0x20004000) (j := scalarSize)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ## `ProverState`'s methods -/

/-- The heap of a `ProverState` with an empty proof and no openings: no block. -/
def h00 : PsHeap := ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩

theorem h00_blocks : h00.blocks = [] := rfl

/-- An empty `Vec` with capacity `0` and pointer `0` at `A`. -/
theorem vecHdr0 {A : Nat} (h0 : 0x200002C0 ≤ A) (h1 : A + 24 ≤ 0x28000000) :
    VecHdrAt dP (BitVec.ofNat 64 A) ⟨0, 0⟩ 0 :=
  ⟨zeroWord h0 (by omega), by rw [← BitVec.ofNat_add]; exact zeroWord (by omega) (by omega),
    by rw [← BitVec.ofNat_add]; exact zeroWord (by omega) (by omega), Nat.le_refl _⟩

/-- **A `ProverState` of the zero sponge, an empty proof and no openings, at `A`.** -/
theorem psAt {A : Nat} (h0 : 0x200002C0 ≤ A) (h1 : A + psSize ≤ 0x28000000) :
    ProverStateAt ColdFill.σC dP (BitVec.ofNat 64 A) sponge0 [] [] h00 := by
  have e1 : proofOff = 240 := rfl
  have e2 : openingsOff = 264 := rfl
  have e3 : psSize = 288 := rfl
  refine ⟨fsAt h0 (by omega), ⟨?_, fun b hb ↦ by simp [VecHdr.block, h00] at hb,
      fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, ?_,
    fun b hb ↦ by simp [VecHdr.block, h00] at hb, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
  · rw [← BitVec.ofNat_add]
    exact vecHdr0 (by omega) (by omega)
  · rw [← BitVec.ofNat_add]
    exact vecHdr0 (by omega) (by omega)
  · rw [h00_blocks]
    refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.1 hr
    unfold NoWrap
    rw [ofNat_toNat (by omega)]
    omega

/-- No byte of the round constants or of regions from `0x20000000` is the runtime's. -/
theorem notOwned {rs : List Region} (hrs : ∀ r ∈ rs, r = (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) ∨
    ∃ A n, r = (BitVec.ofNat 64 A, n) ∧ 0x20000000 ≤ A ∧ A + n < 2 ^ 64) : NotOwned ColdFill.σC rs := by
  rintro p ⟨r, hr, hp⟩
  rcases hrs r hr with rfl | ⟨A, n, rfl, h0, h1⟩
  · exact not_own_table rc_mem hp
  · have := rgN hp h1
    exact not_own (by omega)

/-- A call on the `ProverState` at `0x20006000`, the scalar `0` at `0x20004000`. -/
def mAddScalar : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20006000, rsi := 0x20004000 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atAddScalar : AtP mAddScalar := ⟨rfl, rfl⟩

/-- **`mAddScalar` meets `add_scalar`'s precondition** for the runtime `wrt 64` at 144 bytes, the zero sponge, an
empty proof, no openings and the scalar `0`. -/
theorem addScalar_pre : AddScalarPre (wrt 64) 144 ColdFill.σC sponge0 [] [] h00 0 mAddScalar :=
  ⟨⟨rfl, by decide, atAddScalar.rtPre (by decide), psAt (by decide) (by decide),
      disjoint4 atAddScalar (n := addScalarStack 144) (A := 0x20004000) (k := scalarSize) (B := 0x20006000)
        (j := psSize) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      notOwned (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl)
        · exact .inr ⟨0x20006000, psSize, rfl, by decide, by decide⟩
        · exact .inl rfl
        · exact .inr ⟨0x20004000, scalarSize, rfl, by decide, by decide⟩),
      gotApart (by decide) (by decide)⟩,
    rcAt atAddScalar, rfl, zeroE (by decide) (by decide)⟩

/-- The digest of zeros. -/
def root0 : Digest256 := Vector.replicate 4 0

/-- A call on the `ProverState` at `0x20006000`, the zero root at `0x20002000`. -/
def mAddRoot : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20006000, rsi := 0x20002000 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atAddRoot : AtP mAddRoot := ⟨rfl, rfl⟩

/-- **`mAddRoot` meets `add_root`'s precondition** for the runtime `wrt 64` at 144 bytes, the zero sponge, an empty
proof, no openings and the zero root. -/
theorem addRoot_pre : AddRootPre (wrt 64) 144 ColdFill.σC sponge0 [] [] h00 root0 mAddRoot :=
  ⟨⟨rfl, by decide, atAddRoot.rtPre (by decide), psAt (by decide) (by decide),
      disjoint4 atAddRoot (n := addRootStack 144) (A := 0x20002000) (k := digestSize) (B := 0x20006000)
        (j := psSize) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      notOwned (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl)
        · exact .inr ⟨0x20006000, psSize, rfl, by decide, by decide⟩
        · exact .inl rfl
        · exact .inr ⟨0x20002000, digestSize, rfl, by decide, by decide⟩),
      gotApart (by decide) (by decide)⟩,
    rcAt atAddRoot, rfl, zeroAt (by decide) (by decide) (by decide)⟩

/-- A call of `into_proof`: the result's 24 bytes at `0x20008000`, the `ProverState` at `0x20006000`. -/
def mIntoProof : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20008000, rsi := 0x20006000 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atIntoProof : AtP mIntoProof := ⟨rfl, rfl⟩

/-- **`mIntoProof` meets `into_proof`'s precondition** for the runtime `wrt 64` at 144 bytes, the zero sponge, an
empty proof and no openings. -/
theorem intoProof_pre : IntoProofPre (wrt 64) 144 ColdFill.σC sponge0 [] [] h00 mIntoProof := by
  have hn : intoProofStack 144 ≤ 0x1000000 := by decide
  have hs := atIntoProof.stackRegion_eq _ hn
  refine ⟨⟨rfl, by decide, atIntoProof.rtPre hn, psAt (by decide) (by decide), ?_,
      notOwned (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl)
        · exact .inr ⟨0x20006000, psSize, rfl, by decide, by decide⟩
        · exact .inr ⟨0x20008000, vecSize, rfl, by decide, by decide⟩),
      gotApart (by decide) (by decide)⟩,
    atIntoProof.mapped (by decide), gotApart (by decide) (by decide)⟩
  -- the stack, the result, the state: three numeric regions
  rw [h00_blocks, List.cons_append, List.singleton_append, hs]
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (unfold NoWrap; decide)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨apartLt (by decide) (by decide) (by decide), apartLt (by decide) (by decide) (by decide)⟩,
      apartLt (by decide) (by decide) (by decide)⟩

#guard_axioms keccakF_pre
#guard_axioms firstNonce_pre
#guard_axioms linear_pre
#guard_axioms hashMany_pre
#guard_axioms leafHash_pre
#guard_axioms duplex_pre
#guard_axioms observe_pre
#guard_axioms addScalar_pre
#guard_axioms addRoot_pre
#guard_axioms intoProof_pre
end ProverX64V3Clmul.Runtime.Witness.Joint
