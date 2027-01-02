import ProverX64V3Clmul.Runtime.Witness.Joint.PreC2C3
import XmssAsm.Witness.Mem
import ProverAsm.Runtime.LibcWitness.HeapAlloc
import ProverAsm.Contract.Prove.ImageProject
import ProverAsm.Contract.Prove.HoldCommit
import ProverAsm.Commit.X64.Absorb.Placed

/-!
# `absorb`'s precondition holds at a state on the joint host

C2.07 (absorb): `AbsorbSpec (wrt 64) (absorbStack 64) 4` on `hostS` (`JointC2.lean`). Here one entry state `mA` meets
its precondition `AbsorbPre`:

- the memory `dA`: `dP` (`PreC2C3.lean`) after three allocations by the witness's allocator (`HeapInv.alloc`), the
  bump word and each block's header written: the nodes' buffer `q1` (32 bytes), the counters' outer box `q2` (16) and
  level `0`'s box `q3` (8); then the outer box's two words and the 328 bytes of a `MerkleBuilder` at `0x20010000`;
- the runtime `wrt 64` at `σA`, `ColdFill.σC` with the three blocks live;
- the builder of one leaf (`stA`): no cut, a `Direct` leaf hasher of 8-byte rows, the batch width `4`, no node, its
  flags not initialized (the `Once` word `3`); one row of one zero word at `0x20020000`, from leaf `0`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Witness ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All
open ProverAsm.Statement ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Commit.Merkle
open XmssAsm.Witness (storeBytes HoldsAt holdsAt_storeBytes holdsAt_storeBytes_other)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost


/-! ## Writing bytes -/

theorem foldl_insert_ne (base p : BitVec 64) : ∀ (l : List (UInt8 × Nat)) (m : _root_.Mem 64),
    (∀ x ∈ l, base + BitVec.ofNat 64 x.2 ≠ p) →
      (l.foldl (fun acc (b', i') => acc.insert (base + BitVec.ofNat 64 i') b') m).get? p = m.get? p := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons y ys ih =>
    intro m hy
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hy x (List.mem_cons_of_mem _ hx))]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hbf : (base + BitVec.ofNat 64 y.2 == p) = false := beq_false_of_ne (hy y List.mem_cons_self)
    simp [hbf]

/-- Writing `bs` from `A` leaves every byte outside them. -/
theorem storeOut (d : DataMem) {A : Nat} (bs : List UInt8) (hA : A + bs.length < 2 ^ 64) {p : BitVec 64}
    (hout : p.toNat < A ∨ A + bs.length ≤ p.toNat) : (storeBytes d (BitVec.ofNat 64 A) bs).get? p = d.get? p := by
  unfold storeBytes
  refine foldl_insert_ne _ p bs.zipIdx d fun x hx heq => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx, Nat.zero_add] at heq
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : A + j < 2 ^ 64)] at hnat
  omega

/-- Writing keeps data memory. -/
theorem storeKept (d : DataMem) {A : Nat} (bs : List UInt8) (hA : A + bs.length < 2 ^ 64) :
    Kept d (storeBytes d (BitVec.ofNat 64 A) bs) := fun p hp => by
  have hp' := p.isLt
  by_cases h : p.toNat < A ∨ A + bs.length ≤ p.toNat
  · rw [storeOut d bs hA h]; exact hp
  · have hi : p = BitVec.ofNat 64 A + BitVec.ofNat 64 (p.toNat - A) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat_toNat (by omega), ofNat_toNat (by omega)]
      omega
    rw [hi, holdsAt_storeBytes d _ bs (by omega) _ (by omega)]
    rfl

/-- Bytes `l` inside the bytes `bs` at `a`, from their `o`-th. -/
theorem bytesIn {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (o : Nat) (l : List UInt8)
    (hl : o + l.length ≤ bs.length) (hb : ∀ i < l.length, bs.getD (o + i) 0 = l.getD i 0) :
    BytesAt d (a + BitVec.ofNat 64 o) l := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by omega), ← List.getD_eq_getElem _ 0, hb i hi,
    List.getD_eq_getElem _ _ hi]

/-- A word inside the bytes `bs` at `a`, from their `o`-th. -/
theorem wordIn {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (o n v : Nat)
    (hl : o + n ≤ bs.length) (hv : v < 256 ^ n) (hb : ∀ i < n, bs.getD (o + i) 0 = UInt8.ofNat (v / 256 ^ i)) :
    ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 o) n v :=
  wordAt_of_digits hv fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by omega), ← List.getD_eq_getElem _ 0, hb i hi]

theorem inR {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-! ## The memory -/

/-- A word's 8 bytes. -/
abbrev wb (v : Nat) : List UInt8 := LeanVM.Protocol.KeccakHash.wordBytes v.toUInt64

theorem length_wb (v : Nat) : (wb v).length = 8 := NativeRustc.length_wordBytes _

/-- The bump word's address. -/
abbrev bumpA : Nat := 0x10000000

/-- The first allocation: the nodes' buffer, 32 bytes at `0x10100040`. -/
def d1 : DataMem := storeBytes (storeBytes dP (BitVec.ofNat 64 bumpA) (wb 0x10100060)) (BitVec.ofNat 64 0x10100038) (wb 32)

/-- The second: the counters' outer box, 16 bytes at `0x10100070`. -/
def d2 : DataMem := storeBytes (storeBytes d1 (BitVec.ofNat 64 bumpA) (wb 0x10100080)) (BitVec.ofNat 64 0x10100068) (wb 16)

/-- The third: level `0`'s box, 8 bytes at `0x10100090`. -/
def d3 : DataMem := storeBytes (storeBytes d2 (BitVec.ofNat 64 bumpA) (wb 0x101000A0)) (BitVec.ofNat 64 0x10100088) (wb 8)

/-- The outer box: level `0`'s box and its count of units, `1`. -/
def upB : List UInt8 := wb 0x10100090 ++ wb 1

/-- The builder's 328 bytes: the `Direct` hasher (tag `0`, rows of 8 bytes, the zero state), the nodes' `Vec` of one
node, the nodes' pointer, one leaf, no cut, the counters, the `Once` word `3`, one leaf, no cut. -/
def bldB : List UInt8 :=
  wb 0 ++ wb 8 ++ List.replicate 208 0 ++ wb 1 ++ wb 0x10100040 ++ wb 1 ++ wb 0x10100040 ++ wb 1 ++ wb 0 ++
    wb 0x10100070 ++ wb 1 ++ List.replicate 16 0 ++ [3, 0, 0, 0, 0, 0, 0, 0] ++ wb 1 ++ wb 0

theorem length_upB : upB.length = 16 := by simp only [upB, List.length_append, length_wb]
theorem length_bldB : bldB.length = 328 := by
  simp only [bldB, List.length_append, length_wb, List.length_replicate, List.length_cons, List.length_nil]

/-- **The memory**: the three allocations, then the outer box and the builder. -/
def dA : DataMem := storeBytes (storeBytes d3 (BitVec.ofNat 64 0x10100070) upB) (BitVec.ofNat 64 0x20010000) bldB

/-- The bytes written: the bump word, the three headers and the outer box, the builder. -/
def WrN (x : Nat) : Prop :=
  (bumpA ≤ x ∧ x < bumpA + 8) ∨ (0x10100038 ≤ x ∧ x < 0x10100040) ∨ (0x10100068 ≤ x ∧ x < 0x10100080) ∨
    (0x10100088 ≤ x ∧ x < 0x10100090) ∨ (0x20010000 ≤ x ∧ x < 0x20010148)

theorem dA_out {p : BitVec 64} (hp : ¬ WrN p.toNat) : dA.get? p = dP.get? p := by
  unfold WrN at hp
  unfold dA d3 d2 d1
  rw [storeOut _ _ (by rw [length_bldB]; decide) (by rw [length_bldB]; omega),
    storeOut _ _ (by rw [length_upB]; decide) (by rw [length_upB]; omega),
    storeOut _ _ (by rw [length_wb]; decide) (by rw [length_wb]; omega),
    storeOut _ _ (by rw [length_wb]; decide) (by rw [length_wb]; omega),
    storeOut _ _ (by rw [length_wb]; decide) (by rw [length_wb]; omega),
    storeOut _ _ (by rw [length_wb]; decide) (by rw [length_wb]; omega),
    storeOut _ _ (by rw [length_wb]; decide) (by rw [length_wb]; omega),
    storeOut _ _ (by rw [length_wb]; decide) (by rw [length_wb]; omega)]

theorem kept01 : Kept dP d1 := fun p h =>
  storeKept _ _ (by rw [length_wb]; decide) p (storeKept _ _ (by rw [length_wb]; decide) p h)
theorem kept12 : Kept d1 d2 := fun p h =>
  storeKept _ _ (by rw [length_wb]; decide) p (storeKept _ _ (by rw [length_wb]; decide) p h)
theorem kept23 : Kept d2 d3 := fun p h =>
  storeKept _ _ (by rw [length_wb]; decide) p (storeKept _ _ (by rw [length_wb]; decide) p h)
theorem kept3A : Kept d3 dA := fun p h =>
  storeKept _ _ (by rw [length_bldB]; decide) p (storeKept _ _ (by rw [length_upB]; decide) p h)

theorem keptA : Kept dP dA := fun p h => kept3A p (kept23 p (kept12 p (kept01 p h)))

theorem mappedA {q : BitVec 64} (hq : q.toNat < 0x40001000) : (dA.get? q).isSome :=
  keptA q (ColdFill.dX_some hq)

theorem mappedA' {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped dA (BitVec.ofNat 64 A) n := fun i hi =>
  keptA _ (ColdFill.dX_mapped h i hi)

/-- Bytes of `dP` outside the written ones are bytes of `dA`. -/
theorem bytesA {a : BitVec 64} {l : List UInt8} (h : BytesAt dP a l)
    (hw : ∀ i < l.length, ¬ WrN (a + BitVec.ofNat 64 i).toNat) : BytesAt dA a l := fun i hi => by
  rw [dA_out (hw i hi)]
  exact h i hi

/-- The builder's bytes. -/
theorem holdsB : HoldsAt dA (BitVec.ofNat 64 0x20010000) bldB := holdsAt_storeBytes _ _ _ (by rw [length_bldB]; decide)

/-- The outer box's bytes. -/
theorem holdsUp : HoldsAt dA (BitVec.ofNat 64 0x10100070) upB :=
  holdsAt_storeBytes_other (holdsAt_storeBytes _ _ _ (by rw [length_upB]; decide))
    (by rw [length_upB, ofNat_toNat (by decide)]; decide) (by rw [length_bldB, ofNat_toNat (by decide)]; decide)
    (by rw [length_upB, length_bldB, ofNat_toNat (by decide), ofNat_toNat (by decide)]; decide)

/-! ## The heap -/

/-- The runtime's state after the three allocations. -/
abbrev σ1 : RtState := grant ColdFill.σC (BitVec.ofNat 64 0x10100040) 32
abbrev σ2 : RtState := grant σ1 (BitVec.ofNat 64 0x10100070) 16
abbrev σA : RtState := grant σ2 (BitVec.ofNat 64 0x10100090) 8

theorem own_σA {p : BitVec 64} (h : σA.own p) : ColdFill.σC.own p := h.1.1.1

/-- The machine of a memory, for `HeapInv.alloc`. -/
def mOf (d : DataMem) : MachineData := { mKeccakF with dmem := d }

/-- A word of two writes, the second elsewhere. -/
theorem word2 {d : DataMem} {A B v : Nat} {l : List UInt8} (hA : A + 8 < 2 ^ 64) (hB : B + l.length < 2 ^ 64)
    (hap : A + 8 ≤ B ∨ B + l.length ≤ A) (hv : v < 256 ^ 8)
    (hb : ∀ i < 8, (wb v).getD i 0 = UInt8.ofNat (v / 256 ^ i)) :
    ProverAsm.Runtime.WordAt (storeBytes (storeBytes d (BitVec.ofNat 64 A) (wb v)) (BitVec.ofNat 64 B) l)
      (BitVec.ofNat 64 A) 8 v := by
  have h := holdsAt_storeBytes_other (holdsAt_storeBytes d (BitVec.ofNat 64 A) (wb v) (by rw [length_wb]; decide))
    (bs' := l) (base := BitVec.ofNat 64 B) (by rw [length_wb, ofNat_toNat (by omega)]; omega)
    (by rw [ofNat_toNat (by omega)]; omega) (by rw [length_wb, ofNat_toNat (by omega), ofNat_toNat (by omega)]; omega)
  have := wordIn h 0 8 v (by rw [length_wb]) hv fun i hi => by rw [Nat.zero_add]; exact hb i hi
  have e : BitVec.ofNat 64 A + BitVec.ofNat 64 0 = BitVec.ofNat 64 A := by rw [← BitVec.ofNat_add, Nat.add_zero]
  rwa [e] at this

/-- A word just written. -/
theorem word1 {d : DataMem} {B v : Nat} (hv : v < 256 ^ 8)
    (hb : ∀ i < 8, (wb v).getD i 0 = UInt8.ofNat (v / 256 ^ i)) :
    ProverAsm.Runtime.WordAt (storeBytes d (BitVec.ofNat 64 B) (wb v)) (BitVec.ofNat 64 B) 8 v := by
  have := wordIn (holdsAt_storeBytes d (BitVec.ofNat 64 B) (wb v) (by rw [length_wb]; decide)) 0 8 v
    (by rw [length_wb]) hv fun i hi => by rw [Nat.zero_add]; exact hb i hi
  have e : BitVec.ofNat 64 B + BitVec.ofNat 64 0 = BitVec.ofNat 64 B := by rw [← BitVec.ofNat_add, Nat.add_zero]
  rwa [e] at this

/-- The bytes outside two writes. -/
theorem out2 {d : DataMem} {A B : Nat} {l l' : List UInt8} (hA : A + l.length < 2 ^ 64) (hB : B + l'.length < 2 ^ 64)
    {p : BitVec 64} (h1 : p.toNat < A ∨ A + l.length ≤ p.toNat) (h2 : p.toNat < B ∨ B + l'.length ≤ p.toNat) :
    (storeBytes (storeBytes d (BitVec.ofNat 64 A) l) (BitVec.ofNat 64 B) l').get? p = d.get? p := by
  rw [storeOut _ _ hB h2, storeOut _ _ hA h1]

theorem e1 : bumpNext 0x10100030 32 = 0x10100060 := by decide
theorem e2 : bumpNext 0x10100060 16 = 0x10100080 := by decide
theorem e3 : bumpNext 0x10100080 8 = 0x101000A0 := by decide

theorem bump_eq : bumpW = BitVec.ofNat 64 bumpA := rfl

theorem bump1 : ProverAsm.Runtime.WordAt d1 bumpW 8 (bumpNext 0x10100030 32) := by
  rw [e1, bump_eq]
  unfold d1
  exact word2 (by decide) (by rw [length_wb]; decide) (by rw [length_wb]; decide) (by decide) (by decide)

theorem bump2 : ProverAsm.Runtime.WordAt d2 bumpW 8 (bumpNext 0x10100060 16) := by
  rw [e2, bump_eq]
  unfold d2
  exact word2 (by decide) (by rw [length_wb]; decide) (by rw [length_wb]; decide) (by decide) (by decide)

theorem bump3 : ProverAsm.Runtime.WordAt d3 bumpW 8 (bumpNext 0x10100080 8) := by
  rw [e3, bump_eq]
  unfold d3
  exact word2 (by decide) (by rw [length_wb]; decide) (by rw [length_wb]; decide) (by decide) (by decide)

theorem hdr1 : ProverAsm.Runtime.WordAt d1 (BitVec.ofNat 64 (0x10100030 + 8)) 8 32 := by
  unfold d1
  exact word1 (by decide) (by decide)

theorem hdr2 : ProverAsm.Runtime.WordAt d2 (BitVec.ofNat 64 (0x10100060 + 8)) 8 16 := by
  unfold d2
  exact word1 (by decide) (by decide)

theorem hdr3 : ProverAsm.Runtime.WordAt d3 (BitVec.ofNat 64 (0x10100080 + 8)) 8 8 := by
  unfold d3
  exact word1 (by decide) (by decide)

theorem out1 : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
    ¬ (0x10100030 + 8 ≤ p.toNat ∧ p.toNat < 0x10100030 + 16) → d1.get? p = (mOf dP).dmem.get? p := fun p h1 h2 => by
  unfold d1
  exact out2 (by rw [length_wb]; decide) (by rw [length_wb]; decide) (by rw [length_wb]; simp only [bumpA]; omega) (by rw [length_wb]; omega)

theorem out2' : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
    ¬ (0x10100060 + 8 ≤ p.toNat ∧ p.toNat < 0x10100060 + 16) → d2.get? p = (mOf d1).dmem.get? p := fun p h1 h2 => by
  unfold d2
  exact out2 (by rw [length_wb]; decide) (by rw [length_wb]; decide) (by rw [length_wb]; simp only [bumpA]; omega) (by rw [length_wb]; omega)

theorem out3 : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
    ¬ (0x10100080 + 8 ≤ p.toNat ∧ p.toNat < 0x10100080 + 16) → d3.get? p = (mOf d2).dmem.get? p := fun p h1 h2 => by
  unfold d3
  exact out2 (by rw [length_wb]; decide) (by rw [length_wb]; decide) (by rw [length_wb]; simp only [bumpA]; omega) (by rw [length_wb]; omega)

theorem alloc1 : AllocOk ColdFill.σC (mOf dP) d1 (BitVec.ofNat 64 (0x10100030 + 16)) 32 ∧
    HeapInv σ1 d1 (bumpNext 0x10100030 32) :=
  HeapInv.alloc (m := mOf dP) ColdFill.heap_inv (ColdFill.rtC (B := 64) factsS).2.1
    (ColdFill.rtC (B := 64) factsS).2.2 (by decide) (by decide) bump1 hdr1 out1 kept01

theorem H1 : HeapInv σ1 d1 0x10100060 := e1 ▸ alloc1.2

theorem alloc2 : AllocOk σ1 (mOf d1) d2 (BitVec.ofNat 64 (0x10100060 + 16)) 16 ∧
    HeapInv σ2 d2 (bumpNext 0x10100060 16) :=
  HeapInv.alloc (m := mOf d1) H1 alloc1.1.apart alloc1.1.got (by decide) (by decide) bump2 hdr2 out2' kept12

theorem H2 : HeapInv σ2 d2 0x10100080 := e2 ▸ alloc2.2

theorem alloc3 : AllocOk σ2 (mOf d2) d3 (BitVec.ofNat 64 (0x10100080 + 16)) 8 ∧
    HeapInv σA d3 (bumpNext 0x10100080 8) :=
  HeapInv.alloc (m := mOf d2) H2 alloc2.1.apart alloc2.1.got (by decide) (by decide) bump3 hdr3 out3 kept23

/-- A byte the runtime owns after the allocations is none of the outer box's or the builder's. -/
theorem own_out {p : BitVec 64} (h : σA.own p) :
    (p.toNat < 0x10100070 ∨ 0x10100080 ≤ p.toNat) ∧ p.toNat < 0x20000000 := by
  have h2 : ¬ InRange (BitVec.ofNat 64 0x10100070) 16 p := h.1.2.1
  have hc := ColdFill.own_iff.1 (own_σA h)
  refine ⟨?_, by omega⟩
  by_contra hn
  exact h2 (rgN' (by omega) (by decide))

theorem HA : HeapInv σA dA 0x101000A0 :=
  (e3 ▸ alloc3.2 : HeapInv σA d3 0x101000A0).frame fun p hp => by
    have := own_out hp
    unfold dA
    exact out2 (by rw [length_upB]; decide) (by rw [length_bldB]; decide) (by rw [length_upB]; omega)
      (by rw [length_bldB]; omega)

theorem liveA : LiveApart σA dA := LiveApart.kept alloc3.1.apart kept3A

/-- The runtime's GOT slots are below `4744`. -/
theorem slot_low {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
  obtain ⟨e, -, h2⟩ := factsS.slot l (List.mem_append_right _ hl)
  rw [e, EntryLoaded.nat_add (by omega)]
  omega

theorem gotA : GotSlots σA dA := GotSlots.frame alloc3.1.got fun l hl i hi => by
  have := slot_low hl hi
  unfold dA
  exact out2 (by rw [length_upB]; decide) (by rw [length_bldB]; decide) (by rw [length_upB]; omega)
    (by rw [length_bldB]; omega)

/-! ## The entry state -/

/-- The builder of one leaf: no cut, a `Direct` hasher of 8-byte rows, the batch width `4`, no node, no unit. -/
def stA : ProverAsm.Model.Merkle.Builder := ⟨1, 0, ⟨8, 8, 0⟩, 4, fun _ _ ↦ none, fun _ _ ↦ 0⟩

/-- The stack of `absorb`. -/
def SA : Nat := 36672

theorem SA_eq : ProverAsm.Commit.X64.Absorb.absorbStack 64 = SA := by decide +kernel

theorem SA_le : SA ≤ 0x1000000 := by decide +kernel

/-- **A call of `absorb`**: the builder at `0x20010000`, leaf `0`, one row of one zero word at `0x20020000`. -/
def mA : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20010000, rsi := 0, rdx := 0x20020000, rcx := 1 }
  dmem := dA
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem rspA : rspOf mA = 0x40000008#64 := rfl

theorem SA_val : SA = 36672 := rfl

theorem stack_rgA {q : BitVec 64} (hq : scratchRet mA SA q) : 0x40000008 - 36672 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  unfold scratchRet at hq
  rw [rspA, SA_val, sub_eq (by omega)] at hq
  have := rgN hq (by omega)
  omega

set_option maxRecDepth 8192 in
theorem stackA : StackOk mA SA := by
  refine ⟨by rw [rspA, SA_val, ofNat_toNat (by omega)]; omega, by rw [rspA, ofNat_toNat (by omega)]; omega, ?_⟩
  rw [rspA, SA_val, sub_eq (by omega)]
  exact mappedA' (by omega)

set_option maxRecDepth 8192 in
theorem rtPreA : RtPre (wrt 64) SA σA mA := by
  refine ⟨stackA, ⟨_, HA⟩, liveA, fun p hp ho => ?_, gotA, fun l hl i hi hs => ?_⟩
  · have := stack_rgA hp
    have := (own_out ho).2
    omega
  · have := stack_rgA hs
    have := slot_low hl hi
    omega

/-- A byte of a region of Prove's image. -/
theorem imgByte {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) :=
  ColdFill.imageC factsS ⟨r, fixed_region hr, hq⟩

theorem linkA : LinkOk proveImageAll := (ColdFill.linkC factsS).link

/-- The stack's region of `absorb`'s call, as numbers. -/
theorem stackRegionA : (rspOf mA - BitVec.ofNat 64 SA) = BitVec.ofNat 64 (0x40000008 - 36672) := by
  rw [rspA, sub_eq (by decide +kernel), SA_val]

/-- A region of Prove's image as `Regions` asks. -/
theorem imgOk {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hpos : 0 < r.2) :
    ProverAsm.Statement.Commit.X64.OffStack mA SA r.1 r.2 ∧ (∀ i < r.2, ¬ σA.own (Commit.off r.1 i)) ∧
      GotApart r.1 r.2 := by
  have hnw : NoWrap r.1 r.2 := linkA.noWrap r (List.mem_append_left _ hr)
  have hsnw : NoWrap (rspOf mA - BitVec.ofNat 64 SA) (SA + 8) := by
    rw [stackRegionA, SA_val]
    unfold NoWrap
    rw [ofNat_toNat (by decide)]
    decide
  refine ⟨⟨hnw, apart_of_disjoint hnw hsnw hpos (by omega) fun q hq hq' => ?_⟩, fun i hi ho => ?_,
    (linkA.linkOff hr).got⟩
  · have := imgByte hr hq
    have := stack_rgA hq'
    omega
  · have := imgByte hr (inR hi (by unfold NoWrap at hnw; omega))
    have := ColdFill.own_iff.1 (own_σA ho)
    unfold Commit.off at this
    omega

/-- A numeric region from `0x10100040` to `0x28000000` and a region of Prove's image are apart. -/
theorem numImg {A n : Nat} (h0 : 0x10100040 ≤ A) (h1 : A + n ≤ 0x28000000) (hn : 0 < n) {r : BitVec 64 × Nat}
    (hr : r ∈ proveImageAll.fixed) (hpos : 0 < r.2) : Apart (BitVec.ofNat 64 A) n r.1 r.2 :=
  apart_of_disjoint (by unfold NoWrap; rw [ofNat_toNat (by omega)]; omega) (linkA.noWrap r (List.mem_append_left _ hr))
    hn hpos fun q hq hq' => by
      have := rgN hq (by omega)
      have := imgByte hr hq'
      omega

theorem notWr {q : BitVec 64} (h : q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0)) :
    ¬ WrN q.toNat := by
  simp only [WrN, bumpA]
  omega

/-! ## The builder -/

abbrev pA : BitVec 64 := BitVec.ofNat 64 0x20010000
abbrev q1 : BitVec 64 := BitVec.ofNat 64 0x10100040
abbrev q2 : BitVec 64 := BitVec.ofNat 64 0x10100070
abbrev q3 : BitVec 64 := BitVec.ofNat 64 0x10100090

theorem usizeB (o n : Nat) (hl : o + 8 ≤ 328) (hb : ∀ i < 8, bldB.getD (o + i) 0 = (wb n).getD i 0)
    (hn : n < 2 ^ 64) : Commit.UsizeAt dA (pA + BitVec.ofNat 64 o) n :=
  ⟨hn, bytesIn holdsB o (wb n) (by rw [length_wb, length_bldB]; exact hl) (by rw [length_wb]; exact hb)⟩

theorem usizeUp (o n : Nat) (hl : o + 8 ≤ 16) (hb : ∀ i < 8, upB.getD (o + i) 0 = (wb n).getD i 0)
    (hn : n < 2 ^ 64) : Commit.UsizeAt dA (q2 + BitVec.ofNat 64 o) n :=
  ⟨hn, bytesIn holdsUp o (wb n) (by rw [length_wb, length_upB]; exact hl) (by rw [length_wb]; exact hb)⟩

theorem add0 (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem off2 (a : BitVec 64) (x y : Nat) : Commit.off (Commit.off a x) y = a + BitVec.ofNat 64 (x + y) := by
  simp only [Commit.off]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The heap's free bytes are zero. -/
theorem heapZero {A : Nat} (h0 : 0x10100030 ≤ A) (h1 : A + 8 ≤ 0x20000000) : BytesAt dP (BitVec.ofNat 64 A) (wb 0) :=
  ColdFill.holds_of (by rw [length_wb]; omega) fun i hi => by
    rw [length_wb] at hi
    have hz : ∀ i < 8, (wb 0).getD i 0 = 0 := by decide +kernel
    rw [ColdFill.bytC_heap (by omega), hz i hi]
    unfold ColdFill.bytH
    repeat rw [ite_eq_right (by omega)]

theorem hasherA : Commit.UsizeAt dA pA 0 ∧
    BytesAt dA (pA + BitVec.ofNat 64 16) (stateBytes (ProverAsm.Model.Merkle.zeroPrefix LeanVM.Semantics.keccakF1600 0)) := by
  have h0 := usizeB 0 0 (by decide) (by decide +kernel) (by decide)
  rw [add0] at h0
  exact ⟨h0, bytesIn holdsB 16 _ (by decide +kernel) (by decide +kernel)⟩

theorem vecA : Commit.VecAt dA (Commit.off pA 224) q1 1 := by
  refine ⟨1, usizeB 224 1 (by decide) (by decide +kernel) (by decide), ?_, ?_, Nat.le_refl _, by decide, by decide,
    by decide⟩
  · rw [off2]
    exact usizeB 232 _ (by decide) (by decide +kernel) (by decide)
  · rw [off2]
    exact usizeB 240 1 (by decide) (by decide +kernel) (by decide)

theorem countersA : ∀ j (h : j < [q3].length), Commit.UsizeAt dA (Commit.off q2 (16 * j)) [q3][j].toNat ∧
    Commit.UsizeAt dA (Commit.off q2 (16 * j + 8)) (unitCount stA j) ∧
    ∀ u < unitCount stA j, Commit.UsizeAt dA (Commit.off [q3][j] (8 * u)) (stA.units j u) := by
  intro j hj
  obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
  have hu : unitCount stA 0 = 1 := by decide
  refine ⟨usizeUp 0 0x10100090 (by decide) (by decide +kernel) (by decide), ?_, fun u hu' => ?_⟩
  · rw [hu]
    exact usizeUp 8 1 (by decide) (by decide +kernel) (by decide)
  · obtain rfl : u = 0 := by omega
    refine ⟨by decide, ?_⟩
    show BytesAt dA (q3 + BitVec.ofNat 64 0) (wb 0)
    rw [add0]
    exact bytesA (heapZero (by decide) (by decide)) fun i hi => by
      rw [length_wb] at hi
      rw [EntryLoaded.nat_add (by omega)]
      simp only [WrN, bumpA]
      omega

theorem builderA : BuilderAt dA pA 4 stA q1 q2 [q3] none := by
  refine ⟨rfl, ⟨0, rfl, by decide⟩, Nat.zero_le _, ⟨usizeB 8 8 (by decide) (by decide +kernel) (by decide), hasherA⟩,
    vecA, usizeB 248 _ (by decide) (by decide +kernel) (by decide),
    usizeB 256 1 (by decide) (by decide +kernel) (by decide), usizeB 264 0 (by decide) (by decide +kernel) (by decide),
    usizeB 312 1 (by decide) (by decide +kernel) (by decide), usizeB 320 0 (by decide) (by decide +kernel) (by decide),
    by unfold NoWrap; decide, mappedA' (by decide), fun _ _ _ _ _ _ h => absurd h (by simp [stA]),
    usizeB 272 _ (by decide) (by decide +kernel) (by decide), usizeB 280 1 (by decide) (by decide +kernel) (by decide),
    by decide +kernel, countersA, ?_⟩
  exact wordIn holdsB 304 4 3 (by rw [length_bldB]; decide) (by decide) (by decide +kernel)

/-! ## The regions -/

/-- The numeric regions: the row, the builder, its three buffers. -/
abbrev numA : List (BitVec 64 × Nat) := [(BitVec.ofNat 64 0x20020000, 8), (pA, 328), (q1, 32), (q2, 16), (q3, 8)]

theorem numA_mem {r : BitVec 64 × Nat} (hr : r ∈ numA) :
    ∃ A n, r = (BitVec.ofNat 64 A, n) ∧ 0x10100040 ≤ A ∧ A + n ≤ 0x28000000 ∧ 0 < n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  · exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  · exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  · exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  · exact ⟨_, _, rfl, by decide, by decide, by decide⟩

/-- The image's regions: the tables of `absorb` and the `call_mut` slot. -/
abbrev imgA : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions absorbTables ++ [ProverAsm.Statement.Commit.X64.claimOnceSlot]

theorem imgA_mem {r : BitVec 64 × Nat} (hr : r ∈ imgA) : r ∈ proveImageAll.fixed ∧ 0 < r.2 := by
  rcases List.mem_append.1 hr with h | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact ⟨table_fixed (absorb_mem ht), absorbTables_pos t ht⟩
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨commitRegions_fixed claim_region, Nat.succ_pos 7⟩

theorem offN (L i : Nat) : Commit.off (BitVec.ofNat 64 L) i = BitVec.ofNat 64 (L + i) := by
  simp only [Commit.off]
  rw [← BitVec.ofNat_add]

/-- Not the runtime's: the three blocks are live, the builder and the row are not in its memory. -/
theorem numOwn {r : BitVec 64 × Nat} (hr : r ∈ numA) {i : Nat} (hi : i < r.2) : ¬ σA.own (Commit.off r.1 i) :=
  fun ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only at hi <;> rw [offN] at ho
    · have hc := ColdFill.own_iff.1 (own_σA ho)
      rw [ofNat_toNat (by omega)] at hc
      omega
    · have hc := ColdFill.own_iff.1 (own_σA ho)
      rw [ofNat_toNat (by omega)] at hc
      omega
    · exact ho.1.1.2.1 (rgN' (by rw [ofNat_toNat (by omega)]; omega) (by decide))
    · exact ho.1.2.1 (rgN' (by rw [ofNat_toNat (by omega)]; omega) (by decide))
    · exact ho.2.1 (rgN' (by rw [ofNat_toNat (by omega)]; omega) (by decide))

theorem numOk {r : BitVec 64 × Nat} (hr : r ∈ numA) :
    ProverAsm.Statement.Commit.X64.OffStack mA SA r.1 r.2 ∧ (∀ i < r.2, ¬ σA.own (Commit.off r.1 i)) ∧
      GotApart r.1 r.2 := by
  refine ⟨?_, fun i hi => numOwn hr hi, ?_⟩
  · obtain ⟨A, n, rfl, h0, h1, -⟩ := numA_mem hr
    refine ⟨by unfold NoWrap; rw [ofNat_toNat (by omega)]; omega, Or.inl ?_⟩
    rw [stackRegionA, ofNat_toNat (by omega), ofNat_toNat (by decide)]
    omega
  · obtain ⟨A, n, rfl, h0, h1, -⟩ := numA_mem hr
    exact gotApart (by omega) (by omega)

theorem pairNum : numA.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  simp only [numA, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, Apart]
  decide +kernel

theorem regionsA : ProverAsm.Statement.Commit.X64.Regions σA mA SA (numA ++ imgA) := by
  refine ⟨fun r hr => (List.mem_append.1 hr).elim numOk fun h => imgOk (imgA_mem h).1 (imgA_mem h).2,
    List.pairwise_append.2 ⟨pairNum, ?_, fun a ha b hb => ?_⟩⟩
  · exact linkA.sink_apart.sublist ((List.Sublist.refl _).append (.cons_cons _ (List.nil_sublist _)))
  · obtain ⟨A, n, rfl, h0, h1, hn⟩ := numA_mem ha
    exact numImg h0 h1 hn (imgA_mem hb).1 (imgA_mem hb).2

/-! ## `absorb`'s precondition -/

set_option maxRecDepth 8192 in
theorem tablesA : TablesAt mA SA absorbTables :=
  tablesAt_of stackA (fun t ht => ⟨bytesA (tableData (absorb_mem ht)).1 fun i hi =>
      notWr (imgByte (table_fixed (absorb_mem ht)) (inR hi (by
        have := tableNoWrap (absorb_mem ht); unfold NoWrap at this; omega))),
    (tableData (absorb_mem ht)).2⟩) (fun t ht => tableNoWrap (absorb_mem ht)) absorbTables_pos
    fun t ht q hq hx => by
      have := imgByte (table_fixed (absorb_mem ht)) hq
      have := stack_rgA hx
      omega

theorem claimA : ProverAsm.Statement.Commit.X64.ClaimOnceVtableAt dA := by
  have hcl := (ColdFill.fileC factsS).slot (ProverAsm.Statement.Commit.X64.claimOnceVtableLabel,
    ProverAsm.Statement.Commit.X64.vtableCallMut, ProverAsm.Statement.Commit.X64.claimOnceClosureLabel) claim_mem
  have hcl' := ProverAsm.Runtime.WordAt.of_agree hcl fun i hi =>
    dA_out (notWr (imgByte (slot_fixed claim_mem) (inR hi (by decide))))
  exact ⟨hcl', linksS.2⟩

theorem rowA : Commit.KsAt dA (BitVec.ofNat 64 0x20020000) [0] := by
  have hl : ([0] : List LeanVM.Parameters.K).flatMap LeanVM.Parameters.K.toBytes = List.replicate 8 0 := by
    decide +kernel
  refine ⟨by unfold NoWrap; decide, ?_⟩
  rw [hl]
  exact bytesA (zeroAt (by decide) (by decide) (by decide +kernel)) fun i hi => by
    rw [List.length_replicate] at hi
    rw [EntryLoaded.nat_add (by omega)]
    simp only [WrN, bumpA]
    omega

set_option maxRecDepth 8192 in
theorem errnoA : OnceErrnoOk SA mA (Commit.off pA 304) ∧
    ∀ i < 8, ¬ σA.own (Commit.off (gotAddr "__errno_location") i) := by
  have herr := imgOk (got_fixed errno_mem) (Nat.succ_pos 7)
  refine ⟨⟨⟨fun i hi => mappedA ?_, herr.1.1, fun i hi hs => ?_⟩, ?_⟩, herr.2.1⟩
  · have := imgByte (got_fixed errno_mem) (inR hi (by decide))
    dsimp only at this
    omega
  · have := imgByte (got_fixed errno_mem) (inR hi (by decide))
    dsimp only at this
    have := stack_rgA hs
    omega
  · have e : Commit.off pA 304 = BitVec.ofNat 64 (0x20010000 + 304) := by
      simp only [Commit.off]; rw [← BitVec.ofNat_add]
    rw [e]
    exact numImg (by decide) (by decide) (by decide) (got_fixed errno_mem) (by decide)

/-- The builder's three buffers are live. -/
theorem liveTailA : ∀ r ∈ (builderRegions pA q1 q2 [q3] none stA).tail, 0 < r.2 → r ∈ σA.live := by
  intro r hr _
  have ht : (builderRegions pA q1 q2 [q3] none stA).tail = [(q1, 32), (q2, 16), (q3, 8)] := by decide +kernel
  have hl : σA.live = (q3, 8) :: (q2, 16) :: (q1, 32) :: ColdFill.σC.live := rfl
  rw [ht] at hr
  rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

theorem rspA16 : (rspOf mA).toNat % 16 = 8 := by rw [rspA, ofNat_toNat (by omega)]

theorem leafOkA : LeafOk stA.leaves := ⟨by decide, by decide, fun h ↦ absurd rfl h⟩

theorem flagsA : FlagsAt dA stA none (fun _ ↦ false) := ⟨by decide, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

set_option maxRecDepth 8192 in
/-- **`mA` meets `absorb`'s precondition** for the runtime `wrt 64` at `σA`, `absorbStack 64` bytes (`SA`), the batch
width `4`, the builder `stA` with its buffers `q1`, `q2`, `q3` and no flags, no block done, leaf `0` and one row of one
zero word. -/
theorem absorb_pre : AbsorbPre (wrt 64) SA 4 σA stA q1 q2 [q3] none (fun _ ↦ false) 0 [0] mA :=
  ⟨rtPreA, rfl, rspA16, builderA, mappedA' (by decide), flagsA, leafOkA, liveTailA, rfl, Nat.zero_le _, rfl, rowA,
    by decide, tablesA, claimA, regionsA, errnoA.1, errnoA.2⟩

/-- `absorb_pre` at `absorbStack 64`, the stack of `JointC2.lean`'s instance of C2.07. -/
theorem absorb_pre' : AbsorbPre (wrt 64) (ProverAsm.Commit.X64.Absorb.absorbStack 64) 4 σA stA q1 q2 [q3] none
    (fun _ ↦ false) 0 [0] mA := SA_eq ▸ absorb_pre

/-- **`absorb` takes the block of `mA`**: it is `Whole`, one row of one leaf, and it was not absorbed before. So
`AbsorbSpecTo.takes` applies at `mA`, and the run from `mA` stops only in the named stops. -/
theorem absorb_takes : ProverAsm.Commit.X64.Absorb.Whole stA 0 [0] none ∧
    ¬ ProverAsm.Commit.X64.Absorb.Claimed stA 0 [0] (fun _ ↦ false) :=
  ⟨⟨0, rfl, Nat.one_dvd _, Nat.le_refl _, Nat.le_refl _, fun _ h ↦ nomatch h⟩, fun ⟨_, _, h⟩ ↦ nomatch h⟩

#guard_axioms absorb_pre'
#guard_axioms absorb_takes

end ProverX64V3Clmul.Runtime.Witness.Joint
