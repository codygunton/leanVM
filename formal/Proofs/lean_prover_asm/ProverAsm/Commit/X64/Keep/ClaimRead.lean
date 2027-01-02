module

public import Mathlib.Data.List.Dedup
public import ProverAsm.Commit.X64.Keep.ClaimCall
import ProverAsm.Heavy

/-!
# The sink's job with its read bytes

`Place.readJob` is the Merkle sink's job (`merkleJob`) at the place with a list of read bytes in its invariant: `absorb`'s
tables, the `call_mut` slot, the closure's environment word and the GOT slot of `__errno_location`. Each byte is a table
of one byte, listed once (`readTabs`), so two read regions may share bytes. `keepJob`, with no tables, stays as it is.

- `inv_read`: the invariant holds each read byte at its value, off the bytes the claims write (`HdrW`, `InBuilder`: the
  footprint `W` of `merkle_sinkAdmissible`), the flags' bytes, the scratch cells and the builder's regions.
- `readInv_of`: the invariant with the read bytes from the one without: what the caller shows at `transform`'s call.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The read bytes -/

section
variable [Host]

/-- The regions a claim reads and does not write: `absorb`'s tables, the `call_mut` slot, the closure's environment word at `env` and the GOT slot of `__errno_location`. -/
def readRegionsAt (env : BitVec 64) : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot, (env, 8), (gotAddr "__errno_location", 8)]

/-- The addresses of the read bytes. -/
def readAddrsAt (env : BitVec 64) : List (BitVec 64) :=
  (readRegionsAt env).flatMap fun r ↦ (List.range r.2).map fun i ↦ r.1 + BitVec.ofNat 64 i

/-- A read byte's value: the environment word holds the builder's address `hdr`; any other byte is as in `d0`. -/
def readByteAt (env hdr : BitVec 64) (d0 : DataMem) (q : BitVec 64) : UInt8 :=
  if (q - env).toNat < 8 then byteOf hdr (q - env).toNat else (d0.get? q).getD 0

/-- **The read bytes as tables of one byte**, each address once. -/
def readTabsAt (env hdr : BitVec 64) (d0 : DataMem) : List (BitVec 64 × List UInt8) :=
  (readAddrsAt env).dedup.map fun q ↦ (q, [readByteAt env hdr d0 q])

/-- The regions a claim reads at the place. -/
abbrev Place.readRegions (P : Place) : List (BitVec 64 × Nat) := readRegionsAt P.env

/-- The addresses of the bytes a claim reads at the place. -/
abbrev Place.readAddrs (P : Place) : List (BitVec 64) := readAddrsAt P.env

/-- The value of a byte a claim reads at the place. -/
abbrev Place.readByte (P : Place) : BitVec 64 → UInt8 := readByteAt P.env P.hdr P.d0

/-- The bytes a claim reads at the place, as tables of one byte. -/
abbrev Place.readTabs (P : Place) : List (BitVec 64 × List UInt8) := readTabsAt P.env P.hdr P.d0

theorem mem_readAddrs {P : Place} {r : BitVec 64 × Nat} (hr : r ∈ P.readRegions) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : q ∈ P.readAddrs :=
  List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, List.mem_range.mpr hq, (eq_add_of_inRange hq).symm⟩⟩

theorem mem_readTabs {P : Place} {q : BitVec 64} (hq : q ∈ P.readAddrs) :
    (q, [P.readByte q]) ∈ P.readTabs :=
  List.mem_map.mpr ⟨q, List.mem_dedup.mpr hq, rfl⟩

omit [Host] in
theorem inRange_one (q : BitVec 64) : InRange q 1 q := by
  unfold InRange; rw [BitVec.sub_self]; decide

omit [Host] in
theorem add_sub_toNat (a : BitVec 64) {i : Nat} (hi : i < 2 ^ 64) : (a + BitVec.ofNat 64 i - a).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

section
variable {P : Place} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {Arena Free : BitVec 64 → Prop} {d : DataMem}

/-- **What the invariant says of a read byte**: its value, and that it is none the claims write (the header words `HdrW`
and the nodes and counters `InBuilder`), none of the flags' bytes, no scratch cell and in no region of the builder. -/
theorem inv_read (hI : MerkleInv p base units uptr N cut lh P.readTabs Arena Free d) {q : BitVec 64}
    (hq : q ∈ P.readAddrs) :
    d.get? q = some (P.readByte q) ∧ (¬ HdrW p q ∧ ¬ InBuilder base uptr N cut q) ∧ ¬ Arena q ∧ ¬ Free q ∧
      ∀ r ∈ merkleRegions p base units uptr N cut [], ¬ InRange r.1 r.2 q := by
  have ht := mem_readTabs hq
  have hrd : MerkleRead p units N P.readTabs q := .inr (.inr ⟨_, ht, inRange_one q⟩)
  have ho := hI.1 q (merkleRead_own hrd)
  refine ⟨?_, ⟨merkleRead_not_hdrW hI hrd, merkleRead_not_inBuilder hI hrd⟩, ho.1, ho.2.1, fun r hr h => ?_⟩
  · have := hI.2.2.2.1 _ ht 0 Nat.one_pos
    simpa using this
  · have hpw := hI.2.2.2.2.2
    have hnw := hI.2.2.2.2.1 r (by rw [merkleRegions_append]; exact List.mem_append_left _ hr)
    rw [merkleRegions_append] at hpw
    have hap := (List.pairwise_append.mp hpw).2.2 r hr (q, 1) (List.mem_map.mpr ⟨_, ht, rfl⟩)
    rw [inRange_iff hnw] at h
    unfold Apart at hap
    dsimp only at hap
    omega

omit [Host] in
/-- The invariant without the read bytes. -/
theorem inv_nil {tabs : List (BitVec 64 × List UInt8)}
    (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    MerkleInv p base units uptr N cut lh [] Arena Free d := by
  obtain ⟨hown, hMA, hfl, -, hnw, hpw⟩ := hI
  rw [merkleRegions_append] at hnw hpw
  refine ⟨fun q hq => hown q ?_, hMA, hfl, fun t ht => absurd ht List.not_mem_nil,
    fun r hr => hnw r (List.mem_append_left _ hr), (List.pairwise_append.mp hpw).1⟩
  rcases hq with h | h | h | h | ⟨t, ht, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact absurd ht List.not_mem_nil

/-- **The invariant with the read bytes** from the one without: each read byte at its value, none of the flags' bytes,
no scratch cell and in no region of the builder. Nothing is asked of two read regions together. -/
theorem readInv_of (hI : MerkleInv p base units uptr N cut lh [] Arena Free d)
    (h : ∀ q ∈ P.readAddrs, d.get? q = some (P.readByte q) ∧ ¬ Arena q ∧ ¬ Free q ∧
      ∀ r ∈ merkleRegions p base units uptr N cut [], ¬ InRange r.1 r.2 q) :
    MerkleInv p base units uptr N cut lh P.readTabs Arena Free d := by
  have hone : ∀ {a q : BitVec 64}, InRange a 1 q → q = a := fun {a q} h => by
    rw [eq_add_of_inRange h, show (q - a).toNat = 0 from Nat.lt_one_iff.mp h]; simp
  refine merkleInv_tabs hI (fun t ht => ?_) ?_ fun r hr t ht => ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hv, hA, hF, -⟩ := h q (List.mem_dedup.mp hq)
    refine ⟨fun i hi => ?_, ?_, fun x hx => ?_⟩
    · obtain rfl : i = 0 := by simpa using hi
      simpa using hv
    · have := q.isLt
      show q.toNat + 1 ≤ 2 ^ 64
      omega
    · rw [hone hx]; exact ⟨hA, hF⟩
  · unfold Place.readTabs readTabsAt
    rw [List.map_map, List.pairwise_map]
    refine (List.nodup_dedup (P.readAddrs)).imp fun {a b} hne => ?_
    have : a.toNat ≠ b.toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
    show Apart a 1 b 1
    unfold Apart
    omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    have hn := (h q (List.mem_dedup.mp hq)).2.2.2 r hr
    rw [inRange_iff (hI.2.2.2.2.1 r hr)] at hn
    show Apart r.1 r.2 q 1
    unfold Apart
    omega

end

/-- The eight bytes of the `call_mut` slot in `d0`. -/
def startSlotAt (d0 : DataMem) : List UInt8 :=
  (List.range 8).map fun i ↦ (d0.get? (claimOnceSlot.1 + BitVec.ofNat 64 i)).getD 0

/-- The place's eight bytes of the `call_mut` slot. -/
abbrev Place.startSlot (P : Place) : List UInt8 := startSlotAt P.d0

/-- **The read-only data of the sink's code, at a place.**
- `tab`: each of `absorb`'s tables holds its bytes in `P.d0`, aligned, not wrapping around, off the closure's environment word.
- `vt`, `slot`: so does the `call_mut` slot, which is off that word.
- `apart`: the tables and the slot are pairwise apart. Only `absorb`'s precondition asks it (`Regions` of `AbsorbPreW`);
  the job does not.
- `errno`: the GOT slot of `__errno_location` does not wrap around. -/
structure Place.Image (P : Place) : Prop where
  tab : ∀ t ∈ absorbTables, ProverAsm.Statement.TableDataAt P.d0 t ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
    ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬ InRange P.env 8 q
  vt : ClaimOnceVtableAt P.d0
  slot : ∀ q, InRange claimOnceSlot.1 8 q → ¬ InRange P.env 8 q
  apart : (ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]).Pairwise
    fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  errno : NoWrap (gotAddr "__errno_location") 8

end

theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {P : Place} {lanes : Nat}

/-! ## The job -/

/-- **The Merkle sink's job at the place with the read bytes**: `P.keepJob` with the tables `P.readTabs`. -/
noncomputable abbrev Place.readJob (P : Place) (cx : Ctx) (a : BitVec 64) : SinkJob :=
  merkleJob P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut P.lh P.readTabs P.Arena P.Free (merkleEff cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena a)
    (MerklePre cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena P.Free (2 ^ (cx.sh.h - cx.sh.b - P.b)) P.blk)

/-- **The job's bytes with the read bytes** (`merkleJ`): all the bytes the job reads, its writes among them. -/
abbrev Place.readJ (P : Place) : BitVec 64 → Prop := merkleJ P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut P.readTabs

/-- A byte of the job without the read bytes is one of the job's. -/
theorem readJ_of_keepJ {q : BitVec 64} (h : P.keepJ q) : P.readJ q := by
  rcases h with (h | h | h | h | ⟨t, ht, -⟩) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact absurd ht List.not_mem_nil
  · exact .inr h

theorem readJ_of_read {q : BitVec 64} (h : q ∈ P.readAddrs) : P.readJ q :=
  .inl (.inr (.inr (.inr (.inr ⟨_, mem_readTabs h, inRange_one q⟩))))

/-- **A call of the job with the read bytes is one of `keepJob`.** -/
theorem sinkCallPre_keep {cx : Ctx} {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat} {xs : List K}
    {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss P.sink (P.readJob cx a) P.readJ
      (merkleHeap P.hdr) σ k first xs m) :
    Sink.SinkCallPre rt Ss P.sink (P.keepJob cx a) P.keepJ
      (merkleHeap P.hdr) σ k first xs m := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrest⟩ := hpre
  exact ⟨hrt, hrdi, hrsi, hrcx, hks, inv_nil hInv, hP, hD, hF, hdf, hal, fun p hp hj => hsJ p hp (readJ_of_keepJ hj),
    fun p hj => hJo p (readJ_of_keepJ hj), hHl, hoff, hrown, hrgot, fun i hi hj => hrJ i hi (readJ_of_keepJ hj), hrest⟩

end

end

#guard_axioms inv_read
#guard_axioms readInv_of

end ProverAsm.Commit.X64.Keep
