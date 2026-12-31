module

public import Mathlib.Data.List.Dedup
public import ProverAsm.Commit.X64.Keep.ClaimCall
import ProverAsm.Heavy

/-!
# The sink's job with its read bytes

`readJob` is the Merkle sink's job (`merkleJob`) at the pins with a list of read bytes in its invariant: `absorb`'s
tables, the `call_mut` slot, the closure's environment word and the GOT slot of `__errno_location`. Each byte is a table
of one byte, listed once (`readTabs`), so two read regions may share bytes. `keepJob`, with no tables, stays as it is.

- `inv_read`: the invariant holds each read byte at its value, off the bytes the claims write (`HdrW`, `InBuilder`: the
  footprint `W` of `merkle_sinkAdmissible`), the flags' bytes, the scratch cells and the builder's regions.
- `readInv_of`: the invariant with the read bytes from the one without: what the caller shows at `transform`'s call.
- `errno_start`: from two threads on, `CommitPre` places the GOT slot of `__errno_location` (one of `threadSyms`, not of
  `runtimeSyms`) off the stack, the runtime, its GOT slots, the scratches, the frame and the commitment's regions.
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
variable [Kraken.Labels]

/-- The regions a claim reads and does not write: `absorb`'s tables, the `call_mut` slot, the closure's environment
word at
`296(%rsp)` and the GOT slot of `__errno_location`. -/
def readRegions (m0 : MachineData) : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions absorbTables ++
    [claimOnceSlot, (frameAt m0 296, 8), (gotAddr "__errno_location", 8)]

/-- The addresses of the read bytes. -/
def readAddrs (m0 : MachineData) : List (BitVec 64) :=
  (readRegions m0).flatMap fun r ↦ (List.range r.2).map fun i ↦ r.1 + BitVec.ofNat 64 i

/-- A read byte's value: the environment word holds the builder's address, `1344(%rsp)`; any other byte is as at the
start. -/
def readByte (m0 : MachineData) (q : BitVec 64) : UInt8 :=
  if (q - frameAt m0 296).toNat < 8 then byteOf (frameAt m0 1344) (q - frameAt m0 296).toNat
  else (m0.dmem.get? q).getD 0

/-- **The read bytes as tables of one byte**, each address once. -/
def readTabs (m0 : MachineData) : List (BitVec 64 × List UInt8) :=
  (readAddrs m0).dedup.map fun q ↦ (q, [readByte m0 q])

theorem mem_readAddrs {m0 : MachineData} {r : BitVec 64 × Nat} (hr : r ∈ readRegions m0) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : q ∈ readAddrs m0 :=
  List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, List.mem_range.mpr hq, (eq_add_of_inRange hq).symm⟩⟩

theorem mem_readTabs {m0 : MachineData} {q : BitVec 64} (hq : q ∈ readAddrs m0) :
    (q, [readByte m0 q]) ∈ readTabs m0 :=
  List.mem_map.mpr ⟨q, List.mem_dedup.mpr hq, rfl⟩

omit [Kraken.Labels] in
theorem inRange_one (q : BitVec 64) : InRange q 1 q := by
  unfold InRange; rw [BitVec.sub_self]; decide

omit [Kraken.Labels] in
theorem add_sub_toNat (a : BitVec 64) {i : Nat} (hi : i < 2 ^ 64) : (a + BitVec.ofNat 64 i - a).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

section
variable {m0 : MachineData} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {Arena Free : BitVec 64 → Prop} {d : DataMem}

/-- **What the invariant says of a read byte**: its value, and that it is none the claims write (the header words `HdrW`
and the nodes and counters `InBuilder`), none of the flags' bytes, no scratch cell and in no region of the builder. -/
theorem inv_read (hI : MerkleInv p base units uptr N cut lh (readTabs m0) Arena Free d) {q : BitVec 64}
    (hq : q ∈ readAddrs m0) :
    d.get? q = some (readByte m0 q) ∧ (¬ HdrW p q ∧ ¬ InBuilder base uptr N cut q) ∧ ¬ Arena q ∧ ¬ Free q ∧
      ∀ r ∈ merkleRegions p base units uptr N cut [], ¬ InRange r.1 r.2 q := by
  have ht := mem_readTabs hq
  have hrd : MerkleRead p units N (readTabs m0) q := .inr (.inr ⟨_, ht, inRange_one q⟩)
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

omit [Kraken.Labels] in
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
    (h : ∀ q ∈ readAddrs m0, d.get? q = some (readByte m0 q) ∧ ¬ Arena q ∧ ¬ Free q ∧
      ∀ r ∈ merkleRegions p base units uptr N cut [], ¬ InRange r.1 r.2 q) :
    MerkleInv p base units uptr N cut lh (readTabs m0) Arena Free d := by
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
  · unfold readTabs
    rw [List.map_map, List.pairwise_map]
    refine (List.nodup_dedup (readAddrs m0)).imp fun {a b} hne => ?_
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

/-- The start's eight bytes of the `call_mut` slot. -/
def startSlot (m0 : MachineData) : List UInt8 :=
  (List.range 8).map fun i ↦ (m0.dmem.get? (claimOnceSlot.1 + BitVec.ofNat 64 i)).getD 0

/-- **What `CommitPre` does not say of `absorb`'s read-only data at the start** `m0`; the loaded image and the frame's
place.
- `tab`: each table but the round constants (`CommitPre` has these) holds its bytes, aligned, not wrapping around, off
  the environment word of the frame.
- `slot`: the `call_mut` slot, whose value `CommitPre` has, is off that word.
- `apart`: the tables and the slot are pairwise apart. Only `absorb`'s precondition asks it (`Regions` of `AbsorbPreW`);
  the job does not.
- `errno`: the GOT slot of `__errno_location` does not wrap around. -/
structure ReadImage (m0 : MachineData) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    ProverAsm.Statement.TableDataAt m0.dmem t ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬ InRange (frameAt m0 296) 8 q
  slot : ∀ q, InRange claimOnceSlot.1 8 q → ¬ InRange (frameAt m0 296) 8 q
  apart : (ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]).Pairwise
    fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  errno : NoWrap (gotAddr "__errno_location") 8

end

theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins}

/-! ## The job -/

/-- **The Merkle sink's job at the pins with the read bytes**: `keepJob` with the tables `readTabs`. -/
noncomputable abbrev readJob (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) : SinkJob :=
  merkleJob (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (merkleEff cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) a)
    (MerklePre cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepBlk T m0 msg))

/-- **The job's bytes with the read bytes** (`merkleJ`): all the bytes the job reads, its writes among them. -/
abbrev readJ (m0 : MachineData) (lanes : Nat) (pin : JPins) : BitVec 64 → Prop :=
  merkleJ (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (readTabs m0)

/-- A byte of the job without the read bytes is one of the job's. -/
theorem readJ_of_keepJ {q : BitVec 64} (h : keepJ m0 lanes pin q) : readJ m0 lanes pin q := by
  rcases h with (h | h | h | h | ⟨t, ht, -⟩) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact absurd ht List.not_mem_nil
  · exact .inr h

theorem readJ_of_read {q : BitVec 64} (h : q ∈ readAddrs m0) : readJ m0 lanes pin q :=
  .inl (.inr (.inr (.inr (.inr ⟨_, mem_readTabs h, inRange_one q⟩))))

/-- **A call of the job with the read bytes is one of `keepJob`.** -/
theorem sinkCallPre_keep {cx : Ctx} {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat} {xs : List K}
    {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m) :
    Sink.SinkCallPre rt Ss (keepSink m0) (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrest⟩ := hpre
  exact ⟨hrt, hrdi, hrsi, hrcx, hks, inv_nil hInv, hP, hD, hF, hdf, hal, fun p hp hj => hsJ p hp (readJ_of_keepJ hj),
    fun p hj => hJo p (readJ_of_keepJ hj), hHl, hoff, hrown, hrgot, fun i hi hj => hrJ i hi (readJ_of_keepJ hj), hrest⟩

/-! ## What `CommitPre` has -/

/-- **`CommitPre` places the GOT slot of `__errno_location` from two threads on**: it is one of `threadSyms`, so
`SharedApart` and `StartReady` speak of it. `GotApart` of the runtime's functions (`runtimeSyms`) does not. -/
theorem errno_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : InRange (gotAddr "__errno_location") 8 q) :
    (m0.dmem.get? q).isSome ∧ ¬ scratchRet m0 S q ∧ ¬ σ0.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRegions ((proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0) q := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hro, hst⟩, -⟩ := h.2.2.1
  have hth : ThreadRo q := .inl (.inl ⟨"__errno_location", by decide, hq⟩)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hro hT q hth
  exact ⟨(hst hT).1 q (.inr hth), h1, h2, h3, h4, fun hf => commitRo_not_frame (h5 _ List.mem_cons_self hf),
    fun ⟨r, hr, hin⟩ => h.regionsRo.not_ro hr hin (h5 r (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))) hin)⟩

end

end

#guard_axioms inv_read
#guard_axioms readInv_of
#guard_axioms errno_start

end ProverAsm.Commit.X64.Keep
