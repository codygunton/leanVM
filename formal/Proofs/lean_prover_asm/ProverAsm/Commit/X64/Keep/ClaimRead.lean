module

public import Mathlib.Data.List.Dedup
public import ProverAsm.Commit.X64.Keep.ClaimCall
import ProverAsm.Heavy

/-!
# The claim segment with the sink's read bytes in its job

`readJob` is the Merkle sink's job (`merkleJob`) at the pins with a list of read bytes in its invariant: `absorb`'s
tables, the `call_mut` slot, the closure's environment word and the GOT slot of `__errno_location`. Each byte is a table
of one byte, listed once (`readTabs`), so two read regions may share bytes. `keepJob`, with no tables, stays as it is.

- `inv_read`: the invariant holds each read byte at its value, off the bytes the claims write (`HdrW`, `InBuilder`: the
  footprint `W` of `merkle_sinkAdmissible`), the flags' bytes, the scratch cells and the builder's regions.
- `readInv_of`: the invariant with the read bytes from the one without: what the caller shows at `transform`'s call.
- `readJob_composes`, `readJob_steps`: the job's laws hold with the read bytes.
- `claimImage_of_read`: a call of the sink with this job has `ClaimImage`, given `ReadImage` at the start and the
  builder's blocks live. `claim_seg_read`: the claim segment from there (`claim_seg_keep`).
- `errno_start`: from two threads on, `CommitPre` places the GOT slot of `__errno_location` (one of `threadSyms`, not of
  `runtimeSyms`) off the stack, the runtime, its GOT slots, the scratches, the frame and the commitment's regions.
- `nodesBound_start`: `CommitPre` bounds the nodes' buffer, the one use `absorb`'s proof makes of the live blocks.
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
no
scratch cell and in no region of the builder. Nothing is asked of two read regions together. -/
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
the
  environment word of the frame.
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

/-- **The job's calls compose** with the read bytes. -/
theorem readJob_composes (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d) {cx : Ctx}
    {a : BitVec 64} (hg : FlagsGap cx.G0 d.dmem a) :
    (readJob cx σ0 T sc lanes m0 msg pin a).Composes (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) :=
  merkle_composes (layout_of_pin h hS hps)
    (fun q hq => ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1) (flags_of_pin hps hg) _ _

/-- **A call of the job keeps its invariant, read bytes included** (`SinkJob.Steps`), when the invariant holds of some
memory (`hInv`: it puts the read bytes off the words the claims write). -/
theorem readJob_steps (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {d d' : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d) {cx : Ctx}
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} (hg : FlagsGap cx.G0 d.dmem a)
    (hInv : (readJob cx σ0 T sc lanes m0 msg pin a).Inv d'.dmem) : (readJob cx σ0 T sc lanes m0 msg pin a).Steps := by
  have hrw := (log_rw_pos h).2
  refine merkleJob_steps (layout_of_pin h hS hps) (flags_of_pin hps hg) (by rw [hcx.hh])
    (fun q hF hr => merkleRead_not_hdrW hInv hr (.inr hF)) (fun f => ?_) ?_
  · rw [hcx.hb]
    show 8 * ((List.range (2 ^ keepLog T m0 * rwOf m0)).map _).length = 2 ^ keepLog T m0 * (8 * rwOf m0)
    rw [List.length_map, List.length_range, Nat.mul_left_comm]
  · show 0 < 8 * rwOf m0
    omega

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

/-! ## `ClaimImage` from the call -/

/-- **A call of the sink with the read bytes in its job has `ClaimImage`**, given `ReadImage` at the start and the
builder's blocks live (`hlive`). -/
theorem claimImage_of_read (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    {cx : Ctx} {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) :
    ClaimImage σ0 T sc lanes m0 pin Ss σ xs (startSlot m0) m := by
  obtain ⟨-, -, -, -, -, hInv, -, -, -, -, -, hsJ, hJo, -, -, -, -, hrJ, -⟩ := hpre
  have hv : ∀ q ∈ readAddrs m0, m.dmem.get? q = some (readByte m0 q) := fun q hq => (inv_read hInv hq).1
  have hsafe : ∀ q ∈ readAddrs m0, Safe σ m Ss q := fun q hq =>
    ⟨fun hs => hsJ q hs (readJ_of_read hq), (hJo q (readJ_of_read hq)).1, (hJo q (readJ_of_read hq)).2⟩
  have hrow : ∀ q ∈ readAddrs m0, ¬ InRange (reg m .rdx) (8 * xs.length) q := fun q hq hin => by
    refine hrJ _ hin ?_
    unfold off
    rw [← eq_add_of_inRange hin]
    exact readJ_of_read hq
  -- the start's bytes off the environment word are the call's
  have hstart : ∀ q ∈ readAddrs m0, ¬ InRange (frameAt m0 296) 8 q →
      m.dmem.get? q = some ((m0.dmem.get? q).getD 0) := fun q hq hn => by
    rw [hv q hq, readByte, ite_eq_right (show ¬ (q - frameAt m0 296).toNat < 8 from hn)]
  -- the regions
  have hslotA : ∀ q, InRange claimOnceSlot.1 8 q → q ∈ readAddrs m0 := fun q hq =>
    mem_readAddrs (r := claimOnceSlot) (List.mem_append_right _ List.mem_cons_self) hq
  have henvA : ∀ q, InRange (frameAt m0 296) 8 q → q ∈ readAddrs m0 := fun q hq =>
    mem_readAddrs (r := (frameAt m0 296, 8)) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hq
  have herrA : ∀ q, InRange (gotAddr "__errno_location") 8 q → q ∈ readAddrs m0 := fun q hq =>
    mem_readAddrs (r := (gotAddr "__errno_location", 8))
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hq
  have htabA : ∀ t ∈ absorbTables, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → q ∈ readAddrs m0 :=
    fun t ht q hq => mem_readAddrs (r := ((Kraken.label! t.1).toBitVec, t.2.length))
      (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) hq
  obtain ⟨-, -, -, -, -, -, -, -, hvt0, hrc, -, -, -, -, -, -, ⟨hreg, -⟩, -, -, hap, -⟩ := id h
  -- the tables: the round constants from `CommitPre`, the others from `ReadImage`
  have htab : ∀ t ∈ absorbTables, (BytesAt m0.dmem (Kraken.label! t.1).toBitVec t.2 ∧
      (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0) ∧
      NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬ InRange (frameAt m0 296) 8 q := fun t ht => by
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      have hm : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      refine ⟨⟨hrc, ?_⟩, ?_, fun q hq he => ?_⟩
      · rw [show ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel = 1 by decide, Nat.mod_one]
      · show NoWrap _ ProverAsm.Statement.Keccak.rcBytes.length
        rw [rcBytes_length]; exact (hreg _ hm).1.1
      · have hq : InRange _ ProverAsm.Statement.Keccak.rcBytes.length q := hq
        rw [rcBytes_length] at hq
        exact hap q (slot_loc h (o' := 296) (n' := 8) (by decide) le_rfl le_rfl (by decide) (by decide) he) ⟨_, hm, hq⟩
    · exact hR.tab t ht hl
  have hslotW : ∀ i < 8, m.dmem.get? (claimOnceSlot.1 + BitVec.ofNat 64 i) =
      m0.dmem.get? (claimOnceSlot.1 + BitVec.ofNat 64 i) := fun i hi => by
    have hin : InRange claimOnceSlot.1 8 (claimOnceSlot.1 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
    rw [hstart _ (hslotA _ hin) (hR.slot _ hin)]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hvt0.1.1 i hi)
    have hv : m0.dmem.get? (claimOnceSlot.1 + BitVec.ofNat 64 i) = some v := hv
    rw [hv]; rfl
  have hslotN : NoWrap claimOnceSlot.1 8 := by
    have h0 := hvt0.2
    unfold NoWrap at h0
    show (addrOf claimOnceVtableLabel + BitVec.ofNat 64 vtableCallMut).toNat + 8 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hread : ∀ t ∈ absorbTabs (startSlot m0), BytesAt m.dmem t.1 t.2 ∧ NoWrap t.1 t.2.length ∧
      ∀ q, InRange t.1 t.2.length q → q ∈ readAddrs m0 := fun t ht => by
    simp only [absorbTabs, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨t, ht, rfl⟩ | rfl
    · obtain ⟨⟨hb, -⟩, hn, he⟩ := htab t ht
      refine ⟨fun i hi => ?_, hn, htabA t ht⟩
      have hin : InRange (Kraken.label! t.1).toBitVec t.2.length ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
        Runtime.inRange_add hi
      rw [hstart _ (htabA t ht _ hin) (he _ hin), hb i hi]; rfl
    · have hl : (startSlot m0).length = 8 := by simp [startSlot]
      refine ⟨fun i hi => ?_, by rw [hl]; exact hslotN, by rw [hl]; exact hslotA⟩
      have hin : InRange claimOnceSlot.1 8 (claimOnceSlot.1 + BitVec.ofNat 64 i) := Runtime.inRange_add (hl ▸ hi)
      rw [hstart _ (hslotA _ hin) (hR.slot _ hin)]
      simp [startSlot]
  have hnil := inv_nil hInv
  have hhdr : (frameAt m0 1344, mbBytes) ∈ pinRegions lanes m0 pin := List.mem_cons_self
  have hsl : (startSlot m0).length = 8 := by simp [startSlot]
  refine ⟨fun i hi => ?_, word_of_bytes fun i hi => ?_, hlive, hsl, fun t ht => ?_, ?_, fun r hr t ht => ?_,
    fun t ht => (htab t ht).1.2, ⟨hvt0.1.of_agree hslotW, hvt0.2⟩, ⟨⟨fun i hi => ?_, hR.errno, fun i hi hs => ?_⟩, ?_⟩,
    fun i hi => (hsafe _ (herrA _ (Runtime.inRange_add hi))).2.1⟩
  · rw [hv _ (henvA _ (Runtime.inRange_add hi))]; rfl
  · rw [hv _ (henvA _ (Runtime.inRange_add hi)), readByte, add_sub_toNat _ (by omega), ite_eq_left hi]
  · obtain ⟨hb, hn, hq⟩ := hread t ht
    exact ⟨hb, hn, fun q hin => ⟨(inv_read hInv (hq q hin)).2.2.1, (inv_read hInv (hq q hin)).2.2.2.1,
      hsafe q (hq q hin), hrow q (hq q hin)⟩⟩
  · rw [absorbTabs_regions hsl]; exact hR.apart
  · refine apart_of_bytes (P := fun q => q ∉ readAddrs m0) (merkleRegions_pos hnil.2.1 (by simp) hr)
      (absorbTabs_pos hsl t ht) (fun i hi hq => (inv_read hInv hq).2.2.2.2 r hr (Runtime.inRange_add hi))
      fun i hi hq => hq ((hread t ht).2.2 _ (Runtime.inRange_add hi))
  · rw [hv _ (herrA _ (Runtime.inRange_add hi))]; rfl
  · exact (hsafe _ (herrA _ (Runtime.inRange_add hi))).1 hs
  · refine apart_of_bytes (P := InRange (frameAt m0 1344) mbBytes) (by decide) (by decide) (fun i hi => ?_)
      fun i hi hq => (inv_read hInv (herrA _ (Runtime.inRange_add hi))).2.2.2.2 _ hhdr hq
    show InRange (frameAt m0 1344) 328 (frameAt m0 1344 + BitVec.ofNat 64 304 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Runtime.inRange_add (by omega)

/-! ## The segment -/

/-- **The claim segment of a call of the sink with the read bytes in its job**: `claim_seg_keep`, its `ClaimImage`
from the
call but for the builder's blocks live. -/
theorem claim_seg_read {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss So : Nat} (honce : OnceInitSpec rt So)
    (hSo : So + Absorb.fsz ≤ Ss) {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) :
    ∃ d0 x, Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      let fp := flagsOf (frameAt m0 1344) m.dmem
      let done := flagsDone (frameAt m0 1344) m.dmem
      Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
        AtF ka m1 Absorb.fsz σ Ss (Xa m1 x.1 pin.np pin.up pin.ups fp) Absorb.cX
          (Absorb.PX rt Ss σ m1 (Xa m1 x.1 pin.np pin.up pin.ups fp) (Xn m1 x.1 pin.np pin.up pin.ups)
            x.1 fp done first xs) g s (rtRel σ.own) ∧
        step1 Host.exe s (fun s' ↦ ∃ g', AtF ka m1 Absorb.fsz σ Ss (Xa m1 x.1 pin.np pin.up pin.ups fp) Absorb.cXs
          (Absorb.PXs rt Ss σ m1 (Xa m1 x.1 pin.np pin.up pin.ups fp) (Xn m1 x.1 pin.np pin.up pin.ups)
            x.1 fp done first xs) g' s' (rtRel σ.own)))
        ⟨m, (keepSink m0).entry⟩ :=
  claim_seg_keep hpc hpa h hS hps hcx honce hSo (sinkCallPre_keep hpre) (claimImage_of_read h hR hpre hlive)

/-! ## What `CommitPre` has -/

/-- **`CommitPre` places the GOT slot of `__errno_location` from two threads on**: it is one of `threadSyms`, so
`SharedApart` and `StartReady` speak of it. `GotApart` of the runtime's functions (`runtimeSyms`) does not. -/
theorem errno_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : InRange (gotAddr "__errno_location") 8 q) :
    (m0.dmem.get? q).isSome ∧ ¬ scratchRet m0 S q ∧ ¬ σ0.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRegions (rsK m0 msg) q := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hro, hst⟩, -⟩ := h.2.2.1
  have hth : ThreadRo q := .inl (.inl ⟨"__errno_location", by decide, hq⟩)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hro hT q hth
  exact ⟨(hst hT).1 q (.inr hth), h1, h2, h3, h4, fun hf => absurd (h5 _ List.mem_cons_self hf) List.not_mem_nil,
    fun ⟨r, hr, hin⟩ => absurd (h5 r (List.mem_cons_of_mem _ (List.mem_append_left _ hr)) hin) List.not_mem_nil⟩

/-- **`CommitPre` bounds the nodes' buffer** below `2^63` bytes. -/
theorem nodesBound_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    NodesBound (builder0 lanes m0) := by
  obtain ⟨-, h57, -⟩ := plan_vals h
  show 32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1) < 2 ^ 63
  have h1 : (2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut ≤ 2 ^ 58 :=
    Nat.le_trans (Nat.shiftRight_le _ _) (by
      rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 (Nat.sub_le_sub_right h1 1)) (by decide)

end

end

#guard_axioms inv_read
#guard_axioms readInv_of
#guard_axioms readJob_composes
#guard_axioms readJob_steps
#guard_axioms claimImage_of_read
#guard_axioms claim_seg_read
#guard_axioms errno_start
#guard_axioms nodesBound_start

end ProverAsm.Commit.X64.Keep
