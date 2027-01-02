module

public import ProverAsm.Commit.X64.Keep.KeepPlace
import ProverAsm.Heavy

/-!
# The sink's read bytes, from `commit_keeping`'s start to each call of `transform`

The Merkle sink's job reads bytes that the commitment does not write: `absorb`'s tables, the `call_mut` slot, the
environment word at `296(%rsp)` and the GOT slot of `__errno_location` (`readAddrs`). Here they are at the start, and at
each state of the fragment.

- `OffStart`: a byte off all that the fragment writes. `offStart_same`: such a byte is as at the start (`FragSame`).
- `ReadStart`, `ReadGot`, `ReadStatics`: what `CommitPre` does not say of the read bytes. They are off what the fragment
  writes, off the runtime's GOT slots, and off the statics that a dispatch reads. `ImageSource` gives the three.
- `read_byte`: each read byte at a state of the fragment has its value and is off the builder's header.
- `readInv_frag`: the job's invariant with the read bytes, from the one without.
- `read_start`: where each read byte is at the start. `read_dispatch`: no dispatch reads it.
- `readJ_cases`: a byte of the job is a builder's byte or a read byte.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The premises at the start -/

section
variable [Kraken.Labels]

/-- The byte `q` at the start `m0` is off what the fragment writes: not on the stack below RSP, none of the runtime's,
in no worker's scratch, none of the memory the pool's threads write, and not in the frame. -/
def OffStart (S : Nat) (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (q : BitVec 64) : Prop :=
  ¬ scratch m0 S q ∧ ¬ σ0.own q ∧ ¬ InRegions (sc.regions T) q ∧
    ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧ ¬ Fragment.InFrag m0 2888 q

/-- **What `CommitPre` does not say of the read bytes' place at the start**: `absorb`'s tables but the round constants
are data memory off what the fragment writes, the `call_mut` slot is off it, and, with fewer than two threads, the GOT
slot of `__errno_location` is data memory off it. It says nothing of the tables' values. -/
structure ReadStart (S : Nat) (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m0 : MachineData) :
    Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → (m0.dmem.get? q).isSome ∧ OffStart S σ0 T pool wp sc m0 q
  slot : ∀ q, InRange claimOnceSlot.1 8 q → OffStart S σ0 T pool wp sc m0 q
  errno : T < 2 → ∀ q, InRange (gotAddr "__errno_location") 8 q →
    (m0.dmem.get? q).isSome ∧ OffStart S σ0 T pool wp sc m0 q

/-- **What `CommitPre` does not say of the read bytes and the runtime's GOT slots** (`GotApart`: those of
`runtimeSyms`): `absorb`'s tables but the round constants and the `call_mut` slot are apart from them, and, with fewer
than two threads, so is the GOT slot of `__errno_location`, which `runtimeSyms` does not list. It speaks of addresses
only. -/
structure ReadGot (T : Nat) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel → GotApart (Kraken.label! t.1).toBitVec t.2.length
  slot : GotApart claimOnceSlot.1 8
  errno : T < 2 → GotApart (gotAddr "__errno_location") 8

/-- The byte `q` is none of the statics a dispatch reads: `TOPOLOGY`'s, `POOL`'s, the dispatcher's `WORKER_ID` at `cell`
(`DispatchStatics`) and `GLOBAL_PANIC_COUNT`'s. -/
def OffStatics (cell q : BitVec 64) : Prop :=
  ¬ DispatchStatics cell q ∧ ¬ InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q

/-- **What `CommitPre` does not say of the read bytes and the statics a dispatch reads**: `absorb`'s tables but the
round constants, the `call_mut` slot and the GOT slot of `__errno_location` are off them. It speaks of addresses only.
-/
structure ReadStatics (cell : BitVec 64) : Prop where
  tab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
    ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → OffStatics cell q
  slot : ∀ q, InRange claimOnceSlot.1 8 q → OffStatics cell q
  errno : ∀ q, InRange (gotAddr "__errno_location") 8 q → OffStatics cell q

omit [Kraken.Labels] in
/-- A byte off the environment word is as at the start. -/
theorem readByte_start {m0 : MachineData} {q : BitVec 64} (hn : ¬ InRange (frameAt m0 296) 8 q)
    (hm : (m0.dmem.get? q).isSome) : m0.dmem.get? q = some (readByte m0 q) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  rw [readByte, readByteAt, ite_eq_right (show ¬ (q - frameAt m0 296).toNat < 8 from hn), hv]
  rfl

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins}

/-! ## Along the fragment -/

/-- **A byte off what the fragment writes is as at the start** along the fragment. -/
theorem offStart_same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {d : MachineData}
    (hf : FragSame S σ0 pool wp T sc m0 d) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (hq : OffStart S σ0 T pool wp sc m0 q) : d.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have unm : ¬ (m0.dmem.get? q).isNone := fun hu => by
    rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
  refine hf q ?_
  rintro (hw | (hw | hw | hw | hw | (⟨i, hi, hw | hw⟩ | hw | hw)) | hw)
  · exact h5 (slotW_frag h hw)
  · exact h1 hw
  · exact h2 hw
  · exact unm hw
  · exact h4 hw
  · exact h3 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hw⟩
  · exact h3 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hw⟩
  · exact h2 hw
  · exact unm hw
  · exact unm hw

/-- **Each read byte at a state of the fragment** whose environment word holds the builder's address: protected
(`Prot`), off the builder's header, and at its value. -/
theorem read_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d)
    (henv : ∀ i < 8, d.dmem.get? (frameAt m0 296 + BitVec.ofNat 64 i) = some (byteOf (frameAt m0 1344) i))
    {q : BitVec 64} (hq : q ∈ readAddrs m0) :
    Prot σ0 T sc m0 q ∧ ¬ InRange (frameAt m0 1344) 328 q ∧ d.dmem.get? q = some (readByte m0 q) := by
  have hF := h.2.2.1
  -- a byte off what the fragment writes
  have off : ∀ q, (m0.dmem.get? q).isSome → OffStart S σ0 T pool wp sc m0 q →
      Prot σ0 T sc m0 q ∧ ¬ InRange (frameAt m0 1344) 328 q ∧ d.dmem.get? q = some (readByte m0 q) := fun q hm ho =>
    ⟨⟨ho.2.1, hm, ho.2.2.1⟩, fun hin => ho.2.2.2.2 (hF.inFrag_slot (by decide) hin), by
      rw [offStart_same h hf hm ho]
      exact readByte_start (fun hin => ho.2.2.2.2 (hF.inFrag_slot (by decide) hin)) hm⟩
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  obtain ⟨-, -, -, -, -, -, -, -, hvt0, hrc, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · -- the round constants
      have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hm : Mapped m0.dmem ProverAsm.Statement.TranscriptTier.rcAddr 192 := rcBytes_length ▸ mapped_of_bytes hrc
      have hro : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ roK :=
        List.mem_append_right _ List.mem_cons_self
      have hin : InRange ProverAsm.Statement.TranscriptTier.rcAddr 192
          (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := Runtime.inRange_add hi8
      have hsl : ∀ {o n : Nat}, (o, n) ∈ frameOffs → 0 < n → o + n ≤ 2888 →
          ¬ InRange (frameAt m0 o) n (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
        fun hm hn hle he => hap _ (slot_loc h hm le_rfl le_rfl hle hn he) ⟨_, roK_rs hro, hin⟩
      refine ⟨prot_rs h (roK_rs hro) hm hin, hsl (by decide) (by decide) (by decide), ?_⟩
      exact (rodata_same h hS hf (.inr hro) hi8 (hm i hi8)).trans
        (readByte_start (hsl (by decide) (by decide) (by decide)) (hm i hi8))
    · exact off _ (hR.tab t ht hl _ hin).1 (hR.tab t ht hl _ hin).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact off _ (hvt0.1.1 i hi) (hR.slot _ hin)
    · -- the environment word
      refine ⟨prot_frame h hS (hF.inFrag_slot (o := 296) (n := 8) (by decide) hin),
        (slot_off h (o := 1344) (n := 328) (o' := 296) (n' := 8) (by decide) (by decide) (by decide) hin).2, ?_⟩
      have hi8 : i < 8 := hi
      rw [henv i hi8, readByte, readByteAt, add_sub_toNat _ (by omega), ite_eq_left hi8]
    · by_cases hT : 2 ≤ T
      · obtain ⟨hm, -, ho, -, hsc, hfr, -⟩ := errno_start h hT hin
        have hro : ThreadRo (gotAddr "__errno_location" + BitVec.ofNat 64 i) :=
          .inl (.inl ⟨"__errno_location", by decide, hin⟩)
        refine ⟨⟨ho, hm, hsc⟩, fun hs => hfr (hF.inFrag_slot (by decide) hs), ?_⟩
        exact (threadRo_same h hf hT hro).trans
          (readByte_start (fun hs => hfr (hF.inFrag_slot (by decide) hs)) hm)
      · exact off _ (hR.errno (by omega) _ hin).1 (hR.errno (by omega) _ hin).2

/-- **The job's invariant with the read bytes at a state of the fragment** from the one without. -/
theorem readInv_frag (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) {σp : RtState} {dp d : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hf : FragSame S σ0 pool wp T sc m0 d)
    (henv : ∀ i < 8, d.dmem.get? (frameAt m0 296 + BitVec.ofNat 64 i) = some (byteOf (frameAt m0 1344) i))
    (hI : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves [] (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d.dmem) :
    MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      d.dmem := by
  have hups := (ups_of_pin hps).1
  have hreg : merkleRegions (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut [] = (frameAt m0 1344, mbBytes) :: builderBlocks lanes m0 pin.np pin.up pin.ups := by
    simp only [merkleRegions, builderBlocks, builderRegions, List.map_nil, List.append_nil, Option.toList,
      List.tail_cons, hups]
    rfl
  refine readInv_of (P := keepPlace σ0 T sc lanes m0 msg pin) hI fun q hq => ?_
  obtain ⟨hP, hn, hv⟩ := read_byte h hS hR hf henv hq
  refine ⟨hv, fun ha => hP.not_rtMem ha.1, not_free_of_prot hP, fun r hr hin => ?_⟩
  rw [hreg] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hn hin
  · exact not_new_of hP.1 hP.2.1 ((hps.2.2.1.2.1 r hr (pos_of_inRange hin)).byte hin)

/-! ## At the start, and for a dispatch -/

/-- **Where each read byte is at the start**: protected (`Prot`), off the stack below RSP and apart from the runtime's
GOT slots. -/
theorem read_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) {q : BitVec 64} (hq : q ∈ readAddrs m0) :
    Prot σ0 T sc m0 q ∧ ¬ scratch m0 S q ∧ GotApart q 1 := by
  have hF := h.2.2.1
  have hsub := Fragment.sub_toNat h.2.2.2.1.1.1
  have hl := (rspOf m0).isLt
  have hS0 := h.2.2.2.1.1.1
  have one : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, GotApart a n → InRange a n q → GotApart q 1 :=
    fun hg hin => GotApart.sub hg fun x hx => by rw [eq_of_inRange_one hx]; exact hin
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  obtain ⟨-, -, -, -, -, -, -, -, hvt0, hrc, -⟩ := id h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl' : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl'
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hm : Mapped m0.dmem ProverAsm.Statement.TranscriptTier.rcAddr 192 := rcBytes_length ▸ mapped_of_bytes hrc
      have hrs : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      have hin : InRange ProverAsm.Statement.TranscriptTier.rcAddr 192
          (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := Runtime.inRange_add hi8
      obtain ⟨⟨hnw, hap⟩, -, hgot⟩ := h.regionEntry hrs
      refine ⟨prot_rs h hrs hm hin, fun hs => ?_, one hgot hin⟩
      have hs : InRange (rspOf m0 - BitVec.ofNat 64 S) S
        (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := hs
      have hnw : NoWrap ProverAsm.Statement.TranscriptTier.rcAddr 192 := hnw
      have hap : Apart ProverAsm.Statement.TranscriptTier.rcAddr 192 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hap
      rw [inRange_iff (by rw [hsub]; omega)] at hs
      rw [inRange_iff hnw] at hin
      unfold Apart at hap
      omega
    · obtain ⟨hm, ho⟩ := hR.tab t ht hl' _ hin
      exact ⟨⟨ho.2.1, hm, ho.2.2.1⟩, ho.1, one (hG.tab t ht hl') hin⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have ho := hR.slot _ hin
      exact ⟨⟨ho.2.1, hvt0.1.1 i hi, ho.2.2.1⟩, ho.1, one hG.slot hin⟩
    · -- the environment word: a frame slot, above the stack
      have hfr := hF.inFrag_slot (o := 296) (n := 8) (by decide) hin
      refine ⟨prot_frame h hS hfr, fun hs => ?_, one hF.gotApart hfr⟩
      have hs : InRange (rspOf m0 - BitVec.ofNat 64 S) S (frameAt m0 296 + BitVec.ofNat 64 i) := hs
      have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
      have e : (frameAt m0 296).toNat = (rspOf m0).toNat + 296 := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (frameAt m0 296) 8 (frameAt m0 296 + BitVec.ofNat 64 i) := hin
      rw [inRange_iff (by rw [hsub]; omega), hsub] at hs
      rw [inRange_iff (by rw [e]; omega), e] at hin
      omega
    · by_cases hT : 2 ≤ T
      · obtain ⟨hm, hs, ho, hg, hsc, -⟩ := errno_start h hT hin
        exact ⟨⟨ho, hm, hsc⟩, fun hx => hs (inRange_mono hx (Nat.le_add_right _ _)), hg⟩
      · obtain ⟨hm, ho⟩ := hR.errno (by omega) _ hin
        exact ⟨⟨ho.2.1, hm, ho.2.2.1⟩, ho.1, one (hG.errno (by omega)) hin⟩

/-- A byte of the job with the read bytes is a builder's byte (`keepJ`) or a read byte. -/
theorem readJ_cases {q : BitVec 64} (hq : readJ m0 lanes pin q) : keepJ m0 lanes pin q ∨ q ∈ readAddrs m0 := by
  rcases hq with (h | h | h | h | ⟨t, ht, h⟩) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inl (.inl (.inr (.inr (.inl h))))
  · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp ht
    rw [eq_of_inRange_one h]
    exact .inr (List.mem_dedup.mp hq')
  · exact .inl (.inr h)

/-- **The read bytes are none a dispatch reads** at a state after the dispatches since the start: the environment word
is a frame slot, `CommitPre` places the round constants, and the others are off the pool's memory (`ReadStart`, or for
the GOT slot from two threads on `PoolReady`) and the statics (`ReadStatics`). -/
theorem read_dispatch (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hR : ReadStart S σ0 T pool wp sc m0) (hX : ReadStatics cell) {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (hq : q ∈ readAddrs m0) :
    ¬ (InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q ∨ DispatchShared pool wp T cell d.dmem q) := by
  intro hp
  have hF := h.2.2.1
  have off : ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) → OffStatics cell q → False := by
    intro h1 h2
    rcases hp with hp | hp | hp
    · exact h2.2 hp
    · exact h1 (pool_start hrt (.inl hp))
    · exact h2.1 hp
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
    · have hall : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
          t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
      obtain rfl := hall t ht hl
      have hi8 : i < 192 := rcBytes_length ▸ hi
      have hrs : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈ rsK m0 msg :=
        List.mem_append_right _ List.mem_cons_self
      exact (hF.used (shared_reads hrt hp)).2.2.2 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hrs)), Runtime.inRange_add hi8⟩
    · exact off (hR.tab t ht hl _ hin).2.2.2.2.1 (hX.tab t ht hl _ hin)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact off (hR.slot _ hin).2.2.2.1 (hX.slot _ hin)
    · exact frame_not_reads h (hF.inFrag_slot (o := 296) (n := 8) (by decide) hin) (shared_reads hrt hp)
    · refine off ?_ (hX.errno _ hin)
      by_cases hT : 2 ≤ T
      · have hro := (h.2.2.2.2.1.2.2.2.1 hT).2.2 _ (.inl (.inl ⟨"__errno_location", by decide, hin⟩))
        exact fun hp => hp.elim hro.1 fun hl => hro.2 hl.2
      · exact (hR.errno (by omega) _ hin).2.2.2.2.1

end

end

#guard_axioms read_byte
#guard_axioms readInv_frag
#guard_axioms read_start
#guard_axioms read_dispatch

end ProverAsm.Commit.X64.Keep
