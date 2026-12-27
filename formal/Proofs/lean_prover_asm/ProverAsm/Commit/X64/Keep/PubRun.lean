module

public import ProverAsm.Commit.X64.Keep.PubEntry
public import ProverAsm.Commit.X64.Keep.SegSwap
import ProverAsm.Heavy

/-!
# A sink call through its claim's `xchgb`, the flags' publication apart

The memory of a call of `readJob` represents a configuration (`Rep`). The memory of a call of `readJobP` may also have
the flags allocated and no block begun (`Pub`). This module gives the facts of a call for `readJobP`.

- `claimImage_of_inv`: `ClaimImage` from the sink's invariant with the read bytes and what a call says of the job's
  bytes. It does not read the job's precondition. `claimImage_of_readP`: so a call of `readJobP` has it.
- `samePRep_startP`, `rowBlock_readP`, `done_of_startP`, `claimAt_repP`: the block's first step, the call's
  rows, the block's flag and the memory at the `xchgb`, with `MerklePreP` and `RepP`.

Not here: other calls' steps, and the block's leaves and climb after the claim.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## The model's state after the allocation -/

/-- **The call's block is at its first step in the model after the allocation**, with the job's
precondition `MerklePreP`. -/
theorem samePRep_startP {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {a : BitVec 64}
    {M : DataMem} {s : DataMem × (Claim → MLoc)} (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) {wt' f : Nat} {blk : Nat → List K} {xs : List K}
    (hp : MerklePreP cx p base uptr N cut Arena Free wt' blk f xs M) (c : Claim) (t : Nat) :
    ∃ d0 x, RepP cx p base uptr N cut d0 Arena Free first0 (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s) x ∧
      AtStart (x.2 (f / 2 ^ cx.sh.b)) := by
  obtain ⟨⟨hi, d0, x, hR, -⟩, d, hd, -, ha⟩ := h
  -- the precondition holds of the model's memory
  have hp1 : MerklePreP cx p base uptr N cut Arena Free wt' blk f xs s.1 :=
    merklePreP_same hL (free_of_inv hi) hd (merklePreP_congr (units := units) (tabs := tabs) hL
      (fun q hq ↦ ha q (hq.imp id heapAt_merkleHeap.mpr)) hp)
  obtain ⟨-, d1, y, hRy, hy, -⟩ := hp1
  have hRs : RepP cx p base uptr N cut d0 Arena Free first0 (s.1, s.2) x := hR
  refine ⟨d0, x, ?_, (atStart_detP hL hRy hRs (lt_of_atStartP hRy hy)).mp hy⟩
  rcases hR with hR | hR
  · rcases rep_pstep hfa c t hR with h | h
    · exact .inr h.2.2.2
    · rw [h.2]; exact .inl hR
  · rw [pub_pstep hL _ c t hR]; exact .inr hR

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-! ## `ClaimImage` from the call -/

/-- **`ClaimImage` at a state `m` that meets the sink's invariant with the read bytes**, given what a call says of the
job's bytes: off its stack (`hsJ`), none of the runtime's and apart from its GOT slots (`hJo`), and off its rows
(`hrJ`). `ReadImage` is at the start, and `hlive` says that the builder's blocks are live. -/
theorem claimImage_of_inv (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    {σ : RtState} {xs : List K} {m : MachineData}
    (hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      m.dmem)
    (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 lanes pin q)
    (hJo : ∀ q, readJ m0 lanes pin q → ¬ σ.own q ∧ GotApart q 1)
    (hrJ : ∀ i < 8 * xs.length, ¬ readJ m0 lanes pin (off (reg m .rdx) i))
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) :
    ClaimImage σ0 T sc lanes m0 pin Ss σ xs (startSlot m0) m := by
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

/-- **A call of the sink with the read bytes in its job and the flags' publication apart has `ClaimImage`**: -/
theorem claimImage_of_readP (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hR : ReadImage m0)
    {a : BitVec 64} {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live) :
    ClaimImage σ0 T sc lanes m0 pin Ss σ xs (startSlot m0) m := by
  obtain ⟨-, -, -, -, -, hInv, -, -, -, -, -, hsJ, hJo, -, -, -, -, hrJ, -⟩ := hpre
  exact claimImage_of_inv h hR hInv hsJ hJo hrJ hlive

/-! ## The claim's flag -/

/-- The call's rows are one block of the builder's rows, for the configuration `x` that memory represents. -/
theorem rowBlock_readP (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hcx : KeepCtx cx T lanes m0 msg) {p' np' : BitVec 64} {uptr : Nat → BitVec 64} {N cut f0 first : Nat}
    {Arena Free : BitVec 64 → Prop} {d0 : DataMem} {M : DataMem × (Claim → MLoc)} {x : MerkleConf} {xs : List K}
    (hRep : RepP cx p' np' uptr N cut d0 Arena Free f0 M x) (hxs : xs = keepBlk T m0 msg first) :
    0 < x.1.leaves.rowBytes ∧ 8 * xs.length = 2 ^ cx.sh.b * x.1.leaves.rowBytes := by
  have hrb : x.1.leaves.rowBytes = 8 * rwOf m0 := by
    obtain ⟨-, B0, C, B, φ, hrun⟩ := repP_run hRep
    rw [hrun.inv.leaves, hcx.hlh]
    rfl
  have hxs : xs.length = 2 ^ keepLog T m0 * rwOf m0 := by
    rw [hxs]; simp [keepBlk, blockRows]
  refine ⟨?_, by rw [hxs, hrb, hcx.hb, Nat.mul_left_comm]⟩
  obtain ⟨-, -, -, h8, -⟩ := plan_vals h
  omega

/-- A block at its first step in the memory at the call's entry is not done there. -/
theorem done_of_startP (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {d d0 : DataMem} {f0 t : Nat}
    {ls : Claim → MLoc} {x : MerkleConf}
    (hRep : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) f0 (d, ls) x) (hst : AtStart (x.2 t)) :
    flagsDone (frameAt m0 1344) d t = false := by
  unfold flagsDone
  rw [decide_eq_false_iff_not]
  refine fun ⟨ho, _, hne⟩ ↦ hne ?_
  have e : d.get? (flagsPtr (frameAt m0 1344) d + BitVec.ofNat 64 t) = OutFlags x.2 t :=
    flag_of_onceP (layout_of_pin h hS hps) hRep ho (lt_of_atStartP hRep hst)
  unfold flagByte
  rw [e]
  simp [OutFlags, hst]

/-- **A run that wrote only the call's stack is at the `xchgb` with memory that represents `s1`** (`ClaimRep`), from
memory `d` that represents `s1`. Of the call it takes the rows (`hxs`) and the job's bytes
off the stack (`hsJ`). -/
theorem claimAt_repP (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {w : Nat} {σ₀ : RtState} {first ka : Nat} {xs : List K} {m : MachineData}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hword : word m.dmem (reg m .rdi) = frameAt m0 1344) (hxs : xs = keepBlk T m0 msg first)
    (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 lanes pin q) {d0 : DataMem} {f0 : Nat}
    {M : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (hRep : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) f0 M x)
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {s1 : DataMem × (Claim → MLoc)} {d : DataMem}
    (hM : readPRep cx σ0 T sc lanes m0 pin w d s1) {s : MachineState}
    (hk : SameOutside d s.data.dmem (scratchRet m Ss))
    (hs : ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups fp done first xs ka m s) :
    ClaimRep cx σ0 T sc lanes m0 pin w s1 (first / 2 ^ cx.sh.b) s := by
  -- the job's bytes and the flags' block are off the stack
  have hrep : readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1 :=
    samePRep_frame (J := readJ m0 lanes pin) readJ_header hM fun q hq ↦ hk q fun hq' ↦ by
      rcases hq with hj | hb
      · exact hsJ q hq' hj
      · exact claimAt_heap hs (by rw [hword]; exact hb) hq'
  obtain ⟨m1, ht, g, hX⟩ := hs
  obtain ⟨h0, hlen⟩ := rowBlock_readP h hcx hRep hxs
  have hf : OnceDone (frameAt m0 1344) s.data.dmem ∧
      first / 2 ^ cx.sh.b < flagsLen (frameAt m0 1344) s.data.dmem ∧
      AtomicAt Host.exe [(flagsPtr (frameAt m0 1344) s.data.dmem + BitVec.ofNat 64 (first / 2 ^ cx.sh.b), 1)] s := by
    have hf := xchg_flag hpa hX
    rwa [ht.2.2.1.trans hword, blockLog_of hX.p.1.2.1 hX.p.1.2.2.1 h0 hlen] at hf
  obtain ⟨ho, hlt, hat⟩ := hf
  exact ⟨hrep, ho, hlt, hat, fun _ _ _ hR hst ↦ (samePRep_flag (J := readJ m0 lanes pin) (layout_of_pin h hS hps)
    readJ_header hrep ho hlt hR).trans (by simp [OutFlags, hst])⟩

end

end

#guard_axioms samePRep_startP
#guard_axioms claimImage_of_inv
#guard_axioms claimImage_of_readP
#guard_axioms claimAt_repP

end ProverAsm.Commit.X64.Keep
