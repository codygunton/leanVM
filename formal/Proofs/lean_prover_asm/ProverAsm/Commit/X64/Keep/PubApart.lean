module

public import ProverAsm.Commit.X64.Keep.ClimbApart
public import ProverAsm.Commit.X64.Keep.PubAt
public import ProverAsm.Commit.X64.Keep.PubNarrow
import ProverAsm.Heavy

/-!
# `atomicOnly` and `excl` at every boundary of a sink call

The boundaries `0` and `1` have these fields in `PubExcl` and `PubOff`. This module has them at every boundary, for the
sets `sinkRd` and `sinkWr` with `laterRd` and `laterWr`, and the words `sinkL` with `ctrWords`.

The boundary is `callAt`, with `CallOff` as a premise: `pubCall` has both.

- `callAt_sets`: the bytes of the two sets. They are the call's stack, its rows, the nodes of the climb of its task
  (`taskNd`), the counters' outer box, the builder's header, the job's read bytes, and GOT slots.
- `callAt_atomicOnly`: no set holds a byte of a flag or of a counter. The counter of the `lock xadd` itself is in no
  set: the step that does it is the atomic step of the segment.
- `callAt_excl`: **`excl` outside the `OnceLock`, for each two boundaries.** A job byte that a call can write is no byte
  of its stack, if the stack is off the hole (`stack_heap_off`). So it is a node of the climb of its task. The nodes of
  another claim's climb are apart from it (`claims_apart`), and the other call's other bytes are no nodes.

- `laterSets_once`: from boundary `2` on, no set holds a byte of the `OnceLock`.

Not here: `excl` on the bytes of the `OnceLock` for two calls at boundary `0` or `1` (`segs_excl_once`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Statement (tableRegions)

@[expose] public section

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki kq w : Nat}

/-- **The model's place of the block's task at boundary `2`**: it is claimed. -/
theorem SinkAt2.place (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) :
    ∃ f rows, s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.claimed f rows) := by
  have hL := layout_of_pin h hS hps
  obtain ⟨s₁, h0, hs⟩ := h2.claimed
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h hS hps
  have hgD := samePRep_flags hL h2.rep h2.once
  have hAD := hgD.1.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (by rw [hgD.2]; exact lt_of_atStartP hRy hy)
  have hsD := clearFlag_out (p := frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
  have ho1 : OnceDone (frameAt m0 1344) s₁.1 :=
    (samePRep_once (J := readJ m0 4 pin) readJ_header h0.rep).mp ((flag_words hL hAD hsD).1.mpr h2.once)
  generalize callRow cx m0 msg pin w i / 2 ^ cx.sh.b = t at hs hy ⊢
  refine ⟨t * 2 ^ cx.sh.b, cx.rows t, ?_⟩
  rw [hs]
  exact (congrFun (congrFun (congrArg Prod.snd (claim_eq hL hRy ho1 hy c fun _ ↦ a)) c) t).trans (by simp)

/-! ## The bytes of the sets -/

/-- **The bytes of a call's sets that are no nodes**, with `len` words of rows: its stack, its rows, the counters' outer
box, the builder's header, the job's read bytes, or a GOT slot of the runtime's. -/
def OtherByte (Ss : Nat) (m0 : MachineData) (pin : JPins) (len : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * len) q ∨ InRange pin.up (16 * pin.ups.length) q ∨
    Hdr (frameAt m0 1344) q ∨ q ∈ readAddrs m0 ∨ ∃ l ∈ runtimeSyms, ∃ j < 8, q = gotAddr l + BitVec.ofNat 64 j

omit [Host] in
/-- The nodes of the block's climb at boundary `2` are those of its task, which is claimed. -/
theorem blockClimb_task {first : Nat} (hd : 2 ^ cx.sh.b ∣ first) {pc : Option AbsorbPc}
    (hpc : ∃ f rows, pc = some (.claimed f rows)) {q : BitVec 64} (hq : blockClimb cx m0 pin first q) :
    taskNd cx pin.np (2 ^ codeLogOf m0) (builder0 4 m0).cut (first / 2 ^ cx.sh.b) pc q := by
  obtain ⟨f, rows, e⟩ := hpc
  refine Or.inl ⟨f, rows, e, ?_⟩
  rw [Nat.div_mul_cancel hd]
  exact hq

omit [Host] in
/-- The nodes of the climb at a task's place (`placeNd`) are the task's. -/
theorem placeNd_task {t : Nat} {pc : Option AbsorbPc} {q : BitVec 64} (hq : placeNd m0 pin pc q) :
    taskNd cx pin.np (2 ^ codeLogOf m0) (builder0 4 m0).cut t pc q :=
  Or.inr hq

/-- **What a call writes at every boundary**: its stack, the `OnceLock`, or the nodes of the climb of its task. -/
theorem callAt_writes (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    {σ : RtState} {m : MachineData} {b : Nat} {st : MachineState} {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hat : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s)
    (hq : sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q) :
    scratchRet m Ss q ∨ InRange (off (frameAt m0 1344) 288) 24 q ∨
      taskNd cx pin.np (2 ^ codeLogOf m0) (builder0 4 m0).cut (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
        (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := by
  match b, hat, hq with
  | 0, _, hq =>
    have hq : claimWr Ss m0 m q := hq
    exact hq.imp_right Or.inl
  | 1, _, hq => exact Or.inl hq
  | 2, hat, hq =>
    have h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s := hat
    have hq : arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    obtain ⟨s₁, h0, -⟩ := h2.claimed
    have hf : MerkleFits (frameAt m0 1344) cx.sh.b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i).length
        s₁.1 := h0.fits
    exact Or.imp_right (fun hq ↦ Or.inr (blockClimb_task hf.2.1 (h2.place h hS hps) hq)) hq
  | k + 3, _, hq =>
    have hq : placeWr Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    exact Or.imp_right (fun hq ↦ Or.inr (placeNd_task hq)) hq

/-- **The bytes of a call's sets at every boundary**: the nodes of the climb of its task, or `OtherByte`. -/
theorem callAt_sets (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    {σ : RtState} {m : MachineData} {b : Nat} {st : MachineState} {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hat : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s)
    (hq : sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s q ∨
      sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q) :
    taskNd cx pin.np (2 ^ codeLogOf m0) (builder0 4 m0).cut (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
        (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q ∨
      OtherByte Ss m0 pin (callRows cx m0 msg pin w i).length m q := by
  have hlow : claimRd Ss m0 m q → OtherByte Ss m0 pin (callRows cx m0 msg pin w i).length m q := fun hq ↦
    (claimRd_cases hq).imp_right fun hq ↦ Or.inr (Or.inr hq)
  have hhdr : Absorb.headO (frameAt m0 1344) q →
      OtherByte Ss m0 pin (callRows cx m0 msg pin w i).length m q := fun hq ↦
    Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hq.1, ProverAsm.Runtime.eq_add_of_inRange hq.1⟩)))
  have htab : (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) →
      OtherByte Ss m0 pin (callRows cx m0 msg pin w i).length m q := fun ⟨r, hr, hq⟩ ↦
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_readAddrs (List.mem_append_left _ hr) hq)))))
  have hgot : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q →
      OtherByte Ss m0 pin (callRows cx m0 msg pin w i).length m q := fun l hl hq ↦
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl, _, hq, ProverAsm.Runtime.eq_add_of_inRange hq⟩))))
  -- the writes
  have hwr : sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q →
      taskNd cx pin.np (2 ^ codeLogOf m0) (builder0 4 m0).cut (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
          (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q ∨
        OtherByte Ss m0 pin (callRows cx m0 msg pin w i).length m q := fun hq ↦ by
    rcases callAt_writes h hS hps hat hq with hq | hq | hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hdr_of_sub (o := mbFlagsPtr) (n := 24) (by decide) hq)))))
    · exact Or.inl hq
  rcases hq with hq | hq
  swap
  · exact hwr hq
  match b, hat, hq, hwr with
  | 0, _, hq, _ => exact Or.inr (hlow hq)
  | 1, _, hq, _ => exact Or.inr (hlow hq)
  | 2, _, hq, hwr =>
    have hq : arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m
      (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq
    · exact hwr hq
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    · exact Or.inr (hhdr hq)
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (htab hq)
    · exact Or.inr (hgot "memset" (by decide) hq)
    · exact Or.inr (hgot "memcpy" (by decide) hq)
  | k + 3, _, hq, hwr =>
    have hq : placeRd Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    rcases hq with hq | hq | hq | hq | hq
    · exact hwr hq
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    · exact Or.inr (hhdr hq)
    · exact Or.inr (htab hq)
    · exact Or.inr (hgot "memcpy" (by decide) hq)

omit [Host] in
/-- A byte of the counters' outer box is of one level's slice. -/
theorem ups_box {up q : BitVec 64} {n : Nat} (hq : InRange up (16 * (n + 1)) q) :
    ∃ j ≤ n, InRange (up + BitVec.ofNat 64 (16 * j)) 16 q := by
  have hk : (q - up).toNat < 16 * (n + 1) := hq
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  generalize (q - up).toNat = k at hk e
  refine ⟨k / 16, by omega, ?_⟩
  have e2 : up + BitVec.ofNat 64 k = up + BitVec.ofNat 64 (16 * (k / 16)) + BitVec.ofNat 64 (k % 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  rw [e, e2]
  exact ProverAsm.Runtime.inRange_add (Nat.mod_lt _ (by decide))

/-- **The other bytes of a call are no node and no counter.** The invariant of the sink puts the header, the outer box
and the read bytes off them, and `CallOff` the rest. -/
theorem otherByte_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {len : Nat}
    {m : MachineData} {d : DataMem} (ho : CallOff Ss m0 pin len m d) {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (hrep : readPRep cx σ0 T sc 4 m0 pin w M s) {q : BitVec 64} (hq : OtherByte Ss m0 pin len m q)
    (hb : InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q) : False := by
  have hL := layout_of_pin h hS hps
  obtain ⟨⟨hInv, -⟩, -⟩ := hrep
  have hJ : readJ m0 4 pin q := merkleJ_builder hb
  rcases hq with hq | hq | hq | ⟨j, hj, e⟩ | hq | ⟨l, hl, j, hj, e⟩
  · exact ho.job q hq hJ
  · exact ho.rows q hq hJ
  · rw [(ups_of_pin hps).1] at hq
    exact merkleRead_not_inBuilder hInv (Or.inr (Or.inl (ups_box hq))) hb
  · rw [e] at hb
    exact (hL.hdr j hj).1 hb
  · exact (inv_read hInv hq).2.1.2 hb
  · refine ho.jobGot q hJ l hl j hj ?_
    rw [← e]
    exact inRange_one q

/-- **The other bytes of a call are no flags** of the machine's memory `d`. -/
theorem otherByte_flags (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {len : Nat}
    {m : MachineData} {d : DataMem} (ho : CallOff Ss m0 pin len m d) {s : DataMem × (Claim → MLoc)}
    (hrep : readPRep cx σ0 T sc 4 m0 pin w d s) {q : BitVec 64} (hq : OtherByte Ss m0 pin len m q)
    {r : BitVec 64 × Nat} (hr : r ∈ merkleHeap (frameAt m0 1344) d) (hin : InRange r.1 r.2 q)
    (hA : keepArena σ0 T sc 4 m0 pin q) : False := by
  have hL := layout_of_pin h hS hps
  have hrH : r ∈ readHeap 4 m0 pin d := readHeap_sub _ _ hr
  obtain ⟨⟨hInv, -⟩, -⟩ := hrep
  rcases hq with hq | hq | hq | ⟨j, hj, e⟩ | hq | ⟨l, hl, j, hj, e⟩
  · exact ho.heap r hrH q hin (Or.inl hq)
  · exact ho.heap r hrH q hin (Or.inr hq)
  · rw [(ups_of_pin hps).1] at hq
    exact (hInv.1 q (merkleRead_own (Or.inr (Or.inl (ups_box hq))))).1 hA
  · rw [e] at hA
    exact (hL.hdr j hj).2.1 hA
  · exact (inv_read hInv hq).2.2.1 hA
  · rw [e] at hin
    exact ho.heapGot r hrH l hl j hj hin

/-! ## `atomicOnly` -/

/-- **The field `atomicOnly` at every boundary**, for the words `sinkL` with the counters `ctrWords`. A flag is in
`keepArena`, off the builder's nodes and counters, and in a block of the heap. A counter is apart from each node. -/
theorem callAt_atomicOnly (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (c : Claim) (i : Nat)
    (σ : RtState) (m : MachineData) {b : Nat} (st : MachineState) (s : DataMem × (Claim → MLoc)) (q : BitVec 64)
    (hat : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s)
    (ho : CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem)
    (hq : sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s q ∨
      sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q) :
    ¬ InWords (sinkL m0 (ctrWords m0 pin) st.data.dmem) q := by
  have hL := layout_of_pin h hS hps
  have hrep := callAt_rep hat
  have hcases := callAt_sets h hS hps hat hq
  rintro ⟨x, hx, hin⟩
  rcases List.mem_append.mp hx with hx | hx
  · -- a flag
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht : t < r.2 := List.mem_range.mp ht
    have hqe : q = r.1 + BitVec.ofNat 64 t := eq_of_sub_lt_one hin
    have hqr : InRange r.1 r.2 q := by rw [hqe]; exact ProverAsm.Runtime.inRange_add ht
    have hA : keepArena σ0 T sc 4 m0 pin q := by
      obtain ⟨hod, hre⟩ := mem_merkleHeap_iff.mp hr
      have hg := (samePRep_flags hL hrep hod).1
      rw [hre] at ht
      rw [hqe, hre]
      exact hg.2 t ht
    rcases hcases with hn | hn
    · obtain ⟨j, i', hj, hnr⟩ := taskNd_node hn
      exact hL.arena q hA (Or.inl ⟨j, i', hj, hnr⟩)
    · exact otherByte_flags h hS hps ho hrep hn hr hqr hA
  · -- a counter
    obtain ⟨j, u, hju, rfl⟩ := ctrWords_unit hx
    rcases hcases with hn | hn
    · obtain ⟨j', i', hj', hnr⟩ := taskNd_node hn
      refine hL.node_unit j' i' j u hj' hju _ hnr ?_
      rw [← ProverAsm.Runtime.eq_add_of_inRange hnr]
      exact hin
    · exact otherByte_off h hS hps ho hrep hn (Or.inr ⟨j, u, hju, hin⟩)

/-! ## `excl` -/

/-- **A call's stack is off the model's flags**, if it is off the hole and the `G0` bytes from `a` are in the hole: the
form of `segAt_off` at every boundary. -/
theorem stack_heap_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (ha : ∀ q, InRange a cx.G0 q → InHole q) {len : Nat} {m : MachineData} {d : DataMem}
    {s : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc 4 m0 pin w d s) (ho : CallOff Ss m0 pin len m d)
    (hpl : FlagsPlace (frameAt m0 1344) a d s) (hstk : ∀ q, scratchRet m Ss q → ¬ InHole q) :
    ∀ q, scratchRet m Ss q → ¬ HeapAt (merkleHeap (frameAt m0 1344)) s.1 q := by
  rintro q hq ⟨x, hx, hin⟩
  rcases hpl x hx with e | hM
  · obtain ⟨⟨-, d0, y, hR, -⟩, -⟩ := hrep
    obtain ⟨hod, hxe⟩ := mem_merkleHeap_iff.mp hx
    have hlen : x.2 = cx.G0 := by rw [hxe]; exact (len_of_onceP (layout_of_pin h hS hps) hR hod).2
    rw [e, hlen] at hin
    exact hstk q hq (ha q hin)
  · exact ho.heap x (readHeap_sub _ _ hM) q hin (Or.inl hq)

/-- **The field `excl` outside the `OnceLock`, for each two boundaries** `b` and `b'` of two concurrent claims at one
state of the model. The writer's stack is off the hole (`hstk`), and the model's flags are at `a` or are the machine's
block (`hpl`). -/
theorem callAt_excl (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hcx : KeepCtx cx T 4 m0 msg) (ha : ∀ q, InRange a cx.G0 q → InHole q) {c c' : Claim} (hcc : Concurrent c c')
    {i i' : Nat} {σ σ' : RtState} {m m' : MachineData} {b b' : Nat} {st st' : MachineState}
    {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hat : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s)
    (hat' : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c' i' m' b' st' s)
    (hof : CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem)
    (hof' : CallOff Ss m0 pin (callRows cx m0 msg pin w i').length m' st'.data.dmem)
    (hpl : FlagsPlace (frameAt m0 1344) a st.data.dmem s) (hstk : ∀ q, scratchRet m Ss q → ¬ InHole q)
    (hw : sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q)
    (hj : JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) s.1 q)
    (ho : ¬ InRange (off (frameAt m0 1344) 288) 24 q) :
    ¬ sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c' i' σ' m' b' s q ∧
      ¬ sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c' i' σ' m' b' s q := by
  have hrep := callAt_rep hat
  -- the byte is a node of the writer's climb
  have hn : taskNd cx pin.np (2 ^ codeLogOf m0) (builder0 4 m0).cut (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
      (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := by
    rcases callAt_writes h hS hps hat hw with hs | hs | hs
    · rw [jobByte_readHeap] at hj
      exact absurd hj fun hj ↦ Or.elim hj (hof.job q hs) (stack_heap_off h hS hps ha hrep hof hpl hstk q hs)
    · exact absurd hs ho
    · exact hs
  have hno : ¬ (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c' i' σ' m' b' s q ∨
      sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c' i' σ' m' b' s q) := fun hq ↦ by
    rcases callAt_sets h hS hps hat' hq with hq | hq
    · obtain ⟨⟨-, d0, x, hR, -⟩, -⟩ := id hrep
      exact claims_apart (layout_of_pin h hS hps) (by rw [hcx.hh]) hcx.hc.symm hcx.hl hR hcc hn hq
    · obtain ⟨j, i₁, hj₁, hnr⟩ := taskNd_node hn
      exact otherByte_off h hS hps hof' hrep hq (Or.inl ⟨j, i₁, hj₁, hnr⟩)
  exact ⟨fun hq ↦ hno (Or.inl hq), fun hq ↦ hno (Or.inr hq)⟩

/-! ## The bytes of the `OnceLock` -/

omit [Host] in
/-- The builder's header is one of the invariant's regions. -/
theorem hdr_mem_regions {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {tabs : List (BitVec 64 × List UInt8)} : (p, mbBytes) ∈ merkleRegions p base units uptr N cut tabs := by
  unfold merkleRegions
  exact List.mem_append_left _ List.mem_cons_self

omit [Host] in
/-- The counters' outer box has no byte of the header. -/
theorem units_not_hdr {p base units q : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {tabs : List (BitVec 64 × List UInt8)}
    (hnw : ∀ r ∈ merkleRegions p base units uptr N cut tabs, NoWrap r.1 r.2)
    (hap : (merkleRegions p base units uptr N cut tabs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hq : InRange units (16 * (Nat.log2 N + 1)) q) : ¬ Hdr p q := by
  rintro ⟨j, hj, rfl⟩
  have hw0 : NoWrap p mbBytes := hnw _ hdr_mem_regions
  unfold merkleRegions at hnw hap
  have hw2 := hnw (units, 16 * (Nat.log2 N + 1))
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨h0r, -⟩ := List.pairwise_cons.mp (List.pairwise_append.mp hap).1
  have h1 := h0r (units, 16 * (Nat.log2 N + 1)) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact not_inRange_both h1 hw0 hw2 (ProverAsm.Runtime.inRange_add hj) hq

omit [Host] in
/-- A byte of the `OnceLock` is of the header. -/
theorem once_hdr {q : BitVec 64} (hO : InRange (off (frameAt m0 1344) 288) 24 q) : Hdr (frameAt m0 1344) q :=
  hdr_of_sub (o := mbFlagsPtr) (n := 24) (by decide) hO

/-- The counters' outer box of the pins has no byte of the header. -/
theorem up_not_hdr (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {q : BitVec 64}
    (hq : InRange pin.up (16 * pin.ups.length) q) : ¬ Hdr (frameAt m0 1344) q := by
  rw [(ups_of_pin hps).1] at hq
  obtain ⟨-, -, -, -, hnw, hap⟩ := inv_of_pin h hS hps
  exact units_not_hdr hnw hap hq

/-- The nodes of a climb have no byte of the header. -/
theorem climbNd_not_hdr (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {L F n : Nat}
    {q : BitVec 64} (hq : climbNd m0 pin L F n q) : ¬ Hdr (frameAt m0 1344) q := by
  have hb : InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)) q :=
    climbSet_buf (h := codeLogOf m0) rfl hq
  exact nodes_not_hdr h hS hps hb

/-- The tables have no byte of the header. -/
theorem tables_not_hdr {M : DataMem} {s : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc 4 m0 pin w M s)
    {q : BitVec 64} (hq : ∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) : ¬ Hdr (frameAt m0 1344) q := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨⟨hInv, -⟩, -⟩ := hrep
  rintro ⟨j, hj, e⟩
  have hin : InRange (frameAt m0 1344) mbBytes q := by
    rw [e]
    exact ProverAsm.Runtime.inRange_add hj
  exact (inv_read hInv (mem_readAddrs (List.mem_append_left _ hr) hq)).2.2.2.2 _ hdr_mem_regions hin

/-- A GOT slot of the runtime's holds no job byte. -/
theorem CallOff.got_not_job {len : Nat} {m : MachineData} {d : DataMem} (ho : CallOff Ss m0 pin len m d) {l}
    (hl : l ∈ runtimeSyms) {q : BitVec 64} (hq : InRange (gotAddr l) 8 q) : ¬ readJ m0 4 pin q := fun hJ ↦ by
  have hj : (q - gotAddr l).toNat < 8 := hq
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  have h1 : InRange q 1 q := inRange_one q
  refine ho.jobGot q hJ l hl _ hj ?_
  rw [← e]
  exact h1

/-- **What a segment from boundary `2` reads** has no byte of the `OnceLock`. -/
theorem arriveRdN_once (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {len : Nat}
    {m : MachineData} {d M : DataMem} {s : DataMem × (Claim → MLoc)} (ho : CallOff Ss m0 pin len m d)
    (hrep : readPRep cx σ0 T sc 4 m0 pin w M s) {L F n : Nat} {q : BitVec 64}
    (hO : InRange (off (frameAt m0 1344) 288) 24 q) : ¬ arriveRdN Ss m0 pin len m (climbNd m0 pin L F n) q := by
  have hH := once_hdr hO
  have hJ : readJ m0 4 pin q := readJ_hdr hH
  rintro ((hq | hq) | hq | hq | hq | hq | hq | hq)
  · exact ho.job q hq hJ
  · exact climbNd_not_hdr h hS hps hq hH
  · exact up_not_hdr h hS hps hq hH
  · exact hq.2 hO
  · exact ho.rows q hq hJ
  · exact tables_not_hdr hrep hq hH
  · exact ho.got_not_job (l := "memset") (by decide) hq hJ
  · exact ho.got_not_job (l := "memcpy") (by decide) hq hJ

/-- **What a segment from boundary `3` on reads**, with the claim's task at the place `pc`, has no byte of the
`OnceLock`. -/
theorem placeRd_once (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {len : Nat}
    {m : MachineData} {d M : DataMem} {s : DataMem × (Claim → MLoc)} (ho : CallOff Ss m0 pin len m d)
    (hrep : readPRep cx σ0 T sc 4 m0 pin w M s) {pc : Option AbsorbPc} {q : BitVec 64}
    (hO : InRange (off (frameAt m0 1344) 288) 24 q) : ¬ placeRd Ss m0 pin m pc q := by
  have hH := once_hdr hO
  have hJ : readJ m0 4 pin q := readJ_hdr hH
  rintro ((hq | ⟨f, lv, F, n, -, hq⟩) | hq | hq | hq | hq)
  · exact ho.job q hq hJ
  · exact climbNd_not_hdr h hS hps hq hH
  · exact up_not_hdr h hS hps hq hH
  · exact hq.2 hO
  · exact tables_not_hdr hrep hq hH
  · exact ho.got_not_job (l := "memcpy") (by decide) hq hJ

/-- The sets at boundary `2`: the writes are among the reads `arriveRdN`. -/
theorem laterSets_two {c : Claim} {i : Nat} {σ : RtState} {m : MachineData} {s : DataMem × (Claim → MLoc)}
    {q : BitVec 64} (hq : sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m 2 s q ∨
      sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m 2 s q) :
    arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := by
  rcases hq with hq | hq
  · exact hq
  · exact Or.inl hq

/-- The sets at a boundary from `3` on: the writes are among the reads `placeRd`. -/
theorem laterSets_add {c : Claim} {i : Nat} {σ : RtState} {m : MachineData} {k : Nat}
    {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hq : sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m (k + 3) s q ∨
      sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m (k + 3) s q) :
    placeRd Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := by
  rcases hq with hq | hq
  · exact hq
  · exact Or.inl hq

/-- **From boundary `2` on a call accesses no byte of the `OnceLock`**: the sets have the header without it, and their
other bytes are off the header. -/
theorem laterSets_once (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (c : Claim) (i : Nat)
    (σ : RtState) {m : MachineData} {b : Nat} (hb : 2 ≤ b) {d M : DataMem} {s s₁ : DataMem × (Claim → MLoc)}
    {q : BitVec 64} (ho : CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m d)
    (hrep : readPRep cx σ0 T sc 4 m0 pin w M s₁) (hO : InRange (off (frameAt m0 1344) 288) 24 q) :
    ¬ (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s q ∨
      sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q) := by
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · exact fun hq ↦ arriveRdN_once h hS hps ho hrep hO (laterSets_two hq)
  · exact fun hq ↦ placeRd_once h hS hps ho hrep hO (laterSets_add hq)

end

end

#guard_axioms SinkAt2.place
#guard_axioms callAt_writes
#guard_axioms callAt_sets
#guard_axioms otherByte_off
#guard_axioms otherByte_flags
#guard_axioms callAt_atomicOnly
#guard_axioms stack_heap_off
#guard_axioms callAt_excl
#guard_axioms laterSets_once

end ProverAsm.Commit.X64.Keep
