module

public import ProverAsm.Commit.X64.Keep.PubSets
import ProverAsm.Heavy

/-!
# Which bytes two sink calls share at the boundaries `0` and `1`

`SinkCodeSteps` asks two things of the access sets that this module reads at the boundaries `0` and `1`, for the sets
`sinkRd` and `sinkWr`.

- `atomicOnly`: no set holds a byte of a word of `L`. `segs_atomicOnly` proves it for `sinkL m0 C`, for words `C` that
  are counters of the builder (`counterWords`).
- `excl`: a job byte that one call may write is in no set of a concurrent call, but for the words `O`.
  `segs_excl` gives the exact answer outside the 24 bytes of the `OnceLock`, and `segs_excl_once` the one inside them.

**Outside the `OnceLock`** the conclusion of `excl` holds, or the byte is on the stacks of both calls and in the flags'
block of the model's memory. `segs_excl_of_off` is the conclusion of `excl` if the writer's stack is off that block. No
premise of the field `start` says this. `SinkCallAt` puts the stack off the heap of the machine's memory
(`HeapOffStack`), and `Rep` allows the model's block at another place of `keepArena`. A byte that is not data memory at
the start and is in none of the regions that `keepArena` names is in `keepArena`. A legal stack of a worker can be of
bytes that are not data memory at the dispatch, and two workers can have the same place (`Placed`).

**Inside the `OnceLock`** a call at boundary `0` has all 24 bytes in `sinkWr`, and each call has them in `sinkRd`. So
the
conclusion of `excl` fails for each pair of calls with a writer at boundary `0`. The offsets are from the builder:

- `288` to `303`: the initializer's closure writes the flags' pointer and their count (`Once.closureWr`);
- `304` to `307`: `Once::call` writes its word (`OnceCallIn`);
- `308` to `311`: padding. The program writes none of it. It is in the set because `onceInitWr` is of 24 bytes.

Not here: a choice of the words `O`, and the later boundaries.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## The boundaries -/

/-- **`At`** at the boundaries `0` and `1`, and `later` after them. -/
def segAt [Host] (rt : Runtime) (Ss Sc : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat)
    (later : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → MLoc) → Prop) :
    Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → MLoc) → Prop
  | c, i, _, m, 0, st, s => SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s
  | c, i, _, m, 1, st, s => SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s
  | c, i, σ, m, b + 2, st, s => later c i σ m (b + 2) st s

/-- The words of the builder's counters: `8` bytes for each unit of each level. -/
def counterWords (uptr : Nat → BitVec 64) (N : Nat) : List (BitVec 64 × Nat) :=
  (List.range (Nat.log2 N + 1)).flatMap fun j ↦ (List.range (unitsOf N j)).map fun u ↦ (unitAddr uptr j u, 8)

/-- The counters' words are among the builder's nodes and counters. -/
theorem counterWords_in {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} (q : BitVec 64)
    (hq : InWords (counterWords uptr N) q) : InBuilder base uptr N cut q := by
  obtain ⟨x, hx, hin⟩ := hq
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact Or.inr ⟨j, u, ⟨Nat.le_of_lt_succ (List.mem_range.mp hj), List.mem_range.mp hu⟩, hin⟩

/-- **The bytes of a call's sets**: its stack, the builder's header, the job's read bytes, or a GOT slot of the
runtime's. -/
theorem claimRd_cases [Kraken.Labels] {Ss : Nat} {m0 m : MachineData} {q : BitVec 64} (hq : claimRd Ss m0 m q) :
    scratchRet m Ss q ∨ Hdr (frameAt m0 1344) q ∨ q ∈ readAddrs m0 ∨
      ∃ l ∈ runtimeSyms, ∃ j < 8, q = gotAddr l + BitVec.ofNat 64 j := by
  rcases hq with (hq | hq) | (hq | hq | hq | hq) | hq | hq
  · exact Or.inl hq
  · exact Or.inr (Or.inl (hdr_of_sub (o := mbFlagsPtr) (n := 24) (by decide) hq))
  · exact Or.inl hq
  · exact Or.inr (Or.inr (Or.inl (mem_readAddrs (r := (frameAt m0 296, 8))
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hq)))
  · exact Or.inr (Or.inl ⟨_, hq, eq_add_of_inRange hq⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨"memcpy", by decide, _, hq, eq_add_of_inRange hq⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_readAddrs (r := claimOnceSlot)
      (List.mem_append_right _ List.mem_cons_self) hq)))
  · exact Or.inr (Or.inr (Or.inr ⟨"calloc", by decide, _, hq, eq_add_of_inRange hq⟩))

/-- The sets of the boundaries `0` and `1` are in `claimRd`. -/
theorem sinkSets_claim [Kraken.Labels] {Ss : Nat} {m0 m : MachineData} {lr lw : SegSet} {c : Claim} {i : Nat}
    {σ : RtState} {b : Nat} (hb : b < 2) {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hq : sinkRd Ss m0 lr c i σ m b s q ∨ sinkWr Ss m0 lw c i σ m b s q) : claimRd Ss m0 m q := by
  match b, hb, hq with
  | 0, _, hq =>
    rcases hq with hq | hq
    · exact hq
    · exact Or.inl hq
  | 1, _, hq =>
    rcases hq with hq | hq
    · exact hq
    · exact Or.inl (Or.inl hq)

section
variable [Host] {rt : Runtime} {S Ss Sc : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki w : Nat}
  {later : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → MLoc) → Prop}

/-- **A call at boundary `0` or `1` has the facts of boundary `0`** for its entry taken in the memory now. -/
theorem segAt_entry {c : Claim} {i : Nat} {σ : RtState} {m : MachineData} {b : Nat} (hb : b < 2) {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (h : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s) :
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := st.data.dmem }
      ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ s := by
  match b, hb, h with
  | 0, _, h =>
    have h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s := h
    exact h0.here
  | 1, _, h =>
    rcases h with ⟨h0, -⟩ | hs
    · exact h0.here
    · exact hs.entry

/-- **A call's stack holds no byte of the job and none of a GOT slot** of the runtime's. -/
theorem segAt_stack {c : Claim} {i : Nat} {σ : RtState} {m : MachineData} {b : Nat} (hb : b < 2) {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (h : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s) {q : BitVec 64}
    (hq : scratchRet m Ss q) :
    ¬ readJ m0 lanes pin q ∧ ∀ l ∈ runtimeSyms, ∀ j < 8, q ≠ gotAddr l + BitVec.ofNat 64 j := by
  obtain ⟨σ₁, hc, -⟩ := (segAt_entry hb h).call
  obtain ⟨⟨-, -, -, -, -, hgo⟩, -, -, -, -, -, -, hsJ, -⟩ := hc
  refine ⟨hsJ q hq, fun l hl j hj e ↦ hgo l hl j hj ?_⟩
  rw [← e]
  exact hq

/-! ## `atomicOnly` -/

/-- **The field `atomicOnly`** at the boundaries `0` and `1`, for the words `sinkL m0 C`, `C` of the builder's nodes
and counters (`counterWords_in` for the counters). A flag is in a live block of the heap, in `keepArena`. So it is off
the call's stack, the header, the read bytes and the GOT slots. A counter is one of the job's bytes, off the header and
the read bytes. -/
theorem segs_atomicOnly (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    {C : List (BitVec 64 × Nat)}
    (hC : ∀ q, InWords C q →
      InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q)
    {lr lw : SegSet} (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) {b : Nat} (hb : b < 2) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) (q : BitVec 64)
    (hat : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s)
    (hq : sinkRd Ss m0 lr c i σ m b s q ∨ sinkWr Ss m0 lw c i σ m b s q) :
    ¬ InWords (sinkL m0 C st.data.dmem) q := by
  have h0 := segAt_entry hb hat
  have hcases := claimRd_cases (sinkSets_claim hb hq)
  obtain ⟨σ₁, hpre⟩ := h0.callPre h hS hps hfa
  obtain ⟨hrt, -, -, -, -, hInv, -, -, -, -, -, hsJ, hJo, hHl, -, -, -, -, -, -, hHS⟩ := id hpre
  obtain ⟨-, -, -, -, hgs, -⟩ := hrt
  have hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      st.data.dmem := hInv
  have hL := layout_of_pin h hS hps
  rintro ⟨x, hx, hin⟩
  rcases List.mem_append.mp hx with hx | hx
  · -- a flag
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht : t < r.2 := List.mem_range.mp ht
    have hqe : q = r.1 + BitVec.ofNat 64 t := eq_of_sub_lt_one hin
    have hqr : InRange r.1 r.2 q := by rw [hqe]; exact ProverAsm.Runtime.inRange_add ht
    have hrH : r ∈ readHeap lanes m0 pin st.data.dmem := readHeap_sub _ _ hr
    have hA : keepArena σ0 T sc lanes m0 pin q := by
      obtain ⟨ho, hre⟩ := mem_merkleHeap_iff.mp hr
      have hg := (samePRep_flags hL h0.rep ho).1
      rw [hre] at ht
      rw [hqe, hre]
      exact hg.2 t ht
    rcases hcases with hs | ⟨j, hj, e⟩ | hrd | ⟨l, hl, j, hj, e⟩
    · exact hHS r hrH q hqr hs
    · rw [e] at hA
      exact (hL.hdr j hj).2.1 hA
    · exact (inv_read hInv hrd).2.2.1 hA
    · rw [e] at hqr
      exact hgs.2.1 r (hHl r hrH) l hl j hj hqr
  · -- a counter
    have hbq := hC q ⟨x, hx, hin⟩
    have hJ : readJ m0 lanes pin q := merkleJ_builder hbq
    rcases hcases with hs | ⟨j, hj, e⟩ | hrd | ⟨l, hl, j, hj, e⟩
    · exact hsJ q hs hJ
    · rw [e] at hbq
      exact (hL.hdr j hj).1 hbq
    · exact (inv_read hInv hrd).2.1.2 hbq
    · refine (hJo q hJ).2 l hl j hj ?_
      rw [← e]
      exact inRange_one q

/-! ## `excl` -/

/-- **`excl` outside the `OnceLock`**, a call `c` at boundary `b` and a call `c'` at boundary `b'`, both `0` or `1`. A
job byte that `c` may write is in no set of `c'`, or it is on both calls' stacks and in the flags' block of the model's
memory. The writer's facts are enough: its stack holds no byte of `readJ` and none of a GOT slot, so the only bytes of
`c'` that it can meet are those of the other stack. -/
theorem segs_excl {lr lw : SegSet} {c c' : Claim} {i i' : Nat} {σ σ' : RtState} {m m' : MachineData} {b b' : Nat}
    (hb : b < 2) (hb' : b' < 2) {st : MachineState} {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hat : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s)
    (hw : sinkWr Ss m0 lw c i σ m b s q) (hj : JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) s.1 q)
    (ho : ¬ InRange (off (frameAt m0 1344) 288) 24 q) :
    (¬ sinkRd Ss m0 lr c' i' σ' m' b' s q ∧ ¬ sinkWr Ss m0 lw c' i' σ' m' b' s q) ∨
      (scratchRet m Ss q ∧ scratchRet m' Ss q ∧ HeapAt (merkleHeap (frameAt m0 1344)) s.1 q) := by
  -- the byte is on the writer's stack
  have hs : scratchRet m Ss q := by
    match b, hb, hw with
    | 0, _, hw =>
      have hw : claimWr Ss m0 m q := hw
      exact hw.resolve_right ho
    | 1, _, hw => exact hw
  obtain ⟨hnJ, hnG⟩ := segAt_stack hb hat hs
  rw [jobByte_readHeap] at hj
  rcases hj with hj | hj
  · exact absurd hj hnJ
  by_cases hs' : scratchRet m' Ss q
  · exact Or.inr ⟨hs, hs', hj⟩
  have hn : ¬ claimRd Ss m0 m' q := fun hr ↦ by
    rcases claimRd_cases hr with h1 | h1 | h1 | ⟨l, hl, j, hj, e⟩
    · exact hs' h1
    · exact hnJ (readJ_hdr h1)
    · exact hnJ (readJ_of_read h1)
    · exact hnG l hl j hj e
  exact Or.inl ⟨fun hr ↦ hn (sinkSets_claim (lr := lr) (lw := lw) hb' (Or.inl hr)),
    fun hr ↦ hn (sinkSets_claim (lr := lr) (lw := lw) hb' (Or.inr hr))⟩

/-- **The conclusion of `excl` outside the `OnceLock`**, if the writer's stack is off the flags' block of the model's
memory (`hoff`). No premise of the field `start` gives `hoff`. -/
theorem segs_excl_of_off {lr lw : SegSet} {c c' : Claim} {i i' : Nat} {σ σ' : RtState} {m m' : MachineData}
    {b b' : Nat} (hb : b < 2) (hb' : b' < 2) {st : MachineState} {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hat : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s)
    (hoff : ∀ q, scratchRet m Ss q → ¬ HeapAt (merkleHeap (frameAt m0 1344)) s.1 q)
    (hw : sinkWr Ss m0 lw c i σ m b s q) (hj : JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) s.1 q)
    (ho : ¬ InRange (off (frameAt m0 1344) 288) 24 q) :
    ¬ sinkRd Ss m0 lr c' i' σ' m' b' s q ∧ ¬ sinkWr Ss m0 lw c' i' σ' m' b' s q :=
  (segs_excl hb hb' hat hw hj ho).resolve_right fun ⟨h1, _, h3⟩ ↦ hoff q h1 h3

/-- **`excl` inside the `OnceLock`**: each of its 24 bytes is a job byte that a call at boundary `0` may write, that
another call at boundary `0` may read and write, and that another call at boundary `1` may read. So the conclusion of
`excl` is false for these bytes if two concurrent calls are at these boundaries at one state `s` of the model. -/
theorem segs_excl_once {lr lw : SegSet} (c c' : Claim) (i i' : Nat) (σ σ' : RtState) (m m' : MachineData)
    (s : DataMem × (Claim → MLoc)) {q : BitVec 64} (hq : InRange (off (frameAt m0 1344) 288) 24 q) :
    sinkWr Ss m0 lw c i σ m 0 s q ∧ JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) s.1 q ∧
      (sinkRd Ss m0 lr c' i' σ' m' 0 s q ∧ sinkWr Ss m0 lw c' i' σ' m' 0 s q) ∧ sinkRd Ss m0 lr c' i' σ' m' 1 s q := by
  have hw : ∀ m : MachineData, claimWr Ss m0 m q := fun _ ↦ Or.inr hq
  have hr : claimRd Ss m0 m' q := Or.inl (hw m')
  exact ⟨hw m, Or.inl (readJ_hdr (hdr_of_sub (o := mbFlagsPtr) (n := 24) (by decide) hq)), ⟨hr, hw m'⟩, hr⟩

end

end

#guard_axioms counterWords_in
#guard_axioms claimRd_cases
#guard_axioms sinkSets_claim
#guard_axioms segAt_entry
#guard_axioms segAt_stack
#guard_axioms segs_atomicOnly
#guard_axioms segs_excl
#guard_axioms segs_excl_of_off
#guard_axioms segs_excl_once

end ProverAsm.Commit.X64.Keep
