module

public import ProverAsm.Commit.X64.Keep.End
public import ProverAsm.Commit.X64.Ood.Entry.After

/-!
# The commitment from `ood_sample`'s stop to the opening

Between `ood_sample`'s stop (3748) and the opening, `prove_execution` proves the bus, the tables and the Keccak
reduction. Each stage dispatches on the pool and frees blocks. None of them reads or writes what the opening takes of
the commitment: `pcs::Committed` at `2192(%rsp)`, 240 bytes, and its heap blocks.

`OpenKeeps` says so for the state after some stages. `OpenKeeps.step` takes it across one more stage, from what the
stage's contract gives: `DispatchRt`, the blocks that it freed, and the bytes that it changed.

At the opening's entry:

- `OpenKeeps.data`: the `ProverData`, also at an address to which the code copied it;
- `OpenKeeps.clauses`: the clauses of `OpenPre` on these blocks: live, apart, off the stack, none of the runtime's, off
  the scratches and off what a dispatch and the pool's threads use.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Commit.X64.Keep (OffLines BlocksApart dataBlocks dataBlocks_copy proverDataAt_copy live_not_own
  live_mapped line_pos)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.Whir (DataBufs ProverDataAt)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

section
section
variable [Kraken.Labels]

/-- **The byte `q` is off all that a stage may write by its contract** but the runtime's memory and the scratches, by
addresses at the commitment's start `m0`: off the `S` bytes of stack below the frame and the return slot, and off what a
dispatch reads and the pool's threads use. -/
structure OpenOff (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (q : BitVec 64) : Prop where
  stack : ¬ scratchRet m0 S q
  shared : ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q)

/-- **What the opening takes of the commitment is as `ood_sample` left it.** `m0` is the state at 3267, `d` the memory
at
3748, `m` a later state with the runtime at `σ` and the scratches with `lines`; `bs` are the blocks to keep, and `os` a
list of other blocks that a stage may free or change.

- `rt`, `ready`: the runtime's facts, and the pool ready for the next dispatch;
- `shared`: what a dispatch reads and the pool's threads use is what it was at `m0`;
- `blocks`: each block of `bs` with a byte is live, no scratch line, not in `os`, off the frame, off what only the
  threads' code reads, and has the bytes of `d`;
- `slots`: the 240 bytes of `pcs::Committed` at `2192(%rsp)` have the bytes of `d`, and none is the runtime's or a live
  block's. -/
structure OpenKeeps (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (d : DataMem) (bs os : List (BitVec 64 × Nat)) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop where
  rt : RtAt rt σ m.dmem
  ready : PoolReady σ T pool wp cell { sc with lines := lines } m.dmem
  shared : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q →
    DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q
  blocks : ∀ r ∈ bs, 0 < r.2 → (r ∈ σ.live ∧ OffLines T lines r ∧ r ∉ os) ∧ ∀ q, InRange r.1 r.2 q →
    (OpenOff S σ0 T pool wp cell sc m0 q ∧ ¬ Fragment.InFrag m0 2888 q ∧ (2 ≤ T → ¬ ThreadRo q)) ∧
      m.dmem.get? q = d.get? q
  slots : ∀ q, InRange (frameAt m0 2192) 240 q →
    (OpenOff S σ0 T pool wp cell sc m0 q ∧ ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) ∧
      ((m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ m.dmem.get? q = d.get? q

end

variable [Host]
variable {rt : Runtime} {S S1 : Nat} {σ0 σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {m0 m m' : MachineData} {d : DataMem} {bs os os' freed : List (BitVec 64 × Nat)}
  {lines lines' : Nat → BitVec 64 × Nat} {W : BitVec 64 → Prop}

/-- **A byte that a stage keeps**: data memory, off the stack, the pool's memory, the scratches and the runtime's
memory, and none of the stage's own writes `W`. -/
theorem OpenKeeps.get (h : OpenKeeps rt S σ0 T pool wp cell sc m0 d bs os σ lines m)
    (hstk : ∀ q, scratch m S1 q → scratchRet m0 S q)
    (hs : SameOutside m.dmem m'.dmem fun q => DispatchMem S1 σ pool wp T { sc with lines := lines } m q ∨ W q)
    {q : BitVec 64} (hoff : OpenOff S σ0 T pool wp cell sc m0 q)
    (hcell : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (hline : ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) (hown : ¬ σ.own q)
    (hsome : (m.dmem.get? q).isSome) (hW : ¬ W q) : m'.dmem.get? q = m.dmem.get? q := hs q (by
  rintro ((hx | hx | hx | hx | ⟨i, hi, hx | hx⟩ | hx | hx) | hx)
  · exact hoff.stack (hstk q hx)
  · exact hown hx
  · exact not_none_of_some hsome hx
  · exact hoff.shared (h.shared q (shared_of_pool hx))
  · exact hcell i hi hx
  · exact hline i hi hx
  · exact hown hx
  · exact not_none_of_some hsome hx
  · exact hW hx)

/-- **One more stage**, from `m` to `m'` with the runtime from `σ` to `σ'`:

- `hstk`: its callees' stack is inside the `S` bytes that the commitment had;
- `hD`, `hs`: its contract. It dispatches, frees `freed`, and changes only what code that dispatches may write and `W`;
- `hf`: the blocks that it frees are live and in `os`;
- `hos`: `os'` has only blocks of `os` and blocks that were not live before the stage;
- `hW`: `W` has no byte of the blocks to keep, and none of the 240 bytes. -/
theorem OpenKeeps.step (h : OpenKeeps rt S σ0 T pool wp cell sc m0 d bs os σ lines m)
    (hstk : ∀ q, scratch m S1 q → scratchRet m0 S q)
    (hD : DispatchRt rt σ σ' pool wp cell T { sc with lines := lines } freed lines' m m')
    (hs : SameOutside m.dmem m'.dmem fun q => DispatchMem S1 σ pool wp T { sc with lines := lines } m q ∨ W q)
    (hf : ∀ b ∈ freed, 0 < b.2 → b ∈ os ∧ b ∈ σ.live) (hos : ∀ b ∈ os', 0 < b.2 → b ∈ os ∨ b ∉ σ.live)
    (hW : ∀ q, W q → ¬ InRegions bs q ∧ ¬ InRange (frameAt m0 2192) 240 q) :
    OpenKeeps rt S σ0 T pool wp cell sc m0 d bs os' σ' lines' m' := by
  have hla := h.rt.2.1
  have hpos : ∀ {b : BitVec 64 × Nat} {q : BitVec 64}, InRange b.1 b.2 q → 0 < b.2 := fun hq =>
    Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  refine ⟨hD.1, hD.2.2.1, fun q hq => h.shared q (shared_back hD hq), fun r hr h0 => ?_, fun q hq => ?_⟩
  · obtain ⟨⟨hlive, hoff, hno⟩, hby⟩ := h.blocks r hr h0
    have hnf : r ∉ freed := fun hb => hno (hf r hb h0).1
    -- no byte of the block is one that the runtime may change in the stage
    have hrt : ∀ q, InRange r.1 r.2 q → ¬ (RtMem σ T lines m.dmem q ∨ InRegions freed q) := by
      rintro q hq ((hx | hx | ⟨j, hj, hx⟩) | ⟨b, hb, hx⟩)
      · exact live_not_own hla hlive hq hx
      · exact not_none_of_some (live_mapped hla hlive hq) hx
      · exact hoff j hj q hx hq
      · exact live_not_both hla hlive (hf b hb (hpos hx)).2 (fun he => hnf (he ▸ hb)) hq hx
    refine ⟨⟨hD.2.1 r hlive (fun hb => ?_) hnf, fun i hi q hl hq => hrt q hq (hD.2.2.2.2.1 i hi q hl), fun hb =>
      (hos r hb h0).elim hno fun hn => hn hlive⟩, fun q hq => ⟨(hby q hq).1, (h.get hstk hs (hby q hq).1.1
        (fun i hi hx => (h.ready.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inl hx) r hlive hq) (fun i hi hx => hoff i hi q hx hq)
        (live_not_own hla hlive hq) (live_mapped hla hlive hq) fun hx => (hW q hx).1 ⟨r, hr, hq⟩).trans (hby q hq).2⟩⟩
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hb
    refine hoff i (List.mem_range.mp hi) r.1 ?_ (inRange_self h0)
    show InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 r.1
    rw [show lineBlock (lines i) = r from he]
    exact inRange_self h0
  · obtain ⟨⟨hoff, hcell⟩, ⟨hsome, hown, hlv⟩, he⟩ := h.slots q hq
    have hline : ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun i hi hx =>
      hlv _ ((h.ready.1.2.2.2.1 i hi).2.1 (Keep.line_pos hx)) hx
    have hfr : ¬ InRegions freed q := fun ⟨b, hb, hx⟩ => hlv b (hf b hb (hpos hx)).2 hx
    have hget := h.get hstk hs hoff hcell hline hown hsome fun hx => (hW q hx).2 hq
    refine ⟨⟨hoff, hcell⟩, ⟨by rw [hget]; exact hsome, fun ho => ?_, fun b hb hx => ?_⟩, hget.trans he⟩
    · rcases hD.2.2.2.2.2.2.1 q ho with hx | hx | ⟨b, hb, hx⟩
      · exact hown hx
      · exact not_none_of_some hsome hx
      · rcases List.mem_append.mp hb with hb | hb
        · exact hfr ⟨b, hb, hx⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact hline i (List.mem_range.mp hi) hx
    · by_cases hbl : b ∈ σ.live
      · exact hlv b hbl hx
      · rcases hD.2.2.2.2.2.1 b hb hbl q hx with (hy | hy | ⟨j, hj, hy⟩) | hy
        · exact hown hy
        · exact not_none_of_some hsome hy
        · exact hline j hj hy
        · exact hfr hy

/-- **The `ProverData` at a later state**, at its place or at an address `p'` that has a copy of the 168 bytes, with the
same blocks: `b` are its buffers at 3748. -/
theorem OpenKeeps.data (h : OpenKeeps rt S σ0 T pool wp cell sc m0 d bs os σ lines m) {b : DataBufs} {logN ρ : Nat}
    {msg : List K} (hd : ProverDataAt d (frameAt m0 2192) b logN ρ msg)
    (hbs : ∀ r ∈ dataBlocks b d (frameAt m0 2192), r ∈ bs) {p' : BitVec 64}
    (hcp : ∀ i < 168, m.dmem.get? (p' + BitVec.ofNat 64 i) = m.dmem.get? (frameAt m0 2192 + BitVec.ofNat 64 i)) :
    ProverDataAt m.dmem p' b logN ρ msg ∧ dataBlocks b m.dmem p' = dataBlocks b d (frameAt m0 2192) := by
  have hs : ∀ i < 168, m.dmem.get? (p' + BitVec.ofNat 64 i) = d.get? (frameAt m0 2192 + BitVec.ofNat 64 i) :=
    fun i hi => (hcp i hi).trans (h.slots _ (ProverAsm.Runtime.inRange_add (by omega))).2.2
  exact ⟨proverDataAt_copy hd hs fun r hr i hi =>
    ((h.blocks r (hbs r hr) (by omega)).2 _ (ProverAsm.Runtime.inRange_add hi)).2, dataBlocks_copy b hs⟩

/-- **The clauses of `OpenPre` on the kept blocks**, at the opening's entry `m` with `S1` bytes of stack inside the `S`
bytes that the commitment had. `rs` are the blocks with a byte. -/
theorem OpenKeeps.clauses (h : OpenKeeps rt S σ0 T pool wp cell sc m0 d bs os σ lines m) (hS1 : StackOk m S1)
    (hstk : ∀ q, scratchRet m S1 q → scratchRet m0 S q) (hap : BlocksApart bs) :
    let rs := bs.filter fun b => 0 < b.2
    (∀ b ∈ rs, b ∈ σ.live) ∧ Regions σ m S1 rs ∧ ScratchPre T { sc with lines := lines } rs ∧
      (∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → ¬ InRegions rs q) ∧
      (2 ≤ T → ∀ q, ThreadRo q → ¬ InRegions rs q) := by
  intro rs
  have hla := h.rt.2.1
  have hrs : ∀ r ∈ rs, r ∈ bs ∧ 0 < r.2 := fun r hr => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
    exact ⟨h1, of_decide_eq_true h2⟩
  have hbl : ∀ r ∈ rs, _ := fun r hr => h.blocks r (hrs r hr).1 (hrs r hr).2
  have hsub := Fragment.sub_toNat hS1.1
  have hnwS : NoWrap (rspOf m - BitVec.ofNat 64 S1) (S1 + 8) := by
    have := hS1.1
    have := hS1.2.1
    unfold NoWrap
    rw [hsub]
    omega
  refine ⟨fun r hr => (hbl r hr).1.1, ⟨fun r hr => ?_, ?_⟩, ?_, fun q hq ⟨r, hr, hx⟩ => ?_,
    fun hT q hq ⟨r, hr, hx⟩ => ?_⟩
  · obtain ⟨⟨hlive, -⟩, hby⟩ := hbl r hr
    have hnw := (hla.2.2 r hlive).2.1
    exact ⟨⟨hnw, Fragment.apart_of_disjoint (hrs r hr).2 (Nat.succ_pos _) hnw hnwS fun q h1 h2 =>
      (hby q h1).1.1.stack (hstk q h2)⟩, fun i hi => hla.1 r hlive i hi, h.rt.2.2.2.1 r hlive⟩
  · refine (List.Pairwise.filter _ hap).imp_of_mem fun h1 h2 hr => hr (hrs _ h1).2 (hrs _ h2).2
  · rintro q ⟨c, hc, hx⟩ ⟨r, hr, hq⟩
    obtain ⟨⟨hlive, hoff, -⟩, -⟩ := hbl r hr
    obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (h.ready.1.2.2.2.1 i (List.mem_range.mp hi)).2.2.2.2.2.2 q (.inl hx) r hlive hq
    · obtain rfl := List.mem_singleton.mp hc
      exact hoff i (List.mem_range.mp hi) q hx hq
  · exact ((hbl r hr).2 q hx).1.1.shared (h.shared q hq)
  · exact ((hbl r hr).2 q hx).1.2.2 hT hq

/-! ## The start -/

/-- A byte that the commitment's start does not hold is off the stack, the shared memory, the frame and what only the
threads' code reads. -/
theorem openOff_of_not_held {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
    (hS : 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64} (hq : ¬ Held σ0 T sc pv m0 q) :
    OpenOff S σ0 T pool wp cell sc m0 q ∧ ¬ Fragment.InFrag m0 2888 q ∧ (2 ≤ T → ¬ ThreadRo q) :=
  ⟨⟨fun hx => hq (held_scr h.2.2.2.1 e hx), fun hx => hq (held_shared h e hx)⟩,
    fun hx => hq (held_frag h.2.2.2.1 hS e hx), fun hT hx => hq (held_thread e hT hx)⟩

/-- The 240 bytes at `2192(%rsp)` are off the callees' stack, the shared memory and the scratches' cells. -/
theorem openOff_slots {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64}
    (hq : InRange (frameAt m0 2192) 240 q) : OpenOff S σ0 T pool wp cell sc m0 q ∧
      ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q := by
  have hfr := e.frame.inFrag_slot (o := 2192) (n := 240) (by decide) hq
  have hstk := h.2.2.2.1.1
  have hsub := Fragment.sub_toNat hstk.1
  have hS := hstk.1
  have hfa := slot_toNat e (o := 2192) (by decide)
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1
  refine ⟨⟨fun hx => ?_, fun hx => (e.frame.sharedApart.2.2.2.1 q hx).2.2.2
    ⟨_, List.mem_append_right _ List.mem_cons_self, hfr⟩⟩, fun i hi hx => (e.frame.byte hfr).2
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩⟩
  rw [inRange_iff (by rw [hfa]; omega), hfa] at hq
  unfold scratchRet at hx
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hx
  omega

end

#guard_axioms OpenKeeps.step
#guard_axioms OpenKeeps.data
#guard_axioms OpenKeeps.clauses

end

end ProverAsm.Commit.X64.Ood.Entry
