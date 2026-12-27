module

public import ProverAsm.Commit.X64.Keep.RunCall
public import ProverAsm.Commit.X64.Keep.PubAssemble
public import ProverAsm.Contract.Commit.SinkOnce
import ProverAsm.Heavy

/-!
# Where the bytes of a sink call's sets are

The dispatch must know where a call's sets lie. A claim's own code must not touch them, and the pool's machine asks
that they are data memory that nobody frees. `SinkCodeStepsOnce` states this in the fields `rdIn`, `wrIn`, `heap`,
`words` and `sets`. This module proves them for the Merkle sink, at each boundary.

- `runRd_in`: a read is of the job's bytes, the call's stack, its rows, or the GOT slot of a function that it calls.
- `runRd_regs`, `runWr_regs`: the sets read only RSP and RDX of the call's entry.
- `runRep_heap`: a block of the heap is one of the builder's own, or the flags' block: held, and in the arena.
- `runRep_flags`, `sinkL_cases`: the flags' block is in the arena, and a word of `sinkL` is a flag or the builder's.
- `sinkL_job`, `sinkL_word`: the words of the atomic instructions are the job's, and apart from the `Once` word.
- `runWr_hdr`, `sinkL_run`: from boundary `5` on a segment writes no byte of the builder's header, so its atomic words
  are those of the memory at its start.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit (HeldBlock SinkGot)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim} {i : Nat}
  {m m' : MachineData} {b : Nat} {M M0 : DataMem} {γ : Ghost} {s : DataMem × (Claim → RLoc)} {q : BitVec 64}

/-! ## The job's bytes -/

theorem hdr_job (hq : InRange (frameAt m0 1344) 328 q) : readJ m0 4 pin q :=
  readJ_hdr ⟨_, hq, ProverAsm.Runtime.eq_add_of_inRange hq⟩

theorem slot_job (hq : InRange claimOnceSlot.1 8 q) : readJ m0 4 pin q :=
  readJ_of_read (mem_readAddrs (r := claimOnceSlot) (List.mem_append_right _ List.mem_cons_self) hq)

theorem env_job (hq : InRange (frameAt m0 296) 8 q) : readJ m0 4 pin q :=
  readJ_of_read (mem_readAddrs (r := (frameAt m0 296, 8))
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hq)

theorem table_job (hq : ∃ t ∈ ProverAsm.Statement.tableRegions absorbTables, InRange t.1 t.2 q) :
    readJ m0 4 pin q := by
  obtain ⟨t, ht, hq⟩ := hq
  exact readJ_of_read (mem_readAddrs (List.mem_append_left _ ht) hq)

/-- The counters' outer box is the builder's. -/
theorem up_job (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hq : InRange pin.up (16 * pin.ups.length) q) : readJ m0 4 pin q := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  rw [(ups_of_pin hps).1] at hq
  exact readJ_of_keepJ (keepJ_region (r := (pin.up, 16 * (Nat.log2 (2 ^ codeLogOf m0) + 1)))
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hq)

theorem climb_job {L F n : Nat} (hq : climbNd m0 pin L F n q) : readJ m0 4 pin q :=
  merkleJ_builder (climbSet_builder hq)

theorem place_job {pc : Option AbsorbPc} (hq : placeNd m0 pin pc q) : readJ m0 4 pin q := by
  obtain ⟨_, _, _, _, -, hq⟩ := hq
  exact climb_job hq

/-! ## The sets -/

/-- **The field `rdIn`.** -/
theorem runRd_in (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hq : runRd Ss σ0 m0 msg pin cx w c i m b s q) :
    readJ m0 4 pin q ∨ scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      SinkGot q := by
  have cpy : InRange (gotAddr "memcpy") 8 q → SinkGot q := fun h ↦ ⟨_, by simp, h⟩
  have zero : InRange (gotAddr "memset") 8 q → SinkGot q := fun h ↦ ⟨_, by simp, h⟩
  have alc : InRange (gotAddr "calloc") 8 q → SinkGot q := fun h ↦ ⟨_, by simp, h⟩
  match b, hq with
  | 0, hq =>
    rcases hq with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl (env_job h)
    · exact .inl (hdr_job h.1)
    · exact .inr (.inr (.inr (cpy h)))
  | 1, hq => exact .inr (.inl hq)
  | 2, hq =>
    rcases hq with h | h
    · exact .inl (slot_job h)
    · exact .inr (.inl h)
  | 3, hq =>
    rcases hq with h | h | h
    · exact .inr (.inl h)
    · exact .inl (lockBox_job (by decide) h.2)
    · exact .inr (.inr (.inr (alc h)))
  | 4, hq =>
    rcases hq with h | h
    · exact .inr (.inl h)
    · exact .inl (lockBox_job (by decide) h.2)
  | 5, hq =>
    rcases hq with (h | h) | (h | h | h | h) | h | h
    · exact .inr (.inl h)
    · exact .inl (lockBox_job (n := 24) (by decide) h)
    · exact .inr (.inl h)
    · exact .inl (env_job h)
    · exact .inl (hdr_job h)
    · exact .inr (.inr (.inr (cpy h)))
    · exact .inl (slot_job h)
    · exact .inr (.inr (.inr (alc h)))
  | 6, hq =>
    have hq : arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m
      (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    rcases hq with (h | h) | h | h | h | h | h | h
    · exact .inr (.inl h)
    · exact .inl (climb_job h)
    · exact .inl (up_job hs h)
    · exact .inl (hdr_job h.1)
    · exact .inr (.inr (.inl h))
    · exact .inl (table_job h)
    · exact .inr (.inr (.inr (zero h)))
    · exact .inr (.inr (.inr (cpy h)))
  | k + 7, hq =>
    have hq : placeRd Ss m0 pin m ((dropRun s).2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    rcases hq with (h | h) | h | h | h | h
    · exact .inr (.inl h)
    · exact .inl (place_job h)
    · exact .inl (up_job hs h)
    · exact .inl (hdr_job h.1)
    · exact .inl (table_job h)
    · exact .inr (.inr (.inr (cpy h)))

omit [Host] in
/-- The stack of a call is known from its RSP. -/
theorem stack_regs {m m' : MachineData} (h : rspOf m = rspOf m') {q : BitVec 64} (hq : scratchRet m Ss q) :
    scratchRet m' Ss q := by
  unfold scratchRet at hq ⊢
  rwa [← h]

/-- **The field `sets`**, for what is read. -/
theorem runRd_regs (h1 : rspOf m = rspOf m') (h2 : reg m .rdx = reg m' .rdx)
    (hq : runRd Ss σ0 m0 msg pin cx w c i m b s q) : runRd Ss σ0 m0 msg pin cx w c i m' b s q := by
  have t : scratchRet m Ss q → scratchRet m' Ss q := stack_regs h1
  match b, hq with
  | 0, hq => exact Or.imp_left t hq
  | 1, hq => exact t hq
  | 2, hq => exact Or.imp_right t hq
  | 3, hq => exact Or.imp_left t hq
  | 4, hq => exact Or.imp_left t hq
  | 5, hq => exact Or.imp (Or.imp_left t) (Or.imp_left (Or.imp_left t)) hq
  | 6, hq =>
    have hq : arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m
      (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    show arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m'
      (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q
    unfold arriveRdN at hq ⊢
    rw [← h2]
    exact Or.imp_left (Or.imp_left t) hq
  | k + 7, hq =>
    have hq : placeRd Ss m0 pin m ((dropRun s).2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    exact Or.imp_left (Or.imp_left t) hq

/-- **The field `sets`**, for what is written. -/
theorem runWr_regs (h1 : rspOf m = rspOf m') (hq : runWr Ss σ0 m0 msg pin cx w c i m b s q) :
    runWr Ss σ0 m0 msg pin cx w c i m' b s q := by
  have t : scratchRet m Ss q → scratchRet m' Ss q := stack_regs h1
  match b, hq with
  | 0, hq => exact t hq
  | 1, hq => exact t hq
  | 2, hq => exact t hq
  | 3, hq => exact Or.imp_left t hq
  | 4, hq => exact Or.imp_left t hq
  | 5, hq => exact t hq
  | 6, hq =>
    have hq : arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    exact Or.imp_left t hq
  | k + 7, hq =>
    have hq : placeWr Ss m0 pin m ((dropRun s).2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    exact Or.imp_left t hq

/-! ## The heap and the atomic words -/

/-- **The flags' block** is held, and it lies in the arena. -/
theorem runRep_flags (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (h : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) {x : BitVec 64 × Nat} (hx : x ∈ merkleHeap (frameAt m0 1344) M) :
    HeldBlock T γ x ∧ ∀ q, InRange x.1 x.2 q → keepArena σ0 T sc 4 m0 pin q := by
  rcases h.2 with hC | ⟨_, _, hO⟩
  swap
  · rw [heap_running hO.run] at hx
    cases hx
  obtain ⟨σp, dp, hps⟩ := hs.pins
  refine ⟨hC.held x hx, fun q hq ↦ ?_⟩
  obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hx
  obtain ⟨⟨⟨-, d0, y, hR, -⟩, d, hd, -, ha⟩, -⟩ := hC.rep
  obtain ⟨e1, -, -, e4, -⟩ := hdr_words (cx := cx) (p := frameAt m0 1344) (Arena := keepArena σ0 T sc 4 m0 pin)
    (d := d) (d' := M) fun i hi ↦ ha _ (.inl (readJ_header i hi))
  have h1 := e1.mp ho
  have h2 := (len_of_onceP (layout_of_pin hs.pre hs.stack hps) hR (hd.once_iff.mp h1)).1
  exact arena_of_flagsIn (e4.mpr ((hd.flagsIn h1).mpr h2)) hq

/-- **The field `heap`**: a block of the heap is one of the builder's own blocks, which each memory has in the heap, or
the flags' block. That block is held, and it lies in the arena. -/
theorem runRep_heap (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (h : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) {x : BitVec 64 × Nat} (hx : x ∈ readHeap 4 m0 pin M) :
    x ∈ readHeap 4 m0 pin M0 ∨ (HeldBlock T γ x ∧ ∀ q, InRange x.1 x.2 q → keepArena σ0 T sc 4 m0 pin q) :=
  (List.mem_append.mp hx).symm.imp (List.mem_append_right _) (runRep_flags hs h)

omit [Host] in
/-- A word of an atomic instruction is a flag or a counter of the builder. -/
theorem sinkL_cases (hq : InWords (sinkL m0 (ctrWords m0 pin) M) q) :
    (∃ y ∈ merkleHeap (frameAt m0 1344) M, InRange y.1 y.2 q) ∨ keepJ m0 4 pin q := by
  obtain ⟨x, hx, hin⟩ := hq
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    refine .inl ⟨y, hy, ?_⟩
    have h0 : (q - (y.1 + BitVec.ofNat 64 t)).toNat = 0 := Nat.lt_one_iff.mp hin
    have e := ProverAsm.Runtime.eq_add_of_inRange hin
    dsimp only at e
    rw [h0, add_ofNat_add] at e
    rw [e]
    exact ProverAsm.Runtime.inRange_add (List.mem_range.mp ht)
  · exact .inr (merkleJ_builder (ctrWords_in ⟨x, hx, hin⟩))

/-- **The field `words`**: a word of an atomic instruction is the job's. -/
theorem sinkL_job (hq : InWords (sinkL m0 (ctrWords m0 pin) M) q) :
    JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) M q :=
  (sinkL_cases hq).symm.imp readJ_of_keepJ fun ⟨y, hy, hin⟩ ↦ ⟨y, readHeap_sub _ _ hy, hin⟩

/-- **The field `wordsOff`**: no word of an atomic instruction has a byte of the `Once` word. -/
theorem sinkL_word (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (h : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) (hq : InWords (sinkL m0 (ctrWords m0 pin) M) q) :
    ¬InRange (lockWord m0) 4 q := fun hw ↦ by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  obtain ⟨x, hx, hin⟩ := hq
  have hH : Hdr (frameAt m0 1344) q := once_hdr (word_once hw)
  rcases h.2 with hC | ⟨_, M1, hO⟩
  · exact sinkL_not_hdr hs.pre hs.stack hps (fun _ ↦ ctrWords_in) hC.rep.1 (fun _ _ ↦ rfl) hx hin hH
  · have hx : x ∈ sinkL m0 (ctrWords m0 pin) M1 := by
      rcases List.mem_append.mp hx with hx | hx
      · rw [heap_running hO.run] at hx
        cases hx
      · exact List.mem_append_right _ hx
    exact sinkL_not_hdr hs.pre hs.stack hps (fun _ ↦ ctrWords_in) hO.rep.1 (fun _ _ ↦ rfl) hx hin hH

/-- **From boundary `5` on a segment writes no byte of the builder's header.** -/
theorem runWr_hdr (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) (hb : 5 ≤ b)
    (hstk : ∀ q, scratchRet m Ss q → ¬readJ m0 4 pin q) (hH : Hdr (frameAt m0 1344) q) :
    ¬runWr Ss σ0 m0 msg pin cx w c i m b s q := fun hq ↦ by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hst : ¬scratchRet m Ss q := fun h ↦ hstk q h (readJ_hdr hH)
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 5 := ⟨b - 5, by omega⟩
  match k, hq with
  | 0, hq => exact hst hq
  | 1, hq =>
    have hq : arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    exact hq.elim hst fun h ↦ climbNd_not_hdr hs.pre hs.stack hps h hH
  | k + 2, hq =>
    have hq : placeWr Ss m0 pin m ((dropRun s).2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    exact hq.elim hst fun ⟨_, _, _, _, _, h⟩ ↦ climbNd_not_hdr hs.pre hs.stack hps h hH

omit [Host] in
/-- Memories that agree on the header have the same atomic words. -/
theorem sinkL_run {C : List (BitVec 64 × Nat)} (h : ∀ q, Hdr (frameAt m0 1344) q → M.get? q = M0.get? q) :
    sinkL m0 C M = sinkL m0 C M0 := by
  unfold sinkL
  rw [merkleHeap_hdr M0 M h]

end

end

#guard_axioms runRd_in
#guard_axioms runRd_regs
#guard_axioms runWr_regs
#guard_axioms runRep_heap
#guard_axioms sinkL_job
#guard_axioms sinkL_word
#guard_axioms runWr_hdr
#guard_axioms sinkL_run

end ProverAsm.Commit.X64.Keep
