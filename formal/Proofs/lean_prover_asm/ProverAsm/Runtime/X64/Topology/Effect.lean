module

public import ProverAsm.Runtime.X64.Hrk.Kit

/-!
# What a callee of `TOPOLOGY`'s setup does to memory and the heap

`parallel::topology::perf_cores` and its callees are code of the pinned prover. The setup's contract says of its
result only that the thread count is positive, so their contracts are free of content but for the
few facts that memory safety or the end of a loop needs. They share one precondition, `CallOk`, and one
effect, `Eff`:

- a call writes the bytes `G` (its out words, a static), its stack, the runtime's memory and the blocks `take`
  that its caller hands over;
- the blocks `take` leave the live blocks and may be unmapped, the blocks `give` join them. A block that a callee grows is in both. The
  callee may leak: the setup's contract asks only that its caller's blocks stay live (`KeepsLive`) and that a new live
  block comes from the runtime (`NewFromRt`).

`Body` (`Topology/Body.lean`) is the state between two calls of a function that meets such a contract.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome isNone_of_kept)

@[expose] public section

/-- A heap block: its address and its size. -/
abbrev Blk := BitVec 64 × Nat

/-- `p` is a byte of one of the blocks. -/
def InBlks (bs : List Blk) (p : BitVec 64) : Prop := ∃ b ∈ bs, InRange b.1 b.2 p

/-- **Where a call may find memory**, from its entry `m`: what the runtime owned, what was not data memory, and the
blocks its caller hands over. The bytes the runtime owns at the return and those of the blocks it gives are there. -/
def Zone (σ : RtState) (take : List Blk) (m : MachineData) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone ∨ InBlks take p

/-- **The effect of a call** from `m` in the runtime's state `σ` to `m'` in `σ'`, writing `G`, taking the blocks
`take` and giving the blocks `give`. -/
structure Eff [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop)
    (take give : List Blk) (m m' : MachineData) : Prop where
  post : RtPostRel rt S σ σ' (fun p ↦ G p ∨ InBlks take p) (InBlks take) m m'
  own : ∀ p, σ'.own p → Zone σ take m p
  live : ∀ R, σ.live.Perm (take ++ R) → ∃ lk, σ'.live.Perm (give ++ (lk ++ R))
  fresh : ∀ b ∈ give, ∀ p, InRange b.1 b.2 p → Zone σ take m p
  hole : HoleKept m m'
  df : m'.df = false
  new : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ p, InRange b.1 b.2 p → Zone σ take m p

/-- **The entry of a call** that takes the blocks `take`: they are live, each once, and off the call's stack. -/
def CallOk [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (take : List Blk) (m : MachineData) : Prop :=
  CallPre rt S σ m ∧ (∃ R, σ.live.Perm (take ++ R)) ∧ ∀ p, InBlks take p → ¬ scratchRet m S p

/-- **The `n` out bytes at `a`**: the caller's, in no GOT slot of the runtime's. -/
def OutOk [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  CallerBytes σ S m a n ∧ GotApart a n

/-- No bytes. -/
abbrev NoG : BitVec 64 → Prop := fun _ ↦ False

/-- The heap block of a buffer of `cap` bytes at `p`: none if it has no capacity. -/
def bufBlk (p : BitVec 64) (cap : Nat) : List Blk := if cap = 0 then [] else [(p, cap)]

/-- **A `Vec<u8>`, `String` or `PathBuf`** at `v`: its capacity, address and length, 8 bytes each. Its block is
`bufBlk p cap`. -/
def VecAt (d : DataMem) (v p : BitVec 64) (cap len : Nat) : Prop :=
  WordAt d v 8 cap ∧ WordAt d (v + 8#64) 8 p.toNat ∧ WordAt d (v + 16#64) 8 len ∧ len ≤ cap

/-- **An `io::Error`** whose drop runs no code: an operating system's code (tag `2`), a simple kind (tag `3`) or a
constant message (tag `0`), never a boxed one (tag `1`). -/
def IoErrOk (e : BitVec 64) : Prop := e.toNat % 4 ≠ 1

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop} {take give : List Blk}
  {m m' : MachineData} {p : BitVec 64} {n : Nat}

omit [Kraken.Labels] in
theorem not_inBlks_nil : ¬ InBlks [] p := fun ⟨_, h, _⟩ ↦ nomatch h

omit [Kraken.Labels] in
theorem inBlks_single {b : Blk} : InBlks [b] p ↔ InRange b.1 b.2 p :=
  ⟨fun ⟨_, h, h'⟩ ↦ by rw [List.mem_singleton] at h; exact h ▸ h', fun h ↦ ⟨b, List.mem_singleton_self _, h⟩⟩

omit [Kraken.Labels] in
theorem InBlks.of_perm {bs bs' : List Blk} (h : bs.Perm bs') (hp : InBlks bs p) : InBlks bs' p :=
  let ⟨b, hb, h'⟩ := hp
  ⟨b, h.mem_iff.mp hb, h'⟩

/-- The return with more bytes given, and more that may be unmapped. -/
theorem rtPost_mono {Rel Rel' : BitVec 64 → Prop} (h : RtPostRel rt S σ σ' G Rel m m') (hG : ∀ p, G p → G' p)
    (hR : ∀ p, Rel p → Rel' p) : RtPostRel rt S σ σ' G' Rel' m m' :=
  ⟨⟨h.1.1, h.1.2.mono fun p hp ↦ hp.imp id (hR p)⟩, h.2.1, h.2.2.1,
    fun p hp ↦ h.2.2.2.1 p fun h' ↦ hp (h'.imp id fun h' ↦ h'.imp id fun h' ↦ h'.imp (hG p) id),
    fun p hp ↦ (h.2.2.2.2.1 p hp).imp id fun h' ↦ h'.imp id (hG p), h.2.2.2.2.2⟩

theorem Eff.mono (h : Eff rt S σ σ' G take give m m') (hG : ∀ p, G p → G' p) :
    Eff rt S σ σ' G' take give m m' :=
  { h with post := rtPost_mono h.post (fun p hp ↦ hp.imp (hG p) id) fun _ h ↦ h }

/-- **The caller's blocks stay live** through a call that takes none. -/
theorem Eff.keepsLive (h : Eff rt S σ σ' G [] give m m') : KeepsLive σ σ' := fun b hb ↦ by
  obtain ⟨lk, hlk⟩ := h.live σ.live (.refl _)
  exact hlk.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hb))

/-- A call that takes nothing gives the runtime nothing. -/
theorem Eff.noGift (h : Eff rt S σ σ' G [] give m m') : NoGift σ σ' m := fun p hp ↦
  (h.own p hp).imp id fun h' ↦ h'.elim id fun h' ↦ absurd h' not_inBlks_nil

/-- A new live block of a call that takes nothing comes from the runtime. -/
theorem Eff.newFromRt (h : Eff rt S σ σ' G [] give m m') : NewFromRt σ σ' m := fun b hb hn p hp ↦
  ((h.new b hb).resolve_left hn p hp).imp id fun h' ↦ h'.elim id fun h' ↦ absurd h' not_inBlks_nil

/-- **A byte of a given block is off the stack** of the call that takes `take`, and of any deeper part of it. -/
theorem zone_off_stack (h : RtPre rt S σ m) (ht : ∀ p, InBlks take p → ¬ scratchRet m S p)
    (hs : scratchRet m S p) : ¬ Zone σ take m p := by
  rintro (h' | h' | h')
  · exact h.2.2.2.1 p hs h'
  · exact not_isNone_of_isSome (stackOk_mapped h.1 hs) h'
  · exact ht p h' hs

/-! ## The allocator's calls -/

/-- `malloc`, and Rust's allocation entries. -/
theorem Eff.of_allocated {A : BitVec 64 → Prop} (h : Allocated rt S σ σ' m m' p n A) (hd : m'.df = false) :
    Eff rt S σ σ' NoG [] (if p = 0 then [] else [(p, n)]) m m' := by
  obtain ⟨hp, hc, hh⟩ := h
  have hz : ∀ q, σ'.own q → Zone σ [] m q := fun q hq ↦
    (hp.2.2.2.2.1 q hq).imp id fun h ↦ h.elim .inl fun h ↦ h.elim
  refine ⟨rtPost_mono hp (fun _ h ↦ h.elim) fun _ h ↦ h.elim, hz, fun R hR ↦ ⟨[], ?_⟩, fun b hb q hq ↦ ?_, hh, hd, fun b hb ↦ ?_⟩
  · rcases hc with ⟨h0, hl, -⟩ | ⟨h0, -, -, hl⟩
    · rw [ite_eq_left h0, hl]
      exact hR
    · rw [ite_eq_right h0, hl]
      exact hR.cons _
  · rcases hc with ⟨h0, -⟩ | ⟨h0, hH, -, -⟩
    · rw [ite_eq_left h0] at hb
      exact nomatch hb
    · rw [ite_eq_right h0, List.mem_singleton] at hb
      subst hb
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact (hH.2.2 i hi).1.imp id fun h ↦ h.elim .inl fun h ↦ h.elim
  · rcases hc with ⟨-, hl, -⟩ | ⟨-, hH, -, hl⟩
    · exact .inl (hl ▸ hb)
    · rw [hl] at hb
      refine (List.mem_cons.mp hb).symm.imp id fun hb q hq ↦ ?_
      subst hb
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact (hH.2.2 i hi).1.imp id fun h ↦ h.elim .inl fun h ↦ h.elim

/-- `free` of a live block. -/
theorem Eff.of_free (h : FreePost rt S σ n m m') (h0 : reg m .rdi ≠ 0) (hd : m'.df = false) :
    ∃ σ', Eff rt S σ σ' NoG [(reg m .rdi, n)] [] m m' := by
  obtain ⟨σ', hc, hh⟩ := h
  rcases hc with ⟨h, -⟩ | ⟨-, hp, hl⟩
  · exact absurd h h0
  refine ⟨σ', rtPost_mono hp (fun _ h ↦ .inr (inBlks_single.mpr h)) fun _ h ↦ inBlks_single.mpr h, fun q hq ↦ ?_, fun R hR ↦ ⟨[], ?_⟩,
    fun _ hb ↦ (nomatch hb), hh, hd, fun b hb ↦ .inl (List.mem_of_mem_erase (hl ▸ hb))⟩
  · exact (hp.2.2.2.2.1 q hq).imp id fun h ↦ h.imp id inBlks_single.mpr
  · rw [hl]
    have := hR.erase (reg m .rdi, n)
    rw [List.singleton_append, List.erase_cons_head] at this
    exact this

/-- `realloc` of a live block: moved and resized, or left as it is. -/
theorem Eff.of_realloc {why : Prop} {a q : BitVec 64} {n0 : Nat} (hh : HoleKept m m') (hd : m'.df = false)
    (h : (q = 0 ∧ RtPost rt S σ σ' NoG m m' ∧ σ'.live = σ.live ∧ why) ∨
      (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange a n0) (InRange a n0) m m' ∧ Handed S σ σ' (InRange a n0) m m' q n ∧
        σ'.live = (q, n) :: σ.live.erase (a, n0))) :
    Eff rt S σ σ' NoG [(a, n0)] [if q = 0 then (a, n0) else (q, n)] m m' := by
  rcases h with ⟨h0, hp, hl, -⟩ | ⟨h0, hp, hH, hl⟩
  · rw [ite_eq_left h0]
    refine ⟨rtPost_mono hp (fun _ h ↦ h.elim) fun _ h ↦ h.elim, fun p hp' ↦ ?_, fun R hR ↦ ⟨[], by rw [hl]; exact hR⟩,
      fun b hb p hp' ↦ ?_, hh, hd, fun b hb ↦ .inl (hl ▸ hb)⟩
    · exact (hp.2.2.2.2.1 p hp').imp id fun h ↦ h.imp id fun h ↦ h.elim
    · exact .inr (.inr ⟨b, hb, hp'⟩)
  · rw [ite_eq_right h0]
    refine ⟨rtPost_mono hp (fun _ h ↦ .inr (inBlks_single.mpr h)) fun _ h ↦ inBlks_single.mpr h, fun p hp' ↦ ?_, fun R hR ↦ ⟨[], ?_⟩,
      fun b hb p hp' ↦ ?_, hh, hd, fun b hb ↦ ?_⟩
    · exact (hp.2.2.2.2.1 p hp').imp id fun h ↦ h.imp id inBlks_single.mpr
    · rw [hl]
      have := hR.erase (a, n0)
      rw [List.singleton_append, List.erase_cons_head] at this
      exact this.cons _
    · rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨i, hi, rfl⟩ := inRange_off hp'
      exact (hH.2.2 i hi).1.imp id fun h ↦ h.imp id inBlks_single.mpr
    · rw [hl] at hb
      refine (List.mem_cons.mp hb).symm.imp List.mem_of_mem_erase fun hb p hp' ↦ ?_
      subst hb
      obtain ⟨i, hi, rfl⟩ := inRange_off hp'
      exact (hH.2.2 i hi).1.imp id fun h ↦ h.imp id inBlks_single.mpr

omit [Kraken.Labels] in
/-- `memcpy`: the callee-saved registers, and memory but for the call's stack and the destination. -/
theorem memcpy_same (h : UpToScratch S MemcpyPost m m') :
    Saved m m' ∧ SameOutside m.dmem m'.dmem fun p ↦ scratch m S p ∨ InRange (reg m .rdi) (reg m .rdx).toNat p := by
  obtain ⟨⟨d, hq, hs⟩, hk⟩ := h
  refine ⟨⟨hq.2.2.2.1, hk⟩, fun p hp ↦ (hs p fun h ↦ hp (.inl h)).trans (hq.2.2.1 p fun h ↦ hp (.inr h))⟩

end

end

end ProverAsm.Runtime.Topo
