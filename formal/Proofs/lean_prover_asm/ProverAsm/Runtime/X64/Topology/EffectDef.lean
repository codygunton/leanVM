module

public import ProverAsm.Runtime.X64.Hrk.KitDef

/-!
# Part of `Effect` (x86-64)

Declarations of `ProverAsm.Runtime.X64.Topology.Effect`:
`of_realloc`, `of_allocated`, `zone_off_stack`, `rtPost_mono`, `inBlks_single`, `NoG`, `InBlks`, `Eff`, `Zone`, `Blk`.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (stackOk_mapped not_isNone_of_isSome)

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

/-- No bytes. -/
abbrev NoG : BitVec 64 → Prop := fun _ ↦ False

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop} {take give : List Blk}
  {m m' : MachineData} {p : BitVec 64} {n : Nat}

omit [Kraken.Labels] in
theorem inBlks_single {b : Blk} : InBlks [b] p ↔ InRange b.1 b.2 p :=
  ⟨fun ⟨_, h, h'⟩ ↦ by rw [List.mem_singleton] at h; exact h ▸ h', fun h ↦ ⟨b, List.mem_singleton_self _, h⟩⟩

/-- The return with more bytes given, and more that may be unmapped. -/
theorem rtPost_mono {Rel Rel' : BitVec 64 → Prop} (h : RtPostRel rt S σ σ' G Rel m m') (hG : ∀ p, G p → G' p)
    (hR : ∀ p, Rel p → Rel' p) : RtPostRel rt S σ σ' G' Rel' m m' :=
  ⟨⟨h.1.1, h.1.2.mono fun p hp ↦ hp.imp id (hR p)⟩, h.2.1, h.2.2.1,
    fun p hp ↦ h.2.2.2.1 p fun h' ↦ hp (h'.imp id fun h' ↦ h'.imp id fun h' ↦ h'.imp (hG p) id),
    fun p hp ↦ (h.2.2.2.2.1 p hp).imp id fun h' ↦ h'.imp id (hG p), h.2.2.2.2.2⟩

/-- **A byte of a given block is off the stack** of the call that takes `take`, and of any deeper part of it. -/
theorem zone_off_stack (h : RtPre rt S σ m) (ht : ∀ p, InBlks take p → ¬ scratchRet m S p)
    (hs : scratchRet m S p) : ¬ Zone σ take m p := by
  rintro (h' | h' | h')
  · exact h.2.2.2.1 p hs h'
  · exact not_isNone_of_isSome (stackOk_mapped h.1 hs) h'
  · exact ht p h' hs

/-- `malloc`, and Rust's allocation entries. -/
theorem Eff.of_allocated {A : BitVec 64 → Prop} (h : Allocated rt S σ σ' m m' p n A) (hd : m'.df = false) :
    Eff rt S σ σ' NoG [] (if p = 0 then [] else [(p, n)]) m m' := by
  obtain ⟨hp, hc, hh⟩ := h
  have hz : ∀ q, σ'.own q → Zone σ [] m q := fun q hq ↦
    (hp.2.2.2.2.1 q hq).imp id fun h ↦ h.elim .inl fun h ↦ h.elim
  refine ⟨rtPost_mono hp (fun _ h ↦ h.elim) fun _ h ↦ h.elim, hz, fun R hR ↦ ⟨[], ?_⟩, fun b hb q hq ↦ ?_, hh, hd, fun b hb ↦ ?_⟩
  · rcases hc with ⟨h0, hl⟩ | ⟨h0, -, -, hl⟩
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
  · rcases hc with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
    · exact .inl (hl ▸ hb)
    · rw [hl] at hb
      refine (List.mem_cons.mp hb).symm.imp id fun hb q hq ↦ ?_
      subst hb
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact (hH.2.2 i hi).1.imp id fun h ↦ h.elim .inl fun h ↦ h.elim

/-- `realloc` of a live block: moved and resized, or left as it is. -/
theorem Eff.of_realloc {a q : BitVec 64} {n0 : Nat} (hh : HoleKept m m') (hd : m'.df = false)
    (h : (q = 0 ∧ RtPost rt S σ σ' NoG m m' ∧ σ'.live = σ.live) ∨
      (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange a n0) (InRange a n0) m m' ∧ Handed S σ σ' (InRange a n0) m m' q n ∧
        σ'.live = (q, n) :: σ.live.erase (a, n0))) :
    Eff rt S σ σ' NoG [(a, n0)] [if q = 0 then (a, n0) else (q, n)] m m' := by
  rcases h with ⟨h0, hp, hl⟩ | ⟨h0, hp, hH, hl⟩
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

end

end

end ProverAsm.Runtime.Topo
