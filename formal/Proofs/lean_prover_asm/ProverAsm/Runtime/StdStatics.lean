module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Ranges

/-!
# std's private statics, from the loaded image to the pool's two setups

`TopologyInitSpec` and `PoolInitSpec` ask for std's private statics (`stdStatics`) off the runtime's memory, the stack
and what else each setup touches (`StdReady`), and `PoolInitSpec` for their values (`StdUsable`; `StdIdle` is the case
of a fresh process). `StdReady` is derived, not assumed at an end statement: `StdReady.of_placed` reads it off the
places of the statics in the program's segments and the memory the runtime starts with, and `StdReady.frame` carries it:
a call takes for the runtime only memory that was the runtime's or unmapped (`NoGift`), and these bytes are neither.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

variable [Kraken.Labels] {S S' : Nat} {σ σ' : RtState} {tb : BitVec 64} {R R' : BitVec 64 → Prop}
  {m m' : MachineData} {d d' : DataMem}

omit [Kraken.Labels] in
/-- A byte of a range is its start plus an offset. -/
private theorem exists_add {a p : BitVec 64} {n : Nat} (h : InRange a n p) : ∃ j < n, p = a + BitVec.ofNat 64 j :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- **The statics at their places**: each inside one of the program's segments `segs` (from its first address to
its end: the image's `.data` and `.bss`, the thread's block of thread-local storage), none of whose bytes is the
runtime's or on the stack. -/
theorem StdReady.of_placed {segs : List (Nat × Nat)} (hend : ∀ s ∈ segs, s.2 ≤ 2 ^ 64)
    (hat : ∀ r ∈ stdStatics tb, ∃ s ∈ segs, s.1 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ s.2)
    (hoff : ∀ s ∈ segs, ∀ p : BitVec 64, s.1 ≤ p.toNat → p.toNat < s.2 → ¬ scratchRet m S p ∧ ¬ σ.own p)
    (hmap : ∀ r ∈ stdStatics tb, Mapped m.dmem r.1 r.2) (hgot : ∀ r ∈ stdStatics tb, GotApart r.1 r.2)
    (hpw : (stdStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hR : ∀ p, StdStatic tb p → ¬ R p) :
    StdReady S σ tb R m := by
  refine ⟨fun r hr ↦ ⟨hmap r hr, ?_, hgot r hr⟩, hpw, fun p hp ↦ ?_⟩
  · obtain ⟨s, hs, -, h2⟩ := hat r hr
    exact Nat.le_trans h2 (hend s hs)
  · obtain ⟨r, hr, hin⟩ := hp
    obtain ⟨s, hs, h1, h2⟩ := hat r hr
    have he := hend s hs
    have hr' := hR p ⟨r, hr, hin⟩
    obtain ⟨j, hj, rfl⟩ := exists_add hin
    have hq : (r.1 + BitVec.ofNat 64 j).toNat = r.1.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨h3, h4⟩ := hoff s hs _ (by rw [hq]; omega) (by rw [hq]; omega)
    exact ⟨h3, h4, hr'⟩

/-- **The statics stay off the runtime's memory and the stack** along a run that unmaps nothing (`Kept`), takes for
the runtime only its own or unmapped memory (`NoGift`), and calls with its stack inside the entry's. -/
theorem StdReady.frame (h : StdReady S σ tb R m) (hk : Kept m.dmem m'.dmem) (hg : NoGift σ σ' m)
    (hs : ∀ p, scratchRet m' S' p → scratchRet m S p) (hR : ∀ p, R' p → R p) : StdReady S' σ' tb R' m' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr ↦ ⟨fun i hi ↦ hk _ ((h1 r hr).1 i hi), (h1 r hr).2⟩, h2, fun p hp ↦ ?_⟩
  obtain ⟨a, b, c⟩ := h3 p hp
  refine ⟨fun h' ↦ a (hs p h'), fun h' ↦ ?_, fun h' ↦ c (hR p h')⟩
  rcases hg p h' with h' | h'
  · exact b h'
  · obtain ⟨r, hr, hin⟩ := hp
    obtain ⟨j, hj, rfl⟩ := exists_add hin
    rw [Option.isNone_iff_eq_none] at h'
    exact absurd ((h1 r hr).1 j hj) (by rw [h']; exact Bool.false_ne_true)

/-- **The values std's private statics hold before the first spawn**: `ENV_LOCK` free, `DLSYM` the image's `1`, no spawn
hook and `SPAWN_HOOKS`' state byte `0` or `1`. The image holds them: a fresh process meets `StdUsable` this way. -/
def StdIdle (tb : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (addrOf envLockLabel) 4 0 ∧ WordAt d (addrOf minStackDlsymLabel) 8 1 ∧
    WordAt d (spawnHooksCell tb) 8 0 ∧ ∃ b ≤ 1, WordAt d (spawnHooksCell tb + 8#64) 1 b

theorem StdIdle.usable (h : StdIdle tb d) : StdUsable tb d := ⟨h.1, .inl h.2.1, h.2.2⟩

/-- The statics keep their values while none of their bytes changes. -/
theorem StdUsable.of_agree (h : StdUsable tb d) (he : ∀ p, StdStatic tb p → d'.get? p = d.get? p) :
    StdUsable tb d' := by
  obtain ⟨h1, h2, h3, b, hb, h4⟩ := h
  have at' : ∀ r ∈ stdStatics tb, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ he _ ⟨r, hr, inRange_add hi⟩
  have hD := at' (addrOf minStackDlsymLabel, 8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hE := at' (addrOf envLockLabel, 12)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hH := at' (spawnHooksCell tb, 16) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  refine ⟨h1.of_agree fun i hi ↦ hE i (Nat.lt_of_lt_of_le hi (show 4 ≤ 12 by decide)),
    h2.imp (·.of_agree hD) (Or.imp (·.of_agree hD) (·.of_agree hD)),
    h3.of_agree fun i hi ↦ hH i (Nat.lt_of_lt_of_le hi (show 8 ≤ 16 by decide)), b, hb, h4.of_agree fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  rw [BitVec.add_assoc]
  exact hH 8 (show 8 < 16 by decide)

end

end ProverAsm.Runtime
