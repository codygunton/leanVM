module

public import ProverAsm.Witness.X64.Glue.Announce.Facts
public import ProverAsm.Transcript.X64Tier.Common

/-!
# The stack and the frame: what the fragment writes besides the runtime

`Near x`: the `S` bytes of stack below the entry's RSP and the `2888` bytes of the frame from it. The fragment's
walks write its frame and its calls their stack, so between the runtime's calls memory changes only there. None
of it is the runtime's memory, a GOT slot or the pool's memory (`near_not_own`, `near_not_got`, `near_not_pool`),
so the runtime and the pool stay as they were (`keepRt`).

`Chg x`: what the whole fragment may change: `Near`, the runtime's memory at the entry, and what was not data
memory then.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue
open ProverAsm.Transcript.X64Tier (not_inRange_of_apart)

@[expose] public section

section
variable [Kraken.Labels] {x : Ctx}

/-- The stack below the entry's RSP and the frame from it. -/
def Near (x : Ctx) (a : BitVec 64) : Prop := InRange (x.r0 - BitVec.ofNat 64 x.S) (x.S + 2888) a

/-- What the fragment may change. -/
def Chg (x : Ctx) (a : BitVec 64) : Prop := Near x a ∨ x.σ.own a ∨ Unm x.m0 a

/-- A near byte is on the entry's stack (with the return slot) or in the frame. -/
theorem Ok.near_split (hx : Ok x) {a : BitVec 64} (h : Near x a) :
    scratchRet x.m0 x.S a ∨ InFrag x.m0 2888 a := by
  rw [Near, hx.big_iff] at h
  have h0 := hx.r0
  have h8 := hx.S8
  by_cases ha : a.toNat < x.r0.toNat + 8
  · refine .inl ?_
    unfold scratchRet
    rw [inRange_iff (by rw [hx.big_toNat]; omega), hx.big_toNat]
    simp only [Ctx.r0] at *
    omega
  · refine .inr ?_
    rw [hx.ff.inFrag_iff]
    simp only [Ctx.r0] at *
    omega

/-- **No near byte is the runtime's.** -/
theorem Ok.near_not_own (hx : Ok x) {a : BitVec 64} (h : Near x a) : ¬ x.σ.own a := by
  rcases hx.near_split h with h | h
  · exact hx.rtPre.2.2.2.1 a h
  · exact (hx.ff.byte h).1

/-- **Near bytes are data memory** at the entry. -/
theorem Ok.near_mapped (hx : Ok x) {a : BitVec 64} (h : Near x a) : (x.m0.dmem.get? a).isSome := by
  rcases hx.near_split h with h | h
  · have hs := hx.stk
    have h0 := hx.r0
    unfold scratchRet at h
    rw [inRange_iff (by rw [hx.big_toNat]; have := hs.2.1; simp only [Ctx.r0] at *; omega), hx.big_toNat] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x.r0 - BitVec.ofNat 64 x.S) (a := a) (n := x.S + 8)
      (by rw [hx.big_toNat]; omega) (by rw [hx.big_toNat]; omega)
    exact hs.2.2 i hi
  · exact hx.ff.isSome hx.stk hx.S8 h

/-- A near byte was data memory at the entry. -/
theorem Ok.near_not_unm (hx : Ok x) {a : BitVec 64} (h : Near x a) : ¬ Unm x.m0 a := fun hu ↦ by
  unfold Unm at hu
  have := hx.near_mapped h
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **No runtime GOT slot is near.** -/
theorem Ok.near_not_got (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬ Near x (gotAddr l + BitVec.ofNat 64 i) := fun h ↦ by
  rcases hx.near_split h with h | h
  · exact hx.rtPre.2.2.2.2.2 l hl i hi h
  · have hap := hx.ff.2.2.2.2.2.2.2 l hl
    have hnw := (hx.rtPre.2.2.2.2.1.1 l hl).2.1
    unfold InFrag at h
    exact not_inRange_of_apart hap.symm hnw hx.ff.noWrap hi h

/-- **No byte the pool's setup reads is near.** -/
theorem Ok.near_not_pool (hx : Ok x) {a : BitVec 64}
    (h : PoolAll x.T x.pool x.wp x.cell x.sc x.m0.dmem a) : ¬ Near x a := by
  have hap := hx.pre.2.2.2.2.2.1
  rcases h with h | h | h | h | h | h
  · exact (hap a (.inl h)).2
  · exact (hap a (.inr (.inl h))).2
  · exact (hap a (.inr (.inr (.inl h)))).2
  · exact (hap a (.inr (.inr (.inr (.inl h))))).2
  · exact (hap a (.inr (.inr (.inr (.inr h))))).2
  · intro hn
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists h
    have hoff := hx.ff.2.2.2.2.1
    have hft := hx.ff.2.2.2.2.2.2.1
    rcases hx.near_split hn with h1 | h1
    · have hs := hx.stk.2.1
      have h0 := hx.r0
      refine not_inRange_of_apart hoff.2 hoff.1 ?_ hi h1
      unfold NoWrap
      rw [hx.big_toNat]
      simp only [Ctx.r0] at *
      omega
    · unfold InFrag at h1
      exact not_inRange_of_apart hft.symm hoff.1 hx.ff.noWrap hi h1

omit [Kraken.Labels] in
/-- A word's bytes are data memory. -/
theorem wordAt_byte {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {p : BitVec 64}
    (hp : InRange a n p) : (d.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hp
  exact h.1 i hi

/-- **The bytes the pool's setup reads are data memory.** -/
theorem PoolReady.mapped {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    (h : PoolReady σ T pool wp cell sc d) {a : BitVec 64} (ha : PoolAll T pool wp cell sc d a) :
    (d.get? a).isSome := by
  obtain ⟨⟨perf, eff, ht0, ht8, ht16, -⟩, hpool, ⟨w0, hcell⟩, htls⟩ := h
  obtain ⟨hp0, hp8, -, -, -, -, -, -, -, -, -, hpm, hnp⟩ := hpool
  rcases ha with h | h | h | h | h | h
  · exact hpm a h
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists h
    by_cases h8 : i < 8
    · exact hp0.1 i h8
    · have := hp8.1 (i - 8) (by omega)
      rwa [add_ofNat_add, show 8 + (i - 8) = i by omega] at this
  · exact wordAt_byte hnp h
  · exact wordAt_byte hcell h
  · obtain ⟨r, hr, hp⟩ := h
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    obtain ⟨hsa, -⟩ := htls i hi
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hp
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hsa.2.2.2.2.2.2.2.2 j hj
    · rw [List.mem_singleton] at hr
      subst hr
      exact hsa.2.2.2.2.2.2.2.1 j hj
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists h
    by_cases h8 : i < 8
    · exact ht0.1 i h8
    by_cases h16 : i < 16
    · have := ht8.1 (i - 8) (by omega)
      rwa [add_ofNat_add, show 8 + (i - 8) = i by omega] at this
    · have := ht16.1 (i - 16) (by omega)
      rwa [add_ofNat_add, show 16 + (i - 16) = i by omega] at this

/-- The pool's memory, as the setup reads it, is not changed by `Chg`. -/
theorem Ok.pool_not_chg (hx : Ok x) {a : BitVec 64}
    (h : PoolAll x.T x.pool x.wp x.cell x.sc x.m0.dmem a) : ¬ Chg x a := by
  rintro (h1 | h1 | h1)
  · exact hx.near_not_pool h h1
  · have hap := hx.pre.2.2.2.2.2.1
    rcases h with h | h | h | h | h | h
    · exact (hap a (.inl h)).1 h1
    · exact (hap a (.inr (.inl h))).1 h1
    · exact (hap a (.inr (.inr (.inl h)))).1 h1
    · exact (hap a (.inr (.inr (.inr (.inl h))))).1 h1
    · exact (hap a (.inr (.inr (.inr (.inr h))))).1 h1
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists h
      exact (hx.ff.2.2.2.2.2.1 i hi).1 h1
  · unfold Unm at h1
    have := PoolReady.mapped hx.pre.2.2.2.2.1 h
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this

/-- The pool's memory at `d`, changed from the entry's only in `Chg`, is the entry's. -/
theorem Ok.poolAll_of (hx : Ok x) {d : DataMem} (hd : SameOutside x.m0.dmem d (Chg x)) {a : BitVec 64}
    (h : PoolAll x.T x.pool x.wp x.cell x.sc d a) : PoolAll x.T x.pool x.wp x.cell x.sc x.m0.dmem a := by
  rcases h with h | h
  · exact .inl (poolMem_of hd (fun p hp ↦ hx.pool_not_chg (.inl (.inr (.inl hp)))) h)
  · exact .inr h

/-- **The runtime and the pool stay** across a change of memory that keeps mapped memory mapped, in near bytes
only, at a runtime state that owns only what the entry's did or what was not data memory then. -/
theorem Ok.keepRt (hx : Ok x) {σ' : RtState} (hown : ∀ a, σ'.own a → x.σ.own a ∨ Unm x.m0 a) {d d' : DataMem}
    (hrt : RtAt x.rt σ' d) (hpool : PoolReady σ' x.T x.pool x.wp x.cell x.sc d)
    (hd : SameOutside x.m0.dmem d (Chg x)) (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ a, R a → Near x a) :
    RtAt x.rt σ' d' ∧ PoolReady σ' x.T x.pool x.wp x.cell x.sc d' ∧ SameOutside x.m0.dmem d' (Chg x) := by
  refine ⟨rtAt_keep hrt hk hs (fun p ho hr ↦ ?_) fun l hl i hi hr ↦ hx.near_not_got hl hi (hR _ hr),
    poolReady_keep hpool hk hs (fun p hp hr ↦ hx.near_not_pool (hx.poolAll_of hd hp) (hR p hr))
      (fun i hi h ↦ (hpool.2.2.2 i hi).2.1 h) fun _ _ _ _ h ↦ h,
    fun p hp ↦ (hs p fun hr ↦ hp (.inl (hR p hr))).trans (hd p hp)⟩
  rcases hown p ho with h | h
  · exact hx.near_not_own (hR p hr) h
  · exact hx.near_not_unm (hR p hr) h
end

end

end ProverAsm.Witness.X64.Glue.Announce
