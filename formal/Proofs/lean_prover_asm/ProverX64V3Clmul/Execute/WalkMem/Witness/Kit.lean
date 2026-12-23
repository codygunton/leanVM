module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Objs

/-!
# The witness's plan and kit

The plan `wPlan`: one op, `Xor(0, 0, 0)`, no hint list, no stream; its program `wProg` one
`XOR`. In `wmem` (`planA`): the `Plan`'s words, its program (`progA`, no site), `at`'s one entry
(`atA`) and the op's 48 bytes (`opsA`), all within the `0x200` bytes from `planA` (`wReads`).

`wKit`: the kit whose `Shared` says that the plan's bytes are `wmem`'s (`wShared`), which keeps
its frame law by definition and gives the layout (`planAt`) and the sites (`sitesAt`); its
`Entries` and `Held` hold always (the witness has no stream and pushes no row before the walk).
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Plan Op)

/-! ## The plan -/

def wPlan : Plan := ⟨#[.xor 0 0 0], 0, fun _ ↦ none, #[]⟩

def wProg : LeanIsaProgram := ⟨0, Nat.zero_le _, fun _ ↦ .xor 0 0 0⟩

/-- The plan's pointers: no list (pointer `8`), no stream (pointer `4`). -/
def wPh : PlanHdr := ⟨A atA, fun _ ↦ 0, 8, 0, fun _ ↦ 0, fun _ ↦ 0, 4, 0, A progA, A opsA⟩

/-- `addr`, the plan's pointers unfolded. -/
macro "paddr" : tactic => `(tactic| ((try simp only [wPh] at *); addr))

/-- The plan's bytes: the `0x200` from `planA`. -/
def wReads (p : BitVec 64) : Prop := InRange (A planA) 0x200 p

theorem inRange_of {a p : BitVec 64} {n : Nat} (h1 : a.toNat ≤ p.toNat)
    (h2 : p.toNat < a.toNat + n) : InRange a n p := by
  have := a.isLt
  have := p.isLt
  unfold InRange
  rw [BitVec.toNat_sub]
  omega

theorem toNat_of_inRange {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64)
    (h : InRange a n p) : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n := by
  have := a.isLt
  have := p.isLt
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  by_cases hle : a.toNat ≤ p.toNat
  · rw [show 2 ^ 64 - a.toNat + p.toNat = (p.toNat - a.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem wReads_iff {p : BitVec 64} : wReads p ↔ planA ≤ p.toNat ∧ p.toNat < planA + 0x200 := by
  constructor
  · intro h
    have := toNat_of_inRange (by decide) h
    rwa [toNat_A (by decide)] at this
  · rintro ⟨h1, h2⟩
    exact inRange_of (by rw [toNat_A (by decide)]; exact h1) (by rw [toNat_A (by decide)]; exact h2)

/-- A word of the plan's bytes, in a memory that agrees with `wmem` on them. -/
theorem planWord {d : DataMem} (hd : ∀ p, wReads p → d.get? p = wmem.get? p) {a : BitVec 64}
    {o n v : Nat} (ha : a.toNat = dBase + o) (ho1 : 0x600 ≤ o) (ho2 : o + n ≤ 0x800)
    (hv : v < 256 ^ n) (h : ∀ i < n, dataByte (o + i) = wb v i) : WordAt d a n v := by
  have hb : dBase = 0x30000000 := rfl
  have hp : planA = 0x30000600 := rfl
  exact wordAt_of_byteAt (by omega)
    (fun i hi ↦ hd _ (wReads_iff.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))) hv
    fun i hi ↦ by rw [ha, Nat.add_assoc, byteAt_data (by omega), h i hi]

theorem planMapped {d : DataMem} (hd : ∀ p, wReads p → d.get? p = wmem.get? p) {a : BitVec 64}
    {o n : Nat} (ha : a.toNat = dBase + o) (ho1 : 0x600 ≤ o) (ho2 : o + n ≤ 0x800) :
    Mapped d a n := fun i hi ↦ by
  have hb : dBase = 0x30000000 := rfl
  have hp : planA = 0x30000600 := rfl
  rw [hd _ (wReads_iff.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)), wmem_get]
  rfl

/-- **The plan's layout**, in a memory that agrees with `wmem` on its bytes. -/
theorem planAt {d : DataMem} (hd : ∀ p, wReads p → d.get? p = wmem.get? p) :
    PlanAt hintFields opFields d (A planA) wPh wPlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun pc hpc ↦ ?_, fun i hi ↦ ?_, by decide, by decide⟩
  · exact planWord hd (o := 0x608) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x610) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x620) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x628) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x638) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x640) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x648) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x688) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · exact planWord hd (o := 0x690) (by paddr) (by omega) (by omega) (by decide) (by decide)
  · obtain rfl : pc = 0 := by simp [wPlan] at hpc; omega
    exact ⟨planWord hd (o := 0x700) (by paddr) (by omega) (by omega) (by decide) (by decide), rfl⟩
  · obtain rfl : i = 0 := by simp [wPlan] at hi; omega
    rw [show wPlan.prog[0]'hi = .xor 0 0 0 from rfl]
    exact ⟨planWord hd (o := 0x740) (by paddr) (by omega) (by omega) (by decide) (by decide),
      planMapped hd (o := 0x740) (by paddr) (by omega) (by omega),
      planWord hd (o := 0x744) (by paddr) (by omega) (by omega) (by decide) (by decide),
      planWord hd (o := 0x748) (by paddr) (by omega) (by omega) (by decide) (by decide),
      planWord hd (o := 0x74C) (by paddr) (by omega) (by omega) (by decide) (by decide)⟩

/-- **The program's sites**: none. -/
theorem sitesAt {d : DataMem} (hd : ∀ p, wReads p → d.get? p = wmem.get? p) :
    SegWalk.SitesAt d (A progA) :=
  ⟨0, 0, 0, 0, planWord hd (o := 0x6A0) (by paddr) (by omega) (by omega) (by decide) (by decide),
    planWord hd (o := 0x6A8) (by paddr) (by omega) (by omega) (by decide) (by decide),
    planWord hd (o := 0x6B8) (by paddr) (by omega) (by omega) (by decide) (by decide),
    planWord hd (o := 0x6C0) (by paddr) (by omega) (by omega) (by decide) (by decide),
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- **The program's sites with `b-errnew`'s `NoWrap`s** (its `SitesAt`, not yet on this branch):
the 40 bytes from `progA + 32` mapped and not wrapping, both slices and every name (none) too. -/
theorem sitesAt_noWrap {d : DataMem} (hd : ∀ p, wReads p → d.get? p = wmem.get? p) :
    ∃ fp fl lp ll : Nat, WordAt d (A progA + 32#64) 8 fp ∧ WordAt d (A progA + 40#64) 8 fl ∧
      WordAt d (A progA + 56#64) 8 lp ∧ WordAt d (A progA + 64#64) 8 ll ∧
      Mapped d (A progA + 32#64) 40 ∧ NoWrap (A progA + 32#64) 40 ∧
      Mapped d (BitVec.ofNat 64 fp) (32 * fl) ∧ NoWrap (BitVec.ofNat 64 fp) (32 * fl) ∧
      Mapped d (BitVec.ofNat 64 lp) (4 * ll) ∧ NoWrap (BitVec.ofNat 64 lp) (4 * ll) ∧
      ∀ i < fl, ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
        WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧ sl < 2 ^ 63 ∧
        Mapped d (BitVec.ofNat 64 sp) sl ∧ NoWrap (BitVec.ofNat 64 sp) sl :=
  ⟨0, 0, 0, 0, planWord hd (o := 0x6A0) (by paddr) (by omega) (by omega) (by decide) (by decide),
    planWord hd (o := 0x6A8) (by paddr) (by omega) (by omega) (by decide) (by decide),
    planWord hd (o := 0x6B8) (by paddr) (by omega) (by omega) (by decide) (by decide),
    planWord hd (o := 0x6C0) (by paddr) (by omega) (by omega) (by decide) (by decide),
    planMapped hd (o := 0x6A0) (by paddr) (by omega) (by omega), by unfold NoWrap; paddr,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by unfold NoWrap; decide,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by unfold NoWrap; decide,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-! ## The kit -/

/-- The plan at `pl` is the witness's, its bytes `wmem`'s. -/
def wShared (d : DataMem) (pl : BitVec 64) (plan : Plan) (prog : LeanIsaProgram) (ph : PlanHdr) :
    Prop :=
  pl = A planA ∧ plan = wPlan ∧ prog = wProg ∧ ph = wPh ∧ ∀ p, wReads p → d.get? p = wmem.get? p

/-- `n` bytes from `a`, an offset `o` from `dBase` within the plan's, are among them. -/
theorem reads_of {a : BitVec 64} {o n : Nat} (ha : a.toNat = dBase + o) (ho1 : 0x600 ≤ o)
    (ho2 : o + n ≤ 0x800) : NoWrap a n ∧ ∀ j < n, wReads (a + BitVec.ofNat 64 j) := by
  have hb : dBase = 0x30000000 := rfl
  have hp : planA = 0x30000600 := rfl
  exact ⟨by unfold NoWrap; omega,
    fun j hj ↦ wReads_iff.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩

/-- **The witness's kit.** -/
def wKit : MemWalkKit where
  Shared := wShared
  Entries _ _ _ := True
  reads := wReads
  shared_frame := by
    rintro d d' pl plan prog ph ⟨h1, h2, h3, h4, hd⟩ he
    exact ⟨h1, h2, h3, h4, fun p hp ↦ (he p hp).trans (hd p hp)⟩
  shared_plan := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩
    exact planAt hd
  shared_sites := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩
    exact sitesAt hd
  shared_hints := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩ pc l h
    exact absurd h (by simp [wPlan])
  shared_sids := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩ pc l h
    exact absurd h (by simp [wPlan])
  shared_refs := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩ pc l h
    exact absurd h (by simp [wPlan])
  shared_ops := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩ i hi
    obtain rfl : i = 0 := by simp [wPlan] at hi; omega
    exact reads_of (o := 0x740) (by paddr) (by omega) (by omega)
  shared_at := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩ pc hpc
    obtain rfl : pc = 0 := by simp [wPlan] at hpc; omega
    exact reads_of (o := 0x700) (by paddr) (by omega) (by omega)
  shared_lists := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩ i hi
    exact absurd hi (Nat.not_lt_zero _)
  shared_prog := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩
    exact reads_of (o := 0x688) (by paddr) (by omega) (by omega)
  shared_size := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩
    decide
  shared_hdr := by
    rintro d pl plan prog ph ⟨rfl, rfl, rfl, rfl, hd⟩
    exact reads_of (o := 0x608) (by paddr) (by omega) (by omega)
  entries_frame _ _ _ _ _ _ := trivial
  entries_next _ _ _ _ _ := trivial
  Held _ _ _ _ _ _ := True
  held_move _ _ _ _ _ _ _ _ _ _ _ := trivial
  held_push _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial

/-- The program's sites' bytes (`sitesFoot`) are among the plan's: the words at `progA + 32` to
`progA + 72`; both slices are empty. The law `MemWalkKit.shared_sitesReads` of `b-memerrnew`. -/
theorem wKit_sitesReads {d pl plan prog ph} (hs : wKit.Shared d pl plan prog ph) :
    ∀ q, SegWalk.sitesFoot d ph.program q → wKit.reads q := by
  obtain ⟨rfl, rfl, rfl, rfl, hd⟩ := hs
  show ∀ q, SegWalk.sitesFoot d (A progA) q → wReads q
  have hfl : WordAt d (A progA + 40#64) 8 0 :=
    planWord hd (o := 0x6A8) (by paddr) (by omega) (by omega) (by decide) (by decide)
  have hll : WordAt d (A progA + 64#64) 8 0 :=
    planWord hd (o := 0x6C0) (by paddr) (by omega) (by omega) (by decide) (by decide)
  have hword : ∀ o, 0x20 ≤ o → o + 8 ≤ 0x48 → ∀ j < 8,
      wReads (A progA + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o h1 h2 j hj ↦
    wReads_iff.mpr (by simp only [A, progA, planA, dBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hz : ∀ {fp fl lp ll : Nat}, WordAt d (A progA + 32#64) 8 fp → WordAt d (A progA + 40#64) 8 fl →
      WordAt d (A progA + 56#64) 8 lp → WordAt d (A progA + 64#64) 8 ll → fl = 0 ∧ ll = 0 :=
    fun _ h2 _ h4 ↦ ⟨(h2.2.symm.trans hfl.2), (h4.2.symm.trans hll.2)⟩
  intro q hq
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨fp, fl, lp, ll, h1, h2, h3, h4, hq⟩
  · exact hword 32 (by omega) (by omega) j hj
  · exact hword 40 (by omega) (by omega) j hj
  · exact hword 56 (by omega) (by omega) j hj
  · exact hword 64 (by omega) (by omega) j hj
  · obtain ⟨rfl, rfl⟩ := hz h1 h2 h3 h4
    rcases hq with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨i, hi, -⟩ <;> omega

/-- The witness's plan is shared. -/
theorem wKit_shared : wKit.Shared wmem (A planA) wPlan wProg wPh :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
