module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Hints.Words

/-!
# `segments::run`'s cuts (x86-64): what `Sofar` says of the pool, the runtime and the live blocks

`Sofar.next` is the pool's environment, the runtime's memory and the live blocks since the entry
(`DispatchEnv.Next`). This module reads it (`Sofar.pool`, `own`, `live_of_lv`, `not_needs`,
`not_reads`, `dispOff`) and carries it over a step:

- `Sofar.next_trans`: a step that is a `Next` itself (a dispatch, the pool's setup);
- `Sofar.next_keep`: a step that keeps the threads and the bytes the pool reads (the call's own
  writes, a call into the runtime, a `free`), given what became of the call's blocks.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Kraken.Labels] {c : Ctx} {σ σ' : RtState} {lv lv' : List Region}
  {tb tb' : Option GPowHdr} {d d' : DataMem}

omit [Kraken.Labels] in
/-- A byte of a region is its base plus its offset. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    (p - a).toNat < n ∧ a + BitVec.ofNat 64 (p - a).toNat = p :=
  ⟨h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

omit [Kraken.Labels] in
/-- A block of the `TABLE` built from `tb0` to `tb` is one of `tb`'s blocks. -/
theorem mem_tableNew {tb0 tb : Option GPowHdr} {x : Region} (h : x ∈ tableNew tb0 tb) :
    ∃ hg, tb = some hg ∧ x ∈ hg.blocks ProverAsm.Model.Hints.babyTable := by
  rcases tb0 with _ | _ <;> rcases tb with _ | hg <;>
    simp only [tableNew, List.not_mem_nil] at h
  exact ⟨hg, rfl, h⟩

/-! ## Reading `next` -/

/-- The pool's environment holds. -/
theorem Sofar.pool (h : Sofar c σ lv tb d) : c.E.Ok σ (c.virt d) c.threads := h.next.ok

/-- **What the runtime owns** it owned, was unmapped, or was the caller's blocks' or a freed line's. -/
theorem Sofar.own (h : Sofar c σ lv tb d) : ∀ p, σ.own p → c.E.Src c.σ0 c.m0 c.bl0 p := h.next.own

/-- The call's blocks and those of the `TABLE` built since the entry are live. -/
theorem Sofar.live_of_new (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv ++ tableNew c.tb0 tb) :
    x ∈ σ.live := by
  obtain ⟨_, _, -, hs, -, -⟩ := h.next.live
  exact (hs x).mpr (.inr (List.mem_append_left _ hx))

/-- **A live block of the call's own is live.** -/
theorem Sofar.live_of_lv (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv) : x ∈ σ.live :=
  h.live_of_new (List.mem_append_left _ hx)

/-- The call's own blocks are none the pool needs. -/
theorem Sofar.not_needs (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv) :
    ¬ c.E.needs σ (c.virt d) x := (h.next.off x (List.mem_append_left _ hx)).1

/-- The call's own blocks hold no byte the pool reads. -/
theorem Sofar.not_reads (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv) :
    ∀ q, c.E.reads σ (c.virt d) q → ¬ InRange x.1 x.2 q :=
  (h.next.off x (List.mem_append_left _ hx)).2

/-- **A block of the call's own is none of the `TABLE` built since the entry** (`fresh`: it is
apart from `TABLE`'s blocks). -/
theorem Sofar.not_tableNew (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv) (hpos : 0 < x.2) :
    x ∉ tableNew c.tb0 tb := fun ht ↦ by
  obtain ⟨hg, rfl, hb⟩ := mem_tableNew ht
  have := (h.fresh x hx x (List.mem_singleton_self _)).2 hg rfl x hb
  unfold Apart at this
  omega

/-- A byte unmapped now was unmapped at the entry. -/
theorem Sofar.unm0 (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : (d.get? p).isNone) :
    (c.m0.dmem.get? p).isNone := by
  cases e : c.m0.dmem.get? p with
  | none => rfl
  | some v =>
    have hs := h.kept p (by rw [e]; rfl)
    rw [Option.isNone_iff_eq_none.mp hp] at hs
    cases hs

/-- **The bytes of the call's blocks come from where new memory comes from.** -/
theorem Sofar.blk_src (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv ++ tableNew c.tb0 tb)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : c.E.Src c.σ0 c.m0 c.bl0 q := by
  obtain ⟨hi, he⟩ := eq_add_of_inRange hq
  rcases List.mem_append.mp hb with hb | hb
  · rcases h.handed b hb with hb | hb
    · exact .inr (.inr (.inl ⟨b, hb, hq⟩))
    · have h1 := (hb.2.2 _ hi).1
      rw [he] at h1
      exact h1
  · have h1 := h.tabSrc b hb _ hi
    rwa [he] at h1

/-- Such a byte is one the postcondition lets the call change. -/
theorem src_same {p : BitVec 64} (hp : c.E.Src c.σ0 c.m0 c.bl0 p) :
    c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb p ∨
      (c.m0.dmem.get? p).isNone := by
  rcases hp with h1 | h1 | ⟨r, hr, hin⟩ | ⟨b, hb, hin⟩
  · exact .inl h1
  · exact .inr (.inr (.inr (.inr h1)))
  · exact .inr (.inr (.inl (.inl ⟨r, List.mem_append_right _ hr, hin⟩)))
  · exact .inr (.inr (.inl (.inr (c.E.line_writes _ _ _ _ hb hin))))

/-- A static byte is none of them. -/
theorem Static0.not_src {q : BitVec 64} (h : Static0 c q) : ¬ c.E.Src c.σ0 c.m0 c.bl0 q := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  rintro (hs | hs | ⟨r, hr, hin⟩ | ⟨b, hb, hin⟩)
  · exact h1 hs
  · rw [Option.isNone_iff_eq_none.mp hs] at h2
    cases h2
  · exact h4 ⟨r, List.mem_append_right _ hr, hin⟩
  · exact h5 (c.E.line_writes _ _ _ _ hb hin)

/-- **No dispatch writes a read-only byte**: none did at the entry, and new memory holds none. -/
theorem Sofar.ro_writes (h : Sofar c σ lv tb d) {q : BitVec 64} (hq : RoByte c q) :
    ¬ c.E.writes σ (c.virt d) q := fun hw ↦
  have h0 := (h.image q hq).1
  (h.next.writes q hw).elim h0.2.2.2.2 h0.not_src

/-- The pool's environment reads a read-only byte only if it did at the entry. -/
theorem Sofar.ro_reads (h : Sofar c σ lv tb d) {q : BitVec 64} (hq : RoByte c q)
    (h0 : ¬ c.E.reads c.σ0 c.m0 q) : ¬ c.E.reads σ (c.virt d) q := fun hr ↦
  (h.next.reads q hr).elim h0 (h.image q hq).1.not_src

/-- **What the call writes itself is what the postcondition allows**: its stack, the objects and
the caller's blocks (`W`), the blocks handed out since the entry. -/
theorem Sofar.wable_same (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : Wable c lv p) :
    c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb p ∨
      (c.m0.dmem.get? p).isNone := by
  rcases hp with hs | ⟨r, hr, hin⟩
  · exact .inr (.inl hs)
  rcases List.mem_append.mp hr with hr | hr
  · exact .inr (.inr (.inl (.inl ⟨r, List.mem_append_left _ hr, hin⟩)))
  · exact src_same (h.blk_src (List.mem_append_left _ hr) hin)

/-- **A read-only byte is quiet**: data memory the runtime does not own, off the call's stack, none the call
writes itself. -/
theorem Sofar.ro_quiet (h : Sofar c σ lv tb d) {q : BitVec 64} (hq : RoByte c q) :
    ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ Wable c lv q := by
  obtain ⟨h0, -, -⟩ := h.image q hq
  have src := h0.not_src
  obtain ⟨-, h2, h3, h4, -⟩ := h0
  refine ⟨fun ho ↦ src (h.own q ho), h.kept q h2, h3, ?_⟩
  rintro (hs | ⟨r, hr, hin⟩)
  · refine h3 ?_
    unfold scratch InRange at hs
    unfold scratchRet InRange
    omega
  rcases List.mem_append.mp hr with hr | hr
  · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
  · exact src (h.blk_src (List.mem_append_left _ hr) hin)

/-- **A dispatch and the read-only regions at a cut** (`DispOff`): what the pool's environment writes
or reads beyond the entry's comes from new memory, which holds no static byte. -/
theorem Sofar.dispOff (h : Sofar c σ lv tb d) : DispOff c σ d := by
  have im : ∀ {q}, InRegions statRegions q → RoByte c q := fun {q} ⟨r, hr, hin⟩ ↦ by
    refine .inl ⟨r, ?_, hin⟩
    unfold segRunImageRegions
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
    · exact List.mem_append_right _ hr
  refine ⟨fun q hq hw ↦ ?_, fun q hq hr ↦ ?_⟩
  · obtain ⟨h0, -, -⟩ := h.image q (im hq)
    exact (h.next.writes q hw).elim h0.2.2.2.2 h0.not_src
  · obtain ⟨r, hr', hin⟩ := id hq
    obtain ⟨h0, -, -⟩ := h.image q (im ⟨r, List.mem_append_right _ hr', hin⟩)
    exact (h.next.reads q hr).elim (h.roReads q hq) h0.not_src

/-- `Sofar.image` where memory agrees on the read-only bytes. -/
theorem Sofar.image_agree (h : Sofar c σ lv tb d) (hag : ∀ q, RoByte c q → d'.get? q = d.get? q) :
    ∀ q, RoByte c q → Static0 c q ∧ ¬ TableMem tb q ∧ d'.get? q = c.m0.dmem.get? q := fun q hq ↦
  have ⟨h1, h2, h3⟩ := h.image q hq
  ⟨h1, h2, (hag q hq).trans h3⟩

/-! ## `next` over a step -/

/-- **`next` over a step that is a `Next`** (a dispatch, the pool's setup), given the call's blocks
and leaving `new`. -/
theorem Sofar.next_trans (h : Sofar c σ lv tb d) {m' : MachineData} {new : List Region}
    (hs : c.E.Next c.threads σ σ' (c.virt d) m' (lv ++ tableNew c.tb0 tb) new) :
    c.E.Next c.threads c.σ0 σ' c.m0 m' c.bl0 new :=
  h.next.trans hs (fun _ hq ↦ .inr (h.unm0 hq)) fun _ hb _ hq ↦ h.blk_src hb hq

/-- `next` at a machine with the cut's memory and other registers. -/
theorem Sofar.next_at (h : Sofar c σ lv tb d) {m' : MachineData} (hd : m'.dmem = d) :
    c.E.Next c.threads c.σ0 σ c.m0 m' c.bl0 (lv ++ tableNew c.tb0 tb) := by
  subst hd
  refine h.next_trans (DispatchEnv.Next.keep h.pool ⟨rfl, rfl⟩ h.apart (fun _ _ ↦ rfl)
    (fun _ hq ↦ .inl hq) (fun q hq ↦ (h.reads q hq).1) (fun b ↦ ?_) (fun _ hb _ ↦ hb)
    (fun b hb ↦ (h.next.off b hb).1) fun b hb ↦ (h.next.off b hb).2)
  by_cases hb : b ∈ lv ++ tableNew c.tb0 tb
  · exact ⟨fun _ ↦ .inr hb, fun _ ↦ h.live_of_new hb⟩
  · exact ⟨fun h1 ↦ .inl ⟨h1, hb⟩, fun h1 ↦ h1.elim And.left fun h2 ↦ absurd h2 hb⟩

/-- **A `Next` is about the blocks it leaves as a set.** -/
theorem next_of_mem {E : DispatchEnv} {T : Nat} {m m' : MachineData} {bl new new' : List Region}
    (h : E.Next T σ σ' m m' bl new) (he : ∀ b, b ∈ new' ↔ b ∈ new) : E.Next T σ σ' m m' bl new' := by
  obtain ⟨gone, pn, h1, h2, h3, h4⟩ := h.live
  have hp : ∀ b, b ∈ new' ++ pn ↔ b ∈ new ++ pn := fun b ↦ by
    rw [List.mem_append, List.mem_append, he]
  exact { h with
    live := ⟨gone, pn, h1, fun b ↦ (h2 b).trans (or_congr Iff.rfl (hp b).symm),
      fun b hb ↦ h3 b ((hp b).mp hb), fun b hb ↦ ⟨fun hx ↦ (h4 b hb).1 ((he b).mp hx), (h4 b hb).2⟩⟩
    off := fun b hb ↦ h.off b ((he b).mp hb) }

/-- **`Sofar` is about the call's blocks as a set.** -/
theorem Sofar.of_mem (h : Sofar c σ lv tb d) (he : ∀ b, b ∈ lv' ↔ b ∈ lv) : Sofar c σ lv' tb d :=
  { h with
    next := next_of_mem h.next fun b ↦ by rw [List.mem_append, List.mem_append, he]
    handed := fun b hb ↦ h.handed b ((he b).mp hb)
    fresh := fun b hb ↦ h.fresh b ((he b).mp hb)
    wOk := fun p hp ↦ h.wOk p (hp.imp id fun ⟨x, hx, hin⟩ ↦
      ⟨x, (List.mem_append.mp hx).elim (List.mem_append_left _)
        (fun hx ↦ List.mem_append_right _ ((he x).mp hx)), hin⟩) }

/-- **A step that leaves the pool alone is a `Next`**: the threads kept (`hthr`), the bytes the pool
reads kept (`hrd`), the runtime given at most the call's blocks (`hown`); the call's blocks and the
table's replaced (`hswap`), each block now one of the old ones or new and off what the pool reads
(`hnew`). -/
theorem Sofar.step_keep (h : Sofar c σ lv tb d) (hthr : SameThreads σ σ') (hla' : LiveApart σ' d')
    (hrd : ∀ q, c.E.reads σ (c.virt d) q → d'.get? q = d.get? q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (hswap : LiveSwap σ σ' (lv ++ tableNew c.tb0 tb) (lv' ++ tableNew c.tb0 tb'))
    (hnew : ∀ b ∈ lv' ++ tableNew c.tb0 tb', b ∈ lv ++ tableNew c.tb0 tb ∨
      (b ∉ σ.live ∧ ∀ q, c.E.reads σ (c.virt d) q → ¬ InRange b.1 b.2 q)) :
    c.E.Next c.threads σ σ' (c.virt d) (c.virt d') (lv ++ tableNew c.tb0 tb)
      (lv' ++ tableNew c.tb0 tb') := by
  refine DispatchEnv.Next.keep h.pool hthr hla' hrd (fun q hq ↦ ?_) (fun q hq ho ↦ ?_)
    hswap (fun b hb hl ↦ (hnew b hb).resolve_right fun hx ↦ hx.1 hl) (fun b hb ↦ (h.next.off b hb).1)
    fun b hb ↦ (hnew b hb).elim (fun hx ↦ (h.next.off b hx).2) And.right
  · rcases hown q hq with h1 | h1 | ⟨r, hr, hin⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl ⟨r, List.mem_append_left _ hr, hin⟩))
  · obtain ⟨h1, -, h3⟩ := h.reads q hq
    rcases hown q ho with h4 | h4 | ⟨r, hr, hin⟩
    · exact h1 h4
    · rw [Option.isNone_iff_eq_none.mp h4] at h3
      cases h3
    · exact h.not_reads hr q hq hin

/-- `next` over such a step. -/
theorem Sofar.next_keep (h : Sofar c σ lv tb d) (hthr : SameThreads σ σ') (hla' : LiveApart σ' d')
    (hrd : ∀ q, c.E.reads σ (c.virt d) q → d'.get? q = d.get? q)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (hswap : LiveSwap σ σ' (lv ++ tableNew c.tb0 tb) (lv' ++ tableNew c.tb0 tb'))
    (hnew : ∀ b ∈ lv' ++ tableNew c.tb0 tb', b ∈ lv ++ tableNew c.tb0 tb ∨
      (b ∉ σ.live ∧ ∀ q, c.E.reads σ (c.virt d) q → ¬ InRange b.1 b.2 q)) :
    c.E.Next c.threads c.σ0 σ' c.m0 (c.virt d') c.bl0 (lv' ++ tableNew c.tb0 tb') :=
  h.next_trans (h.step_keep hthr hla' hrd hown hswap hnew)

/-- The scratch lines are the same after such a step. -/
theorem Sofar.line_iff (h : Sofar c σ lv tb d) (hthr : SameThreads σ σ')
    (hrd : ∀ q, c.E.reads σ (c.virt d) q → d'.get? q = d.get? q) (b : Region) :
    c.E.line σ' (c.virt d') b ↔ c.E.line σ (c.virt d) b :=
  ((c.E.frame σ σ' (c.virt d) (c.virt d') c.threads h.pool hthr hrd).2 b).2

/-- What the pool reads is the same after such a step. -/
theorem Sofar.reads_iff (h : Sofar c σ lv tb d) (hthr : SameThreads σ σ')
    (hrd : ∀ q, c.E.reads σ (c.virt d) q → d'.get? q = d.get? q) (q : BitVec 64) :
    c.E.reads σ' (c.virt d') q ↔ c.E.reads σ (c.virt d) q :=
  ((c.E.frame σ σ' (c.virt d) (c.virt d') c.threads h.pool hthr hrd).1 q).1

end

end ProverX64V3Clmul.Execute.SegRun.Top
