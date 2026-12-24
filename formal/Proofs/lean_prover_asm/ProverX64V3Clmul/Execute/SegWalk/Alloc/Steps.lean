module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Arith
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue

/-!
# `walk::<Segment>`'s allocation path (x86-64): the machine stepped along the cuts from `chk2`

From `chk2` (4258) to `join2` (4328) the path writes, beside the frame's `next_free'` (`1092`),
only the segment's `used` (`248`) and its abandoned flag (`264`), and calls the cache's insert.
Its cuts carry the machine stepped from the entry as `PutKit.Stepped` over the piece `px c`, its
frame range `frA` (`PS`):

- `held_sc`: the machine where memory changed on its footprint only in `used` and the flag;
- `inLim_cases`, `notIn_seg`: what a walk's writes over the frame's `next_free'` and the segment's
  ranges are;
- `write_step`: `Stepped` across such writes;
- `stepped_W`: `Stepped`'s step is one of the handler's (`c.W`);
- `stepped0`: at a cut whose memory is the entry's, the machine itself.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open LeanVM.Parameters (ofK)

@[expose] public section

/-- The path as a `put` piece's context: the handler's context at the path's entry. -/
abbrev px (c : HCtx) : PutKit.PCtx := ⟨c, 0, ofK 1, []⟩

/-- The frame range the path writes from `join1` on: `next_free'` at `1092(%rsp)`. -/
def frA : List (Nat × Nat) := [(1092, 4)]

/-- **At a cut from `chk2` on**: the ghosts, the direction flag, the machine stepped from the entry
to `s'`. -/
def PS [Kraken.Labels] (c : HCtx) (ptr size nf : Nat) (s' : SegMem GPow) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Gh c ptr size nf g ∧ d.df = false ∧ PutKit.Stepped (px c) frA s' (fun _ ↦ True) d

end

public section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The machine where memory changed on its footprint only in `used` and the flag**, which hold
the new machine's; the rest of the segment alike. -/
theorem held_sc (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') (hmem : s'.mem = s.mem)
    (hb : SameBody s.seg s'.seg) (hc : s'.seg.counts = s.seg.counts)
    (hn : s'.seg.nbump = s.seg.nbump) {Y : BitVec 64 → Prop} (hw : SameOutside d d' Y)
    (hY : ∀ p, Y p → Foot sa h s pg pgt ga n gh tb p →
      InRange (sa + 248#64) 8 p ∨ InRange (sa + 264#64) 1 p)
    (hu : WordAt d' (sa + 248#64) 8 s'.seg.used)
    (hab : WordAt d' (sa + 264#64) 1 (if s'.seg.abandoned then 1 else 0)) :
    SegHeld σ d' sa h s' pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 248#64) 8 p →
      ¬ InRange (sa + 264#64) 1 p → d'.get? p = d.get? p := fun p hf h1 h2 ↦
    hw p fun hy ↦ (hY p hy hf).elim h1 h2
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 248 ∨ 256 ≤ o) → (o + k ≤ 264 ∨ 265 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' h1 h2 ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨_, List.mem_cons_self, inRange_of_off hnwS hk' hp⟩)
      (not_both_off hnwS (o := o) (o' := 248) (k' := 8) hk' (by decide) (by omega) hp)
      (not_both_off hnwS (o := o) (o' := 264) (k' := 1) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  refine H.scalars hk (fun p hf hp ↦ hag p hf (fun h' ↦ hp ?_) (fun h' ↦ hp ?_)) hmem hb
    ⟨hu, by rw [hb.parLo]; exact WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)
      (by decide)),
      by rw [hc]; exact WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide) (by decide)),
      hab,
      by rw [hn]; exact WordAt.of_agree sc.nbump (hout 265 1 (by decide) (by decide) (by decide))⟩
  · rw [show sa + 248#64 = (sa + 248#64) + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm] at h'
    exact inRange_of_off hnw (by decide) h'
  · rw [show sa + 264#64 = (sa + 248#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl] at h'
    exact inRange_of_off hnw (by decide) h'

end

public section

variable [Host] {k : Nat} {c : HCtx} {ptr size nf : Nat}

/-- **A walk's write in the frame's `next_free'` or a range of the segment**, at a cut whose regions
0 and 1 are the frame and the segment. -/
theorem inLim_cases (H : HFrame c) {E : Env}
    (h0 : E.regions[0]? = some (c.R - 8#64, frameBytes)) (h1 : E.regions[1]? = some (c.sa, 272))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q = (0, 1100, 1104) ∨ (q.1 = 1 ∧ q.2.2 ≤ 272))
    {p : BitVec 64} (hp : InLim E lim p) :
    (InRange (c.R + BitVec.ofNat 64 1092) 4 p ∧ InRange (frameReg c.R).1 (frameReg c.R).2 p) ∨
      ∃ q ∈ lim, q.1 = 1 ∧ InRange (c.sa + BitVec.ofNat 64 q.2.1) (q.2.2 - q.2.1) p ∧
        InRange c.sa segBytes p := by
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  rcases hl q hq with rfl | ⟨hq1, hq2⟩
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (PutKit.lim0_in (X := px c) (lo := 1100) (hi := 1104) H (by decide) (by decide) hlo hhi)
  · rw [hq1, h1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr ⟨q, hq, hq1, PutKit.lim1_in (X := px c) H hq2 hlo hhi⟩

/-- **Bytes of the segment no write covers**: the `k` bytes at its offset `o`, apart from the
writes' segment ranges. -/
theorem notIn_seg (H : HFrame c) {E : Env}
    (h0 : E.regions[0]? = some (c.R - 8#64, frameBytes)) (h1 : E.regions[1]? = some (c.sa, 272))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q = (0, 1100, 1104) ∨ (q.1 = 1 ∧ q.2.2 ≤ 272))
    {o k : Nat} (hok : o + k ≤ 272) (hd : ∀ q ∈ lim, q.1 = 1 → q.2.2 ≤ o ∨ o + k ≤ q.2.1) :
    ∀ i < k, ¬ InLim E lim (c.sa + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hp
  have hnwS : NoWrap c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hin : InRange (c.sa + BitVec.ofNat 64 o) k (c.sa + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    inRange_of_lt _ hi
  rcases inLim_cases H h0 h1 hl hp with ⟨-, hF⟩ | ⟨q, hq, hq1, hr, -⟩
  · exact not_inRange_of_apart' H.frame.noWrap hnwS (H.frame.seg _ List.mem_cons_self) hF
      (inRange_of_off hnwS (by simp only [segBytes]; omega) hin)
  · have hq2 : q.2.2 ≤ 272 := by
      rcases hl q hq with rfl | ⟨-, h⟩
      · cases hq1
      · exact h
    by_cases h0' : q.2.2 - q.2.1 = 0
    · rw [h0'] at hr; unfold InRange at hr; omega
    · exact not_both_off hnwS (o := o) (k := k) (o' := q.2.1) (k' := q.2.2 - q.2.1)
        (by simp only [segBytes]; omega) (by simp only [segBytes]; omega)
        (by rcases hd q hq hq1 with h | h <;> omega) hin hr

/-- **`Stepped` across a walk's writes** in the frame's `next_free'`, the segment's `used` and its
flag, to a machine alike but for `used` and the flag, which memory holds. -/
theorem write_step (H : HFrame c) {E : Env}
    (h0 : E.regions[0]? = some (c.R - 8#64, frameBytes)) (h1 : E.regions[1]? = some (c.sa, 272))
    {s s' : SegMem GPow} {d d' : MachineData}
    (hst : PutKit.Stepped (px c) frA s (fun _ ↦ True) d) (hr : rspOf d = c.R)
    (hk : Kept d.dmem d'.dmem) {lim : List (Nat × Nat × Nat)}
    (hw : SameOutside d.dmem d'.dmem (InLim E lim))
    (hl : ∀ q ∈ lim, q = (0, 1100, 1104) ∨ q = (1, 248, 256) ∨ q = (1, 264, 265))
    (hmem : s'.mem = s.mem) (hb : SameBody s.seg s'.seg) (hc : s'.seg.counts = s.seg.counts)
    (hn : s'.seg.nbump = s.seg.nbump) (ho : s.seg.own = c.s.seg.own)
    (hu : WordAt d'.dmem (c.sa + 248#64) 8 s'.seg.used ∨
      ((1, 248, 256) ∉ lim ∧ s'.seg.used = s.seg.used))
    (hab : WordAt d'.dmem (c.sa + 264#64) 1 (if s'.seg.abandoned then 1 else 0) ∨
      ((1, 264, 265) ∉ lim ∧ s'.seg.abandoned = s.seg.abandoned)) :
    PutKit.Stepped (px c) frA s' (fun _ ↦ True) d' := by
  have hl' : ∀ q ∈ lim, q = (0, 1100, 1104) ∨ (q.1 = 1 ∧ q.2.2 ≤ 272) := fun q hq ↦ by
    rcases hl q hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨rfl, by decide⟩
    · exact .inr ⟨rfl, by decide⟩
  -- A segment byte a write covers is `used`'s or the flag's.
  have hsegY : ∀ q ∈ lim, q.1 = 1 → ∀ p, InRange (c.sa + BitVec.ofNat 64 q.2.1) (q.2.2 - q.2.1) p →
      InRange (c.sa + 248#64) 8 p ∨ InRange (c.sa + 264#64) 1 p := fun q hq hq1 p hp ↦ by
    rcases hl q hq with rfl | rfl | rfl
    · cases hq1
    · exact .inl hp
    · exact .inr hp
  -- The words kept where no write covers them.
  have hkeep : ∀ {o j v : Nat}, o + j ≤ 272 → (∀ q ∈ lim, q.1 = 1 → q.2.2 ≤ o ∨ o + j ≤ q.2.1) →
      WordAt d.dmem (c.sa + BitVec.ofNat 64 o) j v → WordAt d'.dmem (c.sa + BitVec.ofNat 64 o) j v :=
    fun hoj hd hv ↦ hv.of_agree fun i hi ↦ hw _ (notIn_seg H h0 h1 hl' hoj hd i hi)
  refine PutKit.stepped_write (X := px c) H hst hr hk hw (fun p hp ↦ ?_)
    (fun σ2 h2 tb2 hs _ ↦ ⟨held_sc hs.held hk hmem hb hc hn hw (fun p hp hf ↦ ?_) ?_ ?_, trivial⟩)
    (by rw [hmem]) ho
  · rcases inLim_cases H h0 h1 hl' hp with ⟨hR, hF⟩ | ⟨q, -, -, -, hS⟩
    · exact ⟨.inr hF, fun _ ↦ .inr (.inr ⟨_, List.mem_singleton_self _, hR⟩)⟩
    · exact ⟨.inl hS, fun hF ↦ absurd hS (not_inRange_of_apart' H.frame.noWrap
        (H.on.held.disj.1 _ List.mem_cons_self) (H.frame.seg _ List.mem_cons_self) hF)⟩
  · rcases inLim_cases H h0 h1 hl' hp with ⟨-, hF⟩ | ⟨q, hq, hq1, hR, -⟩
    · exact absurd hf (PutKit.frame_not_foot (X := px c) H hs hF)
    · exact hsegY q hq hq1 p hR
  · rcases hu with hu | ⟨hnot, he⟩
    · exact hu
    · rw [he]
      refine hkeep (o := 248) (by decide) (fun q hq hq1 ↦ ?_) (Scalars.of_full hs.held.full).used
      rcases hl q hq with rfl | rfl | rfl
      · cases hq1
      · exact absurd hq hnot
      · exact .inr (by decide)
  · rcases hab with hab | ⟨hnot, he⟩
    · exact hab
    · rw [he]
      refine hkeep (o := 264) (by decide) (fun q hq hq1 ↦ ?_) (Scalars.of_full hs.held.full).abandoned
      rcases hl q hq with rfl | rfl | rfl
      · cases hq1
      · exact .inl (by decide)
      · exact absurd hq hnot

/-- **`Stepped`'s step is one of the handler's**: its writes are the handler's (`c.W`). -/
theorem stepped_W (H : HFrame c) {s' : SegMem GPow} {d : MachineData}
    (hst : PutKit.Stepped (px c) frA s' (fun _ ↦ True) d) :
    ∃ σ1 h1 tb1, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1
      s' tb1 c.m0 d := by
  obtain ⟨σ1, h1, tb1, hs, -⟩ := hst
  have hfr : PutKit.FrIn (px c) frA :=
    PutKit.frIn_of H fun q hq ↦ by rw [List.mem_singleton.1 hq]; decide
  refine ⟨σ1, h1, tb1, hs.mono fun p hp ↦ ?_⟩
  rcases hp with hp | hp | ⟨q, hq, hp⟩
  · exact .inl hp
  · exact .inr (PutKit.slot_frame (X := px c) H hp)
  · exact .inr (hfr q hq p hp)

/-- **The machine itself**, at memory reading as the entry's. -/
theorem stepped0 (H : HFrame c) {d : MachineData} (hsame : ∀ p, d.dmem.get? p = c.m0.dmem.get? p) :
    PutKit.Stepped (px c) frA c.s (fun _ ↦ True) d :=
  PutKit.stepped_write (X := px c) (Y := fun _ ↦ False) H (PutKit.stepped_refl H) H.rsp
    (fun p hp ↦ by rw [hsame]; exact hp) (fun p _ ↦ hsame p) (fun _ h ↦ h.elim)
    (fun σ2 h2 tb2 hs _ ↦ ⟨hs.held.agree (fun p hp ↦ by rw [hsame]; exact hp)
      fun p _ ↦ hsame p, trivial⟩) rfl rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
