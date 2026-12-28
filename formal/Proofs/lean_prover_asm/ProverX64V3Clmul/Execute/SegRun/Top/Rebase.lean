module

public import ProverX64V3Clmul.Execute.SegRun.Top.Site
import ProverX64V3Clmul.Hints.Words
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# `segments::run`'s invariant across a setup of the pool (x86-64)

`Sofar` compares the runtime with the entry's: the same threads, and the caller's blocks swapped for the call's. A setup of the pool in the call starts
threads and leaves the pool's blocks live, so no `Sofar` from the entry's runtime holds after it. `Ctx.rebase` is the same call from the runtime that has
the pool: the threads named, and the pool's blocks `pn` live. A block of the caller's that the call had given back may be one of `pn`; its bytes count as
the runtime's then. `Sofar.setup`: `Sofar` of the rebased call after the setup.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Pool.FinishCall (inRange_first live_mapped)
open ProverX64V3Clmul.Trace.Append (not_own_of_live)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- **The runtime from which a call has a pool**: `σ` with the threads of `σ1` and the blocks `pn` live; those of the caller's blocks `bl` that are among
`pn` count as the runtime's memory. -/
def rebaseRt (σ σ1 : RtState) (bl pn : List Region) : RtState :=
  { σ with
    own := fun q ↦ σ.own q ∨ ∃ b ∈ bl, b ∈ pn ∧ InRange b.1 b.2 q
    live := σ.live ++ pn
    tls := σ1.tls
    thr := σ1.thr }

/-- **The call from the runtime that has the pool.** -/
def Ctx.rebase [Kraken.Labels] (c : Ctx) (σ1 : RtState) (pn : List Region) : Ctx :=
  { c with
    σ0 := rebaseRt c.σ0 σ1 c.bl0 pn
    bl0 := c.bl0.filter fun b ↦ decide (b ∉ pn) }

/-- **What a setup of the pool in the call does**, memory `d` to `d'`, the runtime from `σ` to `σ'`: it writes the runtime's memory, unmapped bytes, the
call's stack and the setup's statics `W`; it takes no memory of the program and frees nothing; and its new blocks are of the runtime's or unmapped
memory. -/
structure SetupStep [Kraken.Labels] (c : Ctx) (W : BitVec 64 → Prop) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem) : Prop where
  kept : KeptOff σ.own d d'
  same : SameOutside d d' fun q ↦ σ.own q ∨ (d.get? q).isNone ∨ scratch c.m0 (c.S + segRunFrame) q ∨ W q
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  new : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone
  hole : HoleKept (c.virt d) (c.virt d')
  rt : RtAt c.rt σ' d'

end

public section

/-- **`TABLE` has one header.** -/
theorem table_unique [Kraken.Labels] {σ σ' : RtState} {d : DataMem} {t t' : Option GPowHdr} (h : DlogTableAt σ d t) (h' : DlogTableAt σ' d t') : t = t' := by
  have w : ∀ {a : BitVec 64} {x y : BitVec 64}, WordAt d a 8 x.toNat → WordAt d a 8 y.toNat → x = y := fun h1 h2 ↦
    BitVec.eq_of_toNat_eq (h1.2.symm.trans h2.2)
  obtain ⟨-, -, -, -, h⟩ := h
  obtain ⟨-, -, -, -, h'⟩ := h'
  cases t with
  | none =>
    cases t' with
    | none => rfl
    | some g' => exact absurd (h.2.symm.trans h'.1.2) (by decide)
  | some g =>
    cases t' with
    | none => exact absurd (h.1.2.symm.trans h'.2) (by decide)
    | some g' =>
      obtain ⟨-, ⟨⟨a1, a2, -⟩, -, -, ⟨⟨-, a3, -⟩, ⟨-, a4, -⟩, -⟩, ⟨⟨-, a5, -⟩, ⟨-, a6, -⟩, -⟩, -⟩, -⟩ := h
      obtain ⟨-, ⟨⟨b1, b2, -⟩, -, -, ⟨⟨-, b3, -⟩, ⟨-, b4, -⟩, -⟩, ⟨⟨-, b5, -⟩, ⟨-, b6, -⟩, -⟩, -⟩, -⟩ := h'
      obtain ⟨c, s, ⟨i1, i2⟩, ⟨j1, j2⟩⟩ := g
      obtain ⟨c', s', ⟨i1', i2'⟩, ⟨j1', j2'⟩⟩ := g'
      obtain rfl := w a1 b1
      obtain rfl := w a2 b2
      obtain rfl := w a3 b3
      obtain rfl := w a4 b4
      obtain rfl := w a5 b5
      obtain rfl := w a6 b6
      rfl

section
variable [Host] {c : Ctx} {W : BitVec 64 → Prop} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr} {d d' : DataMem} {q : BitVec 64}

omit [Host] in
private theorem none_absurd {x : Option UInt8} (h : x.isSome) (h' : x.isNone) : False := by
  cases x <;> simp_all

/-- What was unmapped in the call was unmapped at its entry, or was the runtime's or the caller's blocks' there. -/
theorem Sofar.none (so : Sofar c σ lv tb d) (hq : (d.get? q).isNone) : c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q := by
  by_cases h1 : c.σ0.own q ∨ InRegions c.bl0 q
  · exact h1.imp_right .inr
  · refine .inr (.inl ?_)
    cases e : c.m0.dmem.get? q with
    | none => rfl
    | some _ => exact (none_absurd (so.kept q h1 (by rw [e]; rfl)) hq).elim

/-- What the runtime had, or was unmapped, was so at the entry, or one of the caller's blocks. -/
theorem Sofar.free_src (so : Sofar c σ lv tb d) (hq : σ.own q ∨ (d.get? q).isNone) : c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q :=
  hq.elim (so.own q) so.none

omit [Host] in
/-- The caller's blocks, in the rebased call. -/
theorem rebase_bl [Kraken.Labels] {c : Ctx} {σ' : RtState} {pn : List Region} (hq : InRegions c.bl0 q) :
    (c.rebase σ' pn).σ0.own q ∨ InRegions (c.rebase σ' pn).bl0 q := by
  obtain ⟨b, hb, hin⟩ := hq
  by_cases hp : b ∈ pn
  · exact .inl (.inr ⟨b, hb, hp, hin⟩)
  · exact .inr ⟨b, List.mem_filter.2 ⟨hb, by simpa using hp⟩, hin⟩

omit [Host] in
theorem rebase_bl0 [Kraken.Labels] {c : Ctx} {σ' : RtState} {pn : List Region} {b : Region} (hb : b ∈ (c.rebase σ' pn).bl0) : b ∈ c.bl0 ∧ b ∉ pn := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hb
  exact ⟨h1, by simpa using h2⟩

/-- **`Sofar` after a setup of the pool in the call**, of the rebased call, for the blocks `pn` that the setup leaves live. `hW`: the setup's statics are
among what the pool's environment writes; `off`: and none of `TABLE`'s bytes, of what the environment reads, and of the call's read-only bytes. -/
theorem Sofar.setup (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ' d') (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hW : ∀ q, W q → c.E.writes c.m0 q)
    (off : ∀ q, W q → ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q) (hts : ∀ q, TableMem tb q → ¬ scratchRet c.m0 (c.S + segRunFrame) q)
    (hO : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2) (hok : c.E.Ok σ' (c.virt d') c.threads) :
    ∃ pn, (∀ b ∈ pn, b ∈ σ'.live ∧ b ∉ σ.live) ∧ Sofar (c.rebase σ' pn) σ' lv tb d' := by
  let pn := σ'.live.filter fun b ↦ decide (b ∉ σ.live)
  have hpn : ∀ {b}, b ∈ pn ↔ b ∈ σ'.live ∧ b ∉ σ.live := fun {b} ↦ by simp [pn]
  refine ⟨pn, fun b hb ↦ hpn.1 hb, ?_⟩
  -- the entry's sources, seen from the rebased call
  have src : ∀ {q}, c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q →
      (c.rebase σ' pn).σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions (c.rebase σ' pn).bl0 q := fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl (.inl hq)
    · exact .inr (.inl hq)
    · exact (rebase_bl hq).imp_right .inr
  -- a mapped byte of the program's stays so
  have stay : ∀ {q}, ¬ σ.own q → (d.get? q).isSome → ¬ σ'.own q ∧ (d'.get? q).isSome := fun h1 h2 ↦
    ⟨fun ho ↦ (H.own _ ho).elim h1 (none_absurd h2), H.kept _ h1 h2⟩
  have sm : ∀ {q}, ¬ σ.own q → (d.get? q).isSome → ¬ scratchRet c.m0 (c.S + segRunFrame) q → ¬ W q → d'.get? q = d.get? q := fun h1 h2 h3 h4 ↦
    H.same _ fun h ↦ h.elim h1 fun h ↦ h.elim (none_absurd h2) fun h ↦ h.elim (fun h ↦ h3 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) h4
  have rds : ∀ q, c.E.reads (c.virt d) q → (c.virt d').dmem.get? q = (c.virt d).dmem.get? q := fun q hq ↦
    have h := so.reads q hq
    sm h.1 h.2.2 h.2.1 fun hw ↦ (off q hw).2.1 hq
  have rf : ∀ {q}, c.E.reads (c.virt d') q ↔ c.E.reads (c.virt d) q := fun {q} ↦ c.E.reads_frame _ _ rds q
  have tbl : DlogTableAt σ d tb ∧ TableStep c.tb0 tb ∧ ∀ hb, tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2 := so.table _ hT
  have tbB : ∀ q, TableMem tb q → ¬ σ.own q ∧ (d.get? q).isSome := fun q hq ↦ by
    obtain ⟨⟨hm, hn, ho, -, hw⟩, -⟩ := tbl
    rcases hq with hq | ⟨g, rfl, b, hb, hq⟩
    · exact ⟨ho q ⟨_, List.mem_singleton_self _, hq⟩, BarFix.mapped hm hq⟩
    · have hb := (hw.2.2.2.1 b hb).1
      exact ⟨not_own_of_live so.apart hb hq, live_mapped so.apart hb hq⟩
  have stkM : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q → ¬ σ.own q ∧ (d.get? q).isSome := fun q hq ↦
    ⟨so.rtPre.2.2.2.1 q hq, BarFix.mapped so.rtPre.1.2.2 hq⟩
  have newB : ∀ b ∈ σ'.live, b ∉ σ.live → 0 < b.2 ∧ NoWrap b.1 b.2 := fun b hb _ ↦ ⟨(H.rt.2.1.2.2 b hb).2.2.2.2.1, (H.rt.2.1.2.2 b hb).2.1⟩
  have lvl : ∀ b ∈ lv, b ∉ pn := fun b hb hp ↦ (hpn.1 hp).2 (so.live_of_lv hb)
  exact
    { inv := H.rt.1
      apart := H.rt.2.1
      same := fun q hq ↦ by
        have hq : ¬ ((c.rebase σ' pn).σ0.own q ∨ scratch c.m0 (c.S + segRunFrame) q ∨ (WalkMem.WalkW c.m0 (c.rebase σ' pn).bl0 q ∨ c.E.writes c.m0 q) ∨
          TableMem tb q ∨ (c.m0.dmem.get? q).isNone) := hq
        have nf : ¬ (c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q) := fun h ↦ (src h).elim (fun h ↦ hq (.inl h)) fun h ↦
          h.elim (fun h ↦ hq (.inr (.inr (.inr (.inr h))))) fun ⟨b, hb, hin⟩ ↦ hq (.inr (.inr (.inl (.inl ⟨b, List.mem_append_right _ hb, hin⟩))))
        refine (H.same q fun h ↦ ?_).trans (so.same q fun h ↦ ?_)
        · rcases h with h | h | h | h
          · exact nf (so.own q h)
          · exact nf (so.none h)
          · exact hq (.inr (.inl h))
          · exact hq (.inr (.inr (.inl (.inr (hW q h)))))
        · rcases h with h | h | (⟨b, hb, h⟩ | h) | h | h
          · exact nf (.inl h)
          · exact hq (.inr (.inl h))
          · rcases List.mem_append.1 hb with hb | hb
            · exact hq (.inr (.inr (.inl (.inl ⟨b, List.mem_append_left _ hb, h⟩))))
            · exact nf (.inr (.inr ⟨b, hb, h⟩))
          · exact hq (.inr (.inr (.inl (.inr h))))
          · exact hq (.inr (.inr (.inr (.inl h))))
          · exact nf (.inr (.inl h))
      kept := fun q hq hm ↦ by
        have h1 : ¬ (c.σ0.own q ∨ InRegions c.bl0 q) := fun h ↦ hq (h.elim (fun h ↦ .inl (.inl h)) rebase_bl)
        have h2 := so.kept q h1 hm
        exact H.kept q (fun ho ↦ (so.own q ho).elim (fun h ↦ h1 (.inl h)) fun h ↦ h.elim (none_absurd hm) fun h ↦ h1 (.inr h)) h2
      threads := ⟨rfl, rfl⟩
      own := fun q hq ↦ src (so.free_src (H.own q hq))
      got := H.rt.2.2
      swap :=
        { keeps := fun b h1 h2 ↦ by
            by_cases hp : b ∈ pn
            · exact (hpn.1 hp).1
            · exact H.live b (so.swap.keeps b ((List.mem_append.1 h1).resolve_right hp) fun h ↦ h2 (List.mem_filter.2 ⟨h, by simpa using hp⟩))
          named := fun b h ↦ H.live b (so.swap.named b h)
          live := fun b hb ↦ by
            by_cases hl : b ∈ σ.live
            · exact (so.swap.live b hl).imp (List.mem_append_left _) fun h i hi ↦ src (h i hi)
            · exact .inl (List.mem_append_right _ (hpn.2 ⟨hb, hl⟩)) }
      handed := fun b hb ↦ by
        rcases so.handed b hb with h | ⟨h1, h2, h3⟩
        · exact .inl (List.mem_filter.2 ⟨h, by simpa using lvl b hb⟩)
        · refine .inr ⟨fun i hi ↦ ?_, h2, fun i hi ↦ ?_⟩
          · obtain ⟨-, k2, -⟩ := h3 i hi
            exact (stay k2 (h1 i hi)).2
          · obtain ⟨k1, k2, k3⟩ := h3 i hi
            exact ⟨src k1, (stay k2 (h1 i hi)).1, k3⟩
      table := fun t ht ↦ by
        obtain rfl := table_unique hT ht
        refine ⟨?_, tbl.2⟩
        have h := DlogTableAt.of_agree tbl.1 fun q hq ↦ sm (tbB q hq).1 (tbB q hq).2 (hts q hq) fun hw ↦ (off q hw).1 hq
        obtain ⟨a1, a2, a3, a4, a5⟩ := h
        refine ⟨a1, a2, fun q ⟨r, hr, hq⟩ ↦ ?_, a4, ?_⟩
        · rw [List.mem_singleton.1 hr] at hq
          exact (stay (tbB q (.inl hq)).1 (tbB q (.inl hq)).2).1
        · cases tb with
          | none => exact a5
          | some g => exact ⟨a5.1, a5.2.1, a5.2.2.1, fun b hb ↦ ⟨H.live b (a5.2.2.2.1 b hb).1, (a5.2.2.2.1 b hb).2⟩, a5.2.2.2.2⟩
      hole := fun q h1 h2 ↦ H.hole q h1 (so.hole q h1 h2)
      pool := hok
      stackLive := so.stackLive.of_new (R := fun q ↦ σ.own q ∨ (d.get? q).isNone) (Nat.succ_pos _) so.stack_noWrap
        (fun i hi h ↦ h.elim (stkM _ (inRange_ofLt hi)).1 (none_absurd (stkM _ (inRange_ofLt hi)).2))
        fun b hb hn ↦ ⟨(newB b hb hn).1, (newB b hb hn).2, fun i hi ↦ H.new b hb hn _ (inRange_ofLt hi)⟩
      rtPre := ⟨⟨so.rtPre.1.1, so.rtPre.1.2.1, fun i hi ↦ (stay (stkM _ (inRange_ofLt hi)).1 (stkM _ (inRange_ofLt hi)).2).2⟩, H.rt.1, H.rt.2.1,
        fun q hq ↦ (stay (stkM q hq).1 (stkM q hq).2).1, H.rt.2.2, so.rtPre.2.2.2.2.2⟩
      fresh := fun b hb ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := so.fresh b hb
        refine ⟨fun hn h' ↦ ?_, fun hn ↦ h2 (c.E.needs_frame _ _ b rds hn), h3, fun q hq ↦ h4 q (rf.1 hq)⟩
        rcases List.mem_append.1 h' with h' | h'
        · exact h1 (fun h ↦ hn (List.mem_filter.2 ⟨h, by simpa using lvl b hb⟩)) h'
        · exact lvl b hb h'
      objsOff := so.objsOff
      objsLive := fun r hr b hb ↦ by
        by_cases hl : b ∈ σ.live
        · exact so.objsLive r hr b hl
        · refine Fragment.apart_of_disjoint (hO r hr).1 (newB b hb hl).1 (hO r hr).2 (newB b hb hl).2 fun q hq hin ↦ ?_
          have h := so.wOk q (.inr ⟨r, List.mem_append_left _ hr, hq⟩)
          exact (H.new b hb hl q hin).elim h.1 (none_absurd h.2.2.2.2)
      reads := fun q hq ↦ by
        obtain ⟨h1, h2, h3⟩ := so.reads q (rf.1 hq)
        exact ⟨(stay h1 h3).1, h2, (stay h1 h3).2⟩
      wOk := fun q hq ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := so.wOk q hq
        exact ⟨(stay h1 h5).1, h2, fun h ↦ h3 (rf.1 h), h4, (stay h1 h5).2⟩
      tabReads := fun q hq ↦ so.tabReads q (rf.1 hq)
      tabSrc := fun b hb i hi ↦ src (so.tabSrc b hb i hi)
      image := fun q hq ↦ by
        obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := so.image q hq
        have nb : ¬ InRegions c.bl0 q := fun ⟨b, hb, hin⟩ ↦ h4 ⟨b, List.mem_append_right _ hb, hin⟩
        have nf : ¬ (c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q) := fun h ↦ h.elim h1 fun h ↦ h.elim (none_absurd h2) nb
        have hm : (d.get? q).isSome := by rw [h6]; exact h2
        refine ⟨⟨fun h ↦ h.elim h1 fun ⟨b, hb, _, hin⟩ ↦ nb ⟨b, hb, hin⟩, h2, h3, fun ⟨b, hb, hin⟩ ↦ h4 ⟨b, ?_, hin⟩⟩, h5,
          (sm (fun h ↦ nf (so.own q h)) hm h3 fun hw ↦ (off q hw).2.2 hq).trans h6⟩
        exact (List.mem_append.1 hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (rebase_bl0 hb).1
      dispOff := ⟨fun q hq hw ↦ so.dispOff.1 q hq (c.E.writes_frame _ _ rds q hw), fun q hq hr ↦ so.dispOff.2 q hq (rf.1 hr)⟩ }

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Sofar.setup
