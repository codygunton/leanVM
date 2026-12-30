module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Model.Segments.WalkFp
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreBack
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCall
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.WalkMem.LanesForm

/-!
# `segments::run` (x86-64): the return of `walk::<Mem>`

`walk_back`: at a call of `walk::<Mem>` from the serial part (`CallAt`), under `segments::run`'s
precondition with the call's memory, `walk::<Mem>`'s postcondition gives `Sofar` and `Back`; where
the walk returns `Ok(b)`, the result's words and `segments::run`'s precondition at the walk's state
with its steps appended; where it fails, the error in the result's slot and what the walk left of the
objects.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt tableNew)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

@[expose] public section

/-- **An empty links' table's control group**: sixteen `EMPTY` bytes, off the result, the `Mem` and
the blocks `nb`. What holds of the `Mem` stays true where only these bytes are kept. -/
def GroupOff [Kraken.Labels] (c : Ctx) (nb : List Region) (d : DataMem) : Prop :=
  ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat → WordAt d (c.ma + 704#64) 8 0 →
    NoWrap ctrl 16 ∧ BytesAt d ctrl (List.replicate 16 0xFF) ∧
      ∀ r ∈ (c.res, walkResBytes) :: (c.ma, memBytes) :: nb, Apart ctrl 16 r.1 r.2

/-- **After `walk::<Mem>` from `x`** (its call at `m`, its return at `m'`): the blocks and `TABLE`
swapped (`Back`), and by the model's walk to `stop`: `Ok(b)` in the result's slot with
`segments::run`'s precondition at the state it ends in, or an error there, the run's parts taken, the
`Mem` and the steps' `Vec` still owning their blocks. -/
structure Walked [Host] [LanesPin] (c : Ctx) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (stop : ProverAsm.Model.Execute.Stop) (σ σ' : RtState) (bl own nb : List Region)
    (tb tb' : Option GPowHdr) (m m' : MachineData) : Prop where
  back : Back c σ σ' bl own own nb tb tb' m.dmem m'.dmem
  df : m'.df = false
  /-- The pool's state, once the frame's word `64` is known to stay. -/
  pool : PoolAt c σ tb (bl ++ own) m.dmem → WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat →
    PoolAt c σ' tb' (own ++ nb) m'.dmem
  /-- The walk may give back blocks of `bl` and `TABLE`'s (`RtPostRel`). -/
  rt : RtPostRel c.rt (c.S + walkFrame) σ σ' (fun p ↦ WalkMem.WalkW m bl p ∨ TableMem tb' p) (InRegions bl) m m'
  res : match (ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1) with
    | .ok (b, y) =>
        WordAt m'.dmem (Ctx.R c + 1024#64) 8 (2 ^ 64 - 1) ∧
        WordAt m'.dmem (Ctx.R c + 1024#64 + 8#64) 1 (if b then 1 else 0) ∧
        SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads y
          (es ++ walkEmits c.plan c.prog stop x.2.2 x.1 x.2.1) nb tb' (c.virt m'.dmem)
    | .error e => ∃ bl' eb, nb = bl' ++ eb ∧ ErrAt m'.dmem (Ctx.R c + 1024#64) eb ∧
        ErrIs m'.dmem (Ctx.R c + 1024#64) e ∧ RunTaken m'.dmem c.ra ∧ GroupOff c nb m'.dmem ∧
        ∃ (hm : MemHdrs) (y : ProverAsm.Model.Execute.Mem GPow) (hk : VecHdr) (n : Nat),
          MemFullAt m'.dmem c.ma hm y ∧ VecHdrAt m'.dmem c.la hk n ∧
          bl' = hm.blocks y ++ hk.block lanesBytes
  /-- With `LanesPin.on`: after an error the steps' `Vec` has an aligned pointer, not null. -/
  lanes : LanesPin.on → LanesOnErr m'.dmem (Ctx.R c + 1024#64) c.la
  /-- After an error, an empty links' table's control group is static memory, in no live block. -/
  group : ∀ e, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e → ∀ ctrl : BitVec 64,
    WordAt m'.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt m'.dmem (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q →
      Safe c σ' m'.dmem q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q

end

public section

variable [Host] {c : Ctx} {σ : RtState} {bl own : List Region} {tb : Option GPowHdr}
  {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {stop : ProverAsm.Model.Execute.Stop} {m m' : MachineData}

/-- **The control group after a call that kept it** (`LinksKept`): it is static memory. -/
theorem Back.groupOff {σ' : RtState} {own' nb : List Region} {tb' : Option GPowHdr} {d d' : DataMem}
    (hB : Back c σ σ' bl own own' nb tb tb' d d')
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hl : LinksKept c.ma d d') : GroupOff c nb d' := fun ctrl h1 h2 ↦ by
  obtain ⟨w1, w2⟩ := hl ctrl h1 h2
  obtain ⟨a1, a2, -, -, a5⟩ := h.empty.1 ctrl w1 w2
  have hs : ∀ {q}, InRange ctrl 16 q → St c σ bl tb d q := fun hq ↦
    group_static hB.before h w1 w2 hq
  refine ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦
    (hB.static (hs (ProverX64V3Clmul.Hints.inRange_off0 (by simpa using hi)))).1, fun r hr ↦ ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact a5 (c.res, walkResBytes) (List.mem_append_left _ List.mem_cons_self)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact a5 (c.ma, memBytes)
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact apart_of_inRange (by decide)
      (hB.after.apart.2.2 r (hB.after.live_of_lv (List.mem_append_right _ hr))).2.2.2.2.1
      fun q q1 q2 ↦ hB.not_new (hs q1) (List.mem_append_left _ hr) q2

/-- **The return of `walk::<Mem>`**, from its postcondition. -/
theorem walk_back [LanesPin] (hpre : EntryPre c) (hL : Layout c) (hc : CallAt c m) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt m.dmem))
    (hso : Sofar c σ (bl ++ own) tb m.dmem) (hown : ∀ b ∈ own, b ∉ bl)
    (hpost : WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl m m') (hlan : LanesPin.on → LanesOnErr m'.dmem (reg m .rdi) (reg m .r8)) :
    ∃ σ' nb tb', Walked c x es stop σ σ' bl own nb tb tb' m m' := by
  obtain ⟨⟨σ', bl', eb, tn, tb', hrt, hdf, hgift, hswap, hdisj, hsrc, htab, hres⟩, hhole⟩ := hpost
  obtain ⟨ht', hstep, rfl, -⟩ := htab tb h.table.1
  have hn : Nums c := Nums.of_stackOk h.rt.1
  have hscR : ∀ p, scratchRet m (c.S + walkFrame) p →
      scratchRet c.m0 (c.S + segRunFrame) p := fun p hp ↦ hn.inStack_of_callee hc.rsp hp
  have hsc : ∀ p, scratch m (c.S + walkFrame) p → scratch c.m0 (c.S + segRunFrame) p :=
    fun p hp ↦ scratch_callee hc.rsp hp
  have hG : ∀ p, WalkMem.WalkW m bl p ∨ TableMem tb' p →
      Wable c (bl ++ own) p ∨ TableMem tb' p := fun p hp ↦ hp.imp_left fun hw ↦ by
    rcases walkW_split hc hw with h1 | ⟨r, hr, hin⟩
    · refine .inl ?_
      rw [hn.inRange_R (o := 1024) (n := walkResBytes) (by decide) (by decide)] at h1
      have hb := hn.base_toNat
      have hl := hn.le
      have ht := hn.top
      have hf := segRunFrame_eq
      have hr : walkResBytes = 104 := rfl
      have hnw : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat +
          (c.S + segRunFrame) ≤ 2 ^ 64 := by
        rw [hb, Nat.sub_add_cancel hl]
        exact Nat.le_trans (Nat.le_add_right _ 8) ht
      unfold scratch
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, hb, Nat.sub_add_cancel hl]
      clear hnw ht hb
      have hw : walkFrame = 2688 := rfl
      omega
    · refine .inr ⟨r, ?_, hin⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_append_left _ hr)
  have hsrc' : ∀ b ∈ bl' ++ eb ++ tableNew tb tb', b ∈ bl ∨
      ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p := fun b hb ↦
    (hsrc b hb).imp_right fun hh p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
      exact (hh.2.2 i hi).1
  have hso' : Sofar c σ' (own ++ (bl' ++ eb)) tb' m'.dmem :=
    hso.swapT hL rfl hscR hsc hG htb0 hown hstep ht' hso.tabReads hrt hgift hhole hdisj hsrc hswap
  have hB : Back c σ σ' bl own own (bl' ++ eb) tb tb' m.dmem m'.dmem :=
    { before := hso
      after := hso'
      kept := hrt.1.2
      thr := hrt.2.2.2.2.2.2
      same := fun p hg hs hw ht ↦ hrt.2.2.2.1 p fun hR ↦ by
        rcases hR with hR | hR | (hR | hR) | hR
        · exact hg.1 hR
        · exact hs (hscR p (scratchRet_of_scratch hR))
        · rcases walkW_split hc hR with h1 | h1
          · exact hs (hn.inStack_of_R (by decide) (by decide) h1)
          · exact hw h1
        · exact ht hR
        · exact isSome_isNone hg.2 hR
      gift := hgift
      step := hstep
      table := ht'
      src := hsrc'
      live := fun b hb ↦ ((hswap b).1 hb).imp_right .inl
      disj := hdisj }
  rw [hc.rdi, hc.rdx, hc.rcx, hc.r8] at hres
  rw [hc.rdi, hc.r8] at hlan
  have hlk : LinksKept c.ma m.dmem m'.dmem := by
    revert hres
    cases ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 with
    | error e => exact fun ⟨_, _, _, h, _⟩ ↦ h
    | ok y => exact fun ⟨_, _, _, _, h, _⟩ ↦ h
  have hgrp : ∀ e, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e → ∀ ctrl : BitVec 64,
      WordAt m'.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt m'.dmem (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q →
        Safe c σ' m'.dmem q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun e he ctrl h1 h2 q hq ↦ by
    rw [he] at hres
    obtain ⟨-, -, -, hl, -⟩ := hres
    obtain ⟨w1, w2⟩ := hl ctrl h1 h2
    obtain ⟨-, s2, s3⟩ := hB.static (group_static hB.before h w1 w2 hq)
    exact ⟨⟨s2.1, s2.2.1⟩, fun b hb hin ↦ ProverAsm.Commit.X64.not_inRange_of_apart'
      ((h.emptyLive ctrl w1 w2).2.2.2.2 b (s3 b hb hin).1) (h.empty.1 ctrl w1 w2).1
      (hso.apart.2.2 b (s3 b hb hin).1).2.1 hq hin⟩
  refine ⟨σ', bl' ++ eb, tb', hB, hdf, fun hP hw ↦
    hP.swapT hL hso hso' hsc hG hstep hrt hgift hsrc hswap hw hlk, hrt, ?_, hlan, hgrp⟩
  cases hw : ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 with
  | error e =>
    rw [hw] at hres
    obtain ⟨h1, hi, h2, hl, h3⟩ := hres
    exact ⟨bl', eb, rfl, h1, hi, h2, hB.groupOff h hl, h3⟩
  | ok y =>
    obtain ⟨b, y1, y2, y3⟩ := y
    rw [hw] at hres
    obtain ⟨rfl, hO, h1, h2, h3, h4, h5, h6, h7⟩ := hres
    refine ⟨h1, h2, h.back hpre hL hB ?_ h6 h7 h3 h4 h5
      (ProverAsm.Model.Segments.walk_entries c.plan stop x.2.2 x.1 x.2.1 hw)
      (ProverAsm.Model.Execute.walk_fp c.plan stop x.2.2 x.1 x.2.1 h.fpLt hw)⟩
    rw [List.append_nil]
    exact hO

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
