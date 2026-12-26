module

public import ProverAsm.Model.Segments.WalkFp
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCall
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall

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

@[expose] public section

/-- **After `walk::<Mem>` from `x`** (its call at `m`, its return at `m'`): the blocks and `TABLE`
swapped (`Back`), and by the model's walk to `stop`: `Ok(b)` in the result's slot with
`segments::run`'s precondition at the state it ends in, or an error there, the run's parts taken, the
`Mem` and the steps' `Vec` still owning their blocks. -/
structure Walked [Host] (c : Ctx) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (stop : ProverAsm.Model.Execute.Stop) (σ σ' : RtState) (bl own nb : List Region)
    (tb tb' : Option GPowHdr) (m m' : MachineData) : Prop where
  back : Back c σ σ' bl own nb tb tb' m.dmem m'.dmem
  df : m'.df = false
  rt : RtPost c.rt (c.S + walkFrame) σ σ' (fun p ↦ WalkMem.WalkW m bl p ∨ TableMem tb' p) m m'
  poolTable : ∀ q, c.E.reads (c.virt m'.dmem) q → ¬ TableMem tb' q
  res : match (ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1) with
    | .ok (b, y) =>
        WordAt m'.dmem (Ctx.R c + 1024#64) 8 (2 ^ 64 - 1) ∧
        WordAt m'.dmem (Ctx.R c + 1024#64 + 8#64) 1 (if b then 1 else 0) ∧
        SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads y
          (es ++ walkEmits c.plan c.prog stop x.2.2 x.1 x.2.1) nb tb' (c.virt m'.dmem)
    | .error _ => ∃ bl' eb, nb = bl' ++ eb ∧ ErrAt m'.dmem (Ctx.R c + 1024#64) eb ∧
        RunTaken m'.dmem c.ra ∧
        ∃ (hm : MemHdrs) (y : ProverAsm.Model.Execute.Mem GPow) (hk : VecHdr) (n : Nat),
          MemFullAt m'.dmem c.ma hm y ∧ VecHdrAt m'.dmem c.la hk n ∧
          bl' = hm.blocks y ++ hk.block lanesBytes

end

public section

variable [Host] {c : Ctx} {σ : RtState} {bl own : List Region} {tb : Option GPowHdr}
  {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {stop : ProverAsm.Model.Execute.Stop} {m m' : MachineData}

/-- **The return of `walk::<Mem>`**, from its postcondition. -/
theorem walk_back (hL : Layout c) (hc : CallAt c m) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt m.dmem))
    (hso : Sofar c σ (bl ++ own) tb m.dmem) (hown : ∀ b ∈ own, b ∉ bl)
    (hE : ∀ q, c.E.reads (c.virt m.dmem) q → ¬ TableMem tb q)
    (hpost : WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl m m') :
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
    hso.swapT hL rfl hscR hsc hG htb0 hown hstep ht' hE hrt hgift hhole hdisj hsrc hswap
  have hB : Back c σ σ' bl own (bl' ++ eb) tb tb' m.dmem m'.dmem :=
    { before := hso
      after := hso'
      kept := hrt.1.2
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
      swap := hswap
      disj := hdisj }
  have hE' := hB.poolTable h hE
  refine ⟨σ', bl' ++ eb, tb', hB, hdf, hrt, hE', ?_⟩
  rw [hc.rdi, hc.rdx, hc.rcx, hc.r8] at hres
  cases hw : ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 with
  | error e =>
    rw [hw] at hres
    obtain ⟨h1, h2, h3⟩ := hres
    exact ⟨bl', eb, rfl, h1, h2, h3⟩
  | ok y =>
    obtain ⟨b, y1, y2, y3⟩ := y
    rw [hw] at hres
    obtain ⟨rfl, hO, h1, h2, h3, h4, h5, h6, h7⟩ := hres
    refine ⟨h1, h2, h.back hL hB hE ?_ h6 h7 h3 h4 h5
      (ProverAsm.Model.Segments.walk_entries c.plan stop x.2.2 x.1 x.2.1 hw)
      (ProverAsm.Model.Execute.walk_fp c.plan stop x.2.2 x.1 x.2.1 h.fpLt hw)⟩
    rw [List.append_nil]
    exact hO

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
