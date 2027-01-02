module

public import ProverX64V3Clmul.Shim.PoolEntry.ProgressStatement
import ProverX64V3Clmul.Pool.SegRun.Inline
import ProverAsm.Heavy

/-!
# How the callers of a dispatch go on

`p05_dispatch` proves `P05Dispatch`, `p05_appendReturn` proves `P05AppendReturn`, for any runtime.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime Wave0.Runtime

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat}

theorem p05_coldProgress : P05ColdProgress rt S tb off := fun c _ ↦
  ⟨@ProverX64V3Clmul.Execute.SegRun.Top.cold_setup _ (c := c) (tb := tb) (off := off) (Si := S),
    @ProverX64V3Clmul.Execute.SegRun.Top.seg_cold _ (c := c) (tb := tb) (off := off) (Si := S)⟩

theorem p05_appendReturn : P05AppendReturn rt S Sw tb cell off := fun _ _ Sappend Sd C _ _ _ _ _ _ ↦
  @ProverX64V3Clmul.Trace.Append.Body.append_whole _ (rt := rt) (S := Sappend) (Sw := Sw) (Sd := Sd) (C := C)

open ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Pool.SegRun

theorem p05_inlineSegmentEntry : P05InlineSegmentEntry rt tb cell off := by
  intro F k n st _ _ _ hp h _ hn hpc hrsp hdf hk hs
  exact (inline_call hp h hn hpc hrsp hdf hk hs).mono fun _ ⟨h1, I, h2⟩ ↦
    ⟨⟨h1, by rw [I.rsp, hrsp], I.ret, I.df⟩, I.rdi, I.rsi, I.rdx, h2, I.kept, I.same⟩

theorem p05_inlineSegmentExit : P05InlineSegmentExit rt tb cell off := by
  intro F k st _ _ _ hp h _ hpc hrsp hdf hmem hw _
  have hF := h.stack.frame
  have hfm : Mapped st.data.dmem (F.R - 8#64) 2456 := fun i hi ↦ by
    rw [hmem]
    exact (h.stk_off (hF.frame_stk hi)).1
  let env : Env := renv F.R st.data [] [] (fun _ ↦ 0) 0
  have hwf : env.WFRo := frame_wf hfm hF.noWrap
  have hm0 : Match env inlS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp,
      trivial⟩ trivial trivial trivial
  obtain ⟨hs, hbx, hw'⟩ := sJ_S
  refine walk_then hp sJ_eq hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm, -, hpc2⟩
  have hd : ∀ q, d.dmem.get? q = st.data.dmem.get? q := fun q ↦ hm.get?_mem0_ro hwf fun ⟨w, hx, _⟩ ↦ by
    rw [hw'] at hx
    exact List.not_mem_nil hx
  refine (seg_clear .ev (hp.walkIn _) h hpc2 ((hm.regs .rsp _ hs).trans (rsp8 F.R)) (fun i hi ↦ by rw [hd]; exact hfm i hi)
    (by rw [hd, hmem]; exact h.itM) (hw.of_agree fun i _ ↦ hd _)).mono fun st3 ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨h1, h2, (h3.trans hm.df).trans hdf, h4.trans (hm.regs .rbx _ hbx), h5, fun q hq ↦ h6 q (by rw [hd]; exact hq),
        fun q hq ↦ (h7 q hq).trans (hd q)⟩

theorem p05_segmentFinishProgress : P05SegmentFinishProgress rt tb cell off :=
  ⟨fun F _ _ _ ↦ @seg_dispatch _ (F := F) (rt := rt), p05_inlineSegmentEntry, p05_inlineSegmentExit,
    fun F _ _ _ ↦ @finish_to_append _ (rt := rt) (F := F)⟩

theorem p05_dispatch : P05Dispatch rt S tb cell off := fun _ ↦ ⟨p05_coldProgress, p05_segmentFinishProgress⟩

end

#guard_axioms p05_coldProgress
#guard_axioms p05_appendReturn
#guard_axioms p05_segmentFinishProgress
#guard_axioms p05_dispatch

end ProverX64V3Clmul.Shim.PoolEntry
