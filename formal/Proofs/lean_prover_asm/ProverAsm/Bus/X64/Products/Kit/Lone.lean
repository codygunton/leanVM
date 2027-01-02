module

public import ProverAsm.Bus.X64.Products.Kit.TaskWalk
import ProverAsm.Runtime.PoolCarry
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A job run by the one thread

With one thread `prove_products_with` sets `IN_TASK` and calls the job's trampoline itself, for all tasks at once. `BodyKept.lone`: from the trampoline's contract (`JobSpecTo`), what the cut after the call keeps, for the twin of the
state (`Twin`): the byte is still set at the return. `Path.lone`: the same in a stretch.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open ProverAsm.Bus.X64.Products.RowText
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Runtime.X64.DispSite

public section

variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)}
  {rw W : List (BitVec 64 × Nat)} {m0 m : MachineData} {st : MachineState} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {vt : Label}

local notation "it" => tb + addrOf inTaskDtpoffLabel

set_option maxHeartbeats 1000000 in
/-- **The call of a trampoline by the one thread**, with `IN_TASK` set: `m` is the twin of the state `st` at the call. The claims write bytes of the body's own memory (`Wr`). -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.lone (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own m)
    (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hT : T = 1) (hS : Sd + 3184 ≤ S) (tw : Twin it st.data m) (h1 : (st.data.dmem.get? it).isSome) {job : Job} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} (hsp : JobSpecTo (fun _ ↦ False) rt Sd T sc.tbs sc.off job cell Inv J (fun _ _ ↦ True) eff Eq (fun _ ↦ [])) (hpc : st.pc = job.entry) (hdi : reg st.data .rdi = job.data)
    (hsi : (reg st.data .rsi).toNat = 0) (hdx : (reg st.data .rdx).toNat = job.tasks) (h0 : 0 < job.tasks) (hInv : Inv st.data.dmem) (hJ : ∀ q, J q → ¬ scratchRet m Sd q ∧ OffRt σ' T sc.tbs sc.off lines' q) {Wr : BitVec 64 → Prop}
    (hW : SameOutside st.data.dmem (eff ⟨0, job.tasks, 0⟩ st.data.dmem) Wr) (hWm : ∀ q, Wr q → Mine S rw own m0 q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ (st'.data.dmem.get? it).isSome ∧
      (∀ q, ¬ scratch m Sd q → ¬ RtMem σ' T lines' m.dmem q → st'.data.dmem.get? q = (eff ⟨0, job.tasks, 0⟩ st.data.dmem).get? q) ∧
      ∃ σ1 l1, ∀ u, Twin it st'.data u → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ1 l1 own u ∧
        SameOutside m.dmem u.dmem fun q ↦ DispatchMem Sd σ' pool wp T { sc with lines := lines' } m q ∨ Wr q) st := by
  have hd := H.depth
  have hr := H.rsp
  have hready := h.ready
  have hrt := h.rtPre H (Sr := Sd) (by omega) (by omega)
  obtain ⟨t1, t2, -, t3, t4⟩ := h.task_now (Sr := Sd) H V.reads (by omega) (by omega)
  have hs := (tw.step h1).1
  have no2 : ¬ 2 ≤ T := by omega
  have trt : ¬ RtMem σ' T lines' m.dmem it := fun hx ↦ hx.elim t2 fun hx ↦ hx.elim (not_none_of_some t1) fun ⟨i, hi, hx⟩ ↦ t3 (line_region (sc := { sc with lines := lines' }) hi hx)
  have tgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ gotAddr l + BitVec.ofNat 64 i = it := fun l hl i hi e ↦ V.got l hl i hi (by rw [e]; exact inRange_self Nat.one_pos)
  have tid : ∀ q, IdMem T sc.tbs q → ¬ q = it := fun q ⟨i, h0, hi, _⟩ ↦ by omega
  have tcell : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes it := fun i hi hx ↦ t3 (cell_region (sc := { sc with lines := lines' }) hi hx)
  have isn : ∀ q, (st.data.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq ↦ by
    by_cases e : q = it
    · exact absurd hq (not_none_of_some (e ▸ h1))
    · rwa [hs.same q e] at hq
  have rts : ∀ q, RtMem σ' T lines' st.data.dmem q → RtMem σ' T lines' m.dmem q := fun q hx ↦ hx.imp_right (.imp_left (isn q))
  have hms : DispatchRt rt σ' σ' pool wp cell T { sc with lines := lines' } [] lines' m st.data :=
    DispatchRt.of_agree (sc := { sc with lines := lines' }) (ProverX64V3Clmul.Runtime.RtAt.of_same h.run.1 hs.kept hs.same (fun q hq ↦ hq ▸ t2) tgot) hready ⟨rfl, rfl⟩ (fun q _ hq ↦ hs.kept q hq)
      (fun q hq _ ↦ hs.same q fun e ↦ (e ▸ hq).elim (fun hq ↦ t4 (.inl hq)) fun ⟨i, hi, hq⟩ ↦ tcell i hi hq) rfl (fun _ ↦ .inl) fun q hq ↦ hs.same q (tid q hq)
  have hPs := hms.2.2.1
  have hsp0 : rspOf st.data = rspOf m := tw.rsp.symm
  have scr : ∀ q, scratchRet st.data Sd q → scratchRet m Sd q := fun q hq ↦ by unfold scratchRet at hq ⊢; rwa [hsp0] at hq
  have hpre : JobPre rt Sd T sc.tbs sc.off job cell Inv J (fun _ _ ↦ True) (fun _ ↦ []) ⟨0, job.tasks, 0⟩ σ' lines' st.data := by
    refine ⟨⟨hdi, hsi, hdx, ⟨by rw [hsp0]; exact hrt.1.1, by rw [hsp0]; exact hrt.1.2.1, fun i hi ↦ ?_⟩, ?_, fun q hq hq' ↦ (hJ q hq').1 (scr q hq), hPs.1.2.2.1, hInv, trivial, tw.df.symm.trans h.df⟩, ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩,
      hms.1, hPs.1.2.2.2.1, fun q hq ↦ hq.elim (fun hq ↦ (hJ q hq).2) fun hq ↦ ?_⟩
    · rw [hsp0]; exact hs.kept _ (hrt.1.2.2 i hi)
    · rw [hsp0, h.rsp, H.sub (by omega)]
      have := H.align
      omega
    · have hq := scr q hq
      refine ⟨hrt.2.2.2.1 q hq, fun l hl i hi hx ↦ hrt.2.2.2.2.2 l hl i hi ?_, fun i hi hx ↦ ?_⟩
      · rwa [BarFix.one hx]
      · refine h.scr_stack H (by omega) (show Sd + (depth m0 + 8) ≤ S by omega) (q := q) ?_ hq
        exact hx.elim (fun hx ↦ cell_region (sc := { sc with lines := lines' }) hi hx) fun hx ↦ line_region (sc := { sc with lines := lines' }) hi hx
  have run := hsp hready.2.1 ⟨0, job.tasks, 0⟩ ⟨h0, Nat.le_refl _, by show 0 < T; omega⟩ σ' lines' st.data hpre
  rw [← hpc] at run
  refine run.mono fun st' hx ↦ ?_
  obtain ⟨hret, hrsp, σ1, l1, ⟨⟨d, rfl, hso⟩, hsv, hdf, hho⟩, ⟨g1, g2, g3, g4, g5, g6, g7⟩, -⟩ := hx.resolve_right id
  have same : ∀ q, ¬ scratch m Sd q → ¬ RtMem σ' T lines' m.dmem q → st'.data.dmem.get? q = (eff ⟨0, job.tasks, 0⟩ st.data.dmem).get? q := fun q hq hq' ↦ hso q fun hx ↦ hx.elim
    (fun hx ↦ hq (by unfold scratch at hx ⊢; rwa [hsp0] at hx)) fun hx ↦ hq' (rts q hx.1)
  have t5 : ¬ σ1.own it := fun hx ↦ trt (rts _ ((g5 _ hx).imp_right (.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx⟩)))
  have t6 : (st'.data.dmem.get? it).isSome := hsv.2 _ (fun hx ↦ trt (rts _ hx)) h1
  refine ⟨hret, hsv.1, t6, same, σ1, l1, fun u hu ↦ ?_⟩
  -- What the pool reads stays.
  have fixed : ∀ q, PoolFixed T wp cell q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    have hq : DispatchReads pool wp T cell m.dmem q := by
      rcases hq with (hq | hq | hq) | hq | hq
      exacts [.inr (.inl hq), .inr (.inr (.inl hq)), .inr (.inr (.inr (.inl hq))), .inr (.inr (.inr (.inr hq))), absurd hq.1 no2]
    have hp := h.pool_back (.inl (.inl hq))
    obtain ⟨a1, a2, a3⟩ := H.poolByte hp
    refine (same q (fun hx ↦ a1 (stk_ret H (h.callee_ret H (by omega) (show Sd + (depth m0 + 8) ≤ S by omega) ?_))) fun hx ↦ (h.back hx).elim a2 fun hx ↦ a3 (inr_reg hx)).trans (hW q fun hx ↦ (h.mine H (by omega) (hWm q hx)).1 hp)
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega
  have hsd : DispatchRt rt σ' σ1 pool wp cell T { sc with lines := lines' } [] l1 st.data st'.data := by
    have hready1 : PoolReady σ1 T pool wp cell { sc with lines := l1 } st'.data.dmem :=
      PoolReady.carry (sc := { sc with lines := lines' }) (lines' := l1) hPs g7 g1.2.1 g1.2.2 g2 (fun _ _ ⟨_, _, hm⟩ ↦ absurd hm.1 no2) (fun i h0 hi ↦ by omega) (fun h ↦ absurd h no2) fixed (fun h ↦ absurd h no2) fun _ i h0 hi ↦ by omega
    refine ⟨g1, fun b hb hn _ ↦ g4 b hb fun i hi e ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩), hready1, fun q hq ↦ absurd hq.1 no2, fun i hi q hq ↦ .inl (g3 i hi q hq), fun b hb hn q hq ↦ .inl (g6 b hb hn q hq), fun q hq ↦ ?_, g7⟩
    refine (g5 q hq).imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, ?_, hx⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hus := (hu.step t6).2
  have hsu : DispatchRt rt σ' σ1 pool wp cell T { sc with lines := lines' } [] l1 st.data u := hsd.keep hus.kept hus.same (fun q hq ↦ by
      subst hq
      refine ⟨t5, fun hx ↦ hx.elim (fun hx ↦ hx.elim (fun hx ↦ absurd hx.1 no2) fun hx ↦ t4 (.inl (.inr hx))) fun ⟨i, hi, hx⟩ ↦ tcell i hi hx⟩) tgot tid
  have hmu := hms.trans hsu (fun q _ hq ↦ hs.kept q hq) h.run.1 hready fun _ hb ↦ nomatch hb
  rw [List.append_nil] at hmu
  have hmem : SameOutside m.dmem u.dmem fun q ↦ DispatchMem Sd σ' pool wp T { sc with lines := lines' } m q ∨ Wr q := fun q hq ↦ by
    by_cases e : q = it
    · rw [e, hu.zero, tw.zero]
    · rw [hu.same q e, same q (fun hx ↦ hq (.inl (.inl hx))) (fun hx ↦ hq (.inl ?_)), hW q (fun hx ↦ hq (.inr hx)), hs.same q e]
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
  refine ⟨h.dispatch (old := []) H (by omega) (show Sd + (depth m0 + 8) ≤ S by omega) hmu (fun q hn hq ↦ hus.kept q (hsv.2 q (fun hx ↦ hn (.inl (rts q hx))) (hs.kept q hq))) (fun _ hb ↦ nomatch hb) hmem hWm ?_ (hu.df.trans hdf) ?_
    (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup h), hmem⟩
  · rw [hu.rsp, hrsp, hsp0, h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add]
    bv_omega
  · refine (HoleKept.of_sameOutside hs.same fun q hq ↦ hq ▸ t1).trans (hho.trans (HoleKept.of_sameOutside hus.same fun q hq ↦ hq ▸ t6))

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.RowText.BodyKept.lone
