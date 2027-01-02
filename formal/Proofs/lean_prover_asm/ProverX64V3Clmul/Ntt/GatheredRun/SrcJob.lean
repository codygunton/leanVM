module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcLoop
public import ProverX64V3Clmul.Ntt.GatheredRun.Tasks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job, for a source in the window

- `SrcIn.start`: the claim's frame at directive 87.
- `src_last_run`: a claim's run from directive 87 to its return (`LastRun`).
  Its tasks run (`TaskRun`).
- `dispatch_src`: a dispatch of the job, from its opening to the end of the site's wait.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

public section

section
variable [Host] {κ : SrcKind} [κ.Win] {X : SrcCx κ} {N0 k : Nat} {st : MachineState}

/-- **`SrcIn` at directive 87**, at the memory from which the claim's last segment runs. -/
theorem SrcIn.start (T : SrcOk X N0) (S : Still X.D X.y X.c X.m0 X.d0) (hen : X.y.need ≤ 8 * X.len)
    (hs : ScratchF X.d0 (cellOf X.D X.c) X.line (2 ^ 64 - 1) X.len) (ht : X.γ.tok X.c.worker = lineTok X.line)
    (hg : GhostOk X.D.rt X.D.T X.γ X.d0) (hpl : Solid X.D X.γ X.d0)
    (hh : ∀ q, InWords (X.γ.tok X.c.worker) q → RtMem X.D.σ X.D.T X.D.lines X.D.mem q) : SrcIn X X.d0 := by
  have h := T.site
  have hff : ∀ q, X.Wr q → ¬ X.D.Id q ∧ (X.d0.get? q).isSome ∧ ¬ X.γ.rt.own q ∧ GotApart q 1 :=
    fun q hq => foot_facts h.ok (h.footOk T.grow hh) T.co S.stk hg hpl hq
  have hm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := hg.1.2.2.1 _ hm
  -- the lines are a live block
  have h0 : 0 < X.line.2 := by
    have h1 := X.y.parts_pos T.win.pos
    have h2 := GJob.need_parts (y := X.y) SrcKind.Win.ne
    have h3 : X.len ≤ X.line.2 := hs.2.2.2.1.2
    omega
  have hin : lineBlock X.line ∈ X.γ.tok X.c.worker := by
    rw [ht]
    unfold lineTok
    rw [ite_eq_left h0]
    exact List.mem_singleton_self _
  have hne : X.line.1 ≠ 0#64 := (hg.1.2.1.2.2 _ (hg.2.1 _ T.co.2.2 _ hin)).2.2.1
  exact ⟨S.pre, S.stk, fun q hq => S.mem q (.inl hq), fun q hq => ⟨(hff q hq).2.1, (hff q hq).2.2.2⟩, ht, hh, ⟨g1, g2⟩,
    hen, hs, h.inv.agree (fun q hq => S.mem q (.inl (.inl hq))) fun i hi =>
      (hpl _ (h.bytes _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))).2.1
        (h.bytes _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))).2.2.1).1, hne, fun _ hq => hq, fun _ _ => rfl⟩

/-- **From directive 87 to the first task.** -/
theorem src_head_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (S : Still X.D X.y X.c X.m0 X.d0) (H : SrcIn X st.data.dmem) (hd : st.data.dmem = X.d0)
    (A : Sized k X.y X.m0 (cellOf X.D X.c) X.line X.len st) : X.Run (AtBorder X k 166 X.c.start X.top) st := by
  obtain ⟨h0, h560⟩ := H.stack T
  have E := H.reads T
  have hs1 : (reg X.m0 .rsi).toNat = X.c.start := S.pre.2.1
  have hpc : ∀ q, InRange X.y.pass 193 q → ¬ InRange (cellOf X.D X.c) scratchCellBytes q := fun q hq =>
    (T.site.use (c := X.c) (.inl (.inl ⟨_, X.y.pass_reads, hq⟩))).2.2.2.2 _ T.co.2.2
  have hs2 : (reg X.m0 .rdx).toNat = X.c.stop := S.pre.2.2.1
  refine Eventually.monoR (toRun (win_head (N := X.D.S) hk SrcKind.Win.ne T.win T.grow.fits h0 (by omega)
    (fun q hq => H.stk_map hq) (fun q hq h => H.cell T hq (.inr (.inr h))) H.inv E.pass.1 E.pass.2
    (fun q hq => ⟨(E.off q (.inl hq)).1, hpc q hq⟩) (by rw [hs1, hs2]; exact T.co.1) A (fun q hq => ?_)
    fun q hq => (SrcCx.stk_acc hq).2))
    fun s ⟨hK, hS, W⟩ => ?_
  · rcases hq with hq | hq | hq
    · exact (SrcCx.stk_acc hq).1
    · exact .inr (.inr (.inr (.inr (.inl ⟨trivial, hq⟩))))
    · exact (E.off q (.inl hq)).2
  · rw [hs1] at W
    refine ⟨W.pc, ⟨W.rsp, W.df, W.loop, H.move T hK (hS.mono fun q hq => .inr (.inr hq)), ?_⟩, W.r15, fun _ => W.r12⟩
    refine WinAt.start (fun q hq => ?_) _ (Nat.le_refl _) T.site.gpOk
    rw [hS q (H.off T (.inl hq)), hd]
    exact S.mem q (.inr hq)

end

section
variable [Host] {κ : SrcKind} [κ.Win] {D : Disp} {y : GJob κ} {N0 k : Nat}

/-- **A claim's run from directive 87 to its return**, for a pass whose tasks run. -/
theorem src_last_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hT : ∀ X : SrcCx κ, SrcOk X N0 → TaskRun X k) (P : SrcSite D y N0) : LastRun k D y := by
  intro c m0 γ line len st hco S A ht hg hpl hh
  let X : SrcCx κ := ⟨D, y, c, m0, γ, line, len, st.data.dmem⟩
  have T : SrcOk X N0 := ⟨P, hco⟩
  have H : SrcIn X st.data.dmem := SrcIn.start (X := X) T S A.enough A.scr ht hg hpl hh
  have h1 : c.start < c.stop := hco.1
  refine Eventually.bindR (src_head_run (X := X) hk T S H rfl A) fun s1 B => ?_
  refine Eventually.bindR (src_tasks_run (X := X) hk (hT X T) T (c.stop - c.start - 1) c.start s1
    (show c.start + (c.stop - c.start - 1) + 1 = c.stop by omega) (Nat.le_refl _) B) fun s2 h => ?_
  rcases h with h | B2
  · exact .done _ (.inl h)
  refine Eventually.monoR (src_tail_run (X := X) hk T B2) fun s3 R => .inr ?_
  have hwr : ∀ q, InRange (cellOf D c) scratchCellBytes q → jWr D True y.W c m0 γ q := fun q hq =>
    .inr (.inr (.inl ⟨trivial, hq⟩))
  refine ⟨R.pc, R.rsp, R.regs, R.df, R.scr, fun q hq => R.kept q (B2.at'.mem.kept q hq), fun q hq =>
    (R.same q fun h => hq (hwr q h)).trans (B2.at'.mem.same q fun h => hq (SrcCx.own_wr h)), fun q hq => ?_⟩
  refine (R.same q fun h => (P.site.use (.inr hq)).2.2.2.2 _ hco.2.2 h).trans ((B2.at'.win.all hq).trans ?_)
  exact GJob.eff_local P.site.gpOk P.site.winNw (fun p hp => P.entry p hp.win) hq

end

/-! ## The dispatch -/

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {k ka kf kr N0 : Nat} {κ : SrcKind} [κ.Win] {y : GJob κ}

omit [κ.Win] in
/-- The site's facts name no stop, and no cause of a refused request. -/
theorem SrcSite.because {D : Disp} (h : SrcSite D y N0) (short : Prop) (stop : MachineState → Prop) : @SrcSite (Host.because short) { D with stop } κ y N0 := by
  have a := h.site.because short stop
  have b : GrowOk { D with stop } y := ⟨h.grow.room, h.grow.cells, h.grow.small, h.grow.fits⟩
  because_of h at short

/-- **A dispatch of the job of a pass on the window**, from its opening to the end of the site's wait. -/
theorem dispatch_src (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hT : ∀ (short : Prop) (X : SrcCx κ), @SrcOk (Host.because short) κ X N0 → @TaskRun (Host.because short) κ X k)
    (hgp : y.gp.Ok) (hg : y.gp.g ≤ 18) (hfit : y.need ≤ 2 ^ 58) (hroom : rt.budget + 640 ≤ S)
    (hn : y.winLen ≤ 2 ^ 64) (hm : Mapped m.dmem y.w y.winLen)
    (hstop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      SrcSite (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y N0) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  dispatch_last hd hA hk hkr hka hkf hgp hg hfit hroom hn hm hstop fun stk mem P =>
    ⟨(hS stk mem P).site, fun short own _ => @src_last_run (Host.because short) _ _ _ _ _ _ hk (hT short) ((hS stk mem P).because short own)⟩

end

end

#guard_axioms src_last_run
#guard_axioms dispatch_src

end ProverX64V3Clmul.Ntt.GatheredRun
