module

public import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Heavy

/-!
# What a cut keeps of its call, across a callee

- `BodyKept.rtCall`: a call into the runtime (`RtPostRel`) that takes the held blocks `old` and hands out `new`.
- `BodyKept.dispatch`: a call of a function that dispatches and frees none of the caller's blocks.
- `own_keep_rt`, `own_keep_disp`, `stk_keep_rt`, `stk_keep_disp`: the bytes of a held block, and those of the stack above the callee's, are the same after the call.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText
open ProverAsm.Statement.TranscriptTier (LiveSwap)

set_option linter.unusedSectionVars false

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m m' : MachineData} {lines' lines'' : Nat → BitVec 64 × Nat} {own own' old new : List (BitVec 64 × Nat)} {f f' : Nat} {q : BitVec 64} {G Gr X : BitVec 64 → Prop}

local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc

/-- **Blocks freed since that are no blocks of the caller's need no mention**, each new since the entry or an old line of a scratch. -/
theorem dispatchRt_freed {freed keep : List (BitVec 64 × Nat)} (h : DispatchRt rt σ σ' pool wp cell T sc freed lines' m0 m)
    (hf : ∀ c ∈ freed, c ∈ keep ∨ ((c ∉ σ.live ∨ c ∈ sc.blocks T) ∧ ∀ p, InRange c.1 c.2 p → RtMem σ T sc.lines m0.dmem p ∨ InRegions keep p)) :
    DispatchRt rt σ σ' pool wp cell T sc keep lines' m0 m := by
  have hreg : ∀ p, RtMem σ T sc.lines m0.dmem p ∨ InRegions freed p → RtMem σ T sc.lines m0.dmem p ∨ InRegions keep p := by
    rintro p (hp | ⟨c, hc, hp⟩)
    · exact .inl hp
    · exact (hf c hc).elim (fun hk ↦ .inr ⟨c, hk, hp⟩) fun hk ↦ hk.2 p hp
  have rtm : ∀ p, RtMem σ T sc.lines m0.dmem p ∨ InRegions keep p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions (keep ++ sc.blocks T) p := by
    rintro p ((h1 | h1 | ⟨i, hi, hp⟩) | ⟨c, hc, hp⟩)
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hp⟩)
    · exact .inr (.inr ⟨c, List.mem_append_left _ hc, hp⟩)
  refine ⟨h.1, fun b hb hn hk ↦ h.2.1 b hb hn fun hbf ↦ ?_, h.2.2.1, h.2.2.2.1, fun i hi p hp ↦ hreg p (h.2.2.2.2.1 i hi p hp), fun b hb hn p hp ↦ hreg p (h.2.2.2.2.2.1 b hb hn p hp),
    fun p ho ↦ ?_, h.2.2.2.2.2.2.2⟩
  · rcases hf b hbf with hc | ⟨hc | hc, -⟩
    · exact hk hc
    · exact hc hb
    · exact hn hc
  · rcases h.2.2.2.2.2.2.1 p ho with h1 | h1 | ⟨c, hc, hp⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · rcases List.mem_append.mp hc with hc | hc
      · exact rtm p (hreg p (.inr ⟨c, hc, hp⟩))
      · exact .inr (.inr ⟨c, List.mem_append_right _ hc, hp⟩)

/-- A callee's stack is the body's. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.callee_stk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hSr : Sr + f ≤ S) :
    scratch m Sr q ↔ (rspOf m0).toNat - f - Sr ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - f := by
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf m0).toNat - f := by rw [h.rsp, H.sub (by omega)]
  have hsub : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - f - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
  unfold scratch
  rw [inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- A callee's stack is among the bytes that the body may write. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.callee_mine (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hf : 48 ≤ f) (hSr : Sr + f ≤ S) (hq : scratch m Sr q) :
    Mine S rw own m0 q := by
  have h1 := H.rsp
  have h2 := (h.callee_stk H hSr).mp hq
  exact .inl ⟨H.stk.mpr (by omega), fun hp ↦ by have := (H.pushes (by omega)).mp hp; omega⟩

/-! ## The bytes that stay -/

/-- **A held block's byte across a call into the runtime** that was not given it. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.own_keep_rt (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hf : 48 ≤ f) (hSr : Sr + f ≤ S)
    (hp : RtPostRel rt Sr σ' σ'' G Gr m m') {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) (hG : ¬ G q) : m'.dmem.get? q = m.dmem.get? q :=
  hp.2.2.2.1 q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact h.own_rt hb hq (.inl hx)
    · have h1 := H.rsp
      have h2 := (h.callee_stk H hSr).mp hx
      exact h.own_stk H hb hq (H.stkR.mpr (by omega))
    · exact hG hx
    · exact h.own_rt hb hq (.inr (.inl hx))

/-- A byte of the body's stack is none of what the runtime may change now. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.stk_rt (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hq : scratchRet m0 S q) : ¬ RtMem σ' T lines' m.dmem q := fun hx ↦
  (h.back hx).elim (H.stk_rt hq).2 fun ⟨r, hr, hin⟩ ↦ H.stk_blocks hq ⟨r, List.mem_append_right _ hr, hin⟩

/-- **A byte of the stack above the callee's across a call into the runtime** that was not given it. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.stk_keep_rt (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hSr : Sr + f ≤ S)
    (hp : RtPostRel rt Sr σ' σ'' G Gr m m') (h1 : (rspOf m0).toNat - f ≤ q.toNat) (h2 : q.toNat < (rspOf m0).toNat + 8) (hG : ¬ G q) : m'.dmem.get? q = m.dmem.get? q :=
  have hs : scratchRet m0 S q := H.stkR.mpr (by have := H.rsp; omega)
  hp.2.2.2.1 q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact h.stk_rt H hs (.inl hx)
    · have := (h.callee_stk H hSr).mp hx
      omega
    · exact hG hx
    · exact h.stk_rt H hs (.inr (.inl hx))

/-- What a callee that dispatches may write: its stack, what the runtime may change now, and bytes of the pool, its threads and the scratches' cells. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.disp_back (_h : Kept' f blocks W m0 σ' lines' own m) (hq : DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q) :
    scratch m Sr q ∨ RtMem σ' T lines' m.dmem q ∨ (PoolMem pool wp T m.dmem q ∨ 2 ≤ T ∧ LateMem σ' T sc.tbs q) ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q := by
  rcases hq with hq | hq | hq | hq | (⟨i, hi, hq | hq⟩ | hq | hq)
  · exact .inl hq
  · exact .inr (.inl (.inl hq))
  · exact .inr (.inl (.inr (.inl hq)))
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr ⟨i, hi, hq⟩))
  · exact .inr (.inl (.inr (.inr ⟨i, hi, hq⟩)))
  · exact .inr (.inl (.inl hq))
  · exact .inr (.inl (.inr (.inl hq)))

theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.disp_pool (h : Kept' f blocks W m0 σ' lines' own m)
    (hq : (PoolMem pool wp T m.dmem q ∨ 2 ≤ T ∧ LateMem σ' T sc.tbs q) ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : PoolByte σ T pool wp cell sc m0 q := by
  rcases hq with (hq | hq) | hq
  · exact h.pool_back (.inl (.inl (.inl hq)))
  · exact h.pool_back (.inr (.inr hq))
  · exact .inr (.inr hq)

/-- **A held block's byte across a call that dispatches.** -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.own_keep_disp (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hSr : Sr + f ≤ S)
    {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) : ¬ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q := fun hx ↦ by
  rcases h.disp_back hx with hx | hx | hx
  · have h1 := H.rsp
    have h2 := (h.callee_stk H hSr).mp hx
    exact h.own_stk H hb hq (H.stkR.mpr (by omega))
  · exact h.own_rt hb hq hx
  · exact h.own_pool H hb hq (h.disp_pool hx)

/-- **A byte of the stack above the callee's across a call that dispatches.** -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.stk_keep_disp (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hSr : Sr + f ≤ S)
    (h1 : (rspOf m0).toNat - f ≤ q.toNat) (h2 : q.toNat < (rspOf m0).toNat + 8) : ¬ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q := fun hx ↦ by
  have hs : scratchRet m0 S q := H.stkR.mpr (by have := H.rsp; omega)
  rcases h.disp_back hx with hx | hx | hx
  · have := (h.callee_stk H hSr).mp hx
    omega
  · exact h.stk_rt H hs hx
  · exact (H.poolByte (h.disp_pool hx)).1 hs

/-! ## The steps -/

/-- **A call into the runtime**, entered `f` below the entry's RSP, that takes back the held blocks `old` and hands out `new`.

- `hG`: what the call is given to write is the body's; `hGo`, `hGr`: what of it the runtime keeps or unmaps is in `old`.
- `hnew`: a new block is one that was held, or of the runtime's memory or of `old`. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.rtCall (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hf : 48 ≤ f) (hSr : Sr + f ≤ S)
    (hp : RtPostRel rt Sr σ' σ'' G Gr m m') (hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') (hdf : m'.df = false) (hh : HoleKept m m')
    (hlive : LiveSwap σ' σ'' old new) (hold : ∀ b ∈ old, b ∈ own ∨ b.2 = 0) (hG : ∀ q, G q → Mine S rw own m0 q) (hGo : ∀ q, G q → σ''.own q → InRegions old q)
    (hGr : ∀ q, Gr q → InRegions old q) (hnew : ∀ b ∈ new, b ∈ own ∨ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions old q)
    (how : ∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ new) (hn : own'.Nodup) : Kept' f' blocks W m0 σ'' lines' own' m' := by
  have hS : 48 ≤ S := by omega
  have hla := h.la
  have hla2 : LiveApart σ'' m'.dmem := hp.2.2.1
  have hD := h.run
  have hK := h.kept
  have hR := h.ready
  have hM := fun q hq ↦ h.mine H hS (hG q hq)
  have hC := fun q hq ↦ h.mine H hS (h.callee_mine H hf hSr (q := q) hq)
  -- A byte of `old` is in a held block.
  have oldown : ∀ q, InRegions old q → ∃ b ∈ own, b ∈ old ∧ InRange b.1 b.2 q := fun q ⟨b, hb, hq⟩ ↦ by
    rcases hold b hb with h' | h'
    · exact ⟨b, h', hb, hq⟩
    · rw [h'] at hq
      exact absurd hq (Nat.not_lt_zero _)
  have noPool : ∀ q, PoolByte σ T pool wp cell sc m0 q → ¬ InRegions old q := fun q hq ho ↦
    let ⟨b, hb, _, hin⟩ := oldown q ho
    h.own_pool H hb hin hq
  have poolRt : ∀ q, PoolByte σ T pool wp cell sc m0 q → ¬ RtMem σ' T lines' m.dmem q := fun q hq hx ↦
    (h.back hx).elim (H.poolByte hq).2.1 fun ⟨r, hr, hin⟩ ↦ (H.poolByte hq).2.2 ⟨r, List.mem_append_right _ hr, hin⟩
  have gone : ∀ b ∈ σ'.live, b ∈ old → b ∈ own := fun b hb ho ↦ (hold b ho).resolve_right fun h0 ↦ by
    have := (hla.2.2 b hb).2.2.2.2.1
    omega
  have lineKeep : ∀ i < T, lineBlock (lines' i) ∈ σ'.live → lineBlock (lines' i) ∈ σ''.live := fun i hi hb ↦
    (hlive _).mpr (.inl ⟨hb, fun ho ↦ h.offLines _ (gone _ hb ho) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)⟩)
  have thr : ∀ i, 0 < i → i < T → (σ'.thr i, threadBytes) ∉ old := fun i h0 hi ho ↦ by
    have hq : InRange (σ'.thr i) threadBytes (σ'.thr i) := inRange_self (by decide)
    refine noPool (σ'.thr i) (h.pool_back (.inr (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hq⟩)⟩))) ⟨_, ho, hq⟩
  have hD2 : DispatchRt rt σ' σ'' pool wp cell T { sc with lines := lines' } old lines' m m' := by
    refine DispatchRt.of_rtPostRel_lines hp hGr hR (fun q hq _ hx ↦ ?_) (fun q hq ↦ noPool q ?_) thr (fun b hb _ ho ↦ (hlive b).mpr (.inl ⟨hb, ho⟩)) (fun i hi _ ↦ lineKeep i hi)
      (fun b hb hnb q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq hx ↦ ?_)
    · have hb := h.pool_back (.inl hq)
      rcases hx with hx | hx | hx
      · exact poolRt q hb (.inl hx)
      · exact (hC q hx).1 hb
      · exact (hM q hx).1 hb
    · rcases hq with hq | ⟨i, hi, hq | hq | ⟨h0, hq⟩⟩
      · exact h.pool_back (.inl (.inl (.inl hq)))
      · exact .inr (.inr ⟨i, hi, hq⟩)
      · exact .inr (.inl (.inl ⟨i, hi, .inr hq⟩))
      · exact .inr (.inl (.inr ⟨by omega, .inl ⟨i, h0, hi, .inr hq⟩⟩))
    · rcases (hlive b).mp hb with hb | hb
      · exact absurd hb.1 hnb
      · exact (hnew b hb).elim (fun ho ↦ absurd (h.own.live b ho) hnb) fun hx ↦ hx q hq
    · rcases hp.2.2.2.2.1 q hq with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (hGo q hx hq))
    · have hb := h.pool_back (.inr (.inl hq))
      exact hx.elim (fun hx ↦ (hC q hx).1 hb) fun hx ↦ (hM q hx).1 hb
  have hD3 := hD.trans hD2 hK ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩ H.ready fun b hb ↦ H.live b hb
  have oldsrc : ∀ q, InRegions old q → RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q := fun q hq ↦ let ⟨b, hb, _, hin⟩ := oldown q hq; h.own_src hb hin
  -- The blocks freed so far, without those that are not the caller's.
  have hD4 : DispatchRt rt σ σ'' pool wp cell T sc blocks lines' m0 m' := dispatchRt_freed hD3 fun c hc ↦ by
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl hc
    · refine Classical.or_iff_not_imp_left.mpr fun hcb ↦ ⟨?_, fun p hp ↦ oldsrc p ⟨c, hc, hp⟩⟩
      refine Classical.or_iff_not_imp_left.mpr fun hcl ↦ ?_
      have hcl : c ∈ σ.live := Classical.not_not.mp hcl
      rcases hold c hc with ho | h0
      · exact (h.old c ho hcl).resolve_left hcb
      · have := (H.rt.2.2.1.2.2 c hcl).2.2.2.2.1
        omega
  have back2 : ∀ q, σ'.own q ∨ (m.dmem.get? q).isNone → RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q := fun q hq ↦ h.back (hq.elim .inl fun hq ↦ .inr (.inl hq))
  have src : ∀ b ∈ own', ∀ q, InRange b.1 b.2 q → RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q := fun b hb q hq ↦ by
    rcases how b hb with hb | hb
    · exact h.own_src hb.1 hq
    · rcases hnew b hb with ho | hx
      · exact h.own_src ho hq
      · rcases hx q hq with hx | hx | hx
        · exact back2 q (.inl hx)
        · exact back2 q (.inr hx)
        · exact oldsrc q hx
  have live2 : ∀ b ∈ own', b ∈ σ''.live := fun b hb ↦ (hlive b).mpr ((how b hb).imp_left fun hb ↦ ⟨h.own.live b hb.1, hb.2⟩)
  have same : ∀ q, ¬ RtMem σ' T lines' m.dmem q → ¬ Mine S rw own m0 q → m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦ hp.2.2.2.1 q fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact h1 (.inl hx)
    · exact h2 (h.callee_mine H hf hSr hx)
    · exact h2 (hG q hx)
    · exact h1 (.inr (.inl hx))
  have kept2 : KeptOff (fun q ↦ RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q) m0.dmem m'.dmem := fun q hq hm ↦ by
    refine hp.1.2 q (fun hx ↦ hq ?_) (hK q (fun hx ↦ hq (hx.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, hr, hin⟩)) hm)
    exact hx.elim (fun hx ↦ back2 q (.inl hx)) fun hx ↦ oldsrc q (hGr q hx)
  obtain ⟨hsv, hrt⟩ := h.kept_words H hS (m' := m') fun q hq ↦ by
    have hs : scratchRet m0 S q := H.stkR.mpr (by have := H.rsp; omega)
    exact same q (h.stk_rt H hs) fun hx ↦ (h.mine H hS hx).2.2.2.1 hq
  refine ⟨hsp, hdf, hsv, hrt, hD4, h.inTask.of_agree fun i hi ↦ ?_, fun q hq hx ↦ hh q hq (h.hole q hq hx), fun q hq ↦ ?_, kept2, fun b hb hl ↦ ?_, fun b hb hx ↦ ?_, ownOk_of H hla2 live2 hn src⟩
  · obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine same _ (fun hx ↦ (h.back hx).elim H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_append_right _ hr, hin⟩) fun hx ↦ (h.mine H hS hx).2.2.2.2 rfl
  · have out : RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q → False := fun hx ↦ hq (hx.elim (fun hx ↦ .inl (rtMem_disp hx)) fun hx ↦ .inr (.inr ((H.written q).mp (inr_reg hx))))
    refine (same q (fun hx ↦ out (h.back hx)) fun hx ↦ ?_).trans (h.mem q hq)
    rcases hx with ⟨hx, -⟩ | hx | ⟨b, hb, hx⟩
    · exact hq (.inl (.inl hx))
    · exact hq (.inr (.inr ((H.written q).mp (inl_reg hx))))
    · exact out (h.own_src hb hx)
  · rcases how b hb with hb | hb
    · exact h.old b hb.1 hl
    rcases hnew b hb with ho | hx
    · exact h.old b ho hl
    -- A new block that was live at the entry: its first byte was then in a line or in a block of the caller's.
    have hpos := (H.rt.2.2.1.2.2 b hl).2.2.2.2.1
    have hq := inRange_self (a := b.1) hpos
    have hbb := live_byte H.rt.2.2.1 hl hq
    have hsrc : RtMem σ T sc.lines m0.dmem b.1 ∨ InRegions blocks b.1 := by
      rcases hx _ hq with hx | hx | hx
      · exact back2 _ (.inl hx)
      · exact back2 _ (.inr hx)
      · exact oldsrc _ hx
    rcases hsrc with (hx | hx | ⟨i, hi, hx⟩) | ⟨r, hr, hx⟩
    · exact absurd hx hbb.2
    · exact absurd hx (not_none_of_some hbb.1)
    · have hp0 : 0 < (sc.lines i).2 := Nat.pos_of_mul_pos_left (show 0 < (lineBlock (sc.lines i)).2 from Nat.lt_of_le_of_lt (Nat.zero_le _) hx)
      have he := live_eq H.rt.2.2.1 hl ((H.ready.1.2.2.2.1 i hi).2.1 hp0) hq hx
      exact .inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩)
    · exact .inl (live_eq H.rt.2.2.1 hl (H.live r hr) hq hx ▸ hr)
  · rcases how b hb with hb | hb
    · exact h.offLines b hb.1 hx
    rcases hnew b hb with ho | hx'
    · exact h.offLines b ho hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hi
    have hpos := (hla2.2.2 _ (live2 _ (by assumption))).2.2.2.2.1
    have hq := inRange_self (a := (lineBlock (lines' i)).1) hpos
    have hl : lineBlock (lines' i) ∈ σ'.live := (h.ready.1.2.2.2.1 i hi).2.1 (Nat.pos_of_mul_pos_left hpos)
    have hbb := live_byte hla hl hq
    rcases hx' _ hq with hx | hx | hx
    · exact hbb.2 hx
    · exact not_none_of_some hbb.1 hx
    · obtain ⟨b', hb', -, hin⟩ := oldown _ hx
      exact h.own_line hb' hin hi hq

/-- **A call of a function that dispatches**, entered `f` below the entry's RSP, that takes back the held blocks `old` and hands out the blocks of `own'` that are not of `own`. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.dispatch (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hf : 48 ≤ f) (hSr : Sr + f ≤ S)
    (hD2 : DispatchRt rt σ' σ'' pool wp cell T { sc with lines := lines' } old lines'' m m') (hK2 : KeptOff (fun q ↦ RtMem σ' T lines' m.dmem q ∨ InRegions old q) m.dmem m'.dmem)
    (hold : ∀ b ∈ old, b ∈ own)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ X q) (hW : ∀ q, X q → Mine S rw own m0 q)
    (hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') (hdf : m'.df = false) (hh : HoleKept m m')
    (how : ∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ σ''.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σ' T lines' m.dmem q ∨ InRegions old q) ∧ b ∉ ({ sc with lines := lines'' } : Scratches).blocks T) (hn : own'.Nodup) :
    Kept' f' blocks W m0 σ'' lines'' own' m' := by
  have hS : 48 ≤ S := by omega
  have hla := h.la
  have hla2 : LiveApart σ'' m'.dmem := hD2.1.2.1
  have hD := h.run
  have hK := h.kept
  have hD3 := hD.trans hD2 hK ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩ H.ready fun b hb ↦ H.live b hb
  have oldsrc : ∀ q, InRegions old q → RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q := fun q ⟨b, hb, hq⟩ ↦ h.own_src (hold b hb) hq
  -- The blocks freed so far, without those that are not the caller's.
  have hD4 : DispatchRt rt σ σ'' pool wp cell T sc blocks lines'' m0 m' := dispatchRt_freed hD3 fun c hc ↦ by
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl hc
    · refine Classical.or_iff_not_imp_left.mpr fun hcb ↦ ⟨?_, fun p hp ↦ oldsrc p ⟨c, hc, hp⟩⟩
      exact Classical.or_iff_not_imp_left.mpr fun hcl ↦ (h.old c (hold c hc) (Classical.not_not.mp hcl)).resolve_left hcb
  have hM := fun q hq ↦ h.mine H hS (hW q hq)
  have src : ∀ b ∈ own', ∀ q, InRange b.1 b.2 q → RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q := fun b hb q hq ↦
    (how b hb).elim (fun hb ↦ h.own_src hb.1 hq) fun hb ↦ (hb.2.1 q hq).elim h.back (oldsrc q)
  have live2 : ∀ b ∈ own', b ∈ σ''.live := fun b hb ↦ (how b hb).elim (fun hb ↦ hD2.2.1 b (h.own.live b hb.1) (h.offLines b hb.1) hb.2) (·.1)
  obtain ⟨hsv, hrt⟩ := h.kept_words H hS (m' := m') fun q hq ↦ hs q fun hx ↦ hx.elim (h.stk_keep_disp H hSr (by omega) hq.2) fun hx ↦ (hM q hx).2.2.2.1 hq
  refine ⟨hsp, hdf, hsv, hrt, hD4, h.inTask.of_agree fun i hi ↦ ?_, fun q hq hx ↦ hh q hq (h.hole q hq hx), fun q hq ↦ ?_, fun q hq hm ↦ ?_, fun b hb hl ↦ ?_, fun b hb hx ↦ ?_, ownOk_of H hla2 live2 hn src⟩
  · obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine hs _ fun hx ↦ hx.elim (fun hx ↦ ?_) fun hx ↦ (hM _ hx).2.2.2.2 rfl
    rcases h.disp_back hx with hx | hx | (hx | ⟨h2, hx⟩) | ⟨i, hi, hx⟩
    · exact H.taskOff.1 (H.stkR.mpr (by have := (h.callee_stk H hSr).mp hx; have := H.rsp; omega))
    · exact (h.back hx).elim H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_append_right _ hr, hin⟩
    · rcases hD.2.2.2.1 _ hx with hx' | ⟨i, h0, hi, hin⟩
      · exact H.taskPool.1 hx'
      · exact H.taskPool.2 (by omega) (.inl (.inl ⟨i, h0, hi, .inl hin⟩))
    · exact H.taskPool.2 h2 (lateMem_threads h.threads hx)
    · obtain ⟨r, hr, hin⟩ := cell_region (sc := sc) hi hx
      exact H.taskOff.2 ⟨r, List.mem_append_left _ hr, hin⟩
  · have out : RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q → False := fun hx ↦ hq (hx.elim (fun hx ↦ .inl (rtMem_disp hx)) fun hx ↦ .inr (.inr ((H.written q).mp (inr_reg hx))))
    refine (hs q fun hx ↦ ?_).trans (h.mem q hq)
    rcases hx with hx | hx
    · rcases h.disp_back hx with hx | hx | (hx | ⟨h2, hx⟩) | ⟨i, hi, hx⟩
      · exact hq (.inl (.inl (H.stk.mpr (by have := (h.callee_stk H hSr).mp hx; have := H.rsp; omega))))
      · exact out (h.back hx)
      · rcases hD.2.2.2.1 _ hx with hx' | ⟨i, h0, hi, hin⟩
        · exact hq (.inl (.inr (.inr (.inr (.inl (.inl hx'))))))
        · exact hq (.inl (.inr (.inr (.inr (.inl (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hin⟩)⟩))))))
      · exact hq (.inl (.inr (.inr (.inr (.inl (.inr ⟨h2, lateMem_threads h.threads hx⟩))))))
      · exact hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))))
    · rcases hW q hx with ⟨hx, -⟩ | hx | ⟨b, hb, hx⟩
      · exact hq (.inl (.inl hx))
      · exact hq (.inr (.inr ((H.written q).mp (inl_reg hx))))
      · exact out (h.own_src hb hx)
  · exact hK2 q (fun hx ↦ hq (hx.elim h.back (oldsrc q))) (hK q hq hm)
  · rcases how b hb with hb | hb
    · exact h.old b hb.1 hl
    have hpos := (H.rt.2.2.1.2.2 b hl).2.2.2.2.1
    have hq := inRange_self (a := b.1) hpos
    have hbb := live_byte H.rt.2.2.1 hl hq
    rcases (hb.2.1 _ hq).elim h.back (oldsrc _) with (hx | hx | ⟨i, hi, hx⟩) | ⟨r, hr, hx⟩
    · exact absurd hx hbb.2
    · exact absurd hx (not_none_of_some hbb.1)
    · have hp0 : 0 < (sc.lines i).2 := Nat.pos_of_mul_pos_left (show 0 < (lineBlock (sc.lines i)).2 from Nat.lt_of_le_of_lt (Nat.zero_le _) hx)
      have he := live_eq H.rt.2.2.1 hl ((H.ready.1.2.2.2.1 i hi).2.1 hp0) hq hx
      exact .inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩)
    · exact .inl (live_eq H.rt.2.2.1 hl (H.live r hr) hq hx ▸ hr)
  · rcases how b hb with hb | hb
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
      have hi := List.mem_range.mp hi
      have hlb := h.own.live b hb.1
      have hpos := (hla.2.2 b hlb).2.2.2.2.1
      have hq := inRange_self (a := b.1) hpos
      rcases hD2.2.2.2.2.1 i hi b.1 (by rw [show lineBlock (lines'' i) = b from he]; exact hq) with hx | ⟨_, hr, hin⟩
      · exact h.own_rt hb.1 hq hx
      · exact hb.2 (live_eq hla hlb (h.own.live _ (hold _ hr)) hq (by assumption) ▸ hr)
    · exact hb.2.2 hx

/-- **Bytes that no code of the call writes** are the entry's: the tables, the configuration, the vtables. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.quiet (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (h1 : (m0.dmem.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ¬ scratchRet m0 S q) (h4 : ¬ InRegions (sc.regions T) q)
    (h5 : ¬ PoolMem pool wp T m0.dmem q) (h6 : 2 ≤ T → ¬ LateMem σ T sc.tbs q) (h7 : q ≠ tb + addrOf inTaskDtpoffLabel) (h8 : ¬ InRegions (rw ++ blocks) q) :
    m.dmem.get? q = m0.dmem.get? q := h.mem q fun hx ↦ by
  rcases hx with (hx | hx | hx | (hx | ⟨h9, hx⟩) | (⟨i, hi, hx | hx⟩ | hx | hx)) | hx | hx
  · exact h3 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  · exact h2 hx
  · exact not_none_of_some h1 hx
  · exact h5 hx
  · exact h6 h9 hx
  · exact h4 (cell_region hi hx)
  · exact h4 (line_region hi hx)
  · exact h2 hx
  · exact not_none_of_some h1 hx
  · refine h7 (sub_eq_zero.mp (BitVec.eq_of_toNat_eq ?_))
    have hx : (q - (tb + addrOf inTaskDtpoffLabel)).toNat < 1 := hx
    have : (q - (tb + addrOf inTaskDtpoffLabel)).toNat = 0 := by omega
    rw [this]
    rfl
  · exact h8 ((H.written q).mpr hx)

end

#guard_axioms BodyKept.rtCall
#guard_axioms BodyKept.dispatch

end ProverAsm.Bus.X64.Products.Kit

