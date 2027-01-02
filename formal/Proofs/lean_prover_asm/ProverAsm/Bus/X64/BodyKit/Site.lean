module

public import ProverAsm.Bus.X64.BodyKit.Callee
public import ProverAsm.Bus.X64.BodyKit.Heap
public import ProverAsm.Runtime.X64.DispSite.Rt
import ProverAsm.Heavy

/-!
# A dispatch inlined in the body

`ProverAsm.Runtime.X64.DispSite` runs a dispatch that is inlined in a function, from what the state before its publication says of the runtime, the pool and the stack (`Pt`). Here a cut of the body gives
that, and the site's end gives the next cut.

The body sets `IN_TASK` before the dispatch and clears it after it. `BodyKept` has it clear, so the step goes from the cut before the store to the one after the clear (`TaskStep` is each of these stores).

- `BodyKept.pt`: a cut, with `IN_TASK` set since, is a state before a publication.
- `BodyKept.mine_byte`, `RoAt.job_byte`: bytes that a job's claims may use.
- `BodyKept.site`: the cut after the dispatch.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A store to the byte at `it`**, from `m` to `s`. -/
structure TaskStep (it : BitVec 64) (m s : MachineData) : Prop where
  same : SameOutside m.dmem s.dmem (· = it)
  kept : Kept m.dmem s.dmem

/-- **What a site asks of the entry** besides `Home`: `IN_TASK` is none of the bytes that a dispatch or a worker's start reads, nor of a GOT slot, `GLOBAL_PANIC_COUNT` does not wrap around, and the job's vtable is read-only data
off what the pool and its threads use. -/
structure SiteHome [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw : List (BitVec 64 × Nat)) (m0 : MachineData) (vt : Label) : Prop where
  reads : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel)
  thread : 2 ≤ T → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)
  got : GotApart (tb + addrOf inTaskDtpoffLabel) 1
  gpc : NoWrap (addrOf globalPanicCountLabel) 8
  vtRo : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf vt, vtableCall + 8)]
  vtPool : OffPool σ T pool wp cell sc m0 [(addrOf vt, vtableCall + 8)]

end

public section

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m s : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {q : BitVec 64} {C : SiteC}

local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0
local notation "it" => tb + addrOf inTaskDtpoffLabel

/-- The state `m` with RSP at the top of the local area: the entry of the site's function, for the pool's contract. -/
@[expose] def topOf (m0 m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp (rspOf m0 - BitVec.ofNat 64 (depth m0 - LocalArea.bytes)) }

omit [Kraken.Labels] in
theorem top_rsp : rspOf (topOf m0 m) = rspOf m0 - BitVec.ofNat 64 (depth m0 - LocalArea.bytes) := by
  show (m.regs.set64 .rsp _).get64 .rsp = _
  exact get64_set64_self _ _ _

theorem kept_top (h : Kept' (depth m0) blocks W m0 σ' lines' own m) : Kept' (depth m0 - LocalArea.bytes) blocks W m0 σ' lines' own (topOf m0 m) :=
  { h with rsp := top_rsp }

/-- The stack of the site. -/
theorem top_stk (H : Home') (hS : Sd + drainFrame + 8 + depth m0 ≤ S) :
    scratchRet (topOf m0 m) (LocalArea.bytes + (Sd + drainFrame + 8)) q ↔ (gf m0 0).toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (gf m0 0).toNat + LocalArea.bytes + 8 := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have h2 : (rspOf (topOf m0 m)).toNat = (rspOf m0).toNat - (depth m0 - LocalArea.bytes) := by
    rw [top_rsp, H.sub (by omega)]
  have h4 : (rspOf (topOf m0 m) - BitVec.ofNat 64 (LocalArea.bytes + (Sd + drainFrame + 8))).toNat = (rspOf m0).toNat - depth m0 - (Sd + drainFrame + 8) := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
    omega
  unfold scratchRet
  rw [inRange_iff (by rw [h4]; omega), h4, hg]
  omega

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m)
include H h

/-- **`IN_TASK` at a cut** is none of the pool's bytes, of its threads', of the scratches, of the runtime's. -/
theorem task_off {vt : Label} (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hS : depth m0 ≤ S) :
    (m.dmem.get? it).isSome ∧ ¬ σ'.own it ∧ ¬ InRegions (Scratches.regions { sc with lines := lines' } T) it ∧ ¬ PoolBytes σ' T pool wp cell sc.tbs m.dmem it := by
  have hd := H.depth
  obtain ⟨h1, h2, -, h4, h5⟩ := h.task_now (Sr := 0) H V.reads (by omega) (by omega)
  exact ⟨h1, h2, h4, h5⟩

/-- **A cut, with `IN_TASK` changed since, is a state before a publication** of the site `C`, whose frame is the local area. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.pt (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 C.vt) (hT : 2 ≤ T) (hS : Sd + drainFrame + 8 + depth m0 ≤ S)
    (hN : C.N = LocalArea.bytes) (hkn : C.kn = []) (hs : TaskStep it m s) :
    Pt C rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' T pool wp cell { sc with lines := lines' } (topOf m0 m) (gf m0 0) Sd lines' σ' s := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have hE := kept_top h
  have hf8 : 48 ≤ depth m0 - LocalArea.bytes := by omega
  have hr : LocalArea.bytes + (Sd + drainFrame + 8) + (depth m0 - LocalArea.bytes) ≤ S := by omega
  have hready := h.ready
  have PP := hready.1.2.1 hT
  obtain ⟨t1, t2, t3, t4⟩ := task_off H h V (by omega)
  have nt : ∀ q, PoolBytes σ' T pool wp cell sc.tbs m.dmem q → s.dmem.get? q = m.dmem.get? q := fun q hq ↦ hs.same q fun e ↦ t4 (e ▸ hq)
  have hL : Lent S (LocalArea.bytes + (Sd + drainFrame + 8)) rw own m0 (topOf m0 m) [] := fun _ hx ↦ nomatch hx
  have hsub : ∀ q, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → InRegions [(addrOf C.vt, vtableCall + 8)] q := fun q hq ↦
    ⟨_, List.mem_singleton.mpr rfl, BarFix.sub hq (Nat.le_refl _) (by show vtableCall + 8 ≤ 2 ^ 32; decide)⟩
  have pin : ∀ q, InRange pool poolBytes q → PoolBytes σ' T pool wp cell sc.tbs m.dmem q := fun q hq ↦ .inl (.inl ⟨hT, .inl hq⟩)
  refine
    { two := hT
      entry := ⟨rt, hE.rtPre H (by omega) hr, hready, ?_, fun q hq ↦ hE.scr_stack H (by omega) hr hq, fun _ ⟨_, hx, _⟩ ↦ (nomatch hx), fun _ _ _ ⟨_, hx, _⟩ ↦ (nomatch hx), fun q hq ↦ ?_⟩
      top := by rw [hN, hg]; omega
      low := by rw [hg]; omega
      align := by rw [hg]; have := H.align; omega
      stk := fun q h1 h2 ↦ (top_stk H hS).mpr ⟨h1, by rw [hN] at h2; omega⟩
      since := CallSince.write hs.kept PP.pool.2.2.2.2.2.2.2.2.2.2.1 (fun q hq ↦ nt q ?_) fun q hq ↦ nt q ?_
      live := fun _ hb _ _ ↦ hb
      rt := ProverX64V3Clmul.Runtime.RtAt.of_same h.run.1 hs.kept hs.same (fun q hq ↦ hq ▸ t2) fun l hl i hi e ↦ V.got l hl i hi (by rw [e]; exact inRange_self Nat.one_pos)
      tls := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hready.1.2.2.2.1 hs.kept hs.same fun i hi q hq e ↦ t3 (e ▸ cell_region (sc := { sc with lines := lines' }) hi hq)
      idle := (PoolIdle.of_pre PP).of_agree fun i hi ↦ nt _ (pin _ (inRange_lt' hi))
      ro := fun q hq ↦ ?_
      vt := fun q hq hx ↦ V.vtPool q (hsub q hq) (h.shared_back hx)
      gpc := V.gpc
      kn := fun _ hx ↦ by rw [hkn] at hx; exact (nomatch hx) }
  · exact hL.sharedApart H hE (by omega) (by omega) hr (ts := []) fun _ ⟨_, hx, _⟩ ↦ (nomatch hx)
  · obtain ⟨-, a2, a3, a4, -, a6⟩ := V.vtRo.now H hE (hsub q hq)
    refine ⟨a2, a3, fun hx ↦ a6 (stk_ret H (hE.callee_ret H (by omega) hr hx)), fun ⟨r, hr, hin⟩ ↦ a4 ⟨r, ?_, hin⟩⟩
    rwa [List.append_nil] at hr
  · rcases hq with hq | hq
    · exact pin q (BarFix.sub hq (by decide) (by decide))
    · exact .inl (.inl ⟨hT, .inr (.inl hq)⟩)
  · obtain ⟨i, h0, hi, hq⟩ := hq
    rw [(hready.1.2.2.2.1 i hi).2.2.2.2.1] at hq
    exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · refine hs.same q fun e ↦ ?_
    subst e
    rcases hq with hq | hq | hq | hq
    · exact t4 (.inl (.inr (hq.imp_right (.imp_right .inl))))
    · exact V.thread hT hq
    · obtain ⟨-, -, -, h4⟩ := V.vtRo.free _ (hsub _ hq)
      exact h4 rfl
    · exact t4 (.inl (.inr (.inr (.inr (.inr hq)))))

/-- **A byte of the body's own memory** that a job's claims may use: above the frame's stack, and in no word that the site writes. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.mine_byte (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hs : TaskStep it m s) (hq : Mine S rw own m0 q)
    (h1 : ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (gf m0 0).toNat)) (h2 : ¬ FrW C (gf m0 0) q) :
    JobByte C σ' T pool wp cell { sc with lines := lines' } (topOf m0 m) (gf m0 0) Sd lines' σ' s q := by
  have h3 := H.depth
  obtain ⟨a1, a2, a3, -, -⟩ := h.mine H (by omega) hq
  refine ⟨hs.kept q (h.mine_map H hq), fun hx ↦ a1 ?_, ⟨fun hx ↦ a2 (.inl hx), fun l hl i hi hx ↦ a3 l hl i hi ?_, fun i hi hx ↦ ?_⟩, h1, h2⟩
  · exact (h.shared_back hx).elim .inl fun hx ↦ .inr (.inl hx)
  · unfold InRange at hx
    exact (BitVec.sub_eq_iff_eq_add.mp (BitVec.eq_of_toNat_eq (by show _ = 0; omega))).trans (BitVec.zero_add _) |>.symm
  · exact hx.elim (fun hx ↦ a1 (.inr (.inr ⟨i, hi, hx⟩))) fun hx ↦ a2 (.inr (.inr ⟨i, hi, hx⟩))

/-- **A byte of read-only data** that a job's claims may read. -/
theorem RoAt.job_byte {ts : List (BitVec 64 × Nat)} (R : RoAt S σ T pool wp tb cell sc blocks rw m0 ts) (hO : OffPool σ T pool wp cell sc m0 ts) (hg : ∀ t ∈ ts, GotApart t.1 t.2)
    (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hN : ∀ x ∈ C.frW, x.1 + x.2 ≤ LocalArea.bytes) (hs : TaskStep it m s) (hq : InRegions ts q) :
    JobByte C σ' T pool wp cell { sc with lines := lines' } (topOf m0 m) (gf m0 0) Sd lines' σ' s q := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg0 : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  obtain ⟨-, a2, a3, a4, -, a6⟩ := R.now H h hq
  refine ⟨hs.kept q a2, fun hx ↦ hO q hq (h.shared_back hx), ⟨a3, fun l hl i hi hx ↦ ?_, fun i hi hx ↦ a4 ?_⟩, fun hx ↦ a6 (H.stkR.mpr (by omega)), fun ⟨x, hx, hin⟩ ↦ a6 (H.stkR.mpr ?_)⟩
  · obtain ⟨t, ht, hq⟩ := hq
    refine hg t ht l hl i hi ?_
    have e : gotAddr l + BitVec.ofNat 64 i = q := by
      unfold InRange at hx
      exact (BitVec.sub_eq_iff_eq_add.mp (BitVec.eq_of_toNat_eq (by show _ = 0; omega))).trans (BitVec.zero_add _)
    rwa [e]
  · exact hx.elim (fun hx ↦ cell_region (sc := { sc with lines := lines' }) hi hx) fun hx ↦ line_region (sc := { sc with lines := lines' }) hi hx
  · have hb := hN x hx
    have e : (gf m0 0 + BitVec.ofNat 64 x.1).toNat = (gf m0 0).toNat + x.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    omega

end

end

section
variable [LocalArea] [Host] {k : Nat} {rt : Runtime} {S Sd : Nat} {σ σ' σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)}
  {rw W : List (BitVec 64 × Nat)} {m0 m s u : MachineData} {st : MachineState} {lines' l1 : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {C : SiteC}

local notation "it" => tb + addrOf inTaskDtpoffLabel

/-- **The cut after a dispatch whose claims may keep blocks**: the body holds `own'` then, blocks that it held and blocks that the claims left. `m` is the cut before the store that sets `IN_TASK`, `s` the state at the site's start, `st` the site's end and `u` the state after the clear. The claims write bytes of the
body's own memory (`Wr`). -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.site_more (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m) (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 C.vt) (hC : C.Ok) (hT : 2 ≤ T)
    (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hN : C.N = LocalArea.bytes) (hs : TaskStep it m s) {J : BitVec 64 → Prop} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} (E : SiteTo C k rt T pool wp cell { sc with lines := lines' } (gf m0 0) Sd lines' σ' J End Wr s σ1 l1 st) (hu : TaskStep it st.data u) (h0 : WordAt u.dmem it 1 0)
    (hsp : rspOf u = rspOf st.data) (hdf : u.df = false) (hW : ∀ q, Wr q → Mine S rw own m0 q) {own' : List (BitVec 64 × Nat)}
    (how : ∀ b ∈ own', b ∈ own ∨ b ∈ σ1.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σ' T lines' m.dmem q) ∧ b ∉ ({ sc with lines := l1 } : Scratches).blocks T) (hn : own'.Nodup) :
    KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ1 l1 own' u ∧
      SameOutside m.dmem u.dmem fun q ↦ DispatchMem (Sd + drainFrame + 8) σ' pool wp T { sc with lines := lines' } m q ∨ Wr q ∨ FrW C (gf m0 0) q := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have hready := h.ready
  obtain ⟨t1, t2, t3, t4⟩ := task_off H h V (by omega)
  have trt : ¬ RtMem σ' T lines' m.dmem it := fun hx ↦ hx.elim t2 fun hx ↦ hx.elim (not_none_of_some t1) fun ⟨i, hi, hx⟩ ↦ t3 (line_region (sc := { sc with lines := lines' }) hi hx)
  have tgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ gotAddr l + BitVec.ofNat 64 i = it := fun l hl i hi e ↦ V.got l hl i hi (by rw [e]; exact inRange_self Nat.one_pos)
  have tid : ∀ q, IdMem T sc.tbs q → ¬ q = it := fun q ⟨i, _, hi, hq⟩ e ↦ t4 (.inr (.inl ⟨i, hi, .inr (e ▸ hq)⟩))
  have tcell : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes it := fun i hi hx ↦ t3 (cell_region (sc := { sc with lines := lines' }) hi hx)
  have isn : ∀ q, (s.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq ↦ by
    by_cases e : q = it
    · exact absurd hq (not_none_of_some (hs.kept q (e ▸ t1)))
    · rwa [hs.same q e] at hq
  have rts : ∀ q, RtMem σ' T lines' s.dmem q → RtMem σ' T lines' m.dmem q := fun q hx ↦ hx.imp_right (.imp_left (isn q))
  -- From the cut to the site's start: the pool stays ready.
  have hms : DispatchRt rt σ' σ' pool wp cell T { sc with lines := lines' } [] lines' m s :=
    DispatchRt.of_agree (sc := { sc with lines := lines' }) (ProverX64V3Clmul.Runtime.RtAt.of_same h.run.1 hs.kept hs.same (fun q hq ↦ hq ▸ t2) tgot) hready ⟨rfl, rfl⟩ (fun q _ hq ↦ hs.kept q hq)
      (fun q hq _ ↦ hs.same q fun e ↦ (e ▸ hq).elim (fun hq ↦ t4 (.inl hq)) fun ⟨i, hi, hq⟩ ↦ tcell i hi hq) rfl (fun _ ↦ .inl) fun q hq ↦ hs.same q (tid q hq)
  -- The site.
  have hsd : DispatchRt rt σ' σ1 pool wp cell T { sc with lines := lines' } [] l1 s st.data :=
    SiteTo.dispatchRt (sc := { sc with lines := lines' }) E hT hms.2.2.1 (fun i hi q hq hp ↦ by
      have hp : PoolByte σ T pool wp cell sc m0 q := h.disp_pool (.inl ((hms.2.2.2.1 q hp).imp_right fun ⟨i, h0, hi, hx⟩ ↦ ⟨hT, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩))
      obtain ⟨-, a2, a3⟩ := H.poolByte hp
      exact (h.back (.inr (.inr ⟨i, hi, hq⟩))).elim a2 fun hx ↦ a3 (inr_reg hx)) fun i _ _ j _ ↦ threadBlock_ne_line _ _
  have t5 : ¬ σ1.own it := fun hx ↦ trt (rts _ (E.step.2.2.2.2.1 _ hx))
  have t6 : (st.data.dmem.get? it).isSome := E.kept _ (fun hx ↦ trt (rts _ hx)) (hs.kept _ t1)
  -- To the clear.
  have hsu : DispatchRt rt σ' σ1 pool wp cell T { sc with lines := lines' } [] l1 s u := hsd.keep hu.kept hu.same (fun q hq ↦ by
      subst hq
      refine ⟨t5, fun hx ↦ hx.elim (fun hx ↦ hx.elim (fun hx ↦ ?_) fun hx ↦ t4 (.inl (.inr hx))) fun ⟨i, hi, hx⟩ ↦ tcell i hi hx⟩
      have late : ∀ i, 0 < i → i < T → InRange (σ'.thr i) threadBytes it → False := fun i h0 hi hx ↦ t4 (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl hx⟩⟩))
      rcases hsd.2.2.2.1 _ hx with hx | ⟨i, h0, hi, hx⟩
      · exact (hms.2.2.2.1 _ hx).elim (fun hx ↦ t4 (.inl (.inl hx))) fun ⟨i, h0, hi, hx⟩ ↦ late i h0 hi hx
      · exact late i h0 hi hx) tgot tid
  have hmu := hms.trans hsu (fun q _ hq ↦ hs.kept q hq) h.run.1 hready fun _ hb ↦ nomatch hb
  rw [List.append_nil] at hmu
  have hmem : SameOutside m.dmem u.dmem fun q ↦ DispatchMem (Sd + drainFrame + 8) σ' pool wp T { sc with lines := lines' } m q ∨ Wr q ∨ FrW C (gf m0 0) q := fun q hq ↦ by
    by_cases e : q = it
    · subst e
      have e1 := h0.byte (i := 0) (by omega)
      have e2 := h.inTask.byte (i := 0) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e1 e2
      rw [e1, e2]
    · have nd : ¬ DispatchMem (Sd + drainFrame + 8) σ' pool wp T { sc with lines := lines' } m q := fun hx ↦ hq (.inl hx)
      refine ((hu.same q e).trans (E.off q (fun hx ↦ nd (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))) (fun hx ↦ nd (.inr (.inr (.inr (.inl ?_))))) (fun hx ↦ nd (.inl ?_)) (fun hx ↦ nd ?_)
        (fun hx ↦ hq (.inr (.inl hx))) fun hx ↦ hq (.inr (.inr hx)))).trans (hs.same q e)
      · rcases hx with hx | ⟨i, h0, hi, hx⟩
        · exact .inr ⟨hT, hx⟩
        · exact .inl ⟨hT, .inr (.inl (by
            have h4 := (hready.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
            have h6 : 0 < workerBytes := by decide
            have h5 : workerBytes * i + workerBytes ≤ workerBytes * T := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
            unfold NoWrap at h4
            have e : (wp + BitVec.ofNat 64 (workerBytes * i)).toNat = wp.toNat + workerBytes * i := toNat_add_ofNat _ _ (by omega)
            rw [inRange_iff (by rw [e]; omega), e] at hx
            rw [inRange_iff h4]
            omega))⟩
      · rw [h.callee_stk H (by omega)]
        omega
      · rcases rts q hx with hx | hx | ⟨i, hi, hx⟩
        · exact .inr (.inl hx)
        · exact .inr (.inr (.inl hx))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
  refine ⟨h.dispatch (old := []) H (by omega) (by omega) hmu (fun q hn hq ↦ hu.kept q (E.kept q (fun hx ↦ hn (.inl (rts q hx))) (hs.kept q hq))) (fun _ hb ↦ nomatch hb) hmem
    (fun q hq ↦ hq.elim (hW q) fun hx ↦ ?_) (by rw [hsp, E.rsp, H.gf0]) hdf ?_ (fun b hb ↦ (how b hb).imp (fun hb ↦ ⟨hb, List.not_mem_nil⟩) fun hb ↦ ⟨hb.1, fun q hq ↦ .inl (hb.2.1 q hq), hb.2.2⟩) hn, hmem⟩
  · have hx := frW_frame hC hx
    rw [hN] at hx
    have hr := H.room
    rw [inRange_iff (by omega), hg] at hx
    refine .inl ⟨H.stk.mpr (by omega), fun hy ↦ ?_⟩
    have := (H.pushes (by omega)).mp hy
    omega
  · refine (HoleKept.of_sameOutside hs.same fun q hq ↦ hq ▸ t1).trans (E.hole.trans (HoleKept.of_sameOutside hu.same fun q hq ↦ hq ▸ t6))

/-- **The cut after a dispatch.** `m` is the cut before the store that sets `IN_TASK`, `s` the state at the site's start, `st` the site's end and `u` the state after the clear. The claims write bytes of the
body's own memory (`Wr`). -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.site (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m) (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 C.vt) (hC : C.Ok) (hT : 2 ≤ T)
    (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hN : C.N = LocalArea.bytes) (hs : TaskStep it m s) {J : BitVec 64 → Prop} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} (E : SiteTo C k rt T pool wp cell { sc with lines := lines' } (gf m0 0) Sd lines' σ' J End Wr s σ1 l1 st) (hu : TaskStep it st.data u) (h0 : WordAt u.dmem it 1 0)
    (hsp : rspOf u = rspOf st.data) (hdf : u.df = false) (hW : ∀ q, Wr q → Mine S rw own m0 q) :
    KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ1 l1 own u ∧
      SameOutside m.dmem u.dmem fun q ↦ DispatchMem (Sd + drainFrame + 8) σ' pool wp T { sc with lines := lines' } m q ∨ Wr q ∨ FrW C (gf m0 0) q :=
  h.site_more H V hC hT hS hN hs E hu h0 hsp hdf hW (fun _ hb ↦ .inl hb) (own_nodup h)

end

end

#guard_axioms BodyKept.pt
#guard_axioms BodyKept.site

end ProverAsm.Bus.X64.BodyKit
