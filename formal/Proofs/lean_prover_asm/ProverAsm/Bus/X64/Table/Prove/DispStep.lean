module

public import ProverAsm.Bus.X64.Table.Prove.Busy
public import ProverAsm.Runtime.ClaimAlloc
import ProverAsm.Runtime.EndState
import ProverAsm.Heavy

/-!
# A dispatch of the body of the table sumcheck

- `own_free`: a claim may write a byte of a block that the body holds.
- `job_end`: what the pool's contract leaves of a job of claims, as a job's end at a site.
- `disp_stay`: across a dispatch whose claims write held blocks, the frame but for the site's words, the other blocks and the transcript stay. The states are those with `IN_TASK` cleared.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Runtime.X64.DispSite

set_option Elab.async false

/-- The frame's ranges that the site writes. -/
@[expose] public def siteRanges (C : SiteC) : List (Nat × Nat) := C.frW.map fun s ↦ (s.1, s.1 + s.2)

/-- **What a step leaves as it was** whose job writes `Wr` in held blocks: RBP, the frame but for the ranges `L`, the other bytes of the held blocks `own`, and the regions that the body writes. -/
public structure Across (c : TCall) (L : List (Nat × Nat)) (own : List (BitVec 64 × Nat)) (Wr : BitVec 64 → Prop) (m m' : MachineData) : Prop where
  rbp : reg m' .rbp = reg m .rbp
  frame : FrSame c.m0 L m.dmem m'.dmem
  blocks : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ Wr q → m'.dmem.get? q = m.dmem.get? q
  own : ∀ q, InRegions (ownWrites c) q → m'.dmem.get? q = m.dmem.get? q

public section

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {vt : Label} {q : BitVec 64}

/-- **A byte of a held block** is off the stack and none that the site or the pool's threads only read. -/
theorem own_free (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m) (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hT : 2 ≤ T) (hS : Sd + drainFrame + 8 + depth m0 ≤ S)
    {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) : ¬ scratchRet (topOf m0 m) (LocalArea.bytes + (Sd + drainFrame + 8)) q ∧ ¬ ReadOnly cell vt q := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  refine ⟨fun hx ↦ h.own_stk H hb hq (H.stkR.mpr ?_), fun hx ↦ ?_⟩
  · have := (top_stk H hS).mp hx
    omega
  have src : (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ InRegions (sc.regions T ++ (rw ++ blocks)) q → False := fun a1 a2 a3 ↦ by
    rcases h.own_src hb hq with (hy | hy | ⟨i, hi, hy⟩) | hy
    · exact a2 hy
    · exact not_none_of_some a1 hy
    · exact a3 (inl_reg (line_region hi hy))
    · exact a3 (inr_reg (inr_reg hy))
  rcases hx with hx | hx | hx | hx
  · exact h.own_pool H hb hq (.inl (.inr (hx.imp_right (.imp_right .inl))))
  · obtain ⟨-, a2, -, a4⟩ := H.threadRo hT q hx
    exact src ((H.start hT).1 q (.inr hx)) a2 a4
  · have hv : InRegions [(addrOf vt, vtableCall + 8)] q := ⟨_, List.mem_singleton.mpr rfl, BarFix.sub hx (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩
    obtain ⟨a1, a2, -, -⟩ := V.vtRo.free q hv
    obtain ⟨r, hr, hin⟩ := hv
    exact src (BarFix.mapped (V.vtRo.map r hr) hin) a1 a2
  · exact h.own_pool H hb hq (.inl (.inr (.inr (.inr (.inr hx)))))

omit [LocalArea] in
/-- **What the pool's contract leaves of a job of claims**, as a job's end at a site: `Ends` from the facts of all claims, whose tasks are all. -/
theorem job_end {off : Nat} {tbs : Nat → BitVec 64} {job : Job} {l : Nat → BitVec 64 × Nat} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} {m : MachineData}
    {w : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {Wr : BitVec 64 → Prop} {Ends : DataMem → Prop} {γ : Ghost} {d : DataMem} (hoff : sc.off = off) (htbs : sc.tbs = tbs)
    (hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    (h : LocalReal (dispOf rt Sd T tbs off job cell σ l 0 m slot priv stop (fun _ ↦ 0) m.dmem) False w Q γ d) (hw : ∀ c q, ClaimOf T job.tasks c → w c q → Wr q)
    (hQ : ∀ cs, Tiles T 0 job.tasks cs → (∀ c ∈ cs, ClaimOf T job.tasks c ∧ ∃ bs, Q c bs d) → Ends d) :
    (∃ σ' l', JobEnd rt T wp sc Sd l σ Wr (fun _ d _ _ ↦ Ends d) m d σ' l') ∧ Woken T wp σ.thr m.dmem d ∧ (WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs d) := by
  subst hwp hoff htbs
  obtain ⟨⟨cs, gs, l', ht, hq, -, hU, hst, -, hhole, hkept, -, hso⟩, hwk, hid⟩ := h
  obtain ⟨-, hl2⟩ := hU id
  have hcof : ∀ (a n : Nat) (cs : List Claim), Tiles T a n cs → ∀ c ∈ cs, ClaimOf T n c := fun a n cs ↦ by
    induction cs generalizing a with
    | nil => exact fun _ _ h ↦ absurd h List.not_mem_nil
    | cons k cs ih => exact fun ⟨h1, h2, h3, h4, h5⟩ c hc ↦ (List.mem_cons.mp hc).elim (fun h ↦ by subst h; exact ⟨by omega, h3, h4⟩) fun h ↦ ih _ h5 c h
  have hco := hcof _ _ _ ht
  refine ⟨⟨γ.rt, l', hst, hhole, hkept, fun q hq hn ↦ ?_, hQ cs ht fun c hc ↦ ⟨hco c hc, _, (hq c hc).1⟩⟩, hwk, hid⟩
  by_cases hs : ∃ w < T, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q
  · obtain ⟨w, hw, hs⟩ := hs
    exact hl2 w hw q hs
  · refine hso q ?_
    rintro ((hx | hx | hx | hx) | hx | hx | ⟨c, hc, hx⟩)
    · exact hq (.inl hx)
    · exact hq (.inr (.inl (.inl hx)))
    · exact hq (.inr (.inl (.inr hx)))
    · exact hq (.inr (.inr (.inl hx)))
    · exact hq (.inr (.inr (.inr hx)))
    · exact hs hx
    · exact hn (hw c q (hco c hc) hx)

omit [LocalArea] in
/-- **What the pool's contract leaves of a job with slots**, as a job's end at a site: `Ends` from the slots after the workers' claims, the facts of all claims, and the blocks that the claims kept, which are
live, lie in memory that the runtime could hand out at the start, are no scratch's line, and no two claims keep one. -/
theorem slot_end {off : Nat} {tbs : Nat → BitVec 64} {job : Job} {l : Nat → BitVec 64 × Nat} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} {m : MachineData} {K : Slots}
    {w : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {Wr : BitVec 64 → Prop} {Ends : DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {γ : Ghost} {d : DataMem} (hoff : sc.off = off) (htbs : sc.tbs = tbs)
    (hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    (h : SlotReal (dispOf rt Sd T tbs off job cell σ l 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False K w Q γ d) (hw : ∀ c q, ClaimOf T job.tasks c → w c q → Wr q)
    (hQ : ∀ (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) l', Tiles T 0 job.tasks cs → (∀ c ∈ cs, ClaimOf T job.tasks c ∧ Q c (gs c) d ∧ ∀ b ∈ gs c, b ∈ γ.rt.live ∧ ∀ i < T, b ∉ lineTok (l' i)) → (∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ∀ b ∈ gs c, b ∉ gs c') →
      (∀ i < T, K.I i (cs.filter (·.worker == i)) d ∧ ∀ b ∈ K.H i d, (∃ c ∈ cs, c.worker = i ∧ b ∈ gs c) ∧ b ∈ γ.rt.live ∧ ∀ q, InRange b.1 b.2 q → RtMem σ T l m.dmem q) → Ends d γ.rt l') :
    (∃ σ' l', JobEnd rt T wp sc Sd l σ Wr (fun _ d σ1 l1 ↦ Ends d σ1 l1) m d σ' l') ∧ Woken T wp σ.thr m.dmem d ∧ (WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs d) := by
  subst hwp hoff htbs
  obtain ⟨cs0, gs0, h0, hsl, ⟨cs, gs, l', ht, hq, hap, hU, hst, -, hhole, hkept, -, hso⟩, hwk, hid⟩ := h
  obtain ⟨-, hl2⟩ := hU id
  have hco : ∀ c ∈ cs, ClaimOf T job.tasks c := ht.claimOf
  obtain rfl := ht.eq_of_subset h0 fun c hc ↦ (hq c hc).1.2.1
  refine ⟨⟨γ.rt, l', hst, hhole, hkept, fun q hq' hn ↦ ?_, hQ cs gs l' ht (fun c hc ↦ ⟨hco c hc, (hq c hc).1.1, fun b hb ↦ ⟨((hq c hc).2 b hb).1, ((hq c hc).2 b hb).2.1⟩⟩) hap fun i hi ↦ ⟨(hsl i hi).1, fun b hb ↦ ?_⟩⟩, hwk, hid⟩
  · by_cases hs : ∃ w < T, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q
    · obtain ⟨w, hw, hs⟩ := hs
      exact hl2 w hw q hs
    · refine hso q ?_
      rintro ((hx | hx | hx | hx) | hx | hx | ⟨c, hc, hx⟩)
      · exact hq' (.inl hx)
      · exact hq' (.inr (.inl (.inl hx)))
      · exact hq' (.inr (.inl (.inr hx)))
      · exact hq' (.inr (.inr (.inl hx)))
      · exact hq' (.inr (.inr (.inr hx)))
      · exact hs hx
      · exact hn (hw c q (hco c hc) hx)
  · obtain ⟨⟨c, hc, hcw, hb'⟩, h2, h3⟩ := (hsl i hi).2 b hb
    exact ⟨⟨c, hc, hcw, (hq c hc).1.2.2 ▸ hb'⟩, h2, h3⟩

omit [LocalArea] [Kraken.Labels] in
/-- A task is one of a claim of the tiling. -/
theorem tiles_task {t : Nat} : ∀ {a n : Nat} {cs : List Claim}, Tiles T a n cs → a ≤ t → t < n → ∃ c ∈ cs, c.start ≤ t ∧ t < c.stop
  | a, n, [], h, h1, h2 => absurd (show n ≤ a from h) (by omega)
  | a, n, k :: cs, ⟨e, _, _, _, h5⟩, h1, h2 => by
    rcases Nat.lt_or_ge t k.stop with h | h
    · exact ⟨k, .head _, by omega, h⟩
    · obtain ⟨c, hc, h⟩ := tiles_task h5 h h2
      exact ⟨c, .tail _ hc, h⟩

end

section
variable [Host] {c : TCall} {k Sd : Nat} {σ' σ1 : RtState} {lines l1 : Nat → BitVec 64 × Nat} {own bs : List (BitVec 64 × Nat)} {s : MachineData} {st : MachineState} {C : SiteC}

/-- **After a job at the site**: the call goes on, with what the job does not write as it was. -/
theorem disp_keep (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own (clr (itOf c) s)) (hi : (s.dmem.get? (itOf c)).isSome) (V : SiteHome c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) c.m0 C.vt)
    (hC : C.Ok) (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) (hN : C.N = 3840) (hbp : (Reg64.rbp, RV.kept) ∈ C.regs) {J : BitVec 64 → Prop}
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {Wr : BitVec 64 → Prop}
    (E : SiteTo C k c.rt c.T c.pool c.wp c.cell { c.sc with lines := lines } (gf c.m0 0) Sd lines σ' J End Wr s σ1 l1 st) (hW : ∀ q, Wr q → InRegions own q) :
    KeptC c (depth c.m0) σ1 l1 own (clr (itOf c) st.data) ∧ (st.data.dmem.get? (itOf c)).isSome ∧ Across c (siteRanges C) own Wr (clr (itOf c) s) (clr (itOf c) st.data) := by
  have hd := H.depth
  have hr := H.rsp
  have eB : LocalArea.bytes = 3840 := rfl
  have tk := taskStep_clr hi
  have hrt : ¬ RtMem σ' c.T lines s.dmem (itOf c) := fun hx ↦ h.task_rt H (hx.imp_right (.imp_left fun hx ↦ absurd hx (not_none_of_some hi)))
  have i1 : (st.data.dmem.get? (itOf c)).isSome := E.kept _ hrt hi
  have hu : TaskStep (itOf c) st.data (clr (itOf c) st.data) := ⟨fun q hq ↦ clr_off hq, fun q hq ↦ by rwa [clr_some i1]⟩
  have hz : ProverAsm.Runtime.WordAt (clr (itOf c) st.data).dmem (itOf c) 1 0 := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, clr_self]
  obtain ⟨k1, hsame⟩ := h.site H V hC hT hS (hN.trans eB.symm) tk E hu hz rfl E.df fun q hq ↦ .inr (.inr (hW q hq))
  have hg : (gf c.m0 0).toNat = (rspOf c.m0).toNat - depth c.m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have fst : ∀ q, FrW C (gf c.m0 0) q → scratchRet c.m0 c.S q := fun q hq ↦ by
    have hx := frW_frame hC hq
    rw [hN, inRange_iff (by omega), hg] at hx
    exact H.stkR.mpr (by omega)
  refine ⟨k1, i1, (E.regs _ hbp), fun i hi hr' ↦ ?_, fun b hb q hq hw ↦ hsame q fun hx ↦ ?_, fun q hq ↦ hsame q fun hx ↦ ?_⟩
  · have hv : (gf c.m0 i).toNat = (rspOf c.m0).toNat - depth c.m0 + i := H.gf_nat (by omega)
    refine hsame _ fun hx ↦ ?_
    rcases hx with hx | hx | ⟨x, hx, hin⟩
    · exact h.stk_keep_disp H hS (by omega) (by omega) hx
    · obtain ⟨b, hb, hin⟩ := hW _ hx
      exact h.own_stk H hb hin (H.slot_stk (by omega))
    · have h2 : x.1 + x.2 ≤ C.N := (hC.frW x hx).1
      have e : (gf c.m0 0 + BitVec.ofNat 64 x.1).toNat = (gf c.m0 0).toNat + x.1 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e, hv, hg] at hin
      have := hr' _ (List.mem_map_of_mem hx)
      simp only at this
      omega
  · rcases hx with hx | hx | hx
    · exact h.own_keep_disp H hS hb hq hx
    · exact hw hx
    · exact h.own_stk H hb hq (fst q hx)
  · rcases hx with hx | hx | hx
    · rcases h.disp_back hx with hx | hx | hx
      · have h2 := (h.callee_stk H hS).mp hx
        exact H.stk_blocks (H.stkR.mpr (by omega)) (inl_reg hq)
      · exact (h.back hx).elim (H.rw_rt hq).2 (H.rw_blocks hq)
      · exact (H.poolByte (h.disp_pool hx)).2.2 (inl_reg hq)
    · obtain ⟨b, hb, hin⟩ := hW q hx
      exact h.own_rw H hb hin hq
    · exact H.stk_blocks (fst q hx) (inl_reg hq)

/-- **Across a dispatch.** `s` is the state at the site's start and `st` its end, both with `IN_TASK` set. The claims write held blocks, none of `bs`. -/
theorem disp_stay (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own (clr (itOf c) s)) (hi : (s.dmem.get? (itOf c)).isSome) (V : SiteHome c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) c.m0 C.vt)
    (hC : C.Ok) (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) (hN : C.N = 3840) (hbp : (Reg64.rbp, RV.kept) ∈ C.regs) {J : BitVec 64 → Prop}
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {Wr : BitVec 64 → Prop}
    (E : SiteTo C k c.rt c.T c.pool c.wp c.cell { c.sc with lines := lines } (gf c.m0 0) Sd lines σ' J End Wr s σ1 l1 st) (hW : ∀ q, Wr q → InRegions own q)
    (hbs : ∀ b ∈ bs, b ∈ own ∧ ∀ q, InRange b.1 b.2 q → ¬ Wr q) :
    KeptC c (depth c.m0) σ1 l1 own (clr (itOf c) st.data) ∧ (st.data.dmem.get? (itOf c)).isSome ∧ Stay c (siteRanges C) bs (clr (itOf c) s) (clr (itOf c) st.data) := by
  obtain ⟨k1, i1, A⟩ := disp_keep H h hi V hC hT hS hN hbp E hW
  exact ⟨k1, i1, A.rbp, A.frame, fun b hb q hq ↦ A.blocks b (hbs b hb).1 q hq ((hbs b hb).2 q hq), A.own⟩

/-- **The same where the claims kept blocks**: the thread may hold them then. -/
theorem disp_more (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own (clr (itOf c) s)) (hi : (s.dmem.get? (itOf c)).isSome) (V : SiteHome c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) c.m0 C.vt)
    (hC : C.Ok) (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) (hN : C.N = 3840) {J : BitVec 64 → Prop} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {Wr : BitVec 64 → Prop}
    (E : SiteTo C k c.rt c.T c.pool c.wp c.cell { c.sc with lines := lines } (gf c.m0 0) Sd lines σ' J End Wr s σ1 l1 st) (hW : ∀ q, Wr q → InRegions own q) {own' : List (BitVec 64 × Nat)}
    (how : ∀ b ∈ own', b ∈ own ∨ b ∈ σ1.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σ' c.T lines (clr (itOf c) s).dmem q) ∧ b ∉ ({ c.sc with lines := l1 } : Scratches).blocks c.T) (hn : own'.Nodup) :
    KeptC c (depth c.m0) σ1 l1 own' (clr (itOf c) st.data) := by
  have eB : LocalArea.bytes = 3840 := rfl
  have tk := taskStep_clr hi
  have hrt : ¬ RtMem σ' c.T lines s.dmem (itOf c) := fun hx ↦ h.task_rt H (hx.imp_right (.imp_left fun hx ↦ absurd hx (not_none_of_some hi)))
  have i1 : (st.data.dmem.get? (itOf c)).isSome := E.kept _ hrt hi
  have hu : TaskStep (itOf c) st.data (clr (itOf c) st.data) := ⟨fun q hq ↦ clr_off hq, fun q hq ↦ by rwa [clr_some i1]⟩
  have hz : ProverAsm.Runtime.WordAt (clr (itOf c) st.data).dmem (itOf c) 1 0 := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, clr_self]
  exact (h.site_more H V hC hT hS (hN.trans eB.symm) tk E hu hz rfl E.df (fun q hq ↦ .inr (.inr (hW q hq))) how hn).1

end

end

#guard_axioms own_free
#guard_axioms job_end
#guard_axioms disp_keep
#guard_axioms disp_stay
#guard_axioms disp_more
#guard_axioms slot_end

end ProverAsm.Bus.X64.Table.Prove
