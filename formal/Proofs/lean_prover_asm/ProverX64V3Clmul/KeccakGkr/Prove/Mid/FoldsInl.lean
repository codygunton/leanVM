module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsSite
public import ProverAsm.Runtime.X64.AllocLone

/-!
# `Witness::prove`'s `BitFold` dispatch where the site calls the trampoline itself (x86-64)

With fewer than two groups or one thread, the site calls the job's trampoline on all groups. The trampoline is the claims' code, whose proof holds for
any other claims beside it (`AllocGo`); alone, it is a run of the program on the C library's contracts (`AllocGo.lone`).

- `FoldsInlPre`, `folds_inlPre`: at the trampoline's entry from the inline path;
- `folds_tramp`: the trampoline's call in the shape of a dispatch's;
- `folds_inl`: the inline path, to the dispatch's end as the pool's path leaves it (`FoldsEnd`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.KeccakGkr.OpenFolds2 (foldCalls)
open ProverX64V3Clmul.BitFold (newStack)

@[expose] public section

/-- **At the trampoline's entry**, called by the site with `Si` bytes of stack, the head's data `d0`: the job's bytes as at the head, and none of them,
of the stack and of the workers' scratches the runtime's or each other's. -/
structure FoldsInlPre [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d0 : MachineData) (Si : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop where
  read : ∀ q, FoldsRd c g q → m.dmem.get? q = d0.dmem.get? q
  kept : Kept d0.dmem m.dmem
  job : ∀ q, FoldsJb c g q → (m.dmem.get? q).isSome ∧ ¬ σc.own q ∧ GotApart q 1 ∧ ¬ scratchRet m Si q
  stk : ∀ q, scratchRet m Si q → ¬ σc.own q ∧ GotApart q 1
  rt : RtAt c.rt σc m.dmem
  tls : TlsScratch σc c.X.T c.X.tbs c.X.off lines m.dmem
  cells : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q → ¬ FoldsJb c g q ∧ ¬ scratchRet m Si q

/-- The `BitFold`s with their blocks, in the shape of a dispatch's `Val`. -/
def FoldsVal [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d0 : MachineData) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (σ' : RtState)
    (ls' : Nat → BitVec 64 × Nat) (_ m' : MachineData) : Prop := ∃ tn, FoldsNew c g σ ls d0 σ' ls' tn m'.dmem

end

public section

/-- **The workers' scratches across a run of an allocating function** that writes none of their cells. -/
theorem tls_lone [Kraken.Labels] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {σ0 σ : RtState} {W : BitVec 64 → Prop} {bs : List (BitVec 64 × Nat)}
    {lines : Nat → BitVec 64 × Nat} {m0 m : MachineData} (h : TlsScratch σ0 T tbs off lines m0.dmem) (L : LoneAt rt S σ0 W [] σ0.live m0 σ bs m)
    (hW : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ W q ∧ ¬ scratchRet m0 S q) : TlsScratch σ T tbs off lines m.dmem := by
  have nz : ∀ {q}, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ Topo.Zone σ0 [] m0 q := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (not_isNone_of_isSome h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  intro i hi
  obtain ⟨⟨a1, a2, a3, ⟨len, a4, a5⟩, ⟨s, a6, a7⟩, a8, a9, a10, a11, a12⟩, h2, h3, h4, h5, h6, h7⟩ := h i hi
  have hcb : ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → (m0.dmem.get? q).isSome ∧ ¬ Topo.Zone σ0 [] m0 q := fun q hq ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hq
    have hm : (m0.dmem.get? q).isSome := e ▸ a11 j hj
    exact ⟨hm, nz hm (h4 q hq).1⟩
  have hsame : ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → m.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    L.body.same q fun hx ↦ hx.elim (hcb q hq).2 fun hx ↦ hx.elim (hW i hi q hq).1 (hW i hi q hq).2
  have w : ∀ {o n v : Nat}, o + n ≤ scratchCellBytes → WordAt m0.dmem (scratchCell (tbs i) off + BitVec.ofNat 64 o) n v →
      WordAt m.dmem (scratchCell (tbs i) off + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_add_ofNat]
    exact hsame _ (inRange_of_lt _ (by omega))
  have hlive : ∀ b ∈ σ0.live, b ∈ σ.live := fun b hb ↦ L.live.mem_iff.mpr (List.mem_append_right _ hb)
  have hnew : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → (∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun q h1 h2 h3 b hb hq ↦
    (L.body.new b hb).elim (fun h ↦ h3 b h hq) fun h ↦ nz h1 h2 (h q hq)
  have hno : ∀ {q}, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ σ.own q := fun h1 h2 ho ↦ nz h1 h2 (L.body.own _ ho)
  refine ⟨⟨?_, w (o := 8) (by decide) a2, w (o := 16) (by decide) a3, ⟨len, w (o := 24) (by decide) a4, a5⟩, ⟨s, w (o := 32) (by decide) a6, a7⟩, a8, a9, ?_,
    fun j hj ↦ by rw [hsame _ (inRange_of_lt _ hj)]; exact a11 j hj, a12⟩, fun h0 ↦ hlive _ (h2 h0), h3, fun q hq ↦ ⟨hno (hcb q hq).1 (h4 q hq).1, (h4 q hq).2⟩, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have := w (o := 0) (n := 8) (v := 0) (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact a1)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · intro j hj
    have h0 : 0 < (lines i).2 := by by_contra h0; rw [Nat.le_zero.mp (Nat.not_lt.mp h0)] at hj; omega
    exact (L.body.at_.2.1.2.2 _ (hlive _ (h2 h0))).1 j hj
  · rw [show σ.tls = σ0.tls from L.body.thr.1]; exact h5
  · obtain ⟨b1, b2, b3⟩ := h6 q hq
    exact ⟨L.body.kept q (nz b1 b2) b1, hno b1 b2, b3⟩
  · rcases hq with hq' | hq'
    · exact hnew q (hcb q hq').1 (h4 q hq').1 (h7 q (.inl hq'))
    · obtain ⟨b1, b2, -⟩ := h6 q hq'
      exact hnew q b1 b2 (h7 q (.inr hq'))

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {sps : List (BitVec 64)} {lines : Nat → BitVec 64 × Nat} {σc : RtState}

/-- **The trampoline's call in the shape of a dispatch's**: a claim's stop at a refused allocation, or its return with the `BitFold`s. -/
theorem folds_tramp (he : Entry c) {d0 : MachineData} (hP : P746 c g d0) (hr : RunAt c lines (blk731 c g) (sp1 c) σc d0)
    (hlay : (layF c g sps).In (FoldsRd c g) d0.dmem) {kT kn : Nat} (hpT : Placed OpenStepSumsClosure02.code kT) (hpn : Placed Field.BitFoldNew.code kn)
    {tb : BitVec 64} (L : LoneLib c.rt tb) (hho : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d) {Si : Nat} (hS : 216 + newStack c.rt.budget ≤ Si) :
    ProverX64V3Clmul.DispKit.CallOrStop (ClaimNull (foldCalls kT kn)) (Kraken.label! kitK1.kit.tramp)
      (fun m ↦ reg m .rdi = kitK1.kit.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 (nG c) ∧ 0 < nG c ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧
        m.df = false ∧ WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ FoldsInlPre c g d0 Si σc lines m)
      (ProverX64V3Clmul.DispKit.DispPost Si (fun _ ↦ False) (InRange (g 108) (56 * nG c)) c.rt σc c.X.T c.X.tbs c.X.off lines (FoldsVal c g d0)) := by
  rintro m ⟨p1, p2, p3, p4, p5, p6, p7, -, -, P⟩
  have hle := nG_le hP
  have hnz : ∀ {q}, (m.dmem.get? q).isSome → ¬ σc.own q → ¬ Topo.Zone σc [] m q := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (not_isNone_of_isSome h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hself : ∀ {q l i}, l ∈ runtimeSyms → i < 8 → GotApart q 1 → q ≠ gotAddr l + BitVec.ofNat 64 i := fun {q l i} hl hi hg e ↦
    hg l hl i hi (by rw [← e]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  have h0 : LonePre c.rt Si σc (FoldsRd c g) (InRange (g 108) (56 * nG c)) [] σc.live m := {
    rt := ⟨p5, P.rt.1, P.rt.2.1, fun q hq ↦ (P.stk q hq).1, P.rt.2.2, fun l hl i hi hq ↦ hself hl hi (P.stk _ hq).2 rfl⟩
    live := .refl _
    off := fun q ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
    use := fun q hq ↦ ⟨(P.job q hq).1, hnz (P.job q hq).1 (P.job q hq).2.1⟩
    got := fun l hl i hi hq ↦ hself hl hi (P.job _ (.inr hq)).2.2.1 rfl
    hole := hho σc _ P.rt }
  let x : OpenFolds.Ctx 2 := ⟨layF c g sps, c.rt, Si, c.rt.budget, m, tb, 0, nG c, FoldsRd c g, InRange (g 108) (56 * nG c), ClaimNull (foldCalls kT kn)⟩
  have hx : x.Ok := {
    stack := p5, room := hS, budget := Nat.le_refl _, df := p7, align := p6, rdi := p1
    rsi := by show (reg m .rsi).toNat = 0; rw [p2]; rfl
    rdx := by show (reg m .rdx).toNat = nG c; rw [p3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    lt := p4, le := Nat.le_refl _
    lay := hlay.agree (fun _ h ↦ h) P.read
    got := ⟨fun l hl ↦ ⟨(P.rt.2.2.1 l hl).1, (P.rt.2.2.1 l hl).2.1⟩, fun q hq ↦ (P.stk q hq).2⟩
    fix := fun q hq ↦ by
      rcases hq with hq | ⟨l, hl, -, hin⟩
      · exact ⟨(P.job q (.inl hq)).2.2.2, folds_sep he hP hr hq⟩
      · obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
        exact ⟨fun hs ↦ hself hl hj (P.stk q hs).2 e, fun hw ↦ hself hl hj (P.job q (.inr hw)).2.2.1 e⟩
    wstk := fun q hq ↦ (P.job q (.inr hq)).2.2.2
    outNw := hP.p.p.nw
    out := fun t _ ht ↦ ⟨fun i hi ↦ (P.job _ (.inr (outA_buf (sps := sps) ht (inRange_of_lt _ hi)))).1, fun i hi ↦ outA_buf (sps := sps) ht (inRange_of_lt _ hi)⟩ }
  have hgo := OpenFolds2.claim_go hx hpT hpn fun _ h ↦ h
  rw [show Kraken.label! kitK1.kit.tramp = Host.addrOf (kT + 0) from hpT.label rfl]
  refine (AllocGo.lone L h0 _ [] σc ⟨m, Host.addrOf (kT + 0)⟩ h0.start hgo).monoR fun st h ↦ h.symm.imp_left fun ⟨σ', bs, A, D⟩ ↦ ⟨D.pc, D.rsp, ?_⟩
  have hz : ∀ {q}, Topo.Zone σc [] m q → RtMem σc c.X.T lines m.dmem q := fun hz ↦
    hz.elim .inl fun hz ↦ hz.elim (fun h ↦ .inr (.inl h)) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hsR : ∀ {q}, InRange (rspOf m) 8 q → st.data.dmem.get? q = m.dmem.get? q := fun hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact D.ret j hj
  have hborn : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines m.dmem q := fun b hb hn q hq ↦
    hz ((A.body.new b hb).resolve_left hn q hq)
  have htls := tls_lone P.tls A fun i hi q hq ↦ ⟨fun hw ↦ (P.cells i hi q hq).1 (.inr hw), (P.cells i hi q hq).2⟩
  have hold : ∀ b ∈ σc.live, b ∈ σ'.live := fun b hb ↦ A.live.mem_iff.mpr (List.mem_append_right _ hb)
  have hnd : (bs ++ σc.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (A.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp A.body.at_.2.1.2.1
  have hmn : ∀ {q}, (m.dmem.get? q).isNone → (d0.dmem.get? q).isNone := fun {q} h ↦ by
    cases hx : d0.dmem.get? q with
    | none => rfl
    | some v => exact absurd h (not_isNone_of_isSome (P.kept q (by rw [hx]; rfl)))
  -- A block that the claim keeps is none that was live.
  have hfresh : ∀ b ∈ bs, b ∉ σc.live := fun b hb hl ↦ by
    have hap := (List.pairwise_append.mp hnd).2.2 b hb b hl
    have := (A.body.at_.2.1.2.2 b (hold b hl)).2.2.2.2.1
    unfold Apart at hap
    omega
  obtain ⟨tn, hN⟩ := foldsNew_of (sps := sps) (d0 := d0) (σc := σc) (σ' := σ') (lines := lines) (lines' := lines) (d := st.data.dmem) (T := 1) (cs := [⟨0, nG c, 0⟩])
    (gs := fun _ ↦ bs) (show Tiles 1 0 (nG c) [⟨0, nG c, 0⟩] from ⟨rfl, p4, Nat.le_refl _, Nat.one_pos, Nat.le_refl _⟩)
    (fun cl hcl ↦ by
      obtain rfl := List.mem_singleton.1 hcl
      refine ⟨D.folds, fun b hb ↦ ⟨A.live.mem_iff.mpr (List.mem_append_left _ hb), fun w hw hl ↦ ?_, .inl (hfresh b hb)⟩⟩
      unfold lineTok at hl
      split at hl
      next h => exact hfresh b hb (List.mem_singleton.1 hl ▸ (P.tls w hw).2.1 h)
      next => exact absurd hl List.not_mem_nil)
    (fun cl h1 cl' h2 hne ↦ absurd ((List.mem_singleton.1 h1).trans (List.mem_singleton.1 h2).symm) hne) A.body.at_.2.1 (fun w hw h ↦ (htls w hw).2.1 h)
    fun b hb hn q hq ↦ (hborn b hb hn q hq).imp_right fun h ↦ h.imp_left hmn
  refine ⟨⟨D.regs, fun q hq hm ↦ A.body.kept q (fun h ↦ hq (hz h)) hm⟩, D.df, σ', lines,
    ⟨A.body.at_, htls, fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩), fun b hb _ ↦ hold b hb, fun q hq ↦ hz (A.body.own q hq), hborn, A.body.thr⟩, fun q hq ↦ ?_, tn, hN⟩
  by_cases hret : InRange (rspOf m) 8 q
  · exact hsR hret
  refine A.body.same q fun h ↦ ?_
  rcases h with h | h | h
  · exact hq (.inr (.inr (.inr (hz h))))
  · exact hq (.inr (.inr (.inl h)))
  · refine hq (.inl ?_)
    obtain ⟨s1, s2, -⟩ := p5
    have e : (rspOf m - BitVec.ofNat 64 Si).toNat = (rspOf m).toNat - Si := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratchRet at h
    unfold scratch
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hret
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega

/-- **At the trampoline's entry from the inline path.** -/
theorem folds_inlPre (he : Entry c) {st0 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st0 (rtRel (RelC c)))
    (hr : RunAt c lines (blk731 c g) (sp1 c) σc st0.data) {Si : Nat} (hSi : Si + 8 ≤ c.S) {st : MachineState}
    (h : ProverX64V3Clmul.DispKit.AtTramp kitK1.kit k c (nG c) st0.data st) : FoldsInlPre c g st0.data Si σc lines st.data := by
  have hP := hA.p
  have hh := foldsHeadK hA hr
  have hk := hh.kit he (foldsVt_kit he)
  have hI := hk.inv
  have hf := hI.fr
  have hdisp := hr.disp
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hbyte := fun {q} (hq : FoldsJb c g q) ↦ folds_byte he hP hr hq
  have hstk : ∀ {q}, scratchRet st.data Si q → kitK1.kit.Stk c q := fun {q} hq ↦ ProverX64V3Clmul.DispKit.scratchRet_stk hf h.rsp hSi hq
  have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hlow : ∀ {q}, scratchRet st.data Si q → q.toNat < c.base.toNat + 16 := fun {q} hq ↦ by
    have e1 : (c.base + 8#64 - BitVec.ofNat 64 Si).toNat = c.base.toNat + 8 - Si := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
    unfold scratchRet at hq
    rw [show rspOf st.data = c.base + 8#64 from h.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
    omega
  have hnst : ∀ {q}, FoldsJb c g q → ¬ scratchRet st.data Si q := fun {q} hq hs ↦ by
    have h1 := (hbyte hq).stack ((stk_iff he).mp (hstk hs))
    have := hlow hs
    omega
  have hcellS : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q → Used c.X lines st0.data.dmem q := fun i hi q hq ↦
    .inr (.inr (.inl ⟨i, hi, hq⟩))
  refine ⟨fun q hq ↦ pub_job hI h.keep (l := "malloc") (by simp [runtimeSyms]) (.inl (hbyte (.inl hq))), h.keep.kept,
    fun q hq ↦ ⟨h.keep.kept q (hbyte hq).map, (hbyte hq).own, (hbyte hq).got, hnst hq⟩,
    fun q hq ↦ ⟨hI.stkOwn q (hstk hq), fun l hl i hi hin ↦ hI.stkGot l hl i hi (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin ▸ hstk hq)⟩, h.keep.rtAt hI,
    ProverX64V3Clmul.DispKit.tls_of_same hI.tls h.keep.kept h.keep.same fun i hi q hq hx ↦ ?_,
    fun i hi q hq ↦ ⟨fun hj ↦ (hbyte hj).shared (hcellS i hi q hq), fun hs ↦ hr.stackX q (.inl ((stk_iff he).mp (hstk hs))) (used_shared (hcellS i hi q hq))⟩⟩
  have hs := used_shared (hcellS i hi q hq)
  rcases hx with hx | hx | hx | hx
  · exact (hdisp.apart q (.inr (.inl (by rw [hx]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
  · exact hr.stackX q (.inl (frame_scratch he hx)) hs
  · exact (hdisp.apart q (.inl ⟨hx.1, .inl hx.2⟩)).2.2.2.1 i hi hq
  · exact hr.stackX q (.inl (he.out_stack hx).1) hs

/-- **The `BitFold`s' dispatch where the site calls the trampoline itself**: a stop at a refused allocation, or the dispatch's end. -/
theorem folds_inl (hp : Placed WitnessProve.code k) (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st0 (rtRel (RelC c))) (hlay : (layF c g sps).In (FoldsRd c g) st0.data.dmem)
    (hr : RunAt c lines (blk731 c g) (sp1 c) σc st0.data) {kT kn : Nat} (hpT : Placed OpenStepSumsClosure02.code kT)
    (hpn : Placed Field.BitFoldNew.code kn) {tb : BitVec 64} (L : LoneLib c.rt tb) (hho : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d) {Si : Nat}
    (hS : 216 + newStack c.rt.budget ≤ Si) (hSi : Si + 8 ≤ c.S) {st1 : MachineState} (h : ProverX64V3Clmul.DispKit.AtInl kitK1.kit k c kitRs1 st0.data st1) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (foldCalls kT kn) st ∨ ∃ lines' σ' tn, FoldsEnd k c g st0 lines σc lines' σ' tn st) st1 := by
  have hP := hA.p
  have hh := foldsHeadK hA hr
  have hk := hh.kit he (foldsVt_kit he)
  have hdisp := hr.disp
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hBf : ∀ q, InRange (g 108) (56 * nG c) q → ∃ b ∈ blk731 c g, InRange b.1 b.2 q := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := buf_blk hP hq
    exact ⟨b, List.mem_append_right _ hb, hin⟩
  refine (ProverX64V3Clmul.DispKit.inl_done kitD1 kitI1 hp hk (bf_kit he hh hBf) hSi (PreI := fun σ ls m ↦ FoldsInlPre c g st0.data Si σ ls m)
    (folds_tramp he hP hr hlay hpT hpn L hho hS) (fun st' h' ↦ folds_inlPre he hA hr hSi h') (fun h0 ↦ ?_) h).mono
    fun st' h' ↦ h'.imp_right fun ⟨σ', lines', h'⟩ ↦ ?_
  · have e : foldsNb c (fun _ ↦ (0, 0)) = [] := by unfold foldsNb; rw [h0]; rfl
    exact ⟨fun _ ↦ (0, 0), fun t ht ↦ absurd ht (by omega), fun b hb ↦ by rw [e] at hb; exact absurd hb List.not_mem_nil,
      fun b hb ↦ by rw [e] at hb; exact absurd hb List.not_mem_nil, by rw [e]; exact .nil⟩
  have E := atDone_of he hh kitD1.okSl hP.p.p.run.2.1 hBf h'
  obtain ⟨m, m', ⟨tn, hN⟩, hm⟩ := E.val
  have A := E.away _ hN.new
  have hnbF := newBlocks_fixed hdisp hN.new
  refine ⟨lines', σ', tn, E.pc, E.rsp, E.regs, E.same.1, fun q hq ↦ E.same.2 q fun hx ↦ hq ?_, E.slots (48, 8, .it) (by simp [kitK1]),
    ⟨fun t ht ↦ ?_, hN.new, hN.pos, hN.apart⟩, A⟩
  · rcases hx with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr hx))
  · -- the clear of `IN_TASK` leaves the output and the blocks alone
    have hb := fun b (hb : b ∈ foldBl (rowM c ((groupsM c).getD t (0, []))) (tn t)) i (hi : i < b.2) ↦ by
      have hmem : b ∈ foldsNb c tn := List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hb⟩
      have hin := inRange_of_lt b.1 hi
      refine hm (b.1 + BitVec.ofNat 64 i) fun hd ↦ ?_
      have hns := he.block_not_stack A.run (List.mem_append_left _ hmem) hin
      have hF := hnbF b hmem _ hin
      obtain ⟨o1, o2, o3⟩ := off_stack he slotsIn1 hns
      rcases hd with hd | hd | ⟨s, hs, hd⟩ | ⟨hT, hd⟩ | hd
      · exact hF (.inr (.inl (by rw [hd]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))
      · exact o1 hd
      · exact o2 s hs hd
      · exact hF (.inl ⟨hT, hd⟩)
      · exact o3 hd
    refine OpenFolds.foldAt_move (hN.fold t ht) (fun i hi ↦ hm _ fun hd ↦ (folds_byte he hP hr (.inr ?_)).disp (.inl hd)) (hb _ List.mem_cons_self)
      (hb _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [add_add_ofNat]
    exact inRange_of_lt _ (by omega)

end

#guard_axioms folds_inl

end ProverX64V3Clmul.KeccakGkr.Prove
