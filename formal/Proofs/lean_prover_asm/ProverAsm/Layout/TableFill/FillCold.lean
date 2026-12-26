module

public import ProverAsm.Layout.TableFill.DispEnds
public import ProverAsm.Layout.TableFill.HeadCold
public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import ProverX64V3Clmul.Runtime.DispKit.DoneRtU

/-!
# `Table::fill`'s dispatch with the pool not set up, in place

`fillDisp_cold`: with `POOL` not set up and two threads or more, a fill of fewer than two tasks runs its job in place
(the kit's `inl_doneU`, under the trampoline's contract for the dispatcher's scratch) and leaves `POOL` not set up:
`DoneP` with one worker before and after (`doneU_dispatchRt`). The kit states the dispatcher's scratch as `lineU`; the
fill's facts name the workers' lines, of which one worker reads the first (`fillTrampPre_one`, `fillValN_one`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists inRange_add not_inRange_of_apart')
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

public section

/-! ## One worker reads one line -/

section
variable [Kraken.Labels] {σ σ' : RtState} {l l' : Nat → BitVec 64 × Nat} {tbs : Nat → BitVec 64} {off : Nat}

omit [Kraken.Labels] in
theorem rtMem_one (d : DataMem) : RtMem σ 1 (lineU (l 0)) d = RtMem σ 1 l d := by
  funext p
  simp only [RtMem, lineU, Nat.lt_one_iff, exists_eq_left]

theorem offRt_one (p : BitVec 64) : OffRt σ 1 tbs off (lineU (l 0)) p = OffRt σ 1 tbs off l p := by
  simp only [OffRt, lineU, Nat.lt_one_iff, forall_eq]

theorem tlsScratch_one (d : DataMem) : TlsScratch σ 1 tbs off (lineU (l 0)) d = TlsScratch σ 1 tbs off l d := by
  simp only [TlsScratch, lineU, Nat.lt_one_iff, forall_eq]

/-- The trampoline's premises with one worker read its line alone. -/
theorem fillTrampPre_one {rt : Runtime} {S n : Nat} {kind : TableKind} {y : FillEnv} {a : FillArgs}
    {Bf : BitVec 64 → Prop} {m : MachineData} (h : FillTrampPre rt S 1 tbs off kind y a Bf n σ l m) :
    FillTrampPre rt S 1 tbs off kind y a Bf n σ (lineU (l 0)) m := by
  unfold FillTrampPre HeapPre JobHeap at h ⊢
  simp only [rtMem_one, offRt_one, tlsScratch_one]
  exact h

/-- What a fill's job leaves with one worker reads the line at the call alone. -/
theorem fillValN_one {kind : TableKind} {a : FillArgs} {m m' : MachineData} :
    FillValN kind a 1 σ (lineU (l 0)) σ' l' m m' = FillValN kind a 1 σ l σ' l' m m' := by
  simp only [FillValN, FillVal, rtMem_one, Nat.lt_one_iff, exists_eq_left, lineU]

/-- What a fill's job leaves with one worker reads the line at the return alone. -/
theorem fillValN_one' {kind : TableKind} {a : FillArgs} {m m' : MachineData} :
    FillValN kind a 1 σ l σ' (lineU (l' 0)) m m' = FillValN kind a 1 σ l σ' l' m m' := by
  simp only [FillValN, FillVal, Nat.lt_one_iff, exists_eq_left, forall_eq, lineU]

end

section
variable [Kraken.Labels] {c : Call}

/-- **A call that dispatched from the head, one worker, is one from the entry**: memory since the entry changed only
where the head's facts say. -/
theorem rtAfter_head {σc σ' : RtState} {T n : Nat} {d0 d : MachineData} (hd : HeadMem c σc d0.dmem) {sc' : Scratches}
    {rt : Runtime} (h : DispatchRtAfter rt σc σ' T 1 1 n c.pool c.wp c.pool c.wp c.cell c.sc sc' [] d0 d) :
    DispatchRtAfter rt c.σ σ' T 1 1 n c.pool c.wp c.pool c.wp c.cell c.sc sc' [] c.m0 d := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  have rtm : ∀ q, RtMem σc 1 c.sc.lines d0.dmem q → RtMem c.σ 1 c.sc.lines c.m0.dmem q := by
    rintro q (h | h | h)
    · exact (hd.2.2.2.2.1 q h).elim .inl (.inr ∘ .inl)
    · exact .inr (.inl (isNone_of_kept hd.1 h))
    · exact .inr (.inr h)
  refine ⟨h1, h2, fun b hb ↦ h3 b (by rw [hd.2.2.2.1]; exact hb), fun q hq ↦ absurd hq.1 (by decide),
    fun i hi hi' ↦ absurd hi (by omega), fun i hi p hp ↦ (h6 i hi p hp).imp_left (rtm p),
    fun b hb hn p hp ↦ (h7 b hb (by rw [hd.2.2.2.1]; exact hn) p hp).imp_left (rtm p), fun p hp ↦ ?_,
    fun _ ↦ ⟨(h9 rfl).1.trans hd.2.2.2.2.2.1, (h9 rfl).2.trans hd.2.2.2.2.2.2⟩⟩
  rcases h8 p hp with h | h | h
  · exact (hd.2.2.2.2.1 p h).imp_right .inl
  · exact .inr (.inl (isNone_of_kept hd.1 h))
  · exact .inr (.inr h)

end

/-! ## The dispatch -/

section
variable [Host]

/-- **A fill's dispatch of fewer than two tasks with the pool not set up**: it runs in place and leaves `POOL` so. -/
theorem fillDisp_cold {code : List Directive} {K : DispSite} (D : DispCode code K) (I : InlCode code K D.rs) {k : Nat}
    (hp : Placed code k) {O : Offs} {c : Call} (he : Entry c) (hu : c.T ≠ c.Th) (hn2 : c.a.tasks < 2) (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16)
    (h56 : 56 ≤ O.fsz) (hitR : K.itRegs ≠ []) (hvt : (K.vt, K.tramp) ∈ tableFillVtables)
    (htr : K.tramp = fillTrampoline c.kind) {v : TableVtable} (hkind : (v, c.kind) ∈ tableKinds)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 + 56 ≤ K.fsz) {cT : Cut2} (hsh : HeadShape O cT) (hborn : 0 ∉ cT.born)
    (hsv : ∀ w ∈ savedWords O, w ∈ cT.words) {P : (Nat → BitVec 64) → MachineData → Prop} {Sr res : Nat}
    (hPT : ∀ g d, P g d → AfterTls c Sr res g d) {Sj : Nat} (hSj : Sj + 8 ≤ c.S - O.fsz)
    (hjob : FillJobSpec c.rt Sj c.sc.off c.cell)
    (hhead : ∀ g st, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT P g st →
      ∃ y, FillHead O K c y st.data ∧ y.data = K.e (kctx O c 0) ∧
        (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
        ∀ w0 T, AtHeadR K k (kctxT O c w0 T) ((c.a.height + runRows - 1) / runRows) st) :
    FillDisp k O cT (cBack O K.done) c P := by
  intro g st hA
  have hS : O.fsz ≤ c.S := by have := hO.le; omega
  obtain ⟨σc, hd⟩ := headMem_of he hS hA hsh (hPT g st.data hA.p)
  obtain ⟨y, hH, hy, hlt, hhR⟩ := hhead g st hA
  obtain ⟨hT1, hT2, hTlt, -, -, -, -, -, hcell, hcnw, -⟩ := he.pool.fresh hu
  have h0T : 0 < c.T := hT1 ▸ Nat.one_pos
  have hF := headOff_of he hO hK hd 0
  have hU := headInvU_of he hu hO hK hvt hd
  have hR := hhR 0 c.Th
  have hBf := fillBf_off he hO hK hd hH 0
  have hcg : CellsGot 1 c.sc.tbs c.sc.off := hT1 ▸ he.pool.facts.2.2.2.2.2.2
  have hitS : itH K = true → (K.itO, 8, DVal.it) ∈ K.hslots := fun h ↦ by
    simp only [itH, Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd h.1 hitR
  have ht := fill_tramp (y := y) (a := c.a) hjob hkind (T := 1) (tbs := c.sc.tbs) (vt := addrOf K.vt) (w0 := 0)
    (n := (c.a.height + runRows - 1) / runRows) (Bf := fillBf c) (σ := σc) (lines := lineU (c.sc.lines 0)) hcg
  have he' : (fillJob c.kind y.data (addrOf K.vt) c.a.height).entry = Kraken.label! K.tramp := by
    simp only [fillJob, htr]
  rw [he', hy] at ht
  refine Eventually.bind (head_endsU D.H hp (hR.headU hU)) fun s1 h1 ↦ ?_
  rcases h1 with ⟨h1, -⟩ | h1
  swap
  · exact absurd h1.n2 (Nat.not_le.mpr hn2)
  refine (inl_doneU (Stp := AtStop) (Bf := fillBf c) (Val := FillValN c.kind c.a 1)
    (PreI := fun σ lines m ↦ FillTrampPre c.rt Sj 1 c.sc.tbs c.sc.off c.kind y c.a (fillBf c)
      ((c.a.height + runRows - 1) / runRows) σ lines m) (Si := Sj)
    I hp hU hR.regsU D.okSl D.okHs D.okN hitS (fun q hq ↦ ⟨(hBf q hq).1, fun h ↦ (hBf q hq).2 (shared_of_U h0T h)⟩)
    hSj (fun m hm ↦ ht m (by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a10⟩ := hm
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, Nat.one_pos, a10⟩)) (fun st' h ↦ ?_) (fun h0 ↦ ?_) h1).mono
    fun st' h ↦ h.imp_right fun ⟨σ', lines', hD⟩ ↦ ⟨g, ?_⟩
  · -- the trampoline's premises
    have hkeep : PubKeep K (kctx O c 0) [] st.data st'.data.dmem :=
      ⟨h.keep.kept, fun q hq ↦ h.keep.same q fun hx ↦ hq (hx.imp_right .inl), h.keep.it, fun q hq hin ↦
        h.keep.frame q (fun hx ↦ hq (hx.imp_right fun hx ↦ hx.imp_right .inl)) hin, fun _ hs ↦ by cases hs⟩
    have hpre := callPre_core he hO hK hd hF hH h.rsp hkeep (S := Sj) hSj
    rw [hT1] at hpre
    exact fillTrampPre_one ⟨rfl, hlt, hpre⟩
  · -- no task
    have h := fillVal_empty he hd hH h0
    rw [hT1] at h
    rw [fillValN_one, fillValN_one']
    exact h
  -- the dispatch's end
  have hW : ∀ q, HeadW K (kctxT O c 0 c.Th) q → DispW K (kctx O c 0) st.data q := fun q hq ↦
    hq.imp_right fun h ↦ h.imp_right .inl
  have hPb : ∀ q, HeadW K (kctxT O c 0 c.Th) q → PubSet K (kctx O c 0) st.data q := fun q hq ↦
    (headW_frame hU.fr D.okSl hq).imp_right .inl
  have hsame : SameOutside st.data.dmem st'.data.dmem (fun q ↦ DispW K (kctx O c 0) st.data q ∨ fillBf c q ∨
      RtMem σc c.T c.sc.lines st.data.dmem q) := fun q hq ↦ hD.same q fun hx ↦ hq (by
    rcases hx with h | h | h | h
    · exact .inl (hW q h)
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inl h)
    · rw [rtMem_one] at h
      exact .inr (.inr (by rw [hT1]; exact h)))
  obtain ⟨m, m', hval, hk1, hs1, -, -, hs3⟩ := id hD.eff
  have hrt := rtAfter_head hd (hD.dispatchRt hU rfl D.okSl hT2 hTlt hn2 rfl hcell hcnw hcg
    (fun q hq h ↦ (hBf q hq).2 (shared_of_U h0T h)) (pool := c.pool) (wp := c.wp) (lines := c.sc.lines))
  refine fill_back he hO hK hd hH hF h56 hsl hsh hborn hsv rfl hA hD.pc hD.rsp hD.kept hsame
    (doneP_core (σ' := σ') (lines' := lines') he hO hK hd hF hH (fun s hs ↦ by have := hsl s hs; omega) hD.df hsame (m := m) (m' := m') ?_
      hk1 (fun q hq ↦ hs1 q fun h ↦ hq (hPb q h)) (fun q hq ↦ hs3 q fun h ↦ hq (hPb q h)) hD.it ?_ g)
  · rw [hT1, ← fillValN_one]
    exact hval
  · rw [hT1]
    exact hrt

end

end

#guard_axioms fillDisp_cold

end ProverAsm.Layout.TableFill
