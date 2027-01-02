module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartPool
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsInl

/-!
# The dispatch of `pack_products_buckets` where the site calls the closure itself (x86-64)

With one thread the site calls the job's trampoline on all tasks. Its contract (`partRuns`) holds for any other claims beside it; alone, it is a run of the program on the C library's contracts (`AllocGo.lone`).

- `PartInlPre`, `part_inlPre`: at the trampoline's entry from the inline path;
- `part_tramp`: the trampoline's call in the shape of a dispatch's;
- `part_inl`: the inline path, to the dispatch's end as the pool's path leaves it (`PartEnd`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (Used used_shared eq_add_of_inRange inRange_of_lt tls_lone)
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **At the trampoline's entry**, called by the site with `Si` bytes of stack, the head's data `d0`: the job's bytes as at the head, and none of them, of the stack and of the thread's own words the runtime's
or each other's. -/
structure PartInlPre [Kraken.Labels] (c : LCall) (E : PartEnv) (M : PartModel) (JS : BitVec 64 → Prop) (d0 : MachineData) (Si : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  read : ∀ x, JS x → m.dmem.get? x = d0.dmem.get? x
  kept : Kept d0.dmem m.dmem
  job : ∀ x, PartJ E M x → JS x ∧ (m.dmem.get? x).isSome ∧ ¬σc.own x ∧ GotApart x 1 ∧ ¬scratchRet m Si x
  stk : ∀ x, scratchRet m Si x → ¬σc.own x ∧ GotApart x 1
  rt : RtAt c.rt σc m.dmem
  tls : TlsScratch σc c.X.T c.X.tbs c.X.off lines m.dmem
  cells : ∀ i < c.X.T, ∀ x, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes x → ¬PartJ E M x ∧ ¬scratchRet m Si x
  num : ∀ x, Num (c.X.tbs 0) x → ¬σc.own x ∧ (m.dmem.get? x).isSome ∧ ¬PartJ E M x ∧ ¬scratchRet m Si x

/-- **The trampoline's return** `s`, called with `m`: what one claim on all tasks does alone. -/
structure PartRet [Kraken.Labels] (c : LCall) (E : PartEnv) (M : PartModel) (S : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (σ' : RtState) (s : MachineState) : Prop where
  pc : s.pc = retOf m
  rsp : rspOf s.data = rspOf m + 8#64
  regs : ∀ r, calleeSaved r = true → reg s.data r = reg m r
  df : s.data.df = false
  step : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines m s.data
  kept : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem s.data.dmem
  same : SameOutside m.dmem s.data.dmem fun x ↦ scratchRet m S x ∨ InRange E.slots (128 * M.T) x ∨ RtMem σc c.X.T lines m.dmem x
  slots : SlotsDone c E M σc lines m.dmem σ' lines [⟨0, M.tasks, 0⟩] s.data.dmem

end

public section

section
variable [Host] {c : LCall} {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState} {d0 : MachineData} {st st1 : MachineState} {k kJ kL P pd S S' : Nat} {V : WitLayer.WitV}
  {rounds wt ob sb q : BitVec 64} {E : PartEnv} {M : PartModel} {JS : BitVec 64 → Prop}

/-- **The trampoline's call**: a stop at a refused `calloc`, or its return with the one worker's sums. -/
theorem part_tramp {m : MachineData} (hT : M.T = c.X.T) (L : JobLib c kJ kL S S') (J : JobFile c) (hI : ∀ e : DataMem, (∀ x, JS x → e.get? x = d0.dmem.get? x) → PartIn c.rt S S' E M e)
    (hcell : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel) (p1 : reg m .rdi = E.env) (p2 : reg m .rsi = 0#64) (p3 : reg m .rdx = BitVec.ofNat 64 M.tasks) (p4 : 0 < M.tasks) (p5 : StackOk m S)
    (p6 : (rspOf m).toNat % 16 = 8) (p7 : m.df = false) (p8 : WordAt m.dmem c.X.cell 8 0) (hT0 : 0 < c.X.T) (R : PartInlPre c E M JS d0 S σc lines m) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull (partCalls kJ) s ∨ ∃ σ', PartRet c E M S σc lines m σ' s) ⟨m, Kraken.label! partK.tramp⟩ := by
  have hIm := hI m.dmem R.read
  have ok := hIm.ok
  have hp8 : WordAt m.dmem (c.X.tbs 0 + addrOf workerIdDtpoffLabel) 8 0 := hcell ▸ p8
  have hfit := hIm.fit.1
  have hnum0 : NoWrap (c.X.tbs 0 + addrOf workerIdDtpoffLabel) 8 := hcell ▸ J.cellNw
  let cl : Claim := ⟨0, M.tasks, 0⟩
  have hcl : ClaimOf M.T M.tasks cl := ⟨p4, Nat.le_refl _, hT ▸ hT0⟩
  have hinit := fun w (hw : w < c.X.T) ↦ ok.use.init w (hT ▸ hw)
  have hH0 : (partSlot E M).slots.H 0 m.dmem = [] := (hinit 0 hT0).1
  have hself : ∀ {x l i}, l ∈ runtimeSyms → i < 8 → GotApart x 1 → x ≠ gotAddr l + BitVec.ofNat 64 i := fun {x l i} hl hi hg e ↦
    hg l hl i hi (by rw [← e]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  have hgo := partRuns (cell := c.X.cell) (vt := addrOf partK.vt) (tbs := c.X.tbs) L.code L.layer (fun _ h ↦ h) hIm cl hcl m []
    ⟨p1, by rw [p2]; rfl, by rw [p3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit], p5, p6, fun x hx hj ↦ (R.job x hj).2.2.2.2 hx, by rw [hcell]; exact hp8, trivial, trivial, p7⟩
    ⟨fun l hl ↦ ⟨(R.rt.2.2.1 l hl).1, (R.rt.2.2.1 l hl).2.1⟩, fun x hx ↦ (R.stk x hx).2⟩
    (fun _ ↦ ⟨hp8, hnum0, fun x hx ↦ (R.num x hx).2.2.2, fun x hx ↦ (R.num x hx).2.2.1⟩) (fun x hx ↦ (R.job x hx).2.1) (L.hole σc _ R.rt) (fun _ _ ↦ rfl) (hinit 0 hT0).2
    (by rw [show cl.worker = 0 from rfl, hH0]; exact ⟨fun b hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ absurd hb List.not_mem_nil⟩)
  have hWl : ∀ {x}, (partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m cl x → (partSlot E M).Line 0 x := fun {x} hx ↦ by
    rcases hx with (hx | hx) | ⟨b, hb, _⟩
    · exact hx
    · exact hx.elim
    · rw [show cl.worker = 0 from rfl, hH0] at hb; exact absurd hb List.not_mem_nil
  have hWs : ∀ {x}, (partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m cl x → PartJ E M x := fun hx ↦ .inr (hIm.line_slots (hT ▸ hT0) (hWl hx))
  have hnz : ∀ {x}, (m.dmem.get? x).isSome → ¬σc.own x → ¬Topo.Zone σc [] m x := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (not_isNone_of_isSome h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have h0 : LonePre c.rt S σc (RdNum True (c.X.tbs 0) (PartRd E M)) ((partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m cl) [] σc.live m := {
    rt := ⟨p5, R.rt.1, R.rt.2.1, fun x hx ↦ (R.stk x hx).1, R.rt.2.2, fun l hl i hi hx ↦ hself hl hi (R.stk _ hx).2 rfl⟩
    live := .refl _
    off := fun x ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
    use := fun x hx ↦ by
      rcases hx with (hx | ⟨_, hx⟩) | hx
      · exact ⟨(R.job x (.inl hx)).2.1, hnz (R.job x (.inl hx)).2.1 (R.job x (.inl hx)).2.2.1⟩
      · exact ⟨(R.num x hx).2.1, hnz (R.num x hx).2.1 (R.num x hx).1⟩
      · exact ⟨(R.job x (hWs hx)).2.1, hnz (R.job x (hWs hx)).2.1 (R.job x (hWs hx)).2.2.1⟩
    got := fun l hl i hi hx ↦ hself hl hi (R.job _ (hWs hx)).2.2.2.1 rfl
    hole := L.hole σc _ R.rt }
  rw [show Kraken.label! partK.tramp = Host.addrOf (kJ + 0) from L.code.label rfl]
  refine (AllocGo.lone L.lone h0 _ [] σc ⟨m, Host.addrOf (kJ + 0)⟩ h0.start hgo).monoR fun st h ↦ h.imp_right fun ⟨σ', bs, A, D1, D2, D3, D4, ⟨_, D5, D6⟩, _⟩ ↦ ⟨σ', ?_⟩
  have hz : ∀ {x}, Topo.Zone σc [] m x → RtMem σc c.X.T lines m.dmem x := fun hz ↦
    hz.elim .inl fun hz ↦ hz.elim (fun h ↦ .inr (.inl h)) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hborn : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ x, InRange b.1 b.2 x → RtMem σc c.X.T lines m.dmem x := fun b hb hn x hx ↦ hz ((A.body.new b hb).resolve_left hn x hx)
  have htls := tls_lone R.tls A fun i hi x hx ↦ ⟨fun hw ↦ (R.cells i hi x hx).1 (hWs hw), (R.cells i hi x hx).2⟩
  have hold : ∀ b ∈ σc.live, b ∈ σ'.live := fun b hb ↦ A.live.mem_iff.mpr (List.mem_append_right _ hb)
  have hnd : (bs ++ σc.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (A.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp A.body.at_.2.1.2.1
  -- A block that the claim keeps is none that was live.
  have hfresh : ∀ b ∈ bs, b ∉ σc.live := fun b hb hl ↦ by
    have hap := (List.pairwise_append.mp hnd).2.2 b hb b hl
    have := (A.body.at_.2.1.2.2 b (hold b hl)).2.2.2.2.1
    unfold Apart at hap
    omega
  have hsame : ∀ {x}, (m.dmem.get? x).isSome → ¬σc.own x → ¬(partSlot E M).Line 0 x → ¬scratchRet m S x → st.data.dmem.get? x = m.dmem.get? x := fun h1 h2 h3 h4 ↦
    A.body.same _ fun hx ↦ hx.elim (hnz h1 h2) fun hx ↦ hx.elim (fun hx ↦ h3 (hWl hx)) h4
  -- The other workers' slots are as they were: empty.
  have hoth : ∀ w < c.X.T, w ≠ 0 → (partSlot E M).slots.H w st.data.dmem = [] ∧ (partSlot E M).After w [] st.data.dmem := fun w hw hne ↦ by
    have hl : ∀ x, (partSlot E M).Line w x → st.data.dmem.get? x = m.dmem.get? x := fun x hx ↦ by
      have hj := R.job x (.inr (hIm.line_slots (hT ▸ hw) hx))
      exact hsame hj.2.1 hj.2.2.1 (ok.apart w 0 (hT ▸ hw) (hT ▸ hT0) hne x hx) hj.2.2.2.2
    exact ⟨(ok.use.blocks w _ _ fun x hx ↦ hl x (hx.resolve_right fun ⟨b, hb, _⟩ ↦ by rw [(hinit w hw).1] at hb; exact absurd hb List.not_mem_nil)).trans (hinit w hw).1, ok.use.keep w [] _ _ (hinit w hw).2 fun x hx ↦ hl x (hx.resolve_right fun ⟨b, hb, _⟩ ↦ by rw [(hinit w hw).1] at hb; exact absurd hb List.not_mem_nil)⟩
  have hb0 : ∀ b ∈ (partSlot E M).slots.H 0 st.data.dmem, b ∈ bs := fun b hb ↦ (D5 b hb).resolve_left fun h ↦ by rw [show cl.worker = 0 from rfl, hH0] at h; exact absurd h List.not_mem_nil
  refine ⟨D1, D2, D3, D4,
    ⟨A.body.at_, htls, fun i hi x hx ↦ .inr (.inr ⟨i, hi, hx⟩), fun b hb _ ↦ hold b hb, fun x hx ↦ hz (A.body.own x hx), hborn, A.body.thr⟩, fun x hx hm ↦ A.body.kept x (fun h ↦ hx (hz h)) hm, fun x hx ↦ A.body.same x fun h ↦ ?_, ⟨⟨rfl, p4, Nat.le_refl _, hT0, Nat.le_refl _⟩, fun w hw ↦ ?_, fun w hw b hb ↦ ?_, fun w hw b hb ↦ ?_⟩⟩
  · rcases h with h | h | h
    · exact hx (.inr (.inr (hz h)))
    · exact hx (.inr (.inl (hIm.line_slots (hT ▸ hT0) (hWl h))))
    · exact hx (.inl h)
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · exact D6 [] (hinit 0 hT0).2
    · have e : [cl].filter (·.worker == w) = [] := by simp [cl]; omega
      rw [e]
      exact (hoth w hw (by omega)).2
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · have hb := hb0 b hb
      have hl := A.live.mem_iff.mpr (List.mem_append_left _ hb)
      exact ⟨hl, hborn b hl (hfresh b hb)⟩
    · rw [(hoth w hw (by omega)).1] at hb; exact absurd hb List.not_mem_nil
  · rcases Nat.eq_zero_or_pos w with rfl | h
    · refine ⟨fun w' hw' hne h ↦ by rw [(hoth w' hw' hne).1] at h; exact absurd h List.not_mem_nil, fun w' hw' hl ↦ hfresh b (hb0 b hb) ?_⟩
      obtain ⟨rfl, hpos⟩ := mem_lineTok.mp hl
      exact (R.tls w' hw').2.1 hpos
    · rw [(hoth w hw (by omega)).1] at hb; exact absurd hb List.not_mem_nil

/-- **At the trampoline's entry from the inline path.** -/
theorem part_inlPre (he : LEntry c) (N : Nums c P pd) (J : JobFile c) (L : JobLib c kJ kL S S') (W : WitM c P V) (H : At603 k c P pd rounds wt ob sb q lines σc st) (h : AtTramp partK k c.dc (c.tk P) st.data st1) :
    PartInlPre c (partE c rounds wt ob sb q) (partM c P pd V) (JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb)) st.data S σc lines st1.data := by
  have hr := H.at_.run
  have hK := partFit J
  have hk := H.head he N J
  have hI := hk.inv
  have hf := hI.fr
  have hdisp := hr.disp
  have hbyte : ∀ {x}, JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x → SiteByte partK c lines σc st.data x := fun hq ↦ jsrc_site J he H hq
  have hjs : ∀ {x}, PartJ (partE c rounds wt ob sb q) (partM c P pd V) x → JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x := fun {x} hx ↦ hx.elim
    (fun hx ↦ (partRd_src he N J W hx).imp_right fun h ↦ h.imp_left fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩) fun hx ↦ .inr (.inl ⟨_, List.mem_cons_self .., hx⟩)
  have hSi : S + 8 ≤ c.dc.S := by have := L.stack; omega
  have hstk : ∀ {x}, scratchRet st1.data S x → partK.Stk c.dc x := fun {x} hq ↦ ProverX64V3Clmul.DispKit.scratchRet_stk hf h.rsp hSi hq
  have h8 : (c.dc.base + 8#64).toNat = c.dc.base.toNat + 8 := by have := hf.top; have := hf.f24; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hlow : ∀ {x}, scratchRet st1.data S x → x.toNat < c.dc.base.toNat + 16 := fun {x} hq ↦ by
    have := hf.lo; have := hf.top; have := hf.f24
    have e1 : (c.dc.base + 8#64 - BitVec.ofNat 64 S).toNat = c.dc.base.toNat + 8 - S := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
    unfold scratchRet at hq
    rw [show rspOf st1.data = c.dc.base + 8#64 from h.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
    omega
  have hnst : ∀ {x}, JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x → ¬scratchRet st1.data S x := fun {x} hq hs ↦ by
    have h1 : c.dc.base.toNat + 16 ≤ x.toNat := (hbyte hq).stack ((hK.stk_iff he).mp (hstk hs))
    have := hlow hs
    omega
  have hst : ∀ {x}, scratchRet st1.data S x → ¬c.X.Shared lines st.data.dmem x := fun hs ↦ hr.stackX _ (.inl (he.stk_ret ((hK.stk_iff he).mp (hstk hs))))
  have hcellS : ∀ i < c.X.T, ∀ x, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes x → Used c.X lines st.data.dmem x := fun i hi x hq ↦ .inr (.inr (.inl ⟨i, hi, hq⟩))
  have hcW : ∀ {x}, Num (c.X.tbs 0) x → InRange c.X.cell 8 x := fun hx ↦ by rw [hdisp.cellE]; exact hx
  have hcS : ∀ {x}, Num (c.X.tbs 0) x → c.X.Shared lines st.data.dmem x := fun hx ↦ .inr (.inl (.inr (.inr (hcW hx))))
  refine ⟨fun x hx ↦ (hbyte hx).pub hK h.keep, h.keep.kept, fun x hx ↦ ⟨hjs hx, h.keep.kept x (hbyte (hjs hx)).map, (hbyte (hjs hx)).own, (hbyte (hjs hx)).got, hnst (hjs hx)⟩,
    fun x hq ↦ ⟨hI.stkOwn x (hstk hq), fun l hl i hi hin ↦ hI.stkGot l hl i hi (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin ▸ hstk hq)⟩, h.keep.rtAt hI,
    ProverX64V3Clmul.DispKit.tls_of_same hI.tls h.keep.kept h.keep.same fun i hi x hq hx ↦ ?_, fun i hi x hq ↦ ⟨fun hj ↦ (hbyte (hjs hj)).used (hcellS i hi x hq), fun hs ↦ hst hs (used_shared (hcellS i hi x hq))⟩,
    fun x hx ↦ ⟨(hdisp.own x (hcS hx)).1, h.keep.kept x (hdisp.mapped x (hcS hx)), fun hj ↦ (hbyte (hjs hj)).used (.inr (.inl (.inr (.inr (hcW hx))))), fun hs ↦ hst hs (hcS hx)⟩⟩
  have hs := used_shared (hcellS i hi x hq)
  rcases hx with hx | hx | hx | hx
  · exact (hdisp.apart x (.inr (.inl (by rw [hx]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
  · exact hr.stackX x (.inl (he.stk_ret ((hK.stk_iff he).mp (hf.frame_stk hx)))) hs
  · exact (hdisp.apart x (.inl ⟨hx.1, .inl hx.2⟩)).2.2.2.1 i hi hq
  · exact hr.stackX x (.inl (he.stk_ret ((hK.stk_iff he).mp (hf.out_stack hx).1))) hs

/-- **The dispatch where the site calls the trampoline itself**, with one thread: a stop at a refused `calloc`, or the dispatch's end. -/
theorem part_inl (hp : Placed ProverProveLayer.code k) (he : LEntry c) (N : Nums c P pd) (J : JobFile c) (L : JobLib c kJ kL S S') (W : WitM c P V) (H : At603 k c P pd rounds wt ob sb q lines σc st)
    (hT : ¬2 ≤ c.X.T) (h : AtInl partK k c.dc partRs st.data st1) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull (partCalls kJ) s ∨ ∃ σ' lines' cs, PartEnd k c (partE c rounds wt ob sb q) (partM c P pd V) σc lines st.data σ' lines' cs s) st1 := by
  have hr := H.at_.run
  have hK := partFit J
  have hk := H.head he N J
  have hI := hk.inv
  have hf := hI.fr
  have hdisp := hr.disp
  have hpos : 0 < c.tk P := by have := held_pos N.written (Nat.pow_pos (show 0 < 2 by decide) (n := P - 5)); show 0 < 2 * _; omega
  refine (inl_step hp hk partD.okSl partD.okHs partD.okN (by show rsOk partK partK.callRegs partRs = true; decide) partI.okRs partI.wI partI.okI h).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨ht, htr⟩ | ⟨h0, _⟩
  swap
  · omega
  have hPre := part_inlPre he N J L W H ht
  obtain ⟨dm, pcm⟩ := s1
  have hpc0 : pcm = Kraken.label! partK.tramp := ht.pc
  subst hpc0
  have hkm : Kept st.data.dmem dm.dmem := ht.keep.kept
  have hSi : S + 8 ≤ c.dc.S := by have := L.stack; omega
  have hq8 : (c.dc.base + 8#64).toNat = c.dc.base.toNat + 8 := by have := hf.top; have := hf.f24; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hcell : WordAt dm.dmem c.X.cell 8 0 := by
    have h0 := hI.pub.cellW
    rw [show c.dc.X.w0 = 0 from hdisp.w0E] at h0
    exact h0.of_agree fun i hi ↦ by
      have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) := inRange_of_lt _ hi
      exact ht.keep.shared hI (.inr (.inr (.inr hin))) (fun hm ↦ absurd hm.1 hT) fun he' ↦ hI.pub.itCell (he' ▸ hin)
  have hT0 : 0 < c.X.T := Nat.lt_of_le_of_lt (Nat.zero_le _) hI.pub.w0
  have htk : (partM c P pd V).tasks = c.tk P := partM_tasks N.low
  refine Eventually.bind (part_tramp rfl L J (fun e he' ↦ partIn_of he N J W H L.room L.budget L.call he') hdisp.cellE ht.rdi ht.rsi (by rw [htk]; exact ht.rdx) (by rw [htk]; exact hpos)
    (stackOk_of hf ht.rsp hSi fun x hx ↦ hkm x (hI.stkMapped x hx)) (by rw [show rspOf dm = _ from ht.rsp, hq8]; have := hf.al; omega) ht.df hcell hT0 hPre) fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σ', R⟩
  · exact .done _ (.inl h2)
  have hm0 : ∀ {x}, RtMem σc c.X.T lines dm.dmem x → RtMem σc c.X.T lines st.data.dmem x := fun {x} hx ↦ hx.imp_right fun hx ↦ hx.imp_left fun hx ↦ by
    cases hy : st.data.dmem.get? x with
    | none => rfl
    | some v => exact absurd hx (not_isNone_of_isSome (hkm x (by rw [hy]; rfl)))
  have hqb : (q, 128 * c.X.T) ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb := List.mem_cons_self ..
  have hstkS : ∀ {x}, partK.Stk c.dc x → ¬c.X.Shared lines st.data.dmem x := fun hx ↦ hr.stackX _ (.inl (he.stk_ret ((hK.stk_iff he).mp hx)))
  -- The call leaves the frame from `16` on alone.
  have hfr2 : ∀ {o : Nat}, 16 ≤ o → o < 74480 → s2.data.dmem.get? (c.l + BitVec.ofNat 64 o) = dm.dmem.get? (c.l + BitVec.ofNat 64 o) := fun {o} h16 ho ↦ by
    have hst : partK.Stk c.dc (c.l + BitVec.ofNat 64 o) := hf.frame_stack ho
    have hb : (c.dc.base + BitVec.ofNat 64 o).toNat = c.dc.base.toNat + o := hf.base_add ho
    have hx := he.stk_ret ((hK.stk_iff he).mp hst)
    refine R.same _ fun hx' ↦ ?_
    rcases hx' with h' | h' | h'
    · have := hf.lo; have := hf.top; have := hf.f24
      have e1 : (c.dc.base + 8#64 - BitVec.ofNat 64 S).toNat = c.dc.base.toNat + 8 - S := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, hq8]; omega), hq8, BitVec.toNat_ofNat]; omega
      unfold scratchRet at h'
      rw [show rspOf dm = c.dc.base + 8#64 from ht.rsp, show c.l = c.dc.base from rfl, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, hb] at h'
      omega
    · exact (hr.block_off he hqb h').1 hx
    · rcases hm0 h' with h' | h' | ⟨i, hi, h'⟩
      · exact hI.stkOwn _ hst h'
      · exact not_isNone_of_isSome (hI.stkMapped _ hst) h'
      · exact hstkS hst (Disp.shared_iff.mpr (.inr ⟨i, hi, h'⟩))
  have h40 : WordAt s2.data.dmem (c.l + BitVec.ofNat 64 40) 8 c.X.it.toNat := (ht.keep.slots (40, 8, .it) (by simp [partK])).of_agree fun i hi ↦ by
    have hi : i < 8 := hi
    rw [show c.dc.base = c.l from rfl, Prove.add_add_ofNat]
    exact hfr2 (by omega) (by omega)
  have hregs2 : ∀ r ∈ partI.tr, reg s2.data r.1 = r.2.eval c.dc st.data := fun r hr ↦ (R.regs r.1 (List.all_eq_true.mp partI.okSv r hr)).trans (htr r hr)
  have hrt2 : ∀ {x}, (st.data.dmem.get? x).isSome → ¬RtMem σc c.X.T lines st.data.dmem x → (s2.data.dmem.get? x).isSome := fun {x} h1 h2 ↦ R.kept x (fun h ↦ h2 (hm0 h)) (hkm x h1)
  refine Eventually.bind (clear_step hp hk partI.okItR partI.wT partI.okT (R.pc.trans ht.retA) (by rw [R.rsp, show rspOf dm = _ from ht.rsp, BitVec.add_assoc]; rfl) (fun {x} hq ↦ ?_) (fun _ ↦ h40) hregs2
    (fun s hs _ ↦ ?_) fun o hf' i hi ↦ ?_) fun s3 h3 ↦ .done _ (.inr ⟨σ', lines, [⟨0, (partM c P pd V).tasks, 0⟩], ?_⟩)
  · have hS : c.X.Shared lines st.data.dmem x ∨ partK.Stk c.dc x := hq.elim .inr fun h ↦ .inl (Disp.shared_iff.mpr (.inl (fixed_disp h)))
    rcases hq with hq | hq
    · refine hrt2 (hI.stkMapped x hq) fun h' ↦ ?_
      rcases h' with h' | h' | ⟨i, hi, h'⟩
      · exact hI.stkOwn _ hq h'
      · exact not_isNone_of_isSome (hI.stkMapped _ hq) h'
      · exact hstkS hq (Disp.shared_iff.mpr (.inr ⟨i, hi, h'⟩))
    · exact hrt2 (hdisp.mapped x (Disp.shared_iff.mpr (.inl (fixed_disp hq)))) fun h' ↦ hr.fixed_born h' (fixed_disp hq)
  · have e : s = (40, 8, .it) := by simpa [partK] using hs
    subst e
    exact h40
  · have hf2 := hf'
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf2
    have e74 : partK.fsz = 74480 := rfl
    rw [show c.dc.base = c.l from rfl, hfr2 (by omega) (by omega)]
    exact frame_same hI ht.keep (by omega) (by omega) (offSlots_of_free hf partD.okSl hf' hi)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := id R.step
  have hitF : c.X.Fixed st.data.dmem c.X.it := .inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _))
  have hrt : RtAt c.rt σ' s3.data.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same t1 e5 e6 (fun x hq ho ↦ hr.fixed_born (hm0 (t5 x ho)) ((show x = c.X.it from hq) ▸ hitF))
    fun l hl i hi hq ↦ hdisp.pub.itGot l hl i hi (by rw [show gotAddr l + BitVec.ofNat 64 i = c.X.it from hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  have hit : ∀ {x}, ¬c.X.Fixed st.data.dmem x → s3.data.dmem.get? x = s2.data.dmem.get? x := fun hF ↦ e6 _ fun h ↦ hF ((show _ = c.X.it from h) ▸ hitF)
  have hS2 := R.slots
  refine ⟨e1, e4 (.r12, .word 272) (by simp [partK]), e4 (.rbp, .kept .rbp) (by simp [partK]), e4 (.r14, .kept .r14) (by simp [partK]), h40.of_agree fun i hi ↦ hit fun hf' ↦ hstkS (x := c.l + BitVec.ofNat 64 40 + BitVec.ofNat 64 i) (by
      have hi : i < 8 := hi
      rw [Prove.add_add_ofNat]; exact hf.frame_stack (by show 40 + i < 74480; omega)) (Disp.shared_iff.mpr (.inl hf')), ⟨e2, e3.trans R.df, fun x hx hm ↦ e5 x (hrt2 hm hx), fun x hx ↦ ?_, e7, fun x hx ↦ hm0 (t5 x hx), fun i hi x hx ↦ hm0 (t3 i hi x hx), t7,
      ProverX64V3Clmul.DispKit.tls_of_same t2 e5 e6 fun i hi x hq hx ↦ ?_, hrt, fun x hx _ ↦ L.hole _ _ hrt x hx, fun h ↦ absurd h hT⟩, t4, fun b hb hn x hx ↦ hm0 (t6 b hb hn x hx), ?_⟩
  · refine (e6 x fun h ↦ hx (.inl (.inl h))).trans ((R.same x fun h ↦ hx ?_).trans ?_)
    · rcases h with h | h | h
      · refine .inl ?_
        rcases scratchRet_low hf ht.rsp hSi h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (hm0 h)))
    · by_cases hin : InRange c.dc.base partK.fsz x
      · exact ht.keep.frame x (fun h ↦ hx (.inl h)) hin
      · refine ht.keep.same x fun h ↦ hx (.inl ?_)
        rcases h with h | h | h | h
        · exact .inl h
        · exact absurd h hin
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
  · exact (hdisp.apart x (.inr (.inl (by rw [show x = c.X.it from hx]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
  · have S2 : SlotsDone c (partE c rounds wt ob sb q) (partM c P pd V) σc lines st.data.dmem σ' lines [⟨0, (partM c P pd V).tasks, 0⟩] s2.data.dmem :=
      ⟨hS2.tiles, hS2.after, fun w hw b hb ↦ ⟨(hS2.live w hw b hb).1, fun x hx ↦ hm0 ((hS2.live w hw b hb).2 x hx)⟩, hS2.apart⟩
    have hIn := partIn_of he N J W H L.room L.budget L.call (e := st.data.dmem) fun _ _ ↦ rfl
    refine S2.move hIn.ok fun w hw x hx ↦ hit fun hf ↦ ?_
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact (hr.blOff _ hqb x (hIn.line_slots hw hx)).1 (Disp.shared_iff.mpr (.inl hf))
    · exact hr.fixed_born ((S2.live w hw b hb).2 x hx) hf

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.part_inl
