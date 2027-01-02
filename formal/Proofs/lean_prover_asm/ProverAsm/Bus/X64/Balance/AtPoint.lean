module

public import ProverAsm.Bus.X64.Balance.Keep
public import ProverAsm.Contract.Bus.Rows.Products
public import ProverAsm.Contract.Bus.LeafLayout
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The call of `prove_products_with` in `leaf::prove_balance` (directive 3466)

`products_step`: from the callee's entry (`AtProducts`) to its return at directive 3467 (`AtPoint`), by the row C8.05 (`ProductsReturn`), or to one of the function's named ends.

`refused_sub`: a refused allocation inside a function that the code calls is such an end.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits)

public section

/-! ## The ends -/

section
variable [Host] {k : Nat} {s0 st st' : MachineState}

theorem refused_abort {st : MachineState} (h : RefusedExit st) : AllocAbort st := h.elim (fun h ↦ .of_raw h.1 h.2.1 h.2.2) fun h ↦ .of_alloc h.1 h.2

/-- **Each end of a stage made of a code's calls is a refused allocation**, for a code that calls no function of `dtorFns`. -/
theorem stageOf_abort {F : List Directive} {lo hi : Nat} (h : StageStop (stageOf F k lo hi) s0 st) (hd : dtorsOf F lo hi = []) : AllocAbort st := by
  cases h with
  | lib mem at_ _ =>
    obtain ⟨⟨i, l⟩, -, hx⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨f, r⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact refused_abort at_
  | sub mem _ _ ends =>
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp mem
    exact ends.2
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem =>
    have h : _ ∈ dtorsOf F lo hi := mem
    rw [hd] at h
    cases h

/-- The functions of the prover that `prove_balance` calls and that are no stop entries. -/
def balanceCallees : List Label := (((callsIn balanceCode 0 balanceCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup

omit [Host] in
/-- A callee, by a call of it at directive `i` and its name. -/
theorem callee_of {l : Label} (i : Nat) (h1 : (i, some l) ∈ callsIn balanceCode 0 balanceCode.length) (h2 : l ∉ stopEntries) (h3 : '@' ∉ l.toList) : l ∈ balanceCallees :=
  List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, h1, rfl⟩, decide_eq_true ⟨h2, h3⟩⟩)

omit [Host] in
theorem products_callee : proveProductsLabel ∈ balanceCallees := callee_of 3466 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem send_callee : ProverAsm.Contract.Bus.BalanceCallees.sendLabel ∈ balanceCallees := callee_of 5283 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem scalar_callee : ProverAsm.Statement.TranscriptTier.addScalarSym ∈ balanceCallees := callee_of 5837 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem fold_callee : ProverAsm.Contract.Bus.BalanceCallees.foldHalvesLabel ∈ balanceCallees := callee_of 5867 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem pair_callee : ProverAsm.Contract.Bus.BalanceCallees.pairGrowOneLabel ∈ balanceCallees := callee_of 5020 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem claims_callee : ProverAsm.Contract.Bus.BalanceCallees.columnClaimGrowOneLabel ∈ balanceCallees := callee_of 5306 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem form_callee : ProverAsm.Contract.Bus.Callees.accumulateFormLabel ∈ balanceCallees := callee_of 5217 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem mle_callee : ProverAsm.Contract.Commit.MleEvalPar.mleEvalParLabel ∈ balanceCallees := callee_of 5273 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem reserve_callee : ProverAsm.Statement.RawVec.coreReserveSym ∈ balanceCallees := callee_of 1620 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem term_grow_callee : ProverAsm.Contract.Bus.BalanceCallees.termGrowOneLabel ∈ balanceCallees := callee_of 2069 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem block_grow_callee : ProverAsm.Contract.Bus.BalanceCallees.leafBlockGrowOneLabel ∈ balanceCallees := callee_of 1156 (by decide +kernel) (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem layout_callee : ProverAsm.Contract.Bus.LeafLayout.leafLayoutLabel ∈ balanceCallees := callee_of 75 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A refused allocation inside a function that the code `F` calls** is a named end of its stage. -/
theorem stageOf_refused {F : List Directive} {lo hi : Nat} {d : List ClaimSite} {l : Label} (hl : l ∈ (((callsIn F lo hi).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup)
    (hr : Reaches s0 st) (hpc : st.pc = Kraken.label! l) (hr' : Reaches st st') (h : AllocAbort st') : StageStop { stageOf F k lo hi with disps := d } s0 st' :=
  .sub (d := SubSite.place l AllocAbort) (List.mem_map.mpr ⟨l, hl, rfl⟩) hr hpc ⟨hr', h⟩

/-- The same for `prove_balance`. -/
theorem refused_sub {l : Label} (hf : ∃ calls, leafJobAllocs calls) (hl : l ∈ balanceCallees) (hr : Reaches s0 st) (hpc : st.pc = Kraken.label! l) (hr' : Reaches st st') (h : AllocAbort st') : BalanceRefused k s0 st' :=
  let ⟨calls, hc⟩ := hf
  ⟨calls, hc, stageOf_refused hl hr hpc hr' h⟩

/-- Function `b` of the bus's directory is placed. -/
theorem bus_placed (h : ProverAsm.Contract.Prove.PlacedCode.ListPlaced) {b : Nat} {l : String} {F : List Directive} (hb : ProverAsm.Statement.X64.busFns[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 0) rfl, List.mem_of_getElem? hb⟩)

theorem leafJob_allocs (h : ProverAsm.Contract.Prove.PlacedCode.ListPlaced) : ∃ calls, leafJobAllocs calls :=
  let ⟨kf, hk⟩ := bus_placed h (b := 43) (l := ProverX64V3Clmul.Bus.LeafBlockFill.entryLabel) (F := ProverX64V3Clmul.Bus.LeafBlockFill.code) rfl
  ⟨_, kf, hk, rfl⟩

end

/-! ## Blocks -/

theorem vb_hdr (n : Nat) (z : VecHdr) : vb n (z.ptr, z.cap.toNat) = z.block n := by
  unfold vb VecHdr.block
  by_cases h : z.cap = 0
  · simp [h]
  · have : z.cap.toNat ≠ 0 := fun h' ↦ h (BitVec.eq_of_toNat_eq h')
    rw [ite_eq_right this, ite_eq_right h]

/-- The `ProverState`'s blocks but the proof's. -/
def psRest (c : Call) : List (BitVec 64 × Nat) := c.a.ps.heap.openings.block TranscriptTier.vecSize ++ c.a.ps.heap.slots.flatMap (·.block 1)

theorem psBlocks_eq (c : Call) (pv : VecHdr) : psBlocks c pv = pv.block 1 ++ psRest c := List.append_assoc _ _ _

theorem heapBlocks_eq (c : Call) : c.a.ps.heap.blocks = c.a.ps.proofBlock ++ psRest c := List.append_assoc _ _ _

/-- **A list of held blocks after a call**: `R` was held and not taken, `N` is new, and no block of `N` was held. -/
theorem nodup_new {N R : List (BitVec 64 × Nat)} (hN : N.Nodup) (hR : R.Nodup) (hd : ∀ b ∈ N, b ∉ R) : (N ++ R).Nodup :=
  List.nodup_append.mpr ⟨hN, hR, fun _ ha _ hb he ↦ hd _ ha (he ▸ hb)⟩

/-! ## The call -/

section
variable [Host] {k : Nat} {c : Call} {F : Fix} {g : ProductsArgs} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState}

/-- What the callee writes that is the caller's: its result, the `Leaves` at `272`, the `ProverState` and blocks that it was given. -/
private def given (c : Call) (own : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  InRange (bf c.m0 1392) 96 q ∨ InRange (bf c.m0 272) 288 q ∨ InRange (balancePs c.m0) 288 q ∨ InRegions own q

/-- **The return of `prove_products_with`.** -/
theorem point_of (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtProducts k c F g s sp σ' lines st) {σ'' : RtState} {pv z : VecHdr} {point values : List E} {sp' : Sponge} {bytes : List UInt8} {st' : MachineState}
    (hb : Back c.rt (c.S - 2464) σ' c.T c.pool c.wp c.tb c.cell { c.sc with lines := lines } (g.taken ++ g.ps.proofBlock) (g.regions st.data) st.data σ'' (pv.block 1 ++ z.block 24) st')
    (hw : transcriptRun (productsA g.D g.P) g.ps.sponge = some ((point, values), sp', bytes)) (hg : sp'.ground = none)
    (hps : TranscriptTier.ProverStateAt σ'' st'.data.dmem (reg st.data .rdx) sp' (g.ps.proof ++ bytes) g.ps.openings { g.ps.heap with proof := pv })
    (hv : VecEAt st'.data.dmem (reg st.data .rdi) z.ptr point) (hz : UsizeAt st'.data.dmem (reg st.data .rdi) z.cap.toNat) :
    st'.pc = Host.addrOf (k + 3467) ∧ ∃ lines', AtPoint c F (z.ptr, z.cap.toNat) pv { s with point := point, values := values } sp' bytes σ'' lines' st'.data := by
  have H := hE.home
  have hk := h.body.call
  have hpsE := h.ps
  obtain ⟨lines', hrun, hoff⟩ := hb.run
  have hSr : c.S - 2464 + (2456 + 8) ≤ c.S := by omega
  have hnd : (c.a.ps.heap.blocks ++ F.blocks c.a ++ g.taken).Nodup := own_nodup hk.own hk.la
  have hpb : g.ps.proofBlock = c.a.ps.proofBlock := by rw [hpsE]; rfl
  have hheap : g.ps.heap = c.a.ps.heap := by rw [hpsE]
  -- The blocks that the callee was given, and those that stay.
  have hold : ∀ b ∈ g.taken ++ g.ps.proofBlock, b ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ g.taken := fun b hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ hx
    · rw [hpb] at hx
      rw [heapBlocks_eq]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
  rw [heapBlocks_eq] at hnd
  have hnd' : (c.a.ps.proofBlock ++ ((psRest c ++ F.blocks c.a) ++ g.taken)).Nodup := by simpa only [List.append_assoc] using hnd
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd'
  obtain ⟨n4, n5, n6⟩ := List.nodup_append.mp n2
  have rest : ∀ b ∈ psRest c ++ F.blocks c.a, b ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ g.taken ∧ b ∉ g.taken ++ g.ps.proofBlock := fun b hx ↦ by
    refine ⟨?_, fun hy ↦ ?_⟩
    · rw [heapBlocks_eq]
      simp only [List.mem_append] at hx ⊢
      tauto
    · rcases List.mem_append.mp hy with hy | hy
      · exact n6 b hx b hy rfl
      · exact n3 b (hpb ▸ hy) b (List.mem_append_left _ hx) rfl
  -- A new block was not held, but for those that the callee was given.
  have src : ∀ b ∈ pv.block 1 ++ z.block 24, b ∈ σ'.live → b ∈ g.taken ++ g.ps.proofBlock ∨ b ∈ ({ c.sc with lines := lines } : Scratches).blocks c.T := hb.old
  have fresh : ∀ b ∈ pv.block 1 ++ z.block 24, b ∉ psRest c ++ F.blocks c.a := fun b hx hy ↦ by
    obtain ⟨h1, h2⟩ := rest b hy
    exact (src b hx (hk.own.live b h1)).elim h2 (hk.offLines b h1)
  have hperm : (psBlocks c pv ++ F.blocks c.a ++ vb 24 (z.ptr, z.cap.toNat)).Perm ((pv.block 1 ++ z.block 24) ++ (psRest c ++ F.blocks c.a)) := by
    rw [vb_hdr, psBlocks_eq]
    refine List.perm_iff_count.mpr fun b ↦ ?_
    simp only [List.count_append]
    omega
  -- What is written.
  have hregs : ∀ q, InRegions (g.regions st.data) q → InRange (bf c.m0 1392) 96 q ∨ InRange (bf c.m0 272) 288 q ∨ InRange (balancePs c.m0) 288 q ∨ InRegions (c.a.ps.heap.blocks ++ g.taken) q := by
    rintro q ⟨r, hr, hq⟩
    simp only [ProductsArgs.regions, PsArgs.regions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [h.rdi, h.rsi, h.rdx, hheap] at hr
    rcases hr with ((rfl | rfl) | rfl | hr) | hr
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr ⟨r, List.mem_append_left _ hr, hq⟩))
    · exact .inr (.inr (.inr ⟨r, List.mem_append_right _ hr, hq⟩))
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ DispatchMem (c.S - 2464) σ' c.pool c.wp c.T { c.sc with lines := lines } st.data q ∨ InRegions (g.regions st.data) q := fun q hq ↦ by
    by_cases hqt : q = c.tb + addrOf inTaskDtpoffLabel
    · have e1 := hb.inTask.byte (i := 0) Nat.zero_lt_one
      have e2 := hk.inTask.byte (i := 0) Nat.zero_lt_one
      rw [hqt]
      have e3 : c.tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = c.tb + addrOf inTaskDtpoffLabel := BitVec.add_zero _
      rw [e3] at e1 e2
      exact e1.trans e2.symm
    · refine hb.mem q fun hx ↦ hq (hx.imp_right fun hx ↦ hx.resolve_left fun hx ↦ hqt ?_)
      have hx : (q - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1 := hx
      exact sub_eq_zero.mp (BitVec.eq_of_toNat_eq (by rw [show (q - (c.tb + addrOf inTaskDtpoffLabel)).toNat = 0 by omega]; rfl))
  have hmine : ∀ q, InRegions (g.regions st.data) q → Mine c.S (balancePs c.m0) (c.a.ps.heap.blocks ++ F.blocks c.a ++ g.taken) c.m0 q := fun q hq ↦ by
    rcases hregs q hq with hq | hq | hq | ⟨r, hr, hq⟩
    · exact .inl (mine_frame hE (by omega) (by omega) hq)
    · exact .inl (mine_frame hE (by omega) (by omega) hq)
    · exact .inr (.inl hq)
    · refine .inr (.inr ⟨r, ?_, hq⟩)
      simp only [List.mem_append] at hr ⊢
      tauto
  have hsp : rspOf st'.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hb.rsp, hk.rsp]
    bv_omega
  have body : Body c σ'' lines' (psBlocks c pv ++ F.blocks c.a ++ vb 24 (z.ptr, z.cap.toNat)) 0 st'.data := by
    refine h.body.dispatch hE hSr hrun hb.kept hb.hole hold hs hmine hsp hb.df (fun b hx ↦ ?_) (hperm.nodup_iff.mpr (nodup_new (own_nodup hb.own hrun.1.2.1) n4 fresh))
    rcases List.mem_append.mp (hperm.mem_iff.mp hx) with hx | hx
    · refine .inr ⟨hb.own.live b hx, fun q hq ↦ ?_, hoff b hx⟩
      by_cases hlive : b ∈ σ'.live
      · rcases src b hx hlive with h' | h'
        · exact .inr ⟨b, h', hq⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h'
          exact .inl (.inr (.inr ⟨i, List.mem_range.mp hi, hq⟩))
      · exact hrun.2.2.2.2.2.1 b (hb.own.live b hx) hlive q hq
    · exact .inl (rest b hx)
  -- What stays.
  have stay : Stay c [(1392, 1488), (272, 560)] (F.blocks c.a) st.data st'.data := by
    refine ⟨frSame_disp H hE.args hk hSr hs fun o ho hq ↦ ?_, ownSame_disp H hk hSr hs (fun b hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)) fun b hx q hq hq' ↦ ?_⟩
    · have hn := H.slot_nat hE.args.wrap (F := 2456) (by omega) ho
      have hst := (slot_cases H hE.args (F := 2456) (by omega) ho).1
      rcases hregs _ hq with hq | hq | hq | ⟨r, hr, hq⟩
      · have := bf_range hE (by omega) (by omega) hq
        exact ⟨(1392, 1488), by simp, by omega⟩
      · have := bf_range hE (by omega) (by omega) hq
        exact ⟨(272, 560), by simp, by omega⟩
      · exact absurd ⟨_, List.mem_cons_self, hq⟩ hst.2.2
      · refine ((hk.own_src (b := r) ?_ hq).elim hst.1 fun ⟨r', hr', hin⟩ ↦ hst.2.2 ⟨r', List.mem_cons_of_mem _ hr', hin⟩).elim
        simp only [List.mem_append] at hr ⊢
        tauto
    · have hown : b ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ g.taken := List.mem_append_left _ (List.mem_append_right _ hx)
      have hstk := hk.own_stk H hown hq
      rcases hregs q hq' with hq' | hq' | hq' | ⟨r, hr, hq'⟩
      · exact hstk (stk_ret H (mine_frame hE (by omega) (by omega) hq').1)
      · exact hstk (stk_ret H (mine_frame hE (by omega) (by omega) hq').1)
      · exact hk.own_ps H hown hq hq'
      · have hr' : r ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ g.taken := by
          simp only [List.mem_append] at hr ⊢
          tauto
        have e : b = r := live_eq hk.la (hk.own.live b hown) (hk.own.live r hr') hq hq'
        subst e
        rcases List.mem_append.mp hr with hr | hr
        · rw [heapBlocks_eq] at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact n3 b hr b (List.mem_append_left _ (List.mem_append_right _ hx)) rfl
          · exact (List.nodup_append.mp n4).2.2 b hr b hx rfl
        · exact n6 b (List.mem_append_right _ hx) b hr rfl
  rw [h.rdi] at hv hz
  rw [h.rdx, hpsE] at hps
  refine ⟨hb.pc.trans h.back, lines', body, ⟨hg, hps⟩, ?_, h.words0.keep hE h.body body stay (by decide) fun b hx ↦ List.mem_cons_of_mem _ hx, h.wordsP.keep stay (by decide), ?_,
    stay.fw h.nPub (by decide) (by omega), ⟨hv.1, hz⟩, hv.2⟩
  · have e : busAt c.a.L c.a.colsA 1 = (busAt c.a.L c.a.colsA 0).bind (busStep c.a.L c.a.colsA 0) := rfl
    rw [h.depth.1, h.leaves, hpsE] at hw
    rw [e, transcriptRun_bind, h.drawn, Option.bind_some, busStep, transcriptRun_bind]
    show Option.map _ ((transcriptRun (productsA (busDepth c.a.L) (sideLeaves c.a.L c.a.colsA s.w s.beta)) sp).bind _) = _
    rw [hw]
    simp [transcriptRun]
  · exact h.sides.keep stay (by decide) (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)) List.mem_cons_self

/-- **From the call of `prove_products_with` to its return**, by the row C8.05. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem products_step {S0 Sw : Nat} {offS : Nat} {s0 : MachineState} (hP : ProductsReturn c.rt S0 Sw c.tb c.cell offS) (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0)
    (ho : c.sc.off = offS) (hE : AtEntry c) (h : AtProducts k c F g s sp σ' lines st) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 3467) ∧ ∃ z pv s' sp' bytes σ'' lines', s'.w = s.w ∧ s'.beta = s.beta ∧ AtPoint c F z pv s' sp' bytes σ'' lines' st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS' : 73728 ≤ c.S := Nat.le_trans (Nat.le_add_left _ _) hS
  obtain ⟨kp, hk⟩ := bus_placed hB.list (b := 30) (l := ProverX64V3Clmul.Bus.GkrProveProductsWith.entryLabel) (F := productsCode) rfl
  have hst : st = ⟨st.data, Kraken.label! proveProductsLabel⟩ := by rw [← h.pc]
  have hrun := hP hB kp hk (c.S - 2464) σ' c.T c.pool c.wp { c.sc with lines := lines } g st.data (by omega) hbud ho h.depth.2 h.call
  rw [← hst] at hrun
  refine (eventually_reaches hrun).mono fun st' ⟨hx, hr'⟩ ↦ ?_
  rcases hx with ⟨σ'', pv, z, point, values, sp', bytes, hb, hw, hg, hps, hv, hz, -, -⟩ | hx
  · obtain ⟨hpc, lines', hp⟩ := point_of hE (by omega) h hb hw hg hps hv hz
    exact .inl ⟨hpc, (z.ptr, z.cap.toNat), pv, { s with point := point, values := values }, sp', bytes, σ'', lines', rfl, rfl, hp⟩
  · exact .inr (refused_sub (leafJob_allocs hB.list) products_callee hr h.pc hr' (stageOf_abort hx products_dtors))

end

#guard_axioms products_step

end

end ProverAsm.Bus.X64.Balance.CutState
