module

public import Mathlib.Data.Finset.Card
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.FrameDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Extend
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Turn
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `m.reserve(reach)`, `m.g.grow_to(reach)` (x86-64): 1862 to 1873

`reserve_walk`: from the end of the frames' scan to the dispatch's preparation, `segments::run`'s precondition at the
prepared state (`LeftP`). `RsvIn`: the precondition and the pool where part a2 starts.

- `used_le`: the pages are blocks apart, so `used` is below `2^62`;
- `end_left`: the precondition after the pages' loop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor)
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr BlocksLive)
open ProverAsm.Model.Execute (Mem WalkState)
open ProverAsm.Model.Hints (GPow maxIndex)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.Grow (growFrame cellGrowOneSym)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64 ult64)

@[expose] public section

/-- **The precondition and the pool where part a2 starts**: `segments::run`'s at `u`, `pos` some cell covered. -/
structure RsvIn [Host] (X : Px a2Fx) (u : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) : Prop where
  entry : EntryPre X.c
  image : Merge.KitImage X.c
  align : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0
  pre : SegRunPre X.c.K X.c.E X.c.rt X.c.S X.σ0 X.c.plan X.c.prog X.c.threads u es X.bl X.tb (X.c.virt X.d0)
  pool : PoolAt X.c X.σ0 X.tb (X.bl ++ X.own) X.d0
  own_off : ∀ b ∈ X.own, b ∉ X.bl
  pos : 0 < u.1.used

/-- **The state that the dispatch gets**: `m.reserve(r)`, `m.g.grow_to(r)`. -/
def prepared (u : WalkState GPow) (r : Nat) : WalkState GPow := ((u.1.reserve r).gGrow r, u.2)

end

public section

/-! ## `used` in range -/

/-- **`n` blocks of `B` bytes pairwise apart** fit in the address space. -/
theorem blocks_fit {pg : Nat → BitVec 64} {n B : Nat} (hB : 0 < B) (hnw : ∀ i < n, NoWrap (pg i) B)
    (hap : ∀ i j, i < j → j < n → Apart (pg i) B (pg j) B) : n * B ≤ 2 ^ 64 := by
  have hdiv : ∀ k ∈ Finset.range (n * B), k / B < n := fun k hk ↦ by
    rw [Nat.div_lt_iff_lt_mul hB]
    exact Finset.mem_range.mp hk
  have h := Finset.card_le_card_of_injOn (s := Finset.range (n * B)) (t := Finset.range (2 ^ 64))
    (fun k ↦ (pg (k / B)).toNat + k % B) (fun k hk ↦ ?_) fun a ha b hb e ↦ ?_
  · rwa [Finset.card_range, Finset.card_range] at h
  · have h1 := hnw _ (hdiv k hk)
    have h2 := Nat.mod_lt k hB
    unfold NoWrap at h1
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    dsimp only
    omega
  · have ha' := hdiv a ha
    have hb' := hdiv b hb
    have h1 := Nat.mod_lt a hB
    have h2 := Nat.mod_lt b hB
    dsimp only at e
    rcases Nat.lt_trichotomy (a / B) (b / B) with h | h | h
    · have := hap _ _ h hb'
      unfold Apart at this
      omega
    · rw [h] at e
      have e2 : a % B = b % B := by omega
      rw [← Nat.div_add_mod a B, ← Nat.div_add_mod b B, h, e2]
    · have := hap _ _ h ha'
      unfold Apart at this
      omega

variable [Host] {X : Px a2Fx} {hm : MemHdrs} {x : Mem GPow} {u : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {rs : List Region} {g : Nat → BitVec 64} {st : MachineState} {R : MachineState → Prop} {t r : Nat}

/-- **`used` is in range**: the pages cover it, and they are live blocks. -/
theorem used_le {σ : RtState} {d : DataMem} {ma : BitVec 64} {tb : Option GPowHdr} (hH : MemHeld σ d ma hm x tb) :
    x.used ≤ 2 ^ 62 := by
  have hmem : ∀ i < x.pages, (hm.pg i, pageBytes) ∈ hm.blocks x := fun i hi ↦ by
    simp only [MemHdrs.blocks, pageRegs, List.append_assoc, List.mem_append, List.mem_map, List.mem_range]
    exact .inr (.inl ⟨i, hi, rfl⟩)
  have hpw : (pageRegs hm.pg x.pages).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    have h1 := (List.pairwise_cons.mp hH.disj.2).2
    simp only [MemHdrs.blocks, List.append_assoc] at h1
    exact (List.pairwise_append.mp (List.pairwise_append.mp h1).2.1).1
  have h := blocks_fit (pg := hm.pg) (n := x.pages) (B := pageBytes) (by decide)
    (fun i hi ↦ hH.disj.1 _ (List.mem_cons_of_mem _ (hmem i hi))) fun i j hij hj ↦ by
      unfold pageRegs at hpw
      rw [List.pairwise_map, List.pairwise_iff_getElem] at hpw
      have := hpw i j (by rw [List.length_range]; omega) (by rw [List.length_range]; exact hj) hij
      simpa only [List.getElem_range] using this
  have h2 := hH.full.mem.usedLe
  have e1 : pageBytes = 2097152 := by decide
  have e2 : pageCells = 65536 := by decide
  rw [e1] at h
  rw [e2] at h2
  omega

/-! ## After the loop -/

omit [Host] in
/-- The places of the virtual entry's stack: `r` the entry's RSP, `S + F` its stack, `W` the callees' frame. -/
theorem virt_arith {r S W F p : Nat} (hF : F = 2448 + W) (h3 : S + F ≤ r) (h4 : r + 8 ≤ 2 ^ 64) :
    S + W + 48 ≤ r - 2400 ∧ r - (S + F) + (S + W + 8) ≤ 2 ^ 64 ∧ r - 2440 + 2448 ≤ 2 ^ 64 ∧
      (¬ (r - (S + F) ≤ p ∧ p < r - (S + F) + (S + W + 8)) → r - 2400 - (S + W + 48) ≤ p ∧ p < r - 2400 →
        r - 2440 ≤ p ∧ p < r - 2440 + 2448) := by
  omega

/-- **A byte of the virtual entry's stack** off the callees' is the frame's. -/
theorem virt_frame {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem} {v : Nat}
    (hso : Sofar c σ lv tb d) {p : BitVec 64} (h1 : ¬ c.callStk p)
    (h2 : scratch (resM c d v) (c.S + walkFrame + growFrame) p) : InRange c.R 2448 p := by
  obtain ⟨hsb, -, hRn, h3, h4⟩ := hso.toNats
  obtain ⟨-, -, h6⟩ := res_stack (u := v) hso
  obtain ⟨a1, a2, a3, a4⟩ := virt_arith (S := c.S) (p := p.toNat) segRunFrame_eq h3 h4
  rw [show growFrame = 48 from rfl, KeccakGkr.scratch_iff (by rw [h6]; exact a1), h6] at h2
  unfold Ctx.callStk at h1
  rw [c.callStk_base, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; exact a2), hsb] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hRn]; exact a3), hRn]
  exact a4 h1 h2

/-- **The precondition after a run on the `Mem`** from the machine `M0` with the start's memory to `M1` with memory `d`. -/
theorem virt_pre (hX : X.Ok) (I : RsvIn X u es) (hbl : X.bl = hm.blocks u.1 ++ rs) (hrs : ∀ b ∈ rs, b ∉ hm.blocks u.1)
    (hH : MemHeld X.σ0 X.d0 X.c.ma hm u.1 X.tb)
    (hmv : ∀ (d' : DataMem) (hm' : MemHdrs) (x' : Mem GPow), MemFullAt d' X.c.ma hm' x' →
      (∀ p, InRange X.c.ra SegRun.runBytes p → d'.get? p = X.d0.get? p) →
      (∀ p, InRange X.c.la 24 p → d'.get? p = X.d0.get? p) → (∀ p, InRegions rs p → d'.get? p = X.d0.get? p) →
      (∀ p, X.c.K.reads p → d'.get? p = X.d0.get? p) →
      WalkMem.ObjsAt X.c.K d' X.c.ma X.c.ra X.c.la (x', u.2) es (hm'.blocks x' ++ rs))
    {d : DataMem} {M0 M1 : MachineData} (e0 : M0.dmem = X.d0) (e1 : M1.dmem = d)
    (s1 : ∀ p, scratchRet M0 (X.c.S + walkFrame + growFrame) p → scratchRet X.c.m0 (X.c.S + segRunFrame) p)
    (s2 : ∀ p, scratch M0 (X.c.S + walkFrame + growFrame) p → scratch X.c.m0 (X.c.S + segRunFrame) p)
    (q : ∀ p, Merge.MemQuiet X.c X.σ0 X.tb hm u.1 X.d0 p → scratch M0 (X.c.S + walkFrame + growFrame) p →
      d.get? p = X.d0.get? p)
    (P : MemCallPost X.c.rt (X.c.S + walkFrame + growFrame) X.σ0 X.c.ma hm u.1 X.tb { u.1 with pages := t } (fun _ ↦
        False) []
      (fun _ _ ↦ True) M0 M1) (h : HoleKept M0 M1) :
    ∃ σ' nb tb', MemLeft X.c σ' X.own nb tb' ({ u.1 with pages := t }, u.2) es X.d0 d :=
  segRunPre_mem (m := M0) (m' := M1) I.entry hX.layout I.image I.align hX.table0 e0 e1 hX.sofar I.pre I.pool I.own_off
      hbl hrs hH
    hmv s1 s2 q P h rfl I.pre.counts

/-- **The pages' loop as a run on the `Mem`** from the virtual entry. -/
theorem virt_post (hso : Sofar X.c X.σ0 (X.bl ++ X.own) X.tb X.d0) (hR : RsvAt X hm x) (hlk : ∀ c, ∀ q ∈ x.links c, q
    < x.used)
    {σ : RtState} {hv : VecHdr} {ps : List (BitVec 64)} {n : Nat} {m : MachineData} (C : RsvC X hm x n σ hv ps m)
    (hn0 : 0 < n) (hn : ps.length = n) (ht : x.pages + n = t) :
    MemCallPost X.c.rt (X.c.S + walkFrame + growFrame) X.σ0 X.c.ma hm x X.tb { x with pages := t } (fun _ ↦ False) []
      (fun _ _ ↦ True) (resM X.c X.d0 x.used) { resM X.c X.d0 x.used with dmem := m.dmem } := by
  have hQ := carry_memPost (resPre0 (u := x.used) hso hR.pre) (resM_al hso hR.pre.align) rfl hR.pos hR.le hlk C hn hn0
  rw [hn, ht, resM_rdi] at hQ
  exact hQ

/-- **The precondition after the pages' loop** (1867). -/
theorem end_left (hX : X.Ok) (I : RsvIn X u es) (hbl : X.bl = hm.blocks u.1 ++ rs) (hrs : ∀ b ∈ rs, b ∉ hm.blocks u.1)
    (hH : MemHeld X.σ0 X.d0 X.c.ma hm u.1 X.tb)
    (hmv : ∀ (d' : DataMem) (hm' : MemHdrs) (x' : Mem GPow), MemFullAt d' X.c.ma hm' x' →
      (∀ p, InRange X.c.ra SegRun.runBytes p → d'.get? p = X.d0.get? p) →
      (∀ p, InRange X.c.la 24 p → d'.get? p = X.d0.get? p) → (∀ p, InRegions rs p → d'.get? p = X.d0.get? p) →
      (∀ p, X.c.K.reads p → d'.get? p = X.d0.get? p) →
      WalkMem.ObjsAt X.c.K d' X.c.ma X.c.ra X.c.la (x', u.2) es (hm'.blocks x' ++ rs))
    (hR : RsvAt X hm u.1) {m : MachineData} (hE : EndP X hm u.1 t g m) :
    LeftP X.c X.g0 X.own es X.d0 ({ u.1 with pages := t }, u.2) g m := by
  obtain ⟨hgs, h280, hdf, hh, n, σ, hv, ps, hn0, hn, ht, C⟩ := hE
  have hso := hX.sofar
  -- the hole's bytes: only the memories of the machines count
  have hh' : HoleKept (resM X.c X.d0 u.1.used) { resM X.c X.d0 u.1.used with dmem := m.dmem } := by
    unfold HoleKept at hh ⊢
    exact hh
  exact ⟨hgs, h280, hdf, virt_pre hX I hbl hrs hH hmv (M0 := resM X.c X.d0 u.1.used)
    (M1 := { resM X.c X.d0 u.1.used with dmem := m.dmem }) rfl rfl (fun _ ↦ res_scratchRet hso) (fun _ ↦ res_scratch hso)
    (fun p hq hp ↦ carry_frame hso hR.pre hR.le C (virt_frame hso hq.2.1 hp))
    (virt_post hso hR hH.full.linksLt C hn0 hn ht) hh'⟩

/-! ## The walk -/

omit [Host] in
/-- No free register at 1862. -/
theorem rs0_free : stFree none rs0.S = true := by
  decide +kernel

/-- **`m.reserve(reach)`, `m.g.grow_to(reach)`** (1862 to 1873), from the start's precondition. -/
theorem reserve_walk0 (hX : X.Ok) (I : RsvIn X u es) (hstop : ∀ st', AllocAbort st' → R st')
    (hcalloc : CallocSpec X.c.rt (X.c.S + walkFrame))
    (hgrow : GrowOneAbortFor cellGrowOneSym 8 8 X.c.rt (X.c.S + walkFrame))
    (hext : MemExtendHoleSpec X.c.rt (X.c.S + walkFrame)) (hr : X.g0 204 = BitVec.ofNat 64 r) (hrm : r < maxIndex)
    (h302 : X.g0 302 = BitVec.ofNat 64 u.1.pages) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rs0 P X.g0 st X.c.rel) (hd : st.data.dmem = X.d0) (hdf : st.data.df
        = false)
    (kR : ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH ready (LeftP X.c X.g0 X.own es X.d0 (prepared u r)) g'
        st' X.c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hso := hX.sofar
  have hr50 : r < 2 ^ 50 := Nat.lt_trans hrm (by decide)
  have hr64 : r < 2 ^ 64 := Nat.lt_trans hr50 (by decide)
  obtain ⟨hm, rs, hbl, hrs, hH, hes, hmv⟩ := memSplit hso I.pre
  have hR : RsvAt X hm u.1 := ⟨pre_virt hso I.pre hH hes, I.pos, used_le hH⟩
  have hpg64 := Merge.wordAt8_lt hH.full.mem.pages.len
  have hT := taken hX (fun b hb ↦ List.mem_append_left _ (hbl ▸ List.mem_append_left _ hb)) fun w hw i hi ↦ by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hw
    have hj13 : j < 13 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rwa [baseRegions_length] at this
    rw [← hd]
    exact hA.wf.mapped j w.1 w.2 ((base_get (B := rs0) (ws := []) hX.g rfl hj13).trans hj) i hi
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (r / 65536) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    norm_num
    omega
  have hq64 : r / 65536 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr64
  have hcond : (SBool.or (.cmp .ult .W64 (.var 302) (.bin .shr .W64 (.var 204) (.lit 16)))
      (.cmp .eq .W64 (.var 302) (.bin .shr .W64 (.var 204) (.lit 16)))).eval (rs0.envAt X.c.k X.g0 st.data) =
        decide (u.1.pages ≤ r / 65536) := by
    show (CmpOp.apply .ult .W64 (X.g0 302) (BinOp.apply .shr .W64 (X.g0 204) (BitVec.ofNat 64 16)) ||
      CmpOp.apply .eq .W64 (X.g0 302) (BinOp.apply .shr .W64 (X.g0 204) (BitVec.ofNat 64 16))) = _
    rw [h302, hr, hshr, ult64 hpg64 hq64, eq64 hpg64 hq64, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  -- `g.grow_to` from the pages reserved
  have ext : ∀ (y : WalkState GPow), prepared u r = (y.1.gGrow r, y.2) → ∀ g' st',
      At2 X.c.k X.c.m0 frameSize (Out X.c) NoH rz (LeftP X.c X.g0 X.own es X.d0 y) g' st' X.c.rel →
      Eventually (step1 Host.exe) R st' := fun y e g' st' hB ↦
    extend_step hX.placed I.entry hX.layout I.image I.align hX.table0 hX.g hext hstop hr hrm hB fun g2 st2 hC ↦ kR g2
        st2 (e ▸ hC)
  refine At2.walkC hX.placed hA rs0_free wRs0 ⟨fun _ ↦ trivial, fun _ ↦ trivial, trivial⟩
    ⟨fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the pages' loop
    have hle : u.1.pages ≤ r / 65536 := by simpa using hcond.symm.trans hc.1
    have hd1 : st1.data.dmem = X.d0 := (hm1.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes ok_Rs0.1))).trans hd
    have hgs' : GSame a2Fx X.g0 (gOf σRs00 (rs0.envAt X.c.k X.g0 st.data)) :=
      gSame_gOf (E := rs0.envAt X.c.k X.g0 st.data) (fun _ _ ↦ rfl) (by decide) fun _ ↦ rfl
    have C0 := resCarry hso (resPre0 (u := u.1.used) hso hR.pre) (resM_al hso hR.pre.align) rfl hR.pos hR.le
    have hB : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH pl (TurnP X hm u.1 (r / 65536 + 1) 0)
        (gOf σRs00 (rs0.envAt X.c.k X.g0 st.data)) st1 X.c.rel :=
      Px.edge (B := pl) (ws := []) (ro := []) hX hA rfl rfl (by decide) rfl hm1 hpc (limF := []) ok_Rs0.1 ok_Rs0.2.1
        (fun q hq ↦ absurd hq List.not_mem_nil) (hgs'.base hX) Wins.nil (fun q hq ↦ absurd hq List.not_mem_nil)
        ⟨⟨hgs', rfl, h302, by
          show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (X.g0 204) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 1) = _
          rw [hr, hshr, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]⟩, hm1.df.trans hdf,
          fun q _ hn ↦ by rw [hd1]; exact hn, X.σ0, hm.pt, [], rfl, Grow.Carry.congr (hR.grow hX) C0 hd1⟩
    refine pages_walk hR hX hT hstop hcalloc hgrow (by omega) (fun g' st' hC ↦ ?_) (r / 65536 + 1) 0 _ st1 (by omega)
        (by omega) hB
    refine ext ({ u.1 with pages := r / 65536 + 1 }, u.2) ?_ g' st' { hC with p := end_left hX I hbl hrs hH hmv hR hC.p }
    show (Mem.gGrow { u.1 with pages := max u.1.pages (r / 65536 + 1) } r, u.2) = _
    rw [Nat.max_eq_right (by omega)]
  · -- the pages enough
    have hlt : ¬ u.1.pages ≤ r / 65536 := by simpa using hcond.symm.trans hc.1
    have hd1 : st1.data.dmem = X.d0 := (hm1.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes ok_Rs0.2.2.1))).trans hd
    refine ext u ?_ _ st1 (Px.edge (B := rz) (ws := []) (ro := []) hX hA rfl rfl (by decide) rfl hm1 hpc (limF := [])
      ok_Rs0.2.2.1 ok_Rs0.2.2.2 (fun q hq ↦ absurd hq List.not_mem_nil) hX.g Wins.nil
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨fun _ _ ↦ rfl, rfl, hm1.df.trans hdf, X.σ0, X.bl, X.tb, by
        rw [hd1]
        exact ⟨hso, I.pre, I.pool, I.own_off, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩)
    show (Mem.gGrow { u.1 with pages := max u.1.pages (r / 65536 + 1) } r, u.2) = _
    rw [Nat.max_eq_left (by omega)]

/-- **From the end of the frames' scan**, the blocks `xb` taken since the start: the reserve starts afresh there. -/
theorem reserve_walk (hX : X.Ok) (I : RsvIn X u es) (hstop : ∀ st', AllocAbort st' → R st')
    (hcalloc : CallocSpec X.c.rt (X.c.S + walkFrame))
    (hgrow : GrowOneAbortFor cellGrowOneSym 8 8 X.c.rt (X.c.S + walkFrame))
    (hext : MemExtendHoleSpec X.c.rt (X.c.S + walkFrame)) (hr : X.g0 204 = BitVec.ofNat 64 r) (hrm : r < maxIndex)
    {xb : List Region} {Q : (Nat → BitVec 64) → DataMem → Prop} (hA : X.At rs0 xb Q g st)
    (h302 : g 302 = BitVec.ofNat 64 u.1.pages)
    (hit : WordAt st.data.dmem (X.c.R + BitVec.ofNat 64 64) 8 (itOf X.c).toNat)
    (kR : ∀ g' st', At2 X.c.k X.c.m0 frameSize (Out X.c) NoH ready (LeftP X.c g (xb ++ X.own) es st.data.dmem (prepared u r))
      g' st' X.c.rel → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, hdf, ⟨σ, S⟩, -⟩ := hA.p
  have hL := hX.layout
  have hcomm : ∀ b, b ∈ X.bl ++ (xb ++ X.own) ↔ b ∈ xb ++ (X.bl ++ X.own) := fun b ↦ by
    simp only [List.mem_append]
    exact or_left_comm
  have so : Sofar X.c σ (X.bl ++ (xb ++ X.own)) X.tb st.data.dmem := Merge.Sofar.congr S.sofar hcomm
  have pre := S.pre I.entry hL (fun _ ↦ Iff.rfl) hX.sofar I.pre
  have env := pre.env I.image I.align so
  let Y : Px a2Fx := ⟨X.c, X.it, g, X.tb, X.bl, xb ++ X.own, σ, st.data.dmem⟩
  have hY : Y.Ok := ⟨hX.low, hX.placed, hL, hX.table0, hgs.base hX, so, env.1, env.2⟩
  have IY : RsvIn Y u es := ⟨I.entry, I.image, I.align, pre, (S.pool hL hX.sofar I.pool hit).sub fun b hb ↦ (hcomm
      b).1 hb, fun b hb hb' ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact S.new b hb (hX.sofar.live_of_lv (List.mem_append_left _ hb'))
    · exact I.own_off b hb hb', I.pos⟩
  exact reserve_walk0 (X := Y) hY IY hstop hcalloc hgrow hext ((hgs 204 (by decide)).trans hr) hrm h302 hA rfl hdf kR

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
