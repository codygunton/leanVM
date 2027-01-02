module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartData
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SiteEnd
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Claim
public import ProverAsm.Runtime.X64.AllocLone

/-!
# The dispatch of `pack_products_buckets` on the pool's path (x86-64)

- `At603.head`: the site's head, as the kit takes it;
- `SlotsDone`, `PartEnd`: what the dispatch leaves at its end, `741`, by either path: the workers' slots after claims that tile the tasks;
- `part_pool`: from the test of `POOL` a claim stops at a refused `calloc`, or the dispatch comes to its end.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (used_shared eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **The workers' slots after the claims `cs`** in the memory `d`, for the runtime `σ'` and the scratch lines `lines'` there: worker `w`'s slot is empty or holds the sums of its claims' tasks; its blocks
are live, come from what the runtime could hand out at the head's `d0`, and are neither another slot's nor a scratch line. -/
structure SlotsDone [Host] (c : LCall) (E : PartEnv) (M : PartModel) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : DataMem) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (cs : List Claim) (d : DataMem) : Prop where
  tiles : Tiles c.X.T 0 M.tasks cs
  after : ∀ w < c.X.T, (partSlot E M).After w (cs.filter (·.worker == w)) d
  live : ∀ w < c.X.T, ∀ b ∈ (partSlot E M).slots.H w d, b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d0 q
  apart : ∀ w < c.X.T, ∀ b ∈ (partSlot E M).slots.H w d, (∀ w' < c.X.T, w' ≠ w → b ∉ (partSlot E M).slots.H w' d) ∧ ∀ w' < c.X.T, b ∉ lineTok (lines' w')

/-- **The dispatch's end**, `741`, from the head's data `d0`. -/
structure PartEnd [Host] (k : Nat) (c : LCall) (E : PartEnv) (M : PartModel) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (cs : List Claim) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 741)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (wordOf d0.dmem (c.l + BitVec.ofNat 64 272) 8)
  rbp : reg st.data .rbp = reg d0 .rbp
  r14 : reg st.data .r14 = reg d0 .r14
  it : WordAt st.data.dmem (c.l + BitVec.ofNat 64 40) 8 c.X.it.toNat
  site : SiteEnd partK c σc lines (InRange E.slots (128 * M.T)) d0 σ' lines' st.data
  keep : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live
  born : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d0.dmem q
  slots : SlotsDone c E M σc lines d0.dmem σ' lines' cs st.data.dmem

/-- **What the job needs of the program and the C library**: the closure and `Witness::layer` are in the program; `drain`'s contract with the closure's stack; the library's contracts, for the one thread's path. -/
structure JobLib [Host] (c : LCall) (kJ kL S S' : Nat) : Prop where
  code : Placed ProverPartClosure1.code kJ
  layer : Placed ProverX64V3Clmul.KeccakGkr.WitnessLayer.code kL
  hole : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d
  room : partFrame + S' ≤ S
  budget : c.rt.budget ≤ S'
  call : 16 ≤ S'
  stack : S + drainFrame + 8 ≤ c.dc.S
  drain : DrainSpecMachine c.rt S c.X.cell c.X.off
  lone : LoneLib c.rt (c.X.tbs 0)

end

public section

section
variable [Host] {c : LCall} {lines lines' : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ' : RtState} {d : MachineData} {d1 d2 : DataMem} {st st1 : MachineState} {k kJ kL P pd S S' : Nat} {V : WitLayer.WitV}
  {rounds wt ob sb q : BitVec 64} {E : PartEnv} {M : PartModel} {cs : List Claim}

/-- A byte that the runtime could hand out is none that a dispatch keeps fixed. -/
theorem LRun.fixed_born (h : LRun c lines bl sp' pf' pv σc d) {x : BitVec 64} (hx : RtMem σc c.X.T lines d.dmem x) : ¬c.X.Fixed d.dmem x := fun hf ↦ by
  have hS := Disp.shared_iff.mpr (.inl hf : _ ∨ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 x)
  rcases hx with hx | hx | ⟨i, hi, hx⟩
  · exact (h.disp.own x hS).1 hx
  · exact not_isNone_of_isSome (h.disp.mapped x hS) hx
  · exact h.disp.linesApart i hi x hx hf

/-- The slots across what leaves their bytes alone. -/
theorem SlotsDone.move (hS : SlotsDone c E M σc lines d1 σ' lines' cs d2) {n : Nat} {J R : BitVec 64 → Prop} {e : DataMem} (ok : (partSlot E M).Ok c.X.T n J R (fun _ _ ↦ False) (fun _ _ ↦ True) e) {d3 : DataMem}
    (h : ∀ w < c.X.T, ∀ x, (partSlot E M).Line w x ∨ (∃ b ∈ (partSlot E M).slots.H w d2, InRange b.1 b.2 x) → d3.get? x = d2.get? x) : SlotsDone c E M σc lines d1 σ' lines' cs d3 := by
  have hH : ∀ w < c.X.T, (partSlot E M).slots.H w d3 = (partSlot E M).slots.H w d2 := fun w hw ↦ ok.use.blocks w _ _ fun x hx ↦ h w hw x (.inl hx)
  refine ⟨hS.tiles, fun w hw ↦ ok.use.keep w _ _ _ (hS.after w hw) fun x hx ↦ h w hw x (hx.imp_right fun hx ↦ hx), fun w hw b hb ↦ ?_, fun w hw b hb ↦ ?_⟩
  · rw [hH w hw] at hb
    exact hS.live w hw b hb
  · rw [hH w hw] at hb
    exact ⟨fun w' hw' hne ↦ by rw [hH w' hw']; exact (hS.apart w hw b hb).1 w' hw' hne, (hS.apart w hw b hb).2⟩

/-- **The site's head.** -/
theorem At603.head (he : LEntry c) (N : Nums c P pd) (J : JobFile c) (H : At603 k c P pd rounds wt ob sb q lines σc st) : AtHeadK partK k c.dc σc lines (c.tk P) st := by
  have hw : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ Wsl c c.X.T q ++ (Wjob c c.X.T ob sb ++ W471 c P rounds wt ob) → BitVec.ofNat 64 (wordOf st.data.dmem (c.l + BitVec.ofNat 64 o) 8) = v := fun {o v} hm ↦ by
    rw [(H.words _ hm).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hn := held_le N.written
  have hn46 := nb_lt N.high
  refine ⟨H.at_.pc, H.at_.rsp, ?_, ?_, by show 2 * _ < _; omega, H.at_.run.headInv (partFit J) he J.free, H.at_.df, fun r hr ↦ ?_, .inl (by simp [partK]), .inl rfl, fun _ h ↦ by cases h⟩
  · show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = c.X.it
    rw [H.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · show BinOp.apply .mul .W64 (reg st.data .r13) ((partK.headEnv c.dc st.data).load 0 528 8) = _
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf']
    show BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 (wordOf st.data.dmem (c.l + BitVec.ofNat 64 528) 8)) = _
    rw [H.r13, hw (v := 2#64) (by simp [W471, Wtw])]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  · have e : r = (.r12, .word 272) := by simpa [partK] using hr
    subst e
    show reg st.data .r12 = BitVec.ofNat 64 (wordOf st.data.dmem (c.l + BitVec.ofNat 64 272) 8)
    rw [H.r12, hw (v := q) (by simp [Wsl])]

/-- The site's job is the closure's. -/
theorem part_job (h5 : 5 ≤ P) (hc : Placed ProverPartClosure1.code kJ) : partK.job c.dc (c.tk P) = partJob (partE c rounds wt ob sb q) (partM c P pd V) (addrOf partK.vt) (Host.addrOf (kJ + 0)) := by
  unfold DispSite.job partJob
  rw [partM_tasks h5, show Kraken.label! partK.tramp = Host.addrOf (kJ + 0) from hc.label rfl]
  rfl

/-- **The dispatch on the pool's path**: a claim stops at a refused `calloc`, or the dispatch's end. -/
theorem part_pool (hp : Placed ProverProveLayer.code k) (he : LEntry c) (N : Nums c P pd) (J : JobFile c) (L : JobLib c kJ kL S S') (W : WitM c P V) (H : At603 k c P pd rounds wt ob sb q lines σc st)
    (hT : 2 ≤ c.X.T) (h : AtPool partH k c.dc (c.tk P) st.data st1) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull (partCalls kJ) s ∨ ∃ σ' lines' cs, PartEnd k c (partE c rounds wt ob sb q) (partM c P pd V) σc lines st.data σ' lines' cs s) st1 := by
  have hr := H.at_.run
  have hK := partFit J
  have hk := H.head he N J
  have HP := hr.openPre hK he J.free hT H.at_.rsp
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  have hbud : c.rt.budget ≤ S + drainFrame := by have := L.room; have := L.budget; omega
  refine Eventually.bind (SiteCert.open_stepK (H := partH) hp hk partOpen partOpen_ok partD.okN partD.okSl h) fun o ⟨hcore, hshut, hbp⟩ ↦ ?_
  have OF := SiteCert.facts hk.inv HP H.at_.rsp hT partC_ok partD.okSl partD.okData L.stack hcore
  have hn2 : c.tk P < 2 ^ 48 := by have := held_le N.written; have := nb_lt N.high; show 2 * _ < _; omega
  have hroom : CounterRoom c.X.T (c.tk P) 0 := by
    have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
    unfold NoWrap workerBytes at hnw
    exact ⟨Nat.zero_le _, by omega⟩
  have hex : AllocExits (partCalls kJ) := by
    intro s hs s' h
    simp only [partCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact fun why ↦ ⟨.inr ⟨h.1, h.2.1⟩, why⟩
  have DA := SiteCert.dispatchAt (claimNull_ok hex) hk.inv hT partC_ok hp L.stack hbud hcore hshut hroom hdisp.w0E hdisp.cellE hdisp.cellsGot OF
  have hVR := SiteCert.view_regs (k := k) (c := c.dc) (Sd := S) (o := o) partC_ok σc.thr
  generalize partC.view ProverProveLayer.code k c.dc S σc.thr o.data = m at OF DA hVR
  have hbyte : ∀ {x}, JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x → SiteByte partK c lines σc st.data x := fun hq ↦ jsrc_site J he H hq
  have hjs : ∀ {x}, PartJ (partE c rounds wt ob sb q) (partM c P pd V) x → JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x := fun {x} hx ↦ hx.elim
    (fun hx ↦ (partRd_src he N J W hx).imp_right fun h ↦ h.imp_left fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩) fun hx ↦ .inr (.inl ⟨_, List.mem_cons_self .., hx⟩)
  have hI := partIn_of he N J W H L.room L.budget L.call (e := m.dmem) fun x hx ↦ (hbyte hx).pub hK OF.memV.keep
  have hids : ∀ w < c.X.T, NoWrap (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw ↦ by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · exact hdisp.cellE ▸ J.cellNw
    · exact (HP.E.shared.2.2.2.2.2 hT).2.1.2 w h0 hw
  have hqb : (q, 128 * c.X.T) ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb := List.mem_cons_self ..
  have hjob := part_job (c := c) (P := P) (pd := pd) (V := V) (rounds := rounds) (wt := wt) (ob := ob) (sb := sb) (q := q) N.low L.code
  have DA' := DA
  rw [hjob] at DA'
  refine Eventually.bind (part_dispatch partRuns L.code L.layer (fun _ h ↦ h) hI L.drain DA' (fun stk mem ↦ ?_) (L.hole σc _ OF.rtV) hids) fun st2 h2 ↦ h2.elim (fun h ↦ .done _ (.inl h)) ?_
  · rw [← hjob]
    exact ⟨fun x hx ↦ ⟨OF.memV.keep.kept x (hbyte (hjs hx)).map, (hbyte (hjs hx)).off hK he hr hT L.stack HP OF (partC.wait c.X.p m).Slot stk mem⟩,
      fun x hx ↦ SiteByte.fixed hK he J.free hr hT OF hqb hx (fun _ ↦ SiteCert.noSlot) stk mem⟩
  rintro ⟨p1, p2, p3, cs, γ, p4, p5, hL⟩
  rw [← hjob] at hL p5
  obtain ⟨r1, r2, r3⟩ := SiteCert.out partC_ok hp p2 p1
  have hwp : WordAt m.dmem (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat := by
    refine (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).1.of_agree fun i hi ↦ ?_
    have hw : poolWorkers = 576 := rfl
    have hpb : poolBytes = 640 := rfl
    rw [Prove.add_add_ofNat]
    exact OF.memV.pool _ (by omega) (by unfold ProverX64V3Clmul.Runtime.PubOff; omega)
  have hWb : ∀ (cl : Claim) x, ClaimOf c.X.T (c.tk P) cl → (partSlot (partE c rounds wt ob sb q) (partM c P pd V)).Wr (fun _ _ ↦ False) cl x → InRange q (128 * c.X.T) x := fun cl x hc hx ↦
    hI.line_slots (w := cl.worker) hc.2.2 (hx.resolve_right id)
  obtain ⟨-, -, lines', -, -, -, hWM, hwk, hll⟩ := hL.waitMemL (c := c.dc) (K := partK) (n := c.tk P) (Bf := InRange q (128 * c.X.T)) hwp OF.rdi hWb
  rw [OF.rdi] at p3
  have hBf : ∀ x, InRange q (128 * c.X.T) x → InRegions ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x := fun x hx ↦ ⟨_, hqb, hx⟩
  have hBk : ∀ x, InRange q (128 * c.X.T) x → ¬partK.Stk c.dc x ∧ ¬c.dc.X.Shared lines st.data.dmem x := fun x hx ↦
    ⟨fun h ↦ (hr.block_off he hqb hx).1 (he.stk_ret ((hK.stk_iff he).mp h)), fun h ↦ (hr.blOff _ hqb x hx).1 (used_shared (shared_used h))⟩
  have hbp' : ∀ r ∈ [Reg64.rbp, .r14], reg st2.data r = reg st.data r := fun r hr' ↦ by
    refine (r2 r (List.mem_cons_of_mem _ hr')).trans ((hVR.2.2.2 r hr').trans ((hbp r hr').trans ?_))
    exact h.regs (r, .reg r) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl <;> simp [partRs])
  refine (after_waitMem hp hk HP hT partD.okSl (kr := [.rbp, .r14]) (lockO := 80) partD.okIt rfl rfl (fun _ ↦ by decide) partD.wU partD.okU L.stack hBk OF hWM p3 hwk p1
    (by rw [show reg st2.data .rsp = _ from r1, hVR.2.1, BitVec.sub_add_cancel]) ((r2 .r12 (by simp [partC])).trans hVR.2.2.1) r3 (fun x v hx ↦ ?_)).mono fun st' E ↦ .inr ?_
  · simp only [knDrain, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨r, hr', rfl, rfl⟩, -⟩ := hx
    have e : r = (.rbp, .kept .rbp) ∨ r = (.r14, .kept .r14) := by simpa [partK] using hr'
    rcases e with rfl | rfl
    · exact hbp' .rbp (by simp)
    · exact hbp' .r14 (by simp)
  have hrt2 : ∀ {x}, RtMem σc c.X.T lines m.dmem x → RtMem σc c.X.T lines st.data.dmem x := fun {x} hx ↦ hx.imp_right fun hx ↦ hx.imp_left fun hx ↦ by
    cases hy : st.data.dmem.get? x with
    | none => rfl
    | some v => exact absurd hx (not_isNone_of_isSome (OF.memV.keep.kept x (by rw [hy]; rfl)))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := id hWM.step
  have hjoin : ∀ {x}, ¬c.X.Fixed st.data.dmem x → st'.data.dmem.get? x = st2.data.dmem.get? x := fun {x} hF ↦
    E.join x (fun h ↦ hF (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))) fun h ↦ hF (.inl ⟨hT, hT, .inl h⟩)
  have S2 : SlotsDone c (partE c rounds wt ob sb q) (partM c P pd V) σc lines st.data.dmem γ.rt lines' cs st2.data.dmem :=
    ⟨p4, fun w hw ↦ (p5 w hw).1, fun w hw b hb ↦ ⟨((p5 w hw).2 b hb).1, fun x hx ↦ hrt2 (((p5 w hw).2 b hb).2.1 x hx)⟩,
      fun w hw b hb ↦ ⟨((p5 w hw).2 b hb).2.2.1, fun w' hw' ↦ by rw [hll w' hw']; exact ((p5 w hw).2 b hb).2.2.2 w' hw'⟩⟩
  have h40 : WordAt st'.data.dmem (c.l + BitVec.ofNat 64 40) 8 c.X.it.toNat := (OF.memV.keep.slots (40, 8, .it) (by simp [partK])).of_agree fun i hi ↦ by
    have hi : i < 8 := hi
    have hf := (hr.headInv hK he J.free).fr
    rw [show c.dc.base = c.l from rfl, Prove.add_add_ofNat]
    have hst : partK.Stk c.dc (c.l + BitVec.ofNat 64 (40 + i)) := hf.frame_stack (by show 40 + i < 74480; omega)
    have hx := he.stk_ret ((hK.stk_iff he).mp hst)
    have hnS := hr.stackX _ (.inl hx)
    have hnF : ¬c.X.Fixed st.data.dmem (c.l + BitVec.ofNat 64 (40 + i)) := fun h ↦ hnS (Disp.shared_iff.mpr (.inl h))
    refine (hjoin hnF).trans (hWM.keep _ (fun hs ↦ ?_) (fun {o} h1 _ hp ↦ hnF (.inl ⟨hT, hT, .inl (inRange_sub hp h1)⟩)) (fun h ↦ ?_) (fun h ↦ hnS (.inl (.inl (hr.late_pool hT h)))) fun h ↦ (hr.block_off he hqb h).1 hx)
    · have hb : (c.dc.base + BitVec.ofNat 64 (40 + i)).toNat = c.dc.base.toNat + (40 + i) := hf.base_add (by show 40 + i < 74480; omega)
      have h8 : (c.dc.base + 8#64).toNat = c.dc.base.toNat + 8 := by have := hf.top; have := hf.f24; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      have := hf.lo; have := hf.top; have := hf.f24; have hst' := L.stack
      have e1 : (c.dc.base + 8#64 - BitVec.ofNat 64 (S + drainFrame)).toNat = c.dc.base.toNat + 8 - (S + drainFrame) := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
      unfold scratch at hs
      rw [show rspOf m = c.dc.base + 8#64 from OF.rsp, show c.l = c.dc.base from rfl, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, hb] at hs
      omega
    · rcases hrt2 h with h' | h' | ⟨i, hi, h'⟩
      · exact hr.fix_off he (.inl hx) (.inl h')
      · exact hr.fix_off he (.inl hx) (.inr h')
      · exact hnS (Disp.shared_iff.mpr (.inr ⟨i, hi, h'⟩))
  refine ⟨γ.rt, lines', cs, E.pc, E.regs (.r12, .word 272) (by simp [partK]), E.regs (.rbp, .kept .rbp) (by simp [partK]), E.regs (.r14, .kept .r14) (by simp [partK]), h40, .of_open hT L.hole E, fun b hb hne ↦ s4 b hb hne, fun b hb hn x hx ↦ hrt2 (s6 b hb hn x hx),
    S2.move hI.ok fun w hw x hx ↦ hjoin fun hf ↦ ?_⟩
  rcases hx with hx | ⟨b, hb, hx⟩
  · exact (hr.blOff _ hqb x (hI.line_slots hw hx)).1 (Disp.shared_iff.mpr (.inl hf))
  · exact hr.fixed_born ((S2.live w hw b hb).2 x hx) hf

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.part_pool
