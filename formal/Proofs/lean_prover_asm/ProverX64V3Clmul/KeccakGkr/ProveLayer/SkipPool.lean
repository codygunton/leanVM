module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipCert
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipTotal
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Mid
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartData
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SiteEnd
public import ProverX64V3Clmul.KeccakGkr.Skip.PoolProof
import ProverAsm.Heavy

/-!
# The dispatch of `skip_sums` on the pool's path (x86-64)

- `SkipAt`: what the site's run holds at the head, `2557`;
- `SkipEnd`: what the dispatch leaves at its end, `2689`, by either path: the workers' slots with their blocks, and the XOR of their totals, `mixedTotals`;
- `skip_pool`: from the test of `POOL` a claim stops at a refused allocation, or the dispatch comes to its end.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat wBytes
open ProverX64V3Clmul.KeccakGkr.Prove (used_shared eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.KeccakGkr.Skip hiding skip_dispatch eq_add_of_inRange
open ProverX64V3Clmul.KeccakGkr.WitLayer (WitV WitAt WitFp blocksOf HasBlock witFrame)
open ProverAsm.Model.KeccakGkr.Clmul (mixedTotals)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **What the job of `skip_sums` needs of the program and the C library**: the closure and `Witness::layer` are in the program; `drain`'s contract with the closure's stack; the library's contracts, for the one thread's path. -/
structure SkipJobLib [Host] (c : LCall) (kJ kL S S' : Nat) : Prop where
  code : Placed SkipClmulSkipBlockClosure1.code kJ
  layer : Placed WitnessLayer.code kL
  hole : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d
  room : closure1Frame + S' ≤ S
  budget : c.rt.budget ≤ S'
  call : 16 ≤ S'
  stack : S + drainFrame + 8 ≤ c.dc.S
  drain : DrainSpecMachine c.rt S c.X.cell c.X.off
  contracts : Contracts c.rt S' (c.X.tbs 0) c.X.cell c.X.off

/-- **At the dispatch's head**: the run, which holds the workers' slots at `p`, and the job in memory, off what a dispatch writes. -/
structure SkipAt [Host] (k : Nat) (c : LCall) (M : SkipModel) (V : WitV) (W R g p : BitVec 64) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σ : RtState)
    (st : MachineState) : Prop where
  run : LRun c lines bl sp' pf' pv σ st.data
  slotsIn : (p, 128 * c.X.T) ∈ bl
  head : AtHeadK skipK k c.dc σ lines M.tasks st
  site : SkipSite skipK c.dc (skipE c.dc p W R c.wit g) M (WitAt c.wit V) (WitFp c.wit V) (fun _ ↦ False) σ lines M.tasks st.data
  src : ∀ x, SkipB (skipE c.dc p W R c.wit g) M V x → SiteByte skipK c lines σ st.data x
  ptr : WordAt st.data.dmem (c.l + BitVec.ofNat 64 208) 8 p.toNat
  small : M.tasks < 2 ^ 48
  blocks : M.blocks = blocksOf V
  has : ∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, HasBlock V ((M.W.rounds M.step).getD s 0) g

/-- **The dispatch's end**, `2689`, from the head's data `d0`: slot `j` is `pl j` with the totals `tv j`; the slots' blocks are live, apart, none a worker's scratch line, and come from what the runtime could hand out at the head. -/
structure SkipEnd [Host] (k : Nat) (c : LCall) (M : SkipModel) (p : BitVec 64) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (pl : ℕ → Option Place) (tv : ℕ → ℕ → ℕ → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2689)
  r12 : reg st.data .r12 = reg d0 .r12
  rbp : reg st.data .rbp = reg d0 .rbp
  r13 : reg st.data .r13 = p
  site : SiteEnd skipK c σc lines (InRange p (128 * c.X.T)) d0 σ' lines' st.data
  keep : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live
  born : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d0.dmem q
  live : ∀ b ∈ mBlocks pl 0 c.X.T, b ∈ σ'.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σc c.X.T lines d0.dmem q) ∧ ∀ i < c.X.T, b ∉ lineTok (lines' i)
  apart : (mBlocks pl 0 c.X.T).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  slots : ∀ j < c.X.T, MSlot st.data.dmem (p + BitVec.ofNat 64 (128 * j)) (pl j) (tv j)
  total : ∀ i < 65, ∀ t < 7, mTotal pl tv 0 c.X.T (fun _ _ ↦ 0#64) i t = mixedTotals M.W M.step M.blocks M.ws M.gs i t

open Classical in
/-- Slot `w` as the merge reads it: where its blocks are, if it is full. -/
noncomputable def skipPl [Kraken.Labels] (d : DataMem) (E : SkipEnv) (w : ℕ) : Option Place := if SlotFull d E w then some (slotPlace d E w) else none

end

public section

theorem mBlocks_flat (pl : ℕ → Option Place) : ∀ f i, mBlocks pl i f = (List.range' i f).flatMap fun w ↦ ((pl w).map Place.blocks).getD []
  | 0, _ => rfl
  | f + 1, i => by rw [List.range'_succ, List.flatMap_cons, ← mBlocks_flat pl f (i + 1)]; rfl

section
variable [Kraken.Labels] {E : SkipEnv} {M : SkipModel} {d : DataMem} {w : ℕ} {ks : List Claim}

theorem skipPl_blocks : ((skipPl d E w).map Place.blocks).getD [] = (skipSlots E M).H w d := by
  unfold skipPl
  by_cases h : SlotFull d E w
  · rw [ite_eq_left h, skipSlots_full h]; rfl
  · rw [ite_eq_right h, skipSlots_empty h]; rfl

/-- **A worker's slot as the merge reads it.** -/
theorem skip_mslot (hI : (skipSlots E M).I w ks d) (hm : ∀ i < 8, (d.get? (slotAddr E w + BitVec.ofNat 64 (8 + i))).isSome) :
    MSlot d (slotAddr E w) (skipPl d E w) (M.after ks).2 ∧ (((skipPl d E w).isSome = true ∧ ks ≠ []) ∨ ((skipPl d E w).isSome = false ∧ ks = [])) := by
  by_cases hk : ks = []
  · have h := hI.1 hk
    unfold skipPl
    rw [ite_eq_right h]
    refine ⟨?_, .inr ⟨rfl, hk⟩⟩
    show WordAt d (slotAddr E w + BitVec.ofNat 64 8) 8 18446744073709551615
    unfold SlotFull at h
    have h' : wordAt d (slotAddr E w + 8#64) = noneCap := not_not.mp h
    refine ⟨fun i hi ↦ by rw [add_add_ofNat]; exact hm i hi, ?_⟩
    have h2 := congrArg BitVec.toNat h'
    rw [show wordAt d (slotAddr E w + 8#64) = BitVec.ofNat 64 (wordOf d (slotAddr E w + BitVec.ofNat 64 8) 8) from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt8 _ _)] at h2
    exact h2
  · obtain ⟨h, H⟩ := hI.2 hk
    unfold skipPl
    rw [ite_eq_left h]
    refine ⟨⟨H.words, fun j hj ↦ ?_, H.tot⟩, .inl ⟨rfl, hk⟩⟩
    have e : (slotPlace d E w).box + BitVec.ofNat 64 30016 + BitVec.ofNat 64 (8 * j) = hdrAddr (slotPlace d E w).box (j / 3) (j % 3) := by
      unfold hdrAddr hdrOff
      rw [add_add_ofNat]
      exact congrArg _ (congrArg _ (by omega))
    rw [e]
    have h3 : j / 3 < 3 := by omega
    obtain ⟨a0, a1, a2⟩ := H.hdr (j / 3) h3
    interval_cases j
    exacts [a0, a1, a2, a0, a1, a2, a0, a1, a2]

end

section
variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st st1 : MachineState} {k kJ kL S S' : Nat} {V : WitV} {W R g p : BitVec 64} {M : SkipModel}

/-- **The dispatch on the pool's path**: a claim stops at a refused allocation, or the dispatch's end. -/
theorem skip_pool (hp : Placed ProverProveLayer.code k) (he : LEntry c) (J : JobFile c) (hK : SiteFit skipK) (L : SkipJobLib c kJ kL S S') (H : SkipAt k c M V W R g p lines bl sp' pf' pv σc st)
    (hT : 2 ≤ c.X.T) (h : AtPool skipH k c.dc M.tasks st.data st1) :
    Eventually (step1 Host.exe) (fun s ↦ SkipStop kJ s ∨ ∃ σ' lines' pl tv, SkipEnd k c M p σc lines st.data σ' lines' pl tv s) st1 := by
  obtain ⟨T, Wt, step, bks, ws, gs, nG⟩ := M
  obtain rfl : T = c.X.T := H.site.threads
  have hr := H.run
  have hk := H.head
  have HP := hr.openPre hK he J.free hT hk.rsp
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  have hbud : c.rt.budget ≤ S + drainFrame := by have := L.room; have := L.budget; omega
  refine Eventually.bind (SiteCert.open_stepK (H := skipH) hp hk skipOpen skipOpen_ok skipD.okN skipD.okSl h) fun o ⟨hcore, hshut, hbp⟩ ↦ ?_
  have OF := SiteCert.facts hk.inv HP hk.rsp hT skipC_ok skipD.okSl skipD.okData L.stack hcore
  have hroom : CounterRoom c.X.T (SkipModel.tasks ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩) 0 := by
    have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
    have := H.small
    unfold NoWrap workerBytes at hnw
    exact ⟨Nat.zero_le _, by omega⟩
  have DA := SiteCert.dispatchAt (skipStop_ok (k := kJ)) hk.inv hT skipC_ok hp L.stack hbud hcore hshut hroom hdisp.w0E hdisp.cellE hdisp.cellsGot OF
  have hVR := SiteCert.view_regs (k := k) (c := c.dc) (Sd := S) (o := o) skipC_ok σc.thr
  generalize skipC.view ProverProveLayer.code k c.dc S σc.thr o.data = m at OF DA hVR
  have hag := fun x hx ↦ pubKeep_off OF.memV.keep (H.site.jOff x hx)
  have hNs : NoWrap p (128 * c.X.T) := H.site.inv.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hI : SkipIn c.rt S S' (skipE c.dc p W R c.wit g) ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩ V m.dmem :=
    { room := L.room, budget := L.budget, call := L.call
      inv := H.site.inv.congr H.site.empty (witFrame c.wit V) hag
      empty := H.site.empty.congr hNs hag
      fit := Nat.lt_trans H.small (by decide), blocks := H.blocks, has := H.has, tls := rfl
      gotApart := OF.rtV.2.2.2.2
      got := fun x hx ↦ (H.src x hx).got }
  have hids : ∀ w < c.X.T, NoWrap (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw ↦ by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · exact hdisp.cellE ▸ J.cellNw
    · exact (HP.E.shared.2.2.2.2.2 hT).2.1.2 w h0 hw
  have huse := hI.use
  refine Eventually.bind (ProverX64V3Clmul.KeccakGkr.Skip.skip_dispatch skipRuns L.code L.layer (fun _ h ↦ h) hI L.drain DA (fun stk mem ↦ ?_) (L.hole σc _ OF.rtV) hids) fun st2 h2 ↦ h2.elim (fun h ↦ .done _ (.inl h)) ?_
  · exact ⟨fun x hx ↦ ⟨OF.memV.keep.kept x (H.src x hx).map, (H.src x hx).off hK he hr hT L.stack HP OF (skipC.wait c.X.p m).Slot stk mem⟩,
      fun x hx ↦ SiteByte.fixed hK he J.free hr hT OF H.slotsIn hx (fun _ ↦ SiteCert.noSlot) stk mem⟩
  rintro ⟨p1, p2, p3, cs, γ, p4, p5, hL⟩
  obtain ⟨r1, r2, r3⟩ := SiteCert.out skipC_ok hp p2 p1
  have hwp : WordAt m.dmem (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat := by
    refine (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).1.of_agree fun i hi ↦ ?_
    have hw : poolWorkers = 576 := rfl
    have hpb : poolBytes = 640 := rfl
    rw [Prove.add_add_ofNat]
    exact OF.memV.pool _ (by omega) (by unfold ProverX64V3Clmul.Runtime.PubOff; omega)
  have hln : ∀ w < c.X.T, ∀ x, InRange (slotAddr (skipE c.dc p W R c.wit g) w) 32 x → InRange p (128 * c.X.T) x := fun w hw x hx ↦ hI.line_slots hw hx
  obtain ⟨-, -, lines', -, -, -, hWM, hwk, hll⟩ := hL.waitMemL (c := c.dc) (K := skipK) (Bf := InRange p (128 * c.X.T)) hwp OF.rdi fun cl x hc hx ↦ hln cl.worker hc.2.2 x hx
  rw [OF.rdi] at p3
  have hBk : ∀ x, InRange p (128 * c.X.T) x → ¬skipK.Stk c.dc x ∧ ¬c.dc.X.Shared lines st.data.dmem x := H.site.slotsOff
  have hbp' : ∀ r ∈ [Reg64.r12, .rbp], reg st2.data r = reg st.data r := fun r hr' ↦ by
    refine (r2 r (List.mem_cons_of_mem _ hr')).trans ((hVR.2.2.2 r hr').trans ((hbp r hr').trans ?_))
    exact h.regs (r, .reg r) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl <;> simp [skipRs])
  refine (after_waitMem hp hk HP hT skipD.okSl (kr := [.r12, .rbp]) (lockO := 80) (lk := false) skipD.okIt rfl rfl (fun h ↦ absurd h (by decide)) skipD.wU skipD.okU L.stack hBk OF hWM p3 hwk p1
    (by rw [show reg st2.data .rsp = _ from r1, hVR.2.1, BitVec.sub_add_cancel]) ((r2 .r13 (by simp [skipC])).trans hVR.2.2.1) r3 (fun x v hx ↦ ?_)).mono fun st' E ↦ .inr ?_
  · simp only [knDrain, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨r, hr', rfl, rfl⟩, -⟩ := hx
    have e : r = (.r12, .kept .r12) ∨ r = (.rbp, .kept .rbp) := by simpa [skipK] using hr'
    rcases e with rfl | rfl
    · exact hbp' .r12 (by simp)
    · exact hbp' .rbp (by simp)
  have hrt2 : ∀ {x}, RtMem σc c.X.T lines m.dmem x → RtMem σc c.X.T lines st.data.dmem x := fun {x} hx ↦ hx.imp_right fun hx ↦ hx.imp_left fun hx ↦ by
    cases hy : st.data.dmem.get? x with
    | none => rfl
    | some v => exact absurd hx (not_isNone_of_isSome (OF.memV.keep.kept x (by rw [hy]; rfl)))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := id hWM.step
  have hjoin : ∀ {x}, ¬c.X.Fixed st.data.dmem x → st'.data.dmem.get? x = st2.data.dmem.get? x := fun {x} hF ↦
    E.join x (fun h ↦ hF (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))) fun h ↦ hF (.inl ⟨hT, hT, .inl h⟩)
  -- The slots' bytes after the locks' release.
  have hmv : ∀ w < c.X.T, ∀ x, (InRange (slotAddr (skipE c.dc p W R c.wit g) w) 32 x ∨ ∃ b ∈ (skipSlots (skipE c.dc p W R c.wit g) ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩).H w st2.data.dmem, InRange b.1 b.2 x) →
      st'.data.dmem.get? x = st2.data.dmem.get? x := fun w hw x hx ↦ hjoin fun hf ↦ by
    rcases hx with hx | ⟨b, hb, hx⟩
    · exact (hr.blOff _ H.slotsIn x (hln w hw x hx)).1 (Disp.shared_iff.mpr (.inl hf))
    · exact hr.fixed_born (hrt2 (((p5 w hw).2 b hb).2.1 x hx)) hf
  have hH := fun w hw ↦ huse.blocks w _ _ (hmv w hw)
  have hS := fun w hw ↦ huse.keep w _ _ _ (p5 w hw).1 (hmv w hw)
  have hmS : ∀ w < c.X.T, ∀ i < 8, (st'.data.dmem.get? (slotAddr (skipE c.dc p W R c.wit g) w + BitVec.ofNat 64 (8 + i))).isSome := fun w hw i hi ↦ by
    have hx := hln w hw (slotAddr (skipE c.dc p W R c.wit g) w + BitVec.ofNat 64 (8 + i)) (inRange_of_lt _ (by omega))
    have hs := site_block hK he hr H.slotsIn hx
    exact E.kept _ (fun h ↦ hs.disp (.inr (.inr h))) hs.map
  have hsl := fun w hw ↦ skip_mslot (hS w hw) (hmS w hw)
  have hb' : ∀ b ∈ mBlocks (skipPl st'.data.dmem (skipE c.dc p W R c.wit g)) 0 c.X.T, ∃ w < c.X.T, b ∈ (skipSlots (skipE c.dc p W R c.wit g) ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩).H w st2.data.dmem := fun b hb ↦ by
    rw [mBlocks_flat] at hb
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
    have hw : w < c.X.T := by simpa using List.mem_range'.mp hw
    rw [skipPl_blocks (M := ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩), hH w hw] at hb
    exact ⟨w, hw, hb⟩
  have hLA := E.rt.2.1
  have hap : ∀ a ∈ γ.rt.live, ∀ b ∈ γ.rt.live, a ≠ b → Apart a.1 a.2 b.1 b.2 := fun a ha b hb hne ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hp := List.pairwise_iff_getElem.mp hLA.2.1
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact hp i j hi hj hij
    · exact absurd rfl hne
    · exact (hp j i hj hi hij).symm
  refine ⟨γ.rt, lines', skipPl st'.data.dmem (skipE c.dc p W R c.wit g), fun w ↦ (SkipModel.after ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩ (cs.filter (·.worker == w))).2,
    { pc := E.pc, r12 := E.regs (.r12, .kept .r12) (by simp [skipK]), rbp := E.regs (.rbp, .kept .rbp) (by simp [skipK]), r13 := (E.regs (.r13, .word 208) (by simp [skipK])).trans ?_, site := .of_open hT L.hole E
      keep := fun b hb hne ↦ s4 b hb hne, born := fun b hb hn x hx ↦ hrt2 (s6 b hb hn x hx), live := fun b hb ↦ ?_, apart := ?_, slots := fun w hw ↦ (hsl w hw).1
      total := mTotal_mixed H.site.inv.enough p4 fun w hw ↦ (hsl w hw).2.imp (fun h ↦ ⟨h.1, rfl⟩) id }⟩
  · show BitVec.ofNat 64 (wordOf st.data.dmem (c.l + BitVec.ofNat 64 208) 8) = p
    rw [H.ptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · obtain ⟨w, hw, hb⟩ := hb' b hb
    obtain ⟨b1, b2, -, b4⟩ := (p5 w hw).2 b hb
    exact ⟨b1, fun x hx ↦ hrt2 (b2 x hx), fun i hi ↦ by rw [hll i hi]; exact b4 i hi⟩
  · rw [mBlocks_flat, ← List.range_eq_range']
    refine List.pairwise_flatMap.mpr ⟨fun w hw ↦ ?_, List.pairwise_lt_range.imp_of_mem fun {w w'} hw hw' hlt a ha b hb ↦ ?_⟩
    · have hw : w < c.X.T := List.mem_range.mp hw
      rw [skipPl_blocks (M := ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩)]
      by_cases hf : SlotFull st'.data.dmem (skipE c.dc p W R c.wit g) w
      · rw [skipSlots_full hf]
        refine ((hS w hw).2 fun hk ↦ (hS w hw).1 hk hf).2.apart
      · rw [skipSlots_empty hf]; exact .nil
    · have hw : w < c.X.T := List.mem_range.mp hw
      have hw' : w' < c.X.T := List.mem_range.mp hw'
      rw [skipPl_blocks (M := ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩), hH w hw] at ha
      rw [skipPl_blocks (M := ⟨c.X.T, Wt, step, bks, ws, gs, nG⟩), hH w' hw'] at hb
      exact hap a ((p5 w hw).2 a ha).1 b ((p5 w' hw').2 b hb).1 fun e ↦ ((p5 w hw).2 a ha).2.2.1 w' hw' (by omega) (e ▸ hb)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.skip_pool
