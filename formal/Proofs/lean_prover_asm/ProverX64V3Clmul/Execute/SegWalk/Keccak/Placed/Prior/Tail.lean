module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.LoopWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Iter
public import ProverX64V3Clmul.Runtime.Via

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: `place_value`

From `.LBB520_1329` (7917, `LoopAt n`): `place_value(528(%rsp), pp, n, 848(%rsp), 2c)`
(`wPv`, `PlaceValueE`); back at 7929, `AtPlaced` (`pv_run`): `PAt` with `place_value`'s block
among the temporary ones (`PAt.call`, the result not the runtime's), its `Vec` at `528`. The call
reads the prior words (a temporary block), the lanes (the frame) and `place_value`'s pools, which
the handler's read-only data (`Pre.consts`, `WalkMem.keccakRoLabels`) holds from its entry. The
run stops only on an allocation failure (`SpecOrAlloc`), a stop entry here (`SpecOrAlloc.orStop`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF ExOk gE gE_gh StartShape)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells placeValue)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt toNat_sub_of_le)
open LeanVM LeanVM.Parameters LeanVM.Semantics

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {cc : Fin 8} {base : Nat} {wr : List Nat × UInt64} {s : SegMem GPow}
  {cp pp : BitVec 64}

omit [Host] in
theorem take_outs (cc : Fin 8) (base : Nat) :
    (outs cc base).take (placedCells cc) = outs cc base :=
  List.take_of_length_le (le_of_eq (outs_length cc base))

omit [Host] in
/-- A `Vec`'s block is not empty and does not wrap, given its bytes handed out. -/
theorem vec_block {hv : VecHdr} {b : Region} (hb : b ∈ hv.block 16) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · rw [List.mem_singleton.1 hb]
    rename_i h
    have : hv.cap.toNat ≠ 0 := fun h' ↦ h (BitVec.eq_of_toNat_eq (by simpa using h'))
    show 0 < 16 * hv.cap.toNat
    omega

omit [Host] in
theorem vec_disjoint {hv : VecHdr} (hnw : ∀ b ∈ hv.block 16, NoWrap b.1 b.2) :
    Disjoint (hv.block 16) := by
  refine ⟨hnw, ?_⟩
  unfold VecHdr.block
  split
  · exact List.Pairwise.nil
  · exact List.pairwise_singleton _ _

/-- `call_leafSR` from a `ρ.SpecStop` contract, its pre- and postcondition first-order. -/
theorem call_specOrStop {env : Env} {l : Label} {i : Nat} {st : MachineState}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : Stop.Ok env k st (.call l i)) (hspec : ρ.SpecStop (Kraken.label! l) P Q)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually ρ.tr R st')
    (hstop : ∀ st', ρ.Stp st' → Eventually ρ.tr R st') :
    Eventually ρ.tr R st :=
  NativeRustcX64.Sym.Cfg.call_leafSR (P := P) (Q := Q) (Stp := ρ.Stp) hpc hspec hP cont hstop

/-- **At the call of `place_value`** (7928): the memory `d` of the loop's end, RSI the prior words' block. -/
@[expose] def AtPv (k : Nat) (pp : BitVec 64) (d : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7928) ∧ st.data.dmem = d ∧ reg st.data .rsi = pp

/-- **`place_value` and back** (7917 over the call at 7928 to 7929): from `LoopAt n`, `AtPlaced`, or a stop entry. -/
theorem pv_run (hp : KOn ρ k c la) (hPV : PlaceValueE ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (P : SegWalk.Keccak.Pre c mo tail b8 cap out x flags la hk ks)
    (hroom : Room s) (hrm : SegWalk.Room ρ s 4 1) (hmax : base + placedCells cc ≤ maxCells) {m : MachineData}
    (LA : LoopAt c la hk ks lanes cc base wr s cp pp (placedCells cc) m) :
    Runtime.Via ρ.tr ρ.Stp (AtPv k pp m.dmem)
      (fun st ↦ (st.pc = Host.addrOf (k + 7929) ∧ AtPlaced c la hk ks lanes cc base wr s st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7917)⟩ := by
  obtain ⟨⟨σ1, h1, tb1, hk', M⟩, W, hrbp, -, -⟩ := LA
  rw [take_outs] at M W
  set n := placedCells cc with hn
  have hn3 := n_le cc
  set Z := XP c σ1 h1 (getRun (outs cc base) s).2 tb1 m 0
    [(62, BitVec.ofNat 64 n), (66, pp), (67, BitVec.ofNat 64 (2 * cc.val))] with hZ
  have HF : HFrame Z.d := M.hframe
  have hex : ExOk Z := exOk_of (by show ([62, 66, 67] : List Nat).Nodup; decide)
    (fun p hp ↦ by
      simp only [Z, XP, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)
  have hg0 : Gh Z (gE Z) := gE_gh HF hex
  have e62 : gE Z 62 = BitVec.ofNat 64 n :=
    gE_ex HF hex (List.mem_of_getElem? (i := 0) rfl)
  have e66 : gE Z 66 = pp :=
    gE_ex HF hex (List.mem_of_getElem? (i := 1) rfl)
  have e67 : gE Z 67 = BitVec.ofNat 64 (2 * cc.val) :=
    gE_ex HF hex (List.mem_of_getElem? (i := 2) rfl)
  have hA := PutKit.start_at (k := k) (fr := fr) HF hex (A := pv) (regs := [(.rbp, 62)])
    (fws := [(144, 66), (1320, 67)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      show reg m .rbp = gE Z 62
      rw [e62]; exact hrbp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show WordAt m.dmem (c.R + BitVec.ofNat 64 144) 8 (gE Z 66).toNat
        rw [e66]; exact W.hdrs.priorP
      · show WordAt m.dmem (c.R + BitVec.ofNat 64 1320) 8 (gE Z 67).toNat
        rw [e67, toNat_small (by omega)]; exact W.w1320)
    M.segW M.df
  obtain ⟨hww, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hrbx1, hrbp1, hr151⟩ := ok_pv_leaf
  obtain ⟨b0', b1'⟩ := PutKit.base_rs (k := k) (B := pv) (rest := []) (by rfl) (g := gE Z) (d := m)
  have b0 : (pv.envAt k (gE Z) m).base 0 = c.R - 8#64 := b0'.trans hg0.base
  have b1 : (pv.envAt k (gE Z) m).base 1 = c.sa := b1'.trans hg0.sa
  obtain ⟨hS8, htop, e8⟩ := pat_nums M
  have hU : Under ρ k Z.d := M.under hp P.readsOff (hrm.looks (by rw [List.length_map, List.length_range]; omega))
  have hcut : ∀ d, pv.In (ρ.Rd d) (ρ.Wr d) (gE Z) := fun d ↦ PutKit.cut_rs (X := Z) hU.ok hU.hin (by rfl) hg0.base hg0.sa d
  refine Runtime.walk_via hU.ok hU.code pv_cut.1 pv_cut.2.1 hA.wf rfl (fun d r b n hb i hi ↦ ⟨(hcut d).rd _ _ r b n hb i hi, fun hr ↦ (hcut d).wr _ _ r b n hb hr i hi⟩) hA.pc hA.m
    (fun b hpcb hmb ↦ ⟨hpcb, Runtime.mem_same hmb hA.wf pv_cut.2.2.1, (hmb.regs .rsi _ pv_cut.2.2.2).trans e66⟩) fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  set env := pv.envAt k (gE Z) m with henv
  have rr : ∀ {r : Reg64} {v : Sym}, wPv.S0.reg r = some v → reg st1.data r = v.eval env :=
    fun h ↦ hm1.regs _ _ h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hA.wf
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2808) := by
    rw [PutKit.regions_eq (k := k) (B := pv) (rest := []) (by rfl) hg0]; rfl
  have hslot : ∀ p, InLim env [(0, 0, 8)] p → InRange (c.R - 8#64) 8 p := fun p h ↦ by
    have := Arith.Put.inLim_range hb0 M.frame.noWrap (by decide) h
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hso : SameOutside m.dmem st1.data.dmem (InLim env [(0, 0, 8)]) :=
    hm1.sameOutside_within hA.wf hww
  have hslotN : ∀ p, InLim env [(0, 0, 8)] p → c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat :=
    fun p h ↦ (pat_inSlot M).1 (hslot p h)
  have hsF : SameOutside m.dmem st1.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    hso.mono fun p h ↦ (pat_inFrame M).2 (by have := hslotN p h; omega)
  have hrspE1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [b0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdf1 : st1.data.df = false := hm1.df.trans M.df
  have hCP := SegOn.call M.on M.frame M.rsp M.align hrspE1 hdf1 hk1 hsF
  -- A byte off the return slot is `m`'s at the call.
  have keep1 : ∀ p, ¬ (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) →
      st1.data.dmem.get? p = m.dmem.get? p := fun p hp ↦ hso p fun h ↦ hp (hslotN p h)
  have hTnum : ∀ p, InRegions (cpBlocks cc cp pp) p →
      ¬ (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) := fun p hT h ↦
    M.T_not_frame hT ((pat_inFrame M).2 ⟨h.1, by omega⟩)
  -- The arguments.
  have hrdi : reg st1.data .rdi = c.R + BitVec.ofNat 64 528 := by
    rw [rr hrdi1]
    show env.base 0 + BitVec.ofInt 64 536 = _
    rw [b0, show BitVec.ofInt 64 536 = BitVec.ofNat 64 536 from rfl,
      FrameAddress.sub8_add _ 536 (by decide)]
  have hrcx : reg st1.data .rcx = c.R + BitVec.ofNat 64 848 := by
    rw [rr hrcx1]
    show env.base 0 + BitVec.ofInt 64 856 = _
    rw [b0, show BitVec.ofInt 64 856 = BitVec.ofNat 64 856 from rfl,
      FrameAddress.sub8_add _ 856 (by decide)]
  have hrsi : reg st1.data .rsi = pp := (rr hrsi1).trans e66
  have hlenW : (getRun (outs cc base) s).1.length = n := by
    rw [getRun_length, outs_length]
  have hprior := W.prior
  -- The result's 56 bytes at `R + 528`.
  obtain ⟨onw, oe, oin⟩ := FrameAddress.frame_sub HF (j := 528 + 8) (n := placedBytes)
    (by omega) (by decide) (by decide)
  simp only [show 528 + 8 - 8 = 528 from rfl] at onw oe oin
  have hout : OutOk σ1 st1.data c.S (c.R + BitVec.ofNat 64 528) placedBytes := by
    refine ⟨fun i hi ↦ hk1 _ (FrameAddress.frame_byte HF (oin _ (inRange_off0 hi))).1, onw,
      fun p ⟨x, hx, hp⟩ ho ↦ ?_, fun l hl i hi hp ↦ M.frame.got l hl i hi (oin _ hp), ?_⟩
    · rw [List.mem_singleton.1 hx] at hp
      exact (FrameAddress.frame_byte HF (oin p hp)).2.1 ho
    · rw [hrspE1]
      unfold Apart
      right
      have oe' : (c.R + 528#64).toNat = c.R.toNat - 8 + (528 + 8) := oe
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8, oe']
      omega
  -- The callees' stack below the return slot, as numbers.
  have hstk : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
    omega
  have hstk8 : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    unfold NoWrap at hstk ⊢; omega
  have eS : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  have scr : ∀ p, scratchRet st1.data c.S p → c.R.toNat - 8 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat :=
    fun p h ↦ by
      unfold scratchRet at h
      rw [hrspE1] at h
      have := (ProverX64V3Clmul.Runtime.inRange_iff hstk8).1 h
      rw [eS] at this
      exact ⟨this.1, by omega⟩
  have hout24 : ∀ p, InRange (c.R + BitVec.ofNat 64 528) 24 p →
      c.R.toNat + 528 ≤ p.toNat ∧ p.toNat < c.R.toNat + 552 := fun p h ↦ by
    have := (pat_inR M (o := 528) (n := 24) (by decide)).1 h
    exact ⟨this.1, by omega⟩
  -- `place_value`'s pools: the handler's read-only data (`Pre.consts`), kept since its entry,
  -- off the frame, none the runtime's.
  have poolR : ∀ t ∈ placeValueTables, NoWrap (addrOf t.1) t.2.length ∧
      Apart (addrOf t.1) t.2.length (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 8) ∧
      0 < t.2.length := fun t ht ↦
    ⟨(P.consts.2 _ (WalkMem.mem_keccakRo_pv ht)).1, (P.consts.2 _ (WalkMem.mem_keccakRo_pv ht)).2.1,
      WalkMem.keccakRoLabels_pos _ (WalkMem.mem_keccakRo_pv ht)⟩
  have pool : ∀ t ∈ placeValueTables, ∀ i (hi : i < t.2.length),
      st1.data.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i) = some t.2[i] ∧
      ¬ σ1.own (addrOf t.1 + BitVec.ofNat 64 i) ∧
      (addrOf t.1 + BitVec.ofNat 64 i).toNat = (addrOf t.1).toNat + i ∧
      ¬ (c.R.toNat - 8 ≤ (addrOf t.1).toNat + i ∧ (addrOf t.1).toNat + i < c.R.toNat + 2800) := by
    intro t ht i hi
    have hmem := WalkMem.mem_keccakRo_pv ht
    have hnw : NoWrap (addrOf t.1) t.2.length := (poolR t ht).1
    obtain ⟨ho, hW, hseg, htb⟩ := (P.consts.2 _ hmem).2.2 i hi
    have hbyte : c.m0.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i) = some t.2[i] :=
      (P.consts.1.2.2.2 t ht).1 i hi
    have hin : InRange (addrOf t.1) t.2.length (addrOf t.1 + BitVec.ofNat 64 i) := inRange_off0 hi
    have hoff : ∀ b ∈ (la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes, NoWrap b.1 b.2 →
        ¬ InRange b.1 b.2 (addrOf t.1 + BitVec.ofNat 64 i) :=
      fun b hb hnwb hpb ↦ not_inRange_of_apart' hnw hnwb (P.constsOff _ hmem b hb) hin hpb
    have hrb : ¬ InRegions (rowBlocks c.rs ++ hk.block lanesBytes)
        (addrOf t.1 + BitVec.ofNat 64 i) := fun ⟨b, hb, hpb⟩ ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · exact hoff b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) (M.rows.live b hb).2.2 hpb
      · exact hoff b (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
          (P.lanes.live b hb).2.2 hpb
    have hm0 : (c.m0.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i)).isSome := by rw [hbyte]; rfl
    have hq : (addrOf t.1 + BitVec.ofNat 64 i).toNat = (addrOf t.1).toNat + i :=
      toNat_add_of_lt (by unfold NoWrap at hnw; omega)
    have hnum : ¬ (c.R.toNat - 8 ≤ (addrOf t.1).toNat + i ∧
        (addrOf t.1).toNat + i < c.R.toNat + 2800) := fun h ↦
      hW (Or.inr ((pat_inFrame M).2 (by rw [hq]; exact h)))
    have hslot : ¬ (c.R.toNat - 8 ≤ (addrOf t.1 + BitVec.ofNat 64 i).toNat ∧
        (addrOf t.1 + BitVec.ofNat 64 i).toNat < c.R.toNat) := fun h ↦ by
      rw [hq] at h
      exact hnum ⟨h.1, by omega⟩
    refine ⟨?_, M.step.not_own hm0 ho hseg hrb, hq, hnum⟩
    rw [keep1 (addrOf t.1 + BitVec.ofNat 64 i) hslot, M.step.keeps hm0 ho hseg htb
      (fun h ↦ h.elim hW fun h ↦ hoff _ List.mem_cons_self P.lanes.noWrap h) hrb, hbyte]
  -- The prior words' block, a temporary one.
  have hreadP : ReadOk σ1 st1.data c.S (c.R + BitVec.ofNat 64 528) (pp, 16 * n) := by
    have hbL := mem_L_of_T (la := la) (hk' := hk') (pp_mem (cc := cc) (cp := cp) (pp := pp))
    obtain ⟨hmp, hnwp, -⟩ := M.mapped _ hbL
    have hmp' : Mapped m.dmem pp (16 * n) := hmp
    have hnwp' : NoWrap pp (16 * n) := hnwp
    refine ⟨fun i hi ↦ hk1 _ (hmp' i hi), hnwp', fun i hi ↦ ?_⟩
    have hi' : i < 16 * n := hi
    have hinT : InRegions (cpBlocks cc cp pp) (pp + BitVec.ofNat 64 i) :=
      ⟨(pp, 16 * n), pp_mem, inRange_off0 hi'⟩
    show ¬ σ1.own (pp + BitVec.ofNat 64 i) ∧ ¬ scratchRet st1.data c.S (pp + BitVec.ofNat 64 i) ∧
      ¬ InRange (c.R + BitVec.ofNat 64 528) 24 (pp + BitVec.ofNat 64 i)
    refine ⟨M.off.notOwned _ ⟨(pp, 16 * n), hbL, inRange_off0 hi'⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · unfold scratchRet at h
      rw [hrspE1] at h
      exact not_inRange_of_apart' hnwp' hstk (M.off.stack _ hbL) (inRange_off0 hi')
        (by unfold InRange at h ⊢; omega)
    · have := hout24 _ h
      exact M.T_not_frame hinT ((pat_inFrame M).2 ⟨by omega, by omega⟩)
  -- The lanes at `848`, in the frame.
  obtain ⟨lnw, -, lin⟩ := FrameAddress.frame_sub HF (j := 848 + 8) (n := 200)
    (by omega) (by decide) (by decide)
  simp only [show 848 + 8 - 8 = 848 from rfl] at lnw lin
  have hlanesN : ∀ i < 200,
      c.R.toNat + 848 ≤ (c.R + BitVec.ofNat 64 848 + BitVec.ofNat 64 i).toNat ∧
      (c.R + BitVec.ofNat 64 848 + BitVec.ofNat 64 i).toNat < c.R.toNat + 1048 := fun i hi ↦ by
    have := (pat_inR M (o := 848) (n := 200) (by decide)).1 (inRange_off0 hi)
    exact ⟨this.1, by omega⟩
  have hreads : ∀ r ∈ placeValueReads (c.R + BitVec.ofNat 64 848),
      ReadOk σ1 st1.data c.S (c.R + BitVec.ofNat 64 528) r ∧
        Apart (c.R + BitVec.ofNat 64 528) placedBytes r.1 r.2 := by
    intro r hr
    simp only [placeValueReads, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨t, ht, rfl⟩
    · show ReadOk σ1 st1.data c.S (c.R + BitVec.ofNat 64 528) (c.R + BitVec.ofNat 64 848, 200) ∧
        Apart (c.R + BitVec.ofNat 64 528) 56 (c.R + BitVec.ofNat 64 848) 200
      refine ⟨⟨fun i hi ↦ hk1 _ (FrameAddress.frame_byte HF (lin _ (inRange_off0 hi))).1, lnw,
        fun i hi ↦ ?_⟩, ?_⟩
      · have hi' : i < 200 := hi
        have hN := hlanesN i hi'
        show ¬ σ1.own (c.R + BitVec.ofNat 64 848 + BitVec.ofNat 64 i) ∧
          ¬ scratchRet st1.data c.S (c.R + BitVec.ofNat 64 848 + BitVec.ofNat 64 i) ∧
          ¬ InRange (c.R + BitVec.ofNat 64 528) 24 (c.R + BitVec.ofNat 64 848 + BitVec.ofNat 64 i)
        refine ⟨(FrameAddress.frame_byte HF (lin _ (inRange_off0 hi'))).2.1, fun h ↦ ?_,
          fun h ↦ ?_⟩
        · have := scr _ h
          omega
        · have := hout24 _ h
          omega
      · unfold Apart
        left
        rw [pat_R_add M (i := 528) (by decide), pat_R_add M (i := 848) (by decide)]
        omega
    · obtain ⟨hnw, hap, hpos⟩ := poolR t ht
      show ReadOk σ1 st1.data c.S (c.R + BitVec.ofNat 64 528) (addrOf t.1, t.2.length) ∧
        Apart (c.R + BitVec.ofNat 64 528) 56 (addrOf t.1) t.2.length
      refine ⟨⟨fun i hi ↦ by
        show (st1.data.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i)).isSome
        rw [(pool t ht i hi).1]; rfl, hnw, fun i hi ↦ ?_⟩, ?_⟩
      · have hi' : i < t.2.length := hi
        obtain ⟨-, hown, hq, hnum⟩ := pool t ht i hi'
        show ¬ σ1.own (addrOf t.1 + BitVec.ofNat 64 i) ∧
          ¬ scratchRet st1.data c.S (addrOf t.1 + BitVec.ofNat 64 i) ∧
          ¬ InRange (c.R + BitVec.ofNat 64 528) 24 (addrOf t.1 + BitVec.ofNat 64 i)
        refine ⟨hown, fun h ↦ ?_, fun h ↦ ?_⟩
        · unfold scratchRet at h
          rw [hrspE1] at h
          exact not_inRange_of_apart' hnw hstk8 hap (inRange_off0 hi') h
        · have h24 := hout24 _ h
          rw [hq] at h24
          omega
      · unfold Apart
        rw [pat_R_add M (i := 528) (by decide)]
        have h0 := (pool t ht 0 hpos).2.2.2
        by_cases hlo : (addrOf t.1).toNat < c.R.toNat - 8
        · right
          refine Classical.byContradiction fun hc ↦ ?_
          have hi : c.R.toNat - 8 - (addrOf t.1).toNat < t.2.length := by omega
          have := (pool t ht _ hi).2.2.2
          omega
        · left
          omega
  -- The pools in place, apart from the stack (`TablesAt`).
  have htabs : ProverAsm.Statement.TablesAt st1.data c.S placeValueTables := fun t ht ↦
    ⟨⟨fun i hi ↦ (pool t ht i hi).1, (P.consts.1.2.2.2 t ht).2⟩,
      ⟨fun i hi ↦ by
        show (st1.data.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i)).isSome
        rw [(pool t ht i hi).1]; rfl,
      (poolR t ht).1,
      by
        show Apart (addrOf t.1) t.2.length (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8)
        rw [hrspE1]
        exact (poolR t ht).2.1⟩⟩
  have hFO : Owns ρ (InRange (c.R + BitVec.ofNat 64 528) placedBytes) := hp.frame_range P.toOpPre (by decide) (by decide)
  have hIn : PlaceIn ρ σ1 c.S (priorOf (getRun (outs cc base) s).1).length st1.data :=
    { stk := hU.hin.onStk hrspE1
      out := by rw [hrdi]; exact hFO
      prior := by
        rw [hrsi, priorOf_length, hlenW]
        exact (M.live _ (List.mem_append_right _ (pp_mem (cc := cc) (cp := cp) (pp := pp)))).1
      reads := by
        rw [hrcx]
        intro r hr
        simp only [placeValueReads, List.mem_cons, List.mem_map] at hr
        rcases hr with rfl | ⟨t, ht, rfl⟩
        · exact fun d q hq ↦ (hp.frame_range P.toOpPre (o := 848) (n := 200) (by decide) (by decide) d q hq).1
        · exact hp.ro (t.1, t.2.length) (WalkMem.mem_keccakRo_pv ht)
      thaw := by
        rw [hrdi]
        exact hU.hin.thaw_off hCP.toSegOn rfl fun a ha hf ↦ foot_not_frame hCP.held M.frame hf (Arith.frame_range P.toHFrame (by decide) (by decide) |>.2.2 a ha) }
  refine call_specOrStop (env := env) (l := placeValueLabel) hpc1
    (hPV σ1 (priorOf (getRun (outs cc base) s).1) (keccakF1600 lanes) cc)
    ⟨⟨hCP.rt, hdf1, hCP.align, by rw [hrdi]; exact hout,
      by rw [rr hrdx1]; show (gE Z 62).toNat = _
         rw [e62, toNat_small (by omega), priorOf_length, hlenW],
      by
        rw [hrsi]
        intro i hi
        have hi' : i < n := by rw [priorOf_length, hlenW] at hi; exact hi
        refine ⟨(hprior i hi).1.of_agree fun t ht ↦ ?_, (hprior i hi).2.of_agree fun t ht ↦ ?_⟩ <;>
          rw [add_ofNat] <;>
          exact keep1 _ (hTnum _ ⟨_, pp_mem, inRange_off0 (by omega)⟩),
      fun l hl ↦ by
        rw [hrcx, add_ofNat]
        exact (W.lanesW l hl).of_agree fun t ht ↦ keep1 _ (by
          rw [add_ofNat, pat_R_add M (by omega)]; omega),
      by rw [rr hr81]; show (gE Z 67).toNat = _; rw [e67, toNat_small (by omega)],
      by
        rw [priorOf_length, hlenW, hn]
        show placedCellsAt (2 * cc.val) = _
        unfold placedCellsAt keccakValueBytes
        omega,
      by rw [hrdi, hrsi, priorOf_length, hlenW]; exact hreadP,
      by rw [hrdi, hrcx]; exact hreads,
      htabs⟩, hIn⟩
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) (fun st h ↦ .done _ (.inr h))
  obtain ⟨hdf2, σ', hv, hrt, hno, hvec, hlimbs2, hfills, hls, hhand, hhkP⟩ := hpost
  rw [hrdi] at hrt hno hvec
  have hk12 : Kept st1.data.dmem st2.data.dmem := hU.hin.kept hU.full hCP.rt hrt
  have hrsp2' : rspOf st2.data = c.R := by
    rw [hrsp2, hrspE1]; exact BitVec.sub_add_cancel _ _
  have hr15m1 : reg st1.data .r15 = reg m .r15 :=
    (rr hr151).trans ((PutKit.gE_fixed (X := Z)).regs .r15)
  have hGnum : ∀ p, InRange (c.R + BitVec.ofNat 64 528) placedBytes p →
      c.R.toNat + 528 ≤ p.toNat ∧ p.toNat < c.R.toNat + 584 := fun p h ↦
    (pat_inR M (o := 528) (n := 56) (by decide)).1 h
  -- A byte off the return slot and the result, of the frame or a temporary block, is kept.
  have keep2 : ∀ p, (InRange (frameReg c.R).1 (frameReg c.R).2 p ∨
      InRegions (cpBlocks cc cp pp) p) →
      ¬ (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) →
      ¬ (c.R.toNat + 528 ≤ p.toNat ∧ p.toNat < c.R.toNat + 584) →
      st2.data.dmem.get? p = m.dmem.get? p := fun p hp hs hg ↦ by
    have hm : (m.dmem.get? p).isSome := by
      rcases hp with hf | ⟨b, hb, hpb⟩
      · exact mapped_byte M.frame.mapped hf
      · exact mapped_byte (M.mapped b (mem_L_of_T (la := la) (hk' := hk') hb)).1 hpb
    refine (hrt.2.2.2.1 p ?_).trans (keep1 p hs)
    rintro (ho | hsc | hG | hun)
    · rcases hp with hf | hT
      · exact M.frame.notOwned p ⟨_, List.mem_singleton_self _, hf⟩ ho
      · exact M.off.notOwned p (by
          obtain ⟨b, hb, hpb⟩ := hT
          exact ⟨b, mem_L_of_T (la := la) (hk' := hk') hb, hpb⟩) ho
    · rcases hp with hf | ⟨b, hb, hpb⟩
      · exact frame_scratch_false M hrspE1 hf hsc
      · have hbL := mem_L_of_T (la := la) (hk' := hk') hb
        have hstk : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) := by
          unfold NoWrap
          rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
          omega
        refine not_inRange_of_apart' (M.mapped b hbL).2.1 hstk (M.off.stack b hbL) hpb ?_
        unfold scratch at hsc
        rw [hrspE1] at hsc
        have := (ProverX64V3Clmul.Runtime.inRange_iff (by
          rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]; omega)).1 hsc
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8] at this
        rw [ProverX64V3Clmul.Runtime.inRange_iff hstk, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
        omega
    · exact hg (hGnum p hG)
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (hk1 p hm) hun
  have hsegW2 : WordAt st2.data.dmem c.R 8 c.sa.toNat := M.segW.of_agree fun i hi ↦
    keep2 _ (.inl (pat_R_frame M (by omega))) (by rw [pat_R_add M (by omega)]; omega)
      (by rw [pat_R_add M (by omega)]; omega)
  have M2 := M.call hk1 hso (X := InLim env [(0, 0, 8)])
    (fun p h ↦ by
      have hn := hslotN p h
      refine .inl ⟨(pat_inFrame M).2 ⟨hn.1, by omega⟩, .inl ((pat_inSlot M).2 hn), fun hr ↦ ?_⟩
      have := pat_inRows M hr
      omega)
    hrspE1 hrt hk12 (fun _ h ↦ h.elim) (old := []) (new := hv.block 16)
    (fun p hg ↦ by
      have hn := hGnum p hg
      refine .inl ⟨(pat_inFrame M).2 ⟨by omega, by omega⟩,
        .inr ⟨(528, 240), by decide, (pat_inR M (o := 528) (n := 240) (by decide)).2
          ⟨hn.1, by omega⟩⟩, fun hr ↦ ?_⟩
      have := pat_inRows M hr
      omega)
    (fun p hg _ ↦ hno p ⟨_, List.mem_singleton_self _, hg⟩)
    (fun b hb ↦ absurd hb List.not_mem_nil) hls
    (fun b hb ↦ ⟨hhand b hb, vec_block hb⟩) (vec_disjoint fun b hb ↦ (hhand b hb).2.1)
    hrsp2' hdf2 ((hrt.1.1 .r15 rfl).trans hr15m1) hsegW2 hhkP
  have eT : tempsAfter (cpBlocks cc cp pp) [] (hv.block 16) = cpBlocks cc cp pp ++ hv.block 16 := by
    simp [tempsAfter]
  rw [eT] at M2
  -- The words `AtPlaced` keeps.
  have kF : ∀ {o v : Nat}, 0 < o → o + 8 ≤ 528 →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v → WordAt st2.data.dmem (c.R + BitVec.ofNat 64 o) 8 v :=
    fun {o v} h0 h1 hw ↦ hw.of_agree fun t ht ↦ by
      rw [add_ofNat]
      exact keep2 _ (.inl (pat_R_frame M (by omega))) (by rw [pat_R_add M (by omega)]; omega)
        (by rw [pat_R_add M (by omega)]; omega)
  have hcells : CellsW cc base cp st2.data.dmem := fun j hj ↦ (W.cells j hj).of_agree fun t ht ↦ by
    rw [add_ofNat]
    have hin : InRegions (cpBlocks cc cp pp) (cp + BitVec.ofNat 64 (4 * j + t)) :=
      ⟨_, cp_mem, inRange_off0 (by have := n_le cc; show 4 * j + t < 16; omega)⟩
    exact keep2 _ (.inr hin) (hTnum _ hin) fun h ↦
      M.T_not_frame hin ((pat_inFrame M).2 ⟨by omega, by omega⟩)
  have hrbx : reg st2.data .rbx = c.sa := by
    refine ((hrt.1.1 .rbx rfl).trans (rr hrbx1)).trans ?_
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrbp2 : (reg st2.data .rbp).toNat = n := by
    rw [show reg st2.data .rbp = gE Z 62 from (hrt.1.1 .rbp rfl).trans (rr hrbp1)]
    rw [e62, toNat_small (by omega)]
  have hlenV : (placeValue (priorOf (getRun (outs cc base) s).1) (keccakF1600 lanes) cc).length =
      n := by
    rw [placeValue_length, priorOf_length, hlenW]
  rw [hlenV] at hvec
  have hroom' : Room (getRun (outs cc base) s).2 :=
    ⟨(getRun_keeps _ _).fit hroom.fit, by rw [(getRun_keeps _ _).nbump]; exact hroom.nbump⟩
  have kHi : ∀ o, 1792 ≤ o → o < 2800 → st2.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
      m.dmem.get? (c.R + BitVec.ofNat 64 o) := fun o h1 h2 ↦
    keep2 _ (.inl (pat_R_frame M h2)) (by rw [pat_R_add M h2]; omega)
      (by rw [pat_R_add M h2]; omega)
  have hRow : RowW c st2.data.dmem wr :=
    W.rowW.keep (fun o v h1 h2 hw ↦ hw.of_agree fun t ht ↦ by
      rw [add_ofNat]; exact kHi _ (by omega) (by omega)) fun v hw ↦ hw.of_agree fun t ht ↦ by
      rw [show (1792#64 : BitVec 64) = BitVec.ofNat 64 1792 from rfl, add_ofNat]
      exact kHi _ (by omega) (by omega)
  exact .done _ (.inl ⟨hpc2, σ', h1, tb1, hk', cp, pp, hv, M2,
    ⟨kF (by decide) (by decide) W.hdrs.cellsP, kF (by decide) (by decide) W.hdrs.cellsCap,
      kF (by decide) (by decide) W.hdrs.priorP, kF (by decide) (by decide) W.hdrs.priorCap⟩,
    hcells, hrbp2, hrbx, hvec, hlimbs2, hroom', hmax, hRow, fun i hi ↦ by
      have := hfills i hi
      rwa [hrdi, add_ofNat, show 528 + (24 + 8 * i) = 552 + 8 * i by omega] at this⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
