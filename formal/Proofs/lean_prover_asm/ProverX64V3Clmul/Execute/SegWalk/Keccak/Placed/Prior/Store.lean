module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Iter

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: an iteration's store

`obs_next`: from 7832 (`ObsAt j`), the word's two low lanes stored at the slot `pp + 16 j` of the
prior words' block, RBX and R14 one step on (`wObsT`): the loop's head before iteration `j + 1`
(7839) or, after the last, `.LBB520_1329` (7917), at `LoopAt (j + 1)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre ExOk gE gE_gh Shape)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open LeanVM LeanVM.Parameters LeanVM.Semantics

public section

/-- A byte of the prior words' first `16 j` bytes is none of slot `j`'s. -/
theorem prefix_not_slot {pp : BitVec 64} {N j i : Nat} (hnw : NoWrap pp N) (hj : 16 * j + 16 ≤ N)
    (hi : i < 16 * j) : ¬ InRange (pp + BitVec.ofNat 64 (16 * j)) 16 (pp + BitVec.ofNat 64 i) := by
  intro h
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_of_lt (by omega)]; omega),
    toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)] at h
  omega

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {cc : Fin 8} {base : Nat} {wr : List Nat × UInt64} {s : SegMem GPow}
  {cp pp : BitVec 64}

/-- **An iteration's store**: from 7832 (`ObsAt j`), the head before iteration `j + 1 < n` or 7917
after the last, at `LoopAt (j + 1)`. -/
theorem obs_next (hp : KOn ρ k c la)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 4 1) {j : Nat} (hj : j < placedCells cc) {m : MachineData}
    (OA : ObsAt c la hk ks lanes cc base wr s cp pp j m) :
    Eventually ρ.tr
      (fun st ↦ ((st.pc = Host.addrOf (k + 7839) ∧ j + 1 < placedCells cc) ∨
          (st.pc = Host.addrOf (k + 7917) ∧ j + 1 = placedCells cc)) ∧
        LoopAt c la hk ks lanes cc base wr s cp pp (j + 1) st.data)
      ⟨m, Host.addrOf (k + 7832)⟩ := by
  obtain ⟨⟨σ2, h2, tb2, hk', M⟩, W, hrbp, hrbx, hr14, hl0, hl1⟩ := OA
  set s' := (getRun ((outs cc base).take (j + 1)) s).2 with hs'
  set w := wordJ cc base s j with hw
  set Y := XP c σ2 h2 s' tb2 m 0 (exS cc pp j w) with hY
  have hn3 := n_le cc
  have HF : HFrame Y.d := M.hframe
  have hex : ExOk Y := exOk_of (by show ([60, 61, 62, 64, 65, 66, 67] : List Nat).Nodup; decide)
    (fun p hp ↦ by
      simp only [Y, XP, exS, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)
  have hgY : Gh Y (gE Y) := gE_gh HF hex
  have e60 : gE Y 60 = pp + BitVec.ofNat 64 (16 * j) :=
    gE_ex HF hex (List.mem_of_getElem? (i := 0) rfl)
  have e61 : gE Y 61 = BitVec.ofNat 64 j :=
    gE_ex HF hex (List.mem_of_getElem? (i := 1) rfl)
  have e62 : gE Y 62 = BitVec.ofNat 64 (placedCells cc) :=
    gE_ex HF hex (List.mem_of_getElem? (i := 2) rfl)
  have e64 : gE Y 64 = w.c0.lane.toBitVec :=
    gE_ex HF hex (List.mem_of_getElem? (i := 3) rfl)
  have e65 : gE Y 65 = w.c1.lane.toBitVec :=
    gE_ex HF hex (List.mem_of_getElem? (i := 4) rfl)
  have e66 : gE Y 66 = pp :=
    gE_ex HF hex (List.mem_of_getElem? (i := 5) rfl)
  have e67 : gE Y 67 = BitVec.ofNat 64 (2 * cc.val) :=
    gE_ex HF hex (List.mem_of_getElem? (i := 6) rfl)
  -- The slot, region 2 of the store's cut.
  have hslotLe : 16 * j + 16 ≤ 16 * placedCells cc := by omega
  obtain ⟨bm, bnw, bF, bS, bout⟩ := block_facts M (t := 0) (ex := exS cc pp j w)
    (b := (pp, 16 * placedCells cc)) pp_mem (o := 16 * j) (n := 16) hslotLe (by decide)
  have hnwPP : NoWrap pp (16 * placedCells cc) :=
    (M.mapped _ (mem_L_of_T (la := la) (hk' := hk') pp_mem)).2.1
  obtain ⟨b0', b1'⟩ := PutKit.base_rs (k := k) (B := obsT) (rest := [(60, 16)]) rfl (g := gE Y)
    (d := m)
  have b0 : (obsT.envAt k (gE Y) m).base 0 = c.R - 8#64 := b0'.trans hgY.base
  have b1 : (obsT.envAt k (gE Y) m).base 1 = c.sa := b1'.trans hgY.sa
  have b2 : (obsT.envAt k (gE Y) m).base 2 = pp + BitVec.ofNat 64 (16 * j) := by
    rw [← e60]
    exact Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := obsT) (rest := [(60, 16)]) rfl hgY]; rfl)
  have frameWd : ∀ {o v : Nat} {x : Sym}, 8 ≤ o → (x.eval (obsT.envAt k (gE Y) m)).toNat = v →
      WordAt m.dmem (c.R + BitVec.ofNat 64 (o - 8)) 8 v →
      WordAt m.dmem ((obsT.envAt k (gE Y) m).base 0 + BitVec.ofNat 64 o) 8
        (x.eval (obsT.envAt k (gE Y) m)).toNat := fun {o v x} ho hx hw ↦ by
    rw [b0, FrameAddress.sub8_add _ o ho, hx]; exact hw
  have hA := at_startR (k := k) (fr := fr) HF hex (B := obsT) (j := 60) (n := 16) rfl rfl rfl rfl
    rfl (fun q hq ↦ PutKit.bounds_ok (X := Y) M.align b0 (os := [56]) (by decide) q hq)
    M.df (by rw [e60]; exact bm) (by rw [e60]; exact bnw) (by rw [e60]; exact bF)
    (by rw [e60]; exact bS) (by rw [e60]; exact bout)
    (fun p hp ↦ by
      simp only [obsT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · show rspOf m = (obsT.envAt k (gE Y) m).base 0 + BitVec.ofInt 64 8
        rw [b0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show reg m .rbx = (obsT.envAt k (gE Y) m).base 2 + BitVec.ofInt 64 0
        rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hrbx
      · show reg m .r14 = gE Y 61
        rw [e61]; exact hr14
      · show reg m .rbp = gE Y 62
        rw [e62]; exact hrbp
      · exact ((PutKit.gE_fixed (X := Y)).regs .r15).symm)
    (fun w' hw' ↦ by
      simp only [obsT, segW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl
      · show WordAt m.dmem ((obsT.envAt k (gE Y) m).base 0 + BitVec.ofNat 64 8) 8
          ((obsT.envAt k (gE Y) m).base 1 + BitVec.ofInt 64 0).toNat
        rw [b0, b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _]
        exact M.segW
      · exact frameWd (o := 56) (by decide) (by show (gE Y 64).toNat = _; rw [e64]; rfl) hl0
      · exact frameWd (o := 64) (by decide) (by show (gE Y 65).toNat = _; rw [e65]; rfl) hl1
      · exact frameWd (o := 152) (by decide) (by show (gE Y 66).toNat = _; rw [e66])
          W.hdrs.priorP
      · exact frameWd (o := 1328) (by decide)
          (by show (gE Y 67).toNat = _; rw [e67, toNat_small (by omega)]) W.w1320)
  have hb2 : (obsT.envAt k (gE Y) m).regions[2]? = some (pp + BitVec.ofNat 64 (16 * j), 16) := by
    rw [PutKit.regions_eq (k := k) (B := obsT) (rest := [(60, 16)]) rfl hgY, ← e60]; rfl
  obtain ⟨hww, hp0, hp1, hrbp', hrsp', hr15'⟩ := ok_store
  obtain ⟨hrbx', hr14'⟩ := ok_obsT_regs
  -- A leaf of the store, the loop's test `b`.
  have leaf : ∀ (st' : MachineState) (b : Bool),
      Match (obsT.envAt k (gE Y) m) wObsT.S0 st'.data →
      endC.eval (obsT.envAt k (gE Y) m) = b →
      (b = true ↔ j + 1 = placedCells cc) ∧
        LoopAt c la hk ks lanes cc base wr s cp pp (j + 1) st'.data := by
    intro st' b hm hc
    have hk1 : Kept m.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hslot : ∀ p, InLim (obsT.envAt k (gE Y) m) [(2, 0, 16)] p →
        InRange (pp + BitVec.ofNat 64 (16 * j)) 16 p := fun p h ↦ by
      have := Arith.Put.inLim_range hb2 bnw (le_refl _) h
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hw1 : SameOutside m.dmem st'.data.dmem (InRange (pp + BitVec.ofNat 64 (16 * j)) 16) :=
      (hm.sameOutside_within hA.wf hww).mono fun p h ↦ hslot p h
    have hinPP : ∀ p, InRange (pp + BitVec.ofNat 64 (16 * j)) 16 p →
        InRange pp (16 * placedCells cc) p := fun p h ↦ Arith.Put.inRange_sub hnwPP hslotLe h
    have notFrame : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p →
        st'.data.dmem.get? p = m.dmem.get? p := fun p hf ↦
      hw1 p fun h ↦ M.T_not_frame ⟨_, pp_mem, hinPP p h⟩ hf
    have hrsp : rspOf st'.data = c.R := by
      show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp']
      show (obsT.envAt k (gE Y) m).base 0 + BitVec.ofInt 64 8 = _
      rw [b0]; exact BitVec.sub_add_cancel _ _
    have hr15 : reg st'.data .r15 = reg m .r15 :=
      (hm.regs .r15 _ hr15').trans ((PutKit.gE_fixed (X := Y)).regs .r15)
    have hsegW : WordAt st'.data.dmem c.R 8 c.sa.toNat := M.segW.of_agree fun i hi ↦
      notFrame _ (pat_R_frame M (i := i) (by omega))
    have M' := M.of_writes hk1 hw1 (fun p h ↦ .inr ⟨_, pp_mem, hinPP p h⟩) hrsp
      (hm.df.trans M.df) hr15 hsegW
    have hlen : (getRun ((outs cc base).take j) s).1.length = j := getRun_take_length hj.le s
    have W' := W.of_agree (d' := st'.data.dmem) (by
      rintro p (⟨i, h64, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact notFrame _ (pat_R_frame M hi)
      · exact hw1 _ fun h ↦ not_inRange_of_apart' (M.mapped _ (mem_L_of_T (la := la) (hk' := hk')
          cp_mem)).2.1 hnwPP (pat_cp_pp M) (inRange_off0 hi) (hinPP _ h)
      · rw [hlen] at hi
        exact hw1 _ (prefix_not_slot hnwPP hslotLe hi))
    -- The slot's two words.
    have hx0 : ((Sym.var 64).eval (obsT.envAt k (gE Y) m)).toNat % 256 ^ 8 = w.c0.lane.toNat := by
      show (gE Y 64).toNat % 256 ^ 8 = _
      rw [e64]; exact Nat.mod_eq_of_lt (lane_lt _)
    have hx1 : ((Sym.var 65).eval (obsT.envAt k (gE Y) m)).toNat % 256 ^ 8 = w.c1.lane.toNat := by
      show (gE Y 65).toNat % 256 ^ 8 = _
      rw [e65]; exact Nat.mod_eq_of_lt (lane_lt _)
    have hs0 := ProverAsm.Runtime.LibcWitness.wordAt_of_write hm hb2 (o := 0) (n := 8)
      (by decide) hp0 hx0
    have hs1 := ProverAsm.Runtime.LibcWitness.wordAt_of_write hm hb2 (o := 8) (n := 8)
      (by decide) hp1 hx1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs0
    rw [add_ofNat] at hs1
    have hlenP : (priorOf (getRun ((outs cc base).take j) s).1).length = j := by
      rw [priorOf_length, hlen]
    refine ⟨?_, ⟨⟨σ2, h2, tb2, hk', M'⟩, ?_, ?_, ?_, ?_⟩⟩
    · rw [← hc]
      show CmpOp.apply .eq .W64 (gE Y 62) (BinOp.apply .add .W64 (gE Y 61) (BitVec.ofNat 64 1)) =
        true ↔ _
      rw [e62, e61, ofNat_add_one, Arith.Put.eq64_eval, decide_eq_true_eq,
        ofNat_eq_iff (lt64 (by omega)) (lt64 (by omega))]
      omega
    · rw [getRun_succ hj]
      refine ⟨W'.hdrs, W'.cells, W'.lanesW, W'.w1320, ?_, W'.rowW⟩
      rw [priorOf_snoc]
      refine limbsAt_snoc W'.prior ?_ ?_ <;> rw [hlenP]
      · exact hs0
      · exact hs1
    · exact (hm.regs .rbp _ hrbp').trans (by show gE Y 62 = _; rw [e62])
    · refine (hm.regs .rbx _ hrbx').trans ?_
      show (obsT.envAt k (gE Y) m).base 2 + BitVec.ofInt 64 16 = _
      rw [b2, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, add_ofNat,
        show 16 * j + 16 = 16 * (j + 1) by omega]
    · refine (hm.regs .r14 _ hr14').trans ?_
      show BinOp.apply .add .W64 (gE Y 61) (BitVec.ofNat 64 1) = _
      rw [e61, ofNat_add_one]
  have hU : Under ρ k Y.d := M.under hp hR (hrm.looks (by rw [List.length_take]; omega))
  refine hU.walk hA (PutKit.cut_one hU.ok hU.hin rfl hgY (by rw [e60]; exact (M.has_temp hU pp_mem).sub hslotLe)) ok_obsT ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨he, LA⟩ := leaf st' true hm hcd.1
    exact .done _ ⟨.inr ⟨hpc, he.1 rfl⟩, LA⟩
  · obtain ⟨he, LA⟩ := leaf st' false hm hcd.1
    exact .done _ ⟨.inl ⟨hpc, by
      have : j + 1 ≠ placedCells cc := fun h ↦ absurd (he.2 h) (by decide)
      omega⟩, LA⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
