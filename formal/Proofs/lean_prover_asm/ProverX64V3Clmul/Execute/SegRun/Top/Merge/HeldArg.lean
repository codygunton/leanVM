module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Pool.Fixups.Probe
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldExit

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the arguments' probe

hashbrown's probe of the arguments' map (40-byte buckets) for cell `k`, inlined: a group
(`ar0_step`, `ar_group`), its matching bytes (`ar_cand`), up to the comparison (`ar_walk`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Cell)

open ProverAsm.Model.Segments (foldHash)

open ProverAsm.Model.Segments.RawTable (foldHash_lt)

open ProverX64V3Clmul.Execute.SegRun (CellAt)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

open ProverX64V3Clmul.Execute.SegWalk.GLog (BitInv HasEmpty bitInv_start)

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL zeroOf eval_zeroOf)

open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt toNat_ofNat_toNat)

public section

variable [Host]

namespace HX

variable {x : HX} {k F n pos stride R0 j0 : Nat} {g : Nat → BitVec 64} {st : MachineState}
  {R : MachineState → Prop}

/-- **The group's position masked**, its window. -/
theorem ar0_step [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cArgProbe0 (x.Ar0Q k F n pos stride) g st)
    (kG : x.Co cArgProbe (x.ArQ k F n pos stride) R) : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hd, -, -, -, ec, em, -, hB, h92⟩ := id hA.2.p
  obtain ⟨hI, h0, hcv, hP, hs, hh⟩ := hB
  refine At2.walkB hp hA.2 wArgProbe0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  set E := cArgProbe0.envAt x.c.k g st.data
  have ep : gOf wArgProbe0_σ0 E 96 = BitVec.ofNat 64 pos := and_pos em HE.args.lt h92
  have eB : gOf wArgProbe0_σ0 E 46 = x.ac + BitVec.ofNat 64 pos := by
    show BinOp.apply .add .W64 (g 67) (gOf wArgProbe0_σ0 E 96) = _
    rw [ep, ec, ProverX64V3Clmul.Trace.add_apply]
  have hb' : (cArgProbe.envAt x.c.k (gOf wArgProbe0_σ0 E) st'.data).base 14 = gOf wArgProbe0_σ0 E
      46 :=
    Env.base_eq (n := 16) (show (cArgProbe.regions _)[14]? = _ from rfl)
  refine kG _ st' (HX.next (B := cArgProbe) hL hA hm wArgProbe0_mem (rest := [(46, 16)]) (ro :=
      [14])
    (al := [(.bin .add .W64 argCtrl (.var 96), 14, 0)]) rfl rfl rfl rfl (by decide) (by decide) hpc
    (σ := wArgProbe0_σ0) (by decide) wArgProbe0_edges wArgProbe0_cov ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩
    (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    ⟨⟨hI.congr rfl rfl, h0, hcv, hP, hs, hh⟩, ep, eB⟩)
  · obtain rfl := List.mem_singleton.mp hq
    show WinOk x.c x.d x.o (gOf wArgProbe0_σ0 E 46) 16
    rw [eB]
    exact HE.args.winG h0 pos hP.le
  · obtain rfl := List.mem_singleton.mp hq
    show BinOp.apply .add .W64 (g 67) (gOf wArgProbe0_σ0 E 96) = _ + BitVec.ofInt 64 0
    rw [hb', eB, ep, ec, ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm

/-- **A group**: no such key (`kC`), the next group (`kN`) or a matching byte (`kD`). -/
theorem ar_group [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cArgProbe (x.ArQ k F n pos stride) g st)
    (kC : x.Co cCmpCells (x.CmpQ k) R)
    (kN : ∀ F' n', n = n' + 1 → x.Co cArgProbe0 (x.Ar0Q k F' n' ((pos + stride + 16) &&& x.T.mask)
      (stride + 16)) R)
    (kD : ∀ R0, x.Co cArgCand (x.ArCQ k F n pos stride R0 0) R) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hd, -, -, -, ec, em, -, hB, ep, eB0⟩ := id hA.2.p
  obtain ⟨hI, h0, hcv, hP, hs, hh⟩ := hB
  have hb14 : (cArgProbe.envAt x.c.k g st.data).base 14 = x.ac + BitVec.ofNat 64 pos :=
    (Env.base_eq (n := 16) (show (cArgProbe.regions g)[14]? = _ from rfl)).trans eB0
  have hgB := HE.args.group (E := cArgProbe.envAt x.c.k g st.data) hd hb14 hP.le
  set E := cArgProbe.envAt x.c.k g st.data with hE
  have hRlt : ((hitS 105).eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
  have hbI : BitInv foldHash x.T k pos ((hitS 105).eval E).toNat 0 :=
    bitInv_start (mask_bits hgB fun q hq ↦ byteV_h2 (E := E) (v := 105) hh hq)
  have hz : (zeroOf (hitS 105)).eval E = decide (((hitS 105).eval E).toNat = 0) :=
    eval_zeroOf hRlt
  have he : (zeroOf emptyS).eval E = decide ((emptyS.eval E).toNat = 0) :=
    eval_zeroOf (movmsk_cmpeq_lt _ _)
  have hE0 : (emptyS.eval E).toNat = 0 ↔ ¬ HasEmpty x.T pos := noEmpty_iff hgB
  have miss : (SBool.not (zeroOf emptyS)).eval E = true → (zeroOf (hitS 105)).eval E = true →
      x.arM k = none := fun h1 h2 ↦ by
    have h1' : (!(zeroOf emptyS).eval E) = true := h1
    rw [he, Bool.not_eq_true', decide_eq_false_iff_not] at h1'
    rw [hz, decide_eq_true_eq] at h2
    rw [h2] at hbI
    exact HE.args.miss k (hP.miss hbI (Classical.byContradiction fun h ↦ h1' (hE0.mpr h)))
  refine At2.walkB hp hA.2 wArgProbe ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no such argument
    have hv : x.ar k = Cell.unwritten := by rw [HX.ar, miss hc.1 hc.2.1]; rfl
    refine kC _ st' (to_cmp hL hA hm wArgProbe_mem.1 hpc (σ := wArgProbe_σ0) (by decide)
        wArgProbe_edges.1 wArgProbe_cov.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hI.congr rfl rfl, hcv, ?_⟩)
    rw [hv]
    exact CellVals.zero
  · -- the next group
    have h1 : (!(zeroOf emptyS).eval E) = false := hc.1
    have h2 : (zeroOf (hitS 105)).eval E = true := hc.2.1
    rw [he, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [hz, decide_eq_true_eq] at h2
    rw [h2] at hbI
    obtain ⟨n', F', hn', hP'⟩ := hP.next hbI (hE0.mp h1)
    exact kN F' n' hn' _ st' (HX.next (B := cArgProbe0) hL hA hm wArgProbe_mem.2.1 (rest := []) (ro
        := []) (al := [])
      rfl rfl rfl rfl (by decide) (by decide) hpc (σ := wArgProbe_σ1) (by decide)
          wArgProbe_edges.2.1 wArgProbe_cov.2.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨⟨hI.congr rfl rfl, h0, hcv, hP', next_stride hs, hh⟩, next_pos ep hs HE.args.lt⟩)
  · -- a matching byte
    have h2 : (zeroOf (hitS 105)).eval E = false := hc.1
    rw [hz, decide_eq_false_iff_not] at h2
    have hcd : Cd x.T k pos (((hitS 105).eval E).toNat) _ := ⟨h2, hRlt, hbI⟩
    have hix : (idxS (.var 96) (hitS 105) (.var 68)).eval E =
        BitVec.ofNat 64 (idxN x.T pos (((hitS 105).eval E).toNat)) := eval_idxS ep
            (toNat_ofNat_toNat _).symm em HE.args.lt
    have eO : gOf wArgProbe_σ2 E 98 = -(BitVec.ofNat 64 ((idxN x.T pos (((hitS 105).eval
        E).toNat))) * 5#64) :=
      (show gOf wArgProbe_σ2 E 98 = (offA (idxS (.var 96) (hitS 105) (.var 68))).eval E from
        rfl).trans (eval_offA hix)
    have eB : gOf wArgProbe_σ2 E 46 = x.ac - BitVec.ofNat 64 (40 * ((idxN x.T pos (((hitS 105).eval
        E).toNat)) + 1)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 67)
        (BinOp.apply .mul .W64 (gOf wArgProbe_σ2 E 98) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 40) =
            _
      rw [eO, ec, args_bkt, sub_apply64]
      exact BitVec.add_sub_cancel _ _
    have hb' : (cArgCand.envAt x.c.k (gOf wArgProbe_σ2 E) st'.data).base 14 = gOf wArgProbe_σ2 E 46
        :=
      Env.base_eq (n := 40) (show (cArgCand.regions _)[14]? = _ from rfl)
    refine kD _ _ st' (HX.next (B := cArgCand) hL hA hm wArgProbe_mem.2.2 (rest := [(46, 40)]) (ro
        := [14])
      (al := [(.bin .add .W64 argCtrl (x8 (.var 98)), 14, 40)]) rfl rfl
      rfl rfl (by decide) (by decide) hpc (σ := wArgProbe_σ2) (by decide) wArgProbe_edges.2.2
          wArgProbe_cov.2.2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      ⟨⟨hI.congr rfl rfl, h0, hcv, hP, hs, hh⟩, ep, hcd, (toNat_ofNat_toNat _).symm, fun q hq ↦ by
        have h := hgB q hq
        rwa [show grpL 14 = [.load 14 0 8, .load 14 8 8] from rfl, byteV_pair _ _ hq] at h, eB, eO⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk x.c x.d x.o (gOf wArgProbe_σ2 E 46) 40
      rw [eB]
      exact HE.args.winB h0 _ (hcd.full HE.args.shape hP.le).1
    · obtain rfl := List.mem_singleton.mp hq
      show BinOp.apply .add .W64 (g 67) (BinOp.apply .mul .W64 (gOf wArgProbe_σ2 E 98)
        (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 40
      rw [hb', eB, eO, ec, args_bkt]

/-- **A matching byte's bucket**: the key (`kC`), another matching byte (`kD`), or none left:
no such key, or the next group (`kN`). -/
theorem ar_cand [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cArgCand (x.ArCQ k F n pos stride R0 j0) g st)
    (kC : x.Co cCmpCells (x.CmpQ k) R)
    (kN : ∀ F' n', n = n' + 1 → x.Co cArgProbe0 (x.Ar0Q k F' n' ((pos + stride + 16) &&& x.T.mask)
      (stride + 16)) R)
    (kD : ∀ R1 j1, 16 - j1 < 16 - j0 → x.Co cArgCand (x.ArCQ k F n pos stride R1 j1) R) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hd, -, -, -, ec, em, -, hB, ep, hcd0, h99, hln, eB0, -⟩ := id hA.2.p
  obtain ⟨hI, h0, hcv, hP, hs, hh⟩ := hB
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hI.2 HE.fin_lt
  have hR1 : 1 ≤ R0 := Nat.one_le_iff_ne_zero.mpr hcd0.nz
  obtain ⟨hle, hfull⟩ := hcd0.full HE.args.shape hP.le
  have hb14 : (cArgCand.envAt x.c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 40) (show (cArgCand.regions g)[14]? = _ from rfl)
  obtain ⟨hkw, hcw⟩ := HE.args.entry _ hle hfull
  rw [← eB0, ← hd] at hkw hcw
  set E := cArgCand.envAt x.c.k g st.data with hE
  have hkey : (Sym.load 14 0 4).eval E = BitVec.ofNat 64 (x.T.key (idxN x.T pos R0)) :=
    load_of (env := E) hb14 (by
      rw [show g 46 + BitVec.ofNat 64 0 = g 46 from BitVec.add_zero _]
      exact hkw)
  have hkc : (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E =
      decide (k = x.T.key (idxN x.T pos R0)) := by
    show CmpOp.apply .eq .W32 (g 90) ((Sym.load 14 0 4).eval E) = _
    rw [hI.1.1, hkey, eq32_apply hk32 (wordAt4_lt hkw)]
  have hmo : (moreS 99).eval E = !decide (R0 &&& (R0 - 1) = 0) := eval_moreS h99 hR1 hcd0.lt
  have hclr : (clrS 99).eval E = BitVec.ofNat 64 (R0 &&& (R0 - 1)) := eval_clrS h99 hR1 hcd0.lt
  have hgB : ∀ q < 16, byteV E [.var 106, .var 107] q = (x.T.ctrl (pos + q)).toNat :=
    fun q hq ↦ (byteV_pair _ _ hq).trans (hln q hq)
  have he : (zeroOf emptyV).eval E = decide ((emptyV.eval E).toNat = 0) :=
    eval_zeroOf (movmsk_cmpeq_lt _ _)
  have hE0 : (emptyV.eval E).toNat = 0 ↔ ¬ HasEmpty x.T pos := noEmpty_iff hgB
  have rest : (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E = false →
      ∃ j1, 16 - j1 < 16 - j0 ∧ BitInv foldHash x.T k pos (R0 &&& (R0 - 1)) j1 := fun h ↦ by
    rw [hkc, decide_eq_false_iff_not] at h
    exact hcd0.rest fun e ↦ h e.symm
  have miss : (SBool.not (zeroOf emptyV)).eval E = true → (moreS 99).eval E = false →
      (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E = false → x.arM k = none :=
    fun h1 h2 h3 ↦ by
    have h1' : (!(zeroOf emptyV).eval E) = true := h1
    obtain ⟨j1, -, hb1⟩ := rest h3
    rw [he, Bool.not_eq_true', decide_eq_false_iff_not] at h1'
    rw [hmo, Bool.not_eq_false', decide_eq_true_eq] at h2
    rw [h2] at hb1
    exact HE.args.miss k (hP.miss hb1 (Classical.byContradiction fun h ↦ h1' (hE0.mpr h)))
  have found : (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E = true →
      x.ar k = x.T.val (idxN x.T pos R0) ∧
        CellVals (x.T.val (idxN x.T pos R0)) ((Sym.load 14 8 8).eval E)
          ((Sym.load 14 16 8).eval E) ((Sym.load 14 24 8).eval E) ((Sym.load 14 32 4).eval E)
          ((Sym.un (.zext .W8) .W32 (.load 14 36 1)).eval E) := fun h ↦ by
    rw [hkc, decide_eq_true_eq] at h
    have hf := HE.args.hit k _ (hcd0.hit hP h.symm)
    have hv := CellVals.of_load (E := E) (o := 8) hb14 hcw
    refine ⟨?_, ⟨hv.c0, hv.c1, hv.c2, hv.n, zext8_state hv.s, hv.lt⟩⟩
    rw [HX.ar, hf]
    rfl
  refine At2.walkB hp hA.2 wArgCand ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the argument
    obtain ⟨hv, hval⟩ := found hc.1
    refine kC _ st' (to_cmp hL hA hm wArgCand_mem.1 hpc (σ := wArgCand_σ0) (by decide)
        wArgCand_edges.1 wArgCand_cov.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hI.congr rfl rfl, hcv, ?_⟩)
    rw [hv]
    exact hval
  · -- another matching byte
    have h1 : (moreS 99).eval E = true := hc.1
    obtain ⟨j1, hj1, hb1⟩ := rest hc.2.1
    rw [hmo, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hcd : Cd x.T k pos (R0 &&& (R0 - 1)) _ := ⟨h1, Nat.lt_of_le_of_lt Nat.and_le_left hcd0.lt,
        hb1⟩
    have hix : (idxS (.var 96) (clrS 99) (.var 68)).eval E =
        BitVec.ofNat 64 (idxN x.T pos (R0 &&& (R0 - 1))) := eval_idxS ep hclr em HE.args.lt
    have eO : gOf wArgCand_σ1 E 98 = -(BitVec.ofNat 64 ((idxN x.T pos (R0 &&& (R0 - 1)))) * 5#64) :=
      (show gOf wArgCand_σ1 E 98 = (offA (idxS (.var 96) (clrS 99) (.var 68))).eval E from
        rfl).trans (eval_offA hix)
    have eB : gOf wArgCand_σ1 E 46 = x.ac - BitVec.ofNat 64 (40 * ((idxN x.T pos (R0 &&& (R0 - 1)))
        + 1)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 67)
        (BinOp.apply .mul .W64 (gOf wArgCand_σ1 E 98) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 40) = _
      rw [eO, ec, args_bkt, sub_apply64]
      exact BitVec.add_sub_cancel _ _
    have hb' : (cArgCand.envAt x.c.k (gOf wArgCand_σ1 E) st'.data).base 14 = gOf wArgCand_σ1 E 46 :=
      Env.base_eq (n := 40) (show (cArgCand.regions _)[14]? = _ from rfl)
    refine kD _ j1 hj1 _ st' (HX.next (B := cArgCand) hL hA hm wArgCand_mem.2.1 (rest := [(46,
        40)]) (ro := [14])
      (al := [(.bin .add .W64 argCtrl (x8 (.var 98)), 14, 40)]) rfl rfl
      rfl rfl (by decide) (by decide) hpc (σ := wArgCand_σ1) (by decide) wArgCand_edges.2.1
          wArgCand_cov.2.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      ⟨⟨hI.congr rfl rfl, h0, hcv, hP, hs, hh⟩, ep, hcd, hclr, hln, eB, eO⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk x.c x.d x.o (gOf wArgCand_σ1 E 46) 40
      rw [eB]
      exact HE.args.winB h0 _ (hcd.full HE.args.shape hP.le).1
    · obtain rfl := List.mem_singleton.mp hq
      show BinOp.apply .add .W64 (g 67) (BinOp.apply .mul .W64 (gOf wArgCand_σ1 E 98)
        (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 40
      rw [hb', eB, eO, ec, args_bkt]
  · -- no such argument
    have hv : x.ar k = Cell.unwritten := by rw [HX.ar, miss hc.1 hc.2.1 hc.2.2.1]; rfl
    refine kC _ st' (to_cmp hL hA hm wArgCand_mem.2.2.1 hpc (σ := wArgCand_σ2) (by decide)
        wArgCand_edges.2.2.1 wArgCand_cov.2.2.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hI.congr rfl rfl, hcv, ?_⟩)
    rw [hv]
    exact CellVals.zero
  · -- the next group
    have h1 : (!(zeroOf emptyV).eval E) = false := hc.1
    have h2 : (moreS 99).eval E = false := hc.2.1
    obtain ⟨j1, -, hb1⟩ := rest hc.2.2.1
    rw [he, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [hmo, Bool.not_eq_false', decide_eq_true_eq] at h2
    rw [h2] at hb1
    obtain ⟨n', F', hn', hP'⟩ := hP.next hb1 (hE0.mp h1)
    exact kN F' n' hn' _ st' (HX.next (B := cArgProbe0) hL hA hm wArgCand_mem.2.2.2 (rest := [])
        (ro := []) (al := [])
      rfl rfl rfl rfl (by decide) (by decide) hpc (σ := wArgCand_σ3) (by decide)
          wArgCand_edges.2.2.2 wArgCand_cov.2.2.2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨⟨hI.congr rfl rfl, h0, hcv, hP', next_stride hs, hh⟩, next_pos ep hs HE.args.lt⟩)

/-- **The whole probe** from a group, by induction on the groups left and on the bytes of a group. -/
theorem ar_walk [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (kC : x.Co cCmpCells (x.CmpQ k) R) :
    ∀ n F pos stride, x.Co cArgProbe0 (x.Ar0Q k F n pos stride) R := by
  intro n
  induction n with
  | zero =>
    intro F pos stride g st hA
    refine ar0_step hp hL HE hA fun g1 st1 h1 ↦ ?_
    have kN : ∀ F' n', 0 = n' + 1 → x.Co cArgProbe0 (x.Ar0Q k F' n'
        ((pos + stride + 16) &&& x.T.mask) (stride + 16)) R := fun _ n' h ↦ by cases h
    have hc : ∀ N R0 j0, 16 - j0 < N → x.Co cArgCand (x.ArCQ k F 0 pos stride R0 j0) R := by
      intro N
      induction N with
      | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ N ih =>
        exact fun R0 j0 hN g2 st2 h2 ↦ ar_cand hp hL HE h2 kC kN fun R1 j1 hj ↦
          ih R1 j1 (by omega)
    exact ar_group hp hL HE h1 kC kN fun R0 ↦ hc 17 R0 0 (by decide)
  | succ n ihn =>
    intro F pos stride g st hA
    refine ar0_step hp hL HE hA fun g1 st1 h1 ↦ ?_
    have kN : ∀ F' n', n + 1 = n' + 1 → x.Co cArgProbe0 (x.Ar0Q k F' n'
        ((pos + stride + 16) &&& x.T.mask) (stride + 16)) R := fun F' n' h ↦ by
      obtain rfl := Nat.succ.inj h
      exact ihn F' _ _
    have hc : ∀ N R0 j0, 16 - j0 < N → x.Co cArgCand (x.ArCQ k F (n + 1) pos stride R0 j0) R := by
      intro N
      induction N with
      | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ N ih =>
        exact fun R0 j0 hN g2 st2 h2 ↦ ar_cand hp hL HE h2 kC kN fun R1 j1 hj ↦
          ih R1 j1 (by omega)
    exact ar_group hp hL HE h1 kC kN fun R0 ↦ hc 17 R0 0 (by decide)

end HX

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
