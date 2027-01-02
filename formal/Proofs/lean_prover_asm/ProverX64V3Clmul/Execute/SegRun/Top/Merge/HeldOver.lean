module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldExit

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the overlay's probe

hashbrown's probe of the overlay (48-byte buckets) for cell `k`, inlined: a group (`ov0_step`,
`ov_group`), its matching bytes (`ov_cand`), up to the arguments' probe or the comparison (`ov_walk`).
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
theorem ov0_step [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cOvProbe0 (x.Ov0Q k F n pos stride) g st)
    (kG : x.Co cOvProbe (x.OvQ k F n pos stride) R) : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hd, -, ec, em, -, -, -, hB, h92⟩ := id hA.2.p
  obtain ⟨hI, h0, hdx, h8, hP, hs, hh⟩ := hB
  refine At2.walkB hp hA.2 wOvProbe0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  set E := cOvProbe0.envAt x.c.k g st.data
  have ep : gOf wOvProbe0_σ0 E 92 = BitVec.ofNat 64 pos := and_pos em HE.over.lt h92
  have eB : gOf wOvProbe0_σ0 E 46 = x.oc + BitVec.ofNat 64 pos := by
    show BinOp.apply .add .W64 (g 54) (gOf wOvProbe0_σ0 E 92) = _
    rw [ep, ec, ProverX64V3Clmul.Trace.add_apply]
  have hb' : (cOvProbe.envAt x.c.k (gOf wOvProbe0_σ0 E) st'.data).base 14 = gOf wOvProbe0_σ0 E 46 :=
    Env.base_eq (n := 16) (show (cOvProbe.regions _)[14]? = _ from rfl)
  refine kG _ st' (HX.next (B := cOvProbe) hL hA hm wOvProbe0_mem (rest := [(46, 16)]) (ro := [14])
    (al := [(.bin .add .W64 ovC (.var 92), 14, 0)]) rfl rfl rfl rfl (by decide) (by decide) hpc
    (σ := wOvProbe0_σ0) (by decide) wOvProbe0_edges wOvProbe0_cov ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩
    (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    ⟨⟨hI.congr rfl rfl, h0, (hm.regs .rdx _ wOvProbe0_regs.1).trans hdx,
        (hm.regs .r8 _ wOvProbe0_regs.2).trans h8, hP, hs, hh⟩, ep, eB⟩)
  · obtain rfl := List.mem_singleton.mp hq
    show WinOk x.c x.d x.o (gOf wOvProbe0_σ0 E 46) 16
    rw [eB]
    exact HE.over.winG h0 pos hP.le
  · obtain rfl := List.mem_singleton.mp hq
    show BinOp.apply .add .W64 (g 54) (gOf wOvProbe0_σ0 E 92) = _ + BitVec.ofInt 64 0
    rw [hb', eB, ep, ec, ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm

/-- **A group**: no such key (`kC`, `kA`), the next group (`kN`) or a matching byte (`kD`). -/
theorem ov_group [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cOvProbe (x.OvQ k F n pos stride) g st)
    (kA : ∀ n, x.Co cArgProbe0 (x.Ar0Q k (x.T.mask + 1) n (foldHash k &&& x.T.mask) 0) R)
    (kC : x.Co cCmpCells (x.CmpQ k) R)
    (kN : ∀ F' n', n = n' + 1 → x.Co cOvProbe0 (x.Ov0Q k F' n' ((pos + stride + 16) &&& x.OT.mask)
      (stride + 16)) R)
    (kD : ∀ R0, x.Co cOvCand (x.OvCQ k F n pos stride R0 0) R) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hd, -, ec, em, -, -, -, hB, ep, eB0⟩ := id hA.2.p
  obtain ⟨hI, h0, hdx, h8, hP, hs, hh⟩ := hB
  have hb14 : (cOvProbe.envAt x.c.k g st.data).base 14 = x.oc + BitVec.ofNat 64 pos :=
    (Env.base_eq (n := 16) (show (cOvProbe.regions g)[14]? = _ from rfl)).trans eB0
  have hgB := HE.over.group (E := cOvProbe.envAt x.c.k g st.data) hd hb14 hP.le
  set E := cOvProbe.envAt x.c.k g st.data with hE
  have hRlt : ((hitS 94).eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
  have hbI : BitInv foldHash x.OT k pos ((hitS 94).eval E).toNat 0 :=
    bitInv_start (mask_bits hgB fun q hq ↦ byteV_h2 (E := E) (v := 94) hh hq)
  have hz : (zeroOf (hitS 94)).eval E = decide (((hitS 94).eval E).toNat = 0) :=
    eval_zeroOf hRlt
  have he : (zeroOf emptyS).eval E = decide ((emptyS.eval E).toNat = 0) :=
    eval_zeroOf (movmsk_cmpeq_lt _ _)
  have hE0 : (emptyS.eval E).toNat = 0 ↔ ¬ HasEmpty x.OT pos := noEmpty_iff hgB
  have miss : (SBool.not (zeroOf emptyS)).eval E = true → (zeroOf (hitS 94)).eval E = true →
      x.ovM k = none := fun h1 h2 ↦ by
    have h1' : (!(zeroOf emptyS).eval E) = true := h1
    rw [he, Bool.not_eq_true', decide_eq_false_iff_not] at h1'
    rw [hz, decide_eq_true_eq] at h2
    rw [h2] at hbI
    exact HE.over.miss k (hP.miss hbI (Classical.byContradiction fun h ↦ h1' (hE0.mpr h)))
  refine At2.walkB hp hA.2 wOvProbe ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no such cell, no arguments
    have hv : x.ov k = Cell.unwritten := by rw [HX.ov, miss hc.2.1 hc.2.2.1]; rfl
    have hv' : x.ar k = Cell.unwritten := by
      rw [HX.ar, HE.argE ((items_cond HE hA hc.1).mpr rfl) k]
      rfl
    have e8 : gOf wOvProbe_σ0 E 113 = BitVec.ofNat 64 0 := h8
    refine kC _ st' (to_cmp hL hA hm wOvProbe_mem.1 hpc (σ := wOvProbe_σ0) (by decide)
        wOvProbe_edges.1 wOvProbe_cov.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hI.congr rfl rfl, ?_, ?_⟩)
    · rw [hv]
      exact CellVals.zero
    · rw [hv', e8]
      exact CellVals.zero
  · -- no such cell: the arguments' probe
    have hv : x.ov k = Cell.unwritten := by rw [HX.ov, miss hc.2.1 hc.2.2.1]; rfl
    obtain ⟨n1, h1⟩ := to_arg hL HE hA hm wOvProbe_mem.2.1 hpc (σ := wOvProbe_σ1) (by decide)
        wOvProbe_edges.2.1
      wOvProbe_cov.2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (s := .reg .rdx) hdx rfl rfl rfl
      (hI.congr rfl rfl) (fun h ↦ absurd ((items_cond HE hA hc.1).mp h) (by decide))
      (by rw [hv]; exact CellVals.zero)
    exact kA n1 _ st' h1
  · -- the next group
    have h1 : (!(zeroOf emptyS).eval E) = false := hc.1
    have h2 : (zeroOf (hitS 94)).eval E = true := hc.2.1
    rw [he, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [hz, decide_eq_true_eq] at h2
    rw [h2] at hbI
    obtain ⟨n', F', hn', hP'⟩ := hP.next hbI (hE0.mp h1)
    exact kN F' n' hn' _ st' (HX.next (B := cOvProbe0) hL hA hm wOvProbe_mem.2.2.1 (rest := []) (ro
        := []) (al := [])
      rfl rfl rfl rfl (by decide) (by decide) hpc (σ := wOvProbe_σ2) (by decide)
          wOvProbe_edges.2.2.1 wOvProbe_cov.2.2.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨⟨hI.congr rfl rfl, h0, (hm.regs .rdx _ wOvProbe_regs.1.1).trans hdx,
        (hm.regs .r8 _ wOvProbe_regs.1.2).trans h8, hP', next_stride hs, hh⟩, next_pos ep hs
            HE.over.lt⟩)
  · -- a matching byte
    have h2 : (zeroOf (hitS 94)).eval E = false := hc.1
    rw [hz, decide_eq_false_iff_not] at h2
    have hcd : Cd x.OT k pos (((hitS 94).eval E).toNat) _ := ⟨h2, hRlt, hbI⟩
    have hix : (idxS (.var 92) (hitS 94) (.var 55)).eval E =
        BitVec.ofNat 64 (idxN x.OT pos (((hitS 94).eval E).toNat)) := eval_idxS ep
            (toNat_ofNat_toNat _).symm em HE.over.lt
    have eO : gOf wOvProbe_σ3 E 95 = 0 - BitVec.ofNat 64 (48 * (idxN x.OT pos (((hitS 94).eval
        E).toNat))) :=
      (show gOf wOvProbe_σ3 E 95 = (offO (idxS (.var 92) (hitS 94) (.var 55))).eval E from
        rfl).trans (eval_offO hix)
    have eB : gOf wOvProbe_σ3 E 46 = x.oc - BitVec.ofNat 64 (48 * ((idxN x.OT pos (((hitS 94).eval
        E).toNat)) + 1)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 54) (gOf wOvProbe_σ3 E 95))
          (BitVec.ofNat 64 48) = _
      rw [eO, ec, ProverX64V3Clmul.Trace.add_apply, sub_apply64, over_bkt]
      exact BitVec.add_sub_cancel _ _
    have hb' : (cOvCand.envAt x.c.k (gOf wOvProbe_σ3 E) st'.data).base 14 = gOf wOvProbe_σ3 E 46 :=
      Env.base_eq (n := 48) (show (cOvCand.regions _)[14]? = _ from rfl)
    refine kD _ _ st' (HX.next (B := cOvCand) hL hA hm wOvProbe_mem.2.2.2 (rest := [(46, 48)]) (ro
        := [14])
      (al := [(.bin .add .W64 ovC (.var 95), 14, 48), (.bin .add .W64 (.var 95) ovC, 14, 48)]) rfl
          rfl
      rfl rfl (by decide) (by decide) hpc (σ := wOvProbe_σ3) (by decide) wOvProbe_edges.2.2.2
          wOvProbe_cov.2.2.2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      ⟨⟨hI.congr rfl rfl, h0, (hm.regs .rdx _ wOvProbe_regs.2.1).trans hdx,
        (hm.regs .r8 _ wOvProbe_regs.2.2).trans h8, hP, hs, hh⟩, ep, hcd, (toNat_ofNat_toNat
            _).symm, fun q hq ↦ by
        have h := hgB q hq
        rwa [show grpL 14 = [.load 14 0 8, .load 14 8 8] from rfl, byteV_pair _ _ hq] at h, eB, eO⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk x.c x.d x.o (gOf wOvProbe_σ3 E 46) 48
      rw [eB]
      exact HE.over.winB h0 _ (hcd.full HE.over.shape hP.le).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g 54) (gOf wOvProbe_σ3 E 95) = _ + BitVec.ofInt 64 48
        rw [hb', eB, eO, ec, ProverX64V3Clmul.Trace.add_apply, over_bkt]
      · show BinOp.apply .add .W64 (gOf wOvProbe_σ3 E 95) (g 54) = _ + BitVec.ofInt 64 48
        rw [hb', eB, eO, ec, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, over_bkt]

/-- **A matching byte's bucket**: the key (`kC`, `kA`), another matching byte (`kD`), or none left:
no such key, or the next group (`kN`). -/
theorem ov_cand [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cOvCand (x.OvCQ k F n pos stride R0 j0) g st)
    (kA : ∀ n, x.Co cArgProbe0 (x.Ar0Q k (x.T.mask + 1) n (foldHash k &&& x.T.mask) 0) R)
    (kC : x.Co cCmpCells (x.CmpQ k) R)
    (kN : ∀ F' n', n = n' + 1 → x.Co cOvProbe0 (x.Ov0Q k F' n' ((pos + stride + 16) &&& x.OT.mask)
      (stride + 16)) R)
    (kD : ∀ R1 j1, 16 - j1 < 16 - j0 → x.Co cOvCand (x.OvCQ k F n pos stride R1 j1) R) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hd, -, ec, em, -, -, -, hB, ep, hcd0, h99, hln, eB0, -⟩ := id hA.2.p
  obtain ⟨hI, h0, hdx, h8, hP, hs, hh⟩ := hB
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hI.2 HE.fin_lt
  have hR1 : 1 ≤ R0 := Nat.one_le_iff_ne_zero.mpr hcd0.nz
  obtain ⟨hle, hfull⟩ := hcd0.full HE.over.shape hP.le
  have hb14 : (cOvCand.envAt x.c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 48) (show (cOvCand.regions g)[14]? = _ from rfl)
  obtain ⟨hkw, hcw⟩ := HE.over.entry _ hle hfull
  rw [← eB0, ← hd] at hkw hcw
  set E := cOvCand.envAt x.c.k g st.data with hE
  have hkey : (Sym.load 14 0 4).eval E = BitVec.ofNat 64 (x.OT.key (idxN x.OT pos R0)) :=
    load_of (env := E) hb14 (by
      rw [show g 46 + BitVec.ofNat 64 0 = g 46 from BitVec.add_zero _]
      exact hkw)
  have hkc : (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E =
      decide (k = x.OT.key (idxN x.OT pos R0)) := by
    show CmpOp.apply .eq .W32 (g 90) ((Sym.load 14 0 4).eval E) = _
    rw [hI.1.1, hkey, eq32_apply hk32 (wordAt4_lt hkw)]
  have hmo : (moreS 99).eval E = !decide (R0 &&& (R0 - 1) = 0) := eval_moreS h99 hR1 hcd0.lt
  have hclr : (clrS 99).eval E = BitVec.ofNat 64 (R0 &&& (R0 - 1)) := eval_clrS h99 hR1 hcd0.lt
  have hgB : ∀ q < 16, byteV E [.var 106, .var 107] q = (x.OT.ctrl (pos + q)).toNat :=
    fun q hq ↦ (byteV_pair _ _ hq).trans (hln q hq)
  have he : (zeroOf emptyV).eval E = decide ((emptyV.eval E).toNat = 0) :=
    eval_zeroOf (movmsk_cmpeq_lt _ _)
  have hE0 : (emptyV.eval E).toNat = 0 ↔ ¬ HasEmpty x.OT pos := noEmpty_iff hgB
  have rest : (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E = false →
      ∃ j1, 16 - j1 < 16 - j0 ∧ BitInv foldHash x.OT k pos (R0 &&& (R0 - 1)) j1 := fun h ↦ by
    rw [hkc, decide_eq_false_iff_not] at h
    exact hcd0.rest fun e ↦ h e.symm
  have miss : (SBool.not (zeroOf emptyV)).eval E = true → (moreS 99).eval E = false →
      (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E = false → x.ovM k = none :=
    fun h1 h2 h3 ↦ by
    have h1' : (!(zeroOf emptyV).eval E) = true := h1
    obtain ⟨j1, -, hb1⟩ := rest h3
    rw [he, Bool.not_eq_true', decide_eq_false_iff_not] at h1'
    rw [hmo, Bool.not_eq_false', decide_eq_true_eq] at h2
    rw [h2] at hb1
    exact HE.over.miss k (hP.miss hb1 (Classical.byContradiction fun h ↦ h1' (hE0.mpr h)))
  have found : (SBool.cmp .eq .W32 (.var 90) (.load 14 0 4)).eval E = true →
      x.ov k = x.OT.val (idxN x.OT pos R0) ∧
        CellVals (x.OT.val (idxN x.OT pos R0)) ((Sym.load 14 8 8).eval E)
          ((Sym.load 14 16 8).eval E) ((Sym.load 14 24 8).eval E) ((Sym.load 14 32 4).eval E)
          ((Sym.un (.zext .W8) .W32 (.load 14 36 1)).eval E) := fun h ↦ by
    rw [hkc, decide_eq_true_eq] at h
    have hf := HE.over.hit k _ (hcd0.hit hP h.symm)
    have hv := CellVals.of_load (E := E) (o := 8) hb14 hcw
    refine ⟨?_, ⟨hv.c0, hv.c1, hv.c2, hv.n, zext8_state hv.s, hv.lt⟩⟩
    rw [HX.ov, hf]
    rfl
  refine At2.walkB hp hA.2 wOvCand ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the cell, no arguments
    obtain ⟨hv, hval⟩ := found hc.2.1
    have hv' : x.ar k = Cell.unwritten := by
      rw [HX.ar, HE.argE ((items_cond HE hA hc.1).mpr rfl) k]
      rfl
    have e8 : gOf wOvCand_σ0 E 113 = BitVec.ofNat 64 0 := h8
    refine kC _ st' (to_cmp hL hA hm wOvCand_mem.1 hpc (σ := wOvCand_σ0) (by decide)
        wOvCand_edges.1 wOvCand_cov.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hI.congr rfl rfl, ?_, ?_⟩)
    · rw [hv]
      exact hval
    · rw [hv', e8]
      exact CellVals.zero
  · -- the cell: the arguments' probe
    obtain ⟨hv, hval⟩ := found hc.2.1
    obtain ⟨n1, h1⟩ := to_arg hL HE hA hm wOvCand_mem.2.1 hpc (σ := wOvCand_σ1) (by decide)
        wOvCand_edges.2.1
      wOvCand_cov.2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (s := .reg .rdx) hdx rfl rfl rfl
      (hI.congr rfl rfl) (fun h ↦ absurd ((items_cond HE hA hc.1).mp h) (by decide))
      (by rw [hv]; exact hval)
    exact kA n1 _ st' h1
  · -- another matching byte
    have h1 : (moreS 99).eval E = true := hc.1
    obtain ⟨j1, hj1, hb1⟩ := rest hc.2.1
    rw [hmo, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hcd : Cd x.OT k pos (R0 &&& (R0 - 1)) _ := ⟨h1, Nat.lt_of_le_of_lt Nat.and_le_left
        hcd0.lt, hb1⟩
    have hix : (idxS (.var 92) (clrS 99) (.var 55)).eval E =
        BitVec.ofNat 64 (idxN x.OT pos (R0 &&& (R0 - 1))) := eval_idxS ep hclr em HE.over.lt
    have eO : gOf wOvCand_σ2 E 95 = 0 - BitVec.ofNat 64 (48 * (idxN x.OT pos (R0 &&& (R0 - 1)))) :=
      (show gOf wOvCand_σ2 E 95 = (offO (idxS (.var 92) (clrS 99) (.var 55))).eval E from
        rfl).trans (eval_offO hix)
    have eB : gOf wOvCand_σ2 E 46 = x.oc - BitVec.ofNat 64 (48 * ((idxN x.OT pos (R0 &&& (R0 - 1)))
        + 1)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 54) (gOf wOvCand_σ2 E 95)) (BitVec.ofNat
          64 48) = _
      rw [eO, ec, ProverX64V3Clmul.Trace.add_apply, sub_apply64, over_bkt]
      exact BitVec.add_sub_cancel _ _
    have hb' : (cOvCand.envAt x.c.k (gOf wOvCand_σ2 E) st'.data).base 14 = gOf wOvCand_σ2 E 46 :=
      Env.base_eq (n := 48) (show (cOvCand.regions _)[14]? = _ from rfl)
    refine kD _ j1 hj1 _ st' (HX.next (B := cOvCand) hL hA hm wOvCand_mem.2.2.1 (rest := [(46,
        48)]) (ro := [14])
      (al := [(.bin .add .W64 ovC (.var 95), 14, 48), (.bin .add .W64 (.var 95) ovC, 14, 48)]) rfl
          rfl
      rfl rfl (by decide) (by decide) hpc (σ := wOvCand_σ2) (by decide) wOvCand_edges.2.2.1
          wOvCand_cov.2.2.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      ⟨⟨hI.congr rfl rfl, h0, (hm.regs .rdx _ wOvCand_regs.1.1).trans hdx,
        (hm.regs .r8 _ wOvCand_regs.1.2).trans h8, hP, hs, hh⟩, ep, hcd, hclr, hln, eB, eO⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk x.c x.d x.o (gOf wOvCand_σ2 E 46) 48
      rw [eB]
      exact HE.over.winB h0 _ (hcd.full HE.over.shape hP.le).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g 54) (gOf wOvCand_σ2 E 95) = _ + BitVec.ofInt 64 48
        rw [hb', eB, eO, ec, ProverX64V3Clmul.Trace.add_apply, over_bkt]
      · show BinOp.apply .add .W64 (gOf wOvCand_σ2 E 95) (g 54) = _ + BitVec.ofInt 64 48
        rw [hb', eB, eO, ec, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, over_bkt]
  · -- no such cell, no arguments
    have hv : x.ov k = Cell.unwritten := by rw [HX.ov, miss hc.2.1 hc.2.2.1 hc.2.2.2.1]; rfl
    have hv' : x.ar k = Cell.unwritten := by
      rw [HX.ar, HE.argE ((items_cond HE hA hc.1).mpr rfl) k]
      rfl
    have e8 : gOf wOvCand_σ3 E 113 = BitVec.ofNat 64 0 := h8
    refine kC _ st' (to_cmp hL hA hm wOvCand_mem.2.2.2.1 hpc (σ := wOvCand_σ3) (by decide)
        wOvCand_edges.2.2.2.1 wOvCand_cov.2.2.2.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hI.congr rfl rfl, ?_, ?_⟩)
    · rw [hv]
      exact CellVals.zero
    · rw [hv', e8]
      exact CellVals.zero
  · -- no such cell: the arguments' probe
    have hv : x.ov k = Cell.unwritten := by rw [HX.ov, miss hc.2.1 hc.2.2.1 hc.2.2.2.1]; rfl
    obtain ⟨n1, h1⟩ := to_arg hL HE hA hm wOvCand_mem.2.2.2.2.1 hpc (σ := wOvCand_σ4) (by decide)
        wOvCand_edges.2.2.2.2.1
      wOvCand_cov.2.2.2.2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (s := .reg .rdx) hdx rfl rfl rfl
      (hI.congr rfl rfl) (fun h ↦ absurd ((items_cond HE hA hc.1).mp h) (by decide))
      (by rw [hv]; exact CellVals.zero)
    exact kA n1 _ st' h1
  · -- the next group
    have h1 : (!(zeroOf emptyV).eval E) = false := hc.1
    have h2 : (moreS 99).eval E = false := hc.2.1
    obtain ⟨j1, -, hb1⟩ := rest hc.2.2.1
    rw [he, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [hmo, Bool.not_eq_false', decide_eq_true_eq] at h2
    rw [h2] at hb1
    obtain ⟨n', F', hn', hP'⟩ := hP.next hb1 (hE0.mp h1)
    exact kN F' n' hn' _ st' (HX.next (B := cOvProbe0) hL hA hm wOvCand_mem.2.2.2.2.2 (rest := [])
        (ro := []) (al := [])
      rfl rfl rfl rfl (by decide) (by decide) hpc (σ := wOvCand_σ5) (by decide)
          wOvCand_edges.2.2.2.2.2 wOvCand_cov.2.2.2.2.2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨⟨hI.congr rfl rfl, h0, (hm.regs .rdx _ wOvCand_regs.2.1).trans hdx,
        (hm.regs .r8 _ wOvCand_regs.2.2).trans h8, hP', next_stride hs, hh⟩, next_pos ep hs
            HE.over.lt⟩)

/-- **The whole probe** from a group, by induction on the groups left and on the bytes of a group. -/
theorem ov_walk [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (kA : ∀ n, x.Co cArgProbe0 (x.Ar0Q k (x.T.mask + 1) n (foldHash k &&& x.T.mask) 0) R)
    (kC : x.Co cCmpCells (x.CmpQ k) R) :
    ∀ n F pos stride, x.Co cOvProbe0 (x.Ov0Q k F n pos stride) R := by
  intro n
  induction n with
  | zero =>
    intro F pos stride g st hA
    refine ov0_step hp hL HE hA fun g1 st1 h1 ↦ ?_
    have kN : ∀ F' n', 0 = n' + 1 → x.Co cOvProbe0 (x.Ov0Q k F' n'
        ((pos + stride + 16) &&& x.OT.mask) (stride + 16)) R := fun _ n' h ↦ by cases h
    have hc : ∀ N R0 j0, 16 - j0 < N → x.Co cOvCand (x.OvCQ k F 0 pos stride R0 j0) R := by
      intro N
      induction N with
      | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ N ih =>
        exact fun R0 j0 hN g2 st2 h2 ↦ ov_cand hp hL HE h2 kA kC kN fun R1 j1 hj ↦
          ih R1 j1 (by omega)
    exact ov_group hp hL HE h1 kA kC kN fun R0 ↦ hc 17 R0 0 (by decide)
  | succ n ihn =>
    intro F pos stride g st hA
    refine ov0_step hp hL HE hA fun g1 st1 h1 ↦ ?_
    have kN : ∀ F' n', n + 1 = n' + 1 → x.Co cOvProbe0 (x.Ov0Q k F' n'
        ((pos + stride + 16) &&& x.OT.mask) (stride + 16)) R := fun F' n' h ↦ by
      obtain rfl := Nat.succ.inj h
      exact ihn F' _ _
    have hc : ∀ N R0 j0, 16 - j0 < N → x.Co cOvCand (x.OvCQ k F (n + 1) pos stride R0 j0) R := by
      intro N
      induction N with
      | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ N ih =>
        exact fun R0 j0 hN g2 st2 h2 ↦ ov_cand hp hL HE h2 kA kC kN fun R1 j1 hj ↦
          ih R1 j1 (by omega)
    exact ov_group hp hL HE h1 kA kC kN fun R0 ↦ hc 17 R0 0 (by decide)

end HX

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
