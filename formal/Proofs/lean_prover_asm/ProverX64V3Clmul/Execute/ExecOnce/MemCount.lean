module

public import ProverX64V3Clmul.Execute.ExecOnce.MemPutSteps
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Execute.ExecOnce.Walks6
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.LoopNew
import ProverX64V3Clmul.Execute.ExecOnce.Steps3
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): `Run::new`'s `bytecode_count` (1137 to 1153)

`vec![0u32; n]`: `calloc(4 n, 1)`, or the dangling pointer `4` for `n = 0`.

- `PCntR`: after `calloc`, a block unless its result (ghost 168) is null;
- `CntM`: the block's zeros beside the other facts;
- `c1137_step`, `c1145_step`; `count_run`: to 1153, or an allocation fails.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- `M` and `n` zero counts at `p`. -/
def CntM (M : DataMem → Prop) (p : BitVec 64) (n : Nat) (d : DataMem) : Prop := M d ∧ Zeros d p (4 * n)

/-- **After `calloc(4 nc, 1)`** (1145): its result (ghost 168), a block of zeros unless null. -/
structure PCntR [Host] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop) (u : Nat)
    (h : GPowHdr) (pt : VecHdr) (pg : Nat → BitVec 64) (n used : Nat) (cells : Nat → Cell) (nc : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  ghosts : ∀ j < 53, g j = g0 j
  nz : nc ≠ 0
  mem : M d.dmem
  s : MemS c u h pt pg n used cells d.dmem
  nd : (memBlk pt pg n h u ++ bl).Nodup
  ptCap : 8 * pt.cap.toNat < 2 ^ 63
  ptForm : pt.ptr ≠ 0 ∧ pt.ptr.toNat % 8 = 0
  null : g 168 = 0 → Host.refuses
  rt : g 168 ≠ 0 → ∃ σ', c.fr.RtNow σ' ((g 168, 4 * nc) :: (memBlk pt pg n h u ++ bl)) d ∧
    Zeros d.dmem (g 168) (4 * nc) ∧ (g 168, 4 * nc) ∉ memBlk pt pg n h u ++ bl ∧ (g 168).toNat % 4 = 0

end

public section

/-- `c1137`'s and `c1145`'s leaves, the frame alone written, off the `Mem`. -/
theorem ok_count :
    (edgeOk2 [(168, .lit 4)] c1137 c1153 12 wk1137.S0 (lim0 ++ []) = true ∧
      writesWithin wk1137.S0 (limF ++ []) = true) ∧
    (callOk2 [] [(.rax, 168)] [] c1137 c1145 12 wk1137.S1 lim0 [] [] = true ∧
      writesWithin wk1137.S1 (limF ++ []) = true) ∧
    edgeOk2 [] c1145 c1153 12 wk1145.S0 (lim0 ++ []) = true ∧ writesWithin wk1145.S0 (limF ++ []) = true := by
  decide +kernel

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st st' : MachineState} {u : Nat} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64}
  {n used : Nat} {cells : Nat → Cell} {nc : Nat}

omit [Host] in
/-- The counts' zeros read only their block. -/
theorem cntM_held (hM : HeldM c bl M) {p : BitVec 64} : HeldM c (hsBlk nc p ++ bl) (CntM M p nc) := fun d d' hs hd ↦
  ⟨hM d d' (fun a ha ↦ hs a (ha.mono fun _ hX ↦ List.mem_append_right _ hX)) hd.1, fun i hi ↦ by
    have hi' : i < 4 * nc := by simpa using hi
    refine (hs _ (.inl ⟨(p, 4 * nc), List.mem_append_left _ ?_, ProverX64V3Clmul.Hints.inRange_off0 hi'⟩)).trans
      (hd.2 i hi)
    rw [hsBlk_pos (by omega)]
    exact List.mem_singleton_self _⟩

/-- **1137's step**: no `pc`, to 1153 with the dangling pointer; else `calloc`'s return (1145). -/
theorem c1137_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hcal : CallocSpec c.rt c.S)
    (hM : HeldM c bl M) (h31 : g 31 = BitVec.ofNat 64 nc) (hnc : 4 * nc < 2 ^ 64)
    (hA : AtD k c D c1137 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', (∀ j < 163, g' j = g j) ∧
        AtD k c D c1153 (PMem c g0 (hsBlk nc (g' 168) ++ bl) (CntM M (g' 168) nc) u h pt pg n used cells) g' st' ∧
        g' 168 ≠ 0 ∧ (g' 168).toNat % 4 = 0) ∨
      ∃ g', (∀ j < 163, g' j = g j) ∧ AtD k c D c1145 (PCntR c g0 bl M u h pt pg n used cells nc) g' st') st := by
  have hP : PMem c g0 bl M u h pt pg n used cells g st.data := hA.p
  obtain ⟨k0, ⟨k1, k1w⟩, -⟩ := ok_count
  obtain ⟨hrsp, hrdi, hrsi⟩ := call_c1137_1
  have hrs : c1137.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hz := nzE (E := c1137.envAt k g st.data) (x := .var 31) h31 (by omega)
  have hMb : HeldM c (memBlk pt pg n h u ++ bl) M := hM.mono fun X hX ↦ List.mem_append_right _ hX
  refine At2.walk hp hA wk1137 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : nc = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    subst h0
    have hB := keep_edge he (A := c1137) (B := c1153) (mA := []) (mB := []) rfl rfl rfl rfl rfl rfl
      (σ := [(168, .lit 4)]) (by decide) k0 hM hA hm hpc (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    have hQ : PMem c g0 bl M u h pt pg n used cells _ st'.data := hB.p
    exact .done _ (.inl ⟨_, fun j hj ↦ gOf_below (n := 163) (by simp) hj, { hB with p :=
      { df := hQ.df
        ghosts := hQ.ghosts
        rt := hQ.rt
        mem := ⟨hQ.mem, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
        s := hQ.s
        nd := hQ.nd
        ptCap := hQ.ptCap
        ptForm := hQ.ptForm } }, by
          rw [show gOf [(168, Sym.lit 4)] (c1137.envAt k g st.data) 168 = 4#64 from rfl]
          decide⟩)
  · have hnz : nc ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    obtain ⟨σ', hrt⟩ := hP.rt
    have hW := callOk2_within k1
    have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hb0 : (c1137.envAt k g st.data).base 0 = c.fr.base := Env.base_eq (region0 hrs hA)
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show (c1137.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrt1 : c.fr.RtNow σ' (memBlk pt pg n h u ++ bl) st1.data :=
      rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have hdf1 : st1.data.df = false := hm.df.trans hP.df
    have hdi : (reg st1.data .rdi).toNat = 4 * nc := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
      show (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 4)).toNat = _
      rw [h31]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hsi : (reg st1.data .rsi).toNat = 1 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
      rfl
    have hnn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 4 * nc := by rw [hdi, hsi, Nat.mul_one]
    have hmem1 : M st1.data.dmem := hMb _ _ (fun _ ha ↦ held_leaf he hrs hA hm hW hrt ha) hP.mem
    have hs1 : MemS c u h pt pg n used cells st1.data.dmem :=
      hP.s.same (frame_same (wl := []) he hrs hA hP.toPAft hm k1w fun q hq ↦ by cases hq) fun X hX a ha ↦
        held_leaf he hrs hA hm hW hrt (.inl ⟨X, List.mem_append_left _ hX, ha⟩)
    refine (At2.call (B := c1145) (P' := PCntR c g0 bl M u h pt pg n used cells nc) (H' := fun g a ↦ heap c g a ∨ D a)
      hA hm hpc (hcal σ') ⟨hpre, by rw [hnn]; omega, (by call_rule hdf1)⟩ rfl (σ := []) (res := [(.rax, 168)]) (resM := [])
      (p := 12) (lim := lim0) (clim := []) (cp := []) (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False)
      k1 fun st2 hq ↦ ?_).mono fun st2 hB ↦ .inr ⟨_, fun j hj ↦ ?_, hB⟩
    · obtain ⟨⟨σ'', ⟨hpost, hcase, hh⟩, hzero⟩, hdf2⟩ := hq
      have hgk : ∀ j, j ≠ 168 → gC [] [(.rax, 168)] [] (c1137.envAt k g st.data) st2.data j = g j := fun j hj ↦
        gC_gok [] [(.rax, 168)] [] (c1137.envAt k g st.data) st2.data j (by simpa [exOf] using hj)
      have hce := Fr.callEff_rt he.ok hrt1 hrsp1 hkm (G := fun _ ↦ False) (fun _ h ↦ h.elim) hpost
        (E := c1137.envAt k g st.data) (B := c1145)
        (g' := gC [] [(.rax, 168)] [] (c1137.envAt k g st.data) st2.data) (p := 12) (clim := [])
        (fun r b n hr i hi ↦ (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
        (fun r b n hr i hi ↦ ⟨Fr.not_own_clean hrt1.own (rs2_clean he hl rfl rfl hA hr) hi,
          fun h ↦ (rs2_clean he hl rfl rfl hA hr).2.2 i hi (he.ok.scratch_out hrsp1 h), id⟩)
      refine ⟨hce, fun x hx ↦ (by cases hx), fresh2_none (B := c1145) (p := 12) (by decide),
        fun q hq ↦ (by cases hq), ?_, fun a ha ↦ ?_, ?_⟩
      · exact frameAl_carry (A := c1137) (B := c1145) (g := g) (d := st.data) (mA := []) (mB := []) rfl rfl
          (hgk 17 (by decide)) (hgk 156 (by decide)) fun q hq ↦ hA.m.bounds q.1 q.2 hq
      · rw [List.append_nil] at ha
        exact (frame_covD (A := c1137) (B := c1145) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)]) rfl rfl
          rfl rfl (hgk 17 (by decide)) a ha).elim .inl fun h ↦ .inr (.inl h)
      · have h168 : gC [] [(.rax, 168)] [] (c1137.envAt k g st.data) st2.data 168 = reg st2.data .rax := rfl
        obtain ⟨w1, w2, w3, w4⟩ := win_safe he hrt1 hrsp1 hkm (o := 1496) (n := 768) (by decide) (by decide) (by decide)
        exact
          { df := hdf2
            ghosts := fun j hj ↦ (hgk j (by omega)).trans (hP.ghosts j hj)
            nz := hnz
            mem := hMb _ _ (fun _ ha ↦ held_call he hrt1 hrsp1 hkm hpost ha) hmem1
            s := hs1.same (fun j h1 h2 ↦ by
              have hin : InRange (memA c) 768 (c.fr.base + BitVec.ofNat 64 j) := by
                rw [show c.fr.base + BitVec.ofNat 64 j = memA c + BitVec.ofNat 64 (j - 1496) by
                  rw [addr_add, show 1496 + (j - 1496) = j by omega]]
                exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
              refine hpost.2.2.2.1 _ ?_
              rintro (h | h | h | h)
              · exact (w4 _ hin).1 h
              · exact (w4 _ hin).2 (scratchRet_of_scratch' h)
              · exact h
              · have := w2 (j - 1496) (by omega)
                rw [addr_add, show 1496 + (j - 1496) = j by omega, Option.isNone_iff_eq_none.mp h] at this
                cases this) fun X hX a ha ↦ held_call he hrt1 hrsp1 hkm hpost (.inl ⟨X, List.mem_append_left _ hX, ha⟩)
            nd := hP.nd
            ptCap := hP.ptCap
            ptForm := hP.ptForm
            null := fun h0 ↦ ProverAsm.Runtime.cause_of_null hcase (h168.symm.trans h0)
            rt := fun hne ↦ by
              rw [h168] at hne ⊢
              rcases hcase with ⟨h0, -⟩ | ⟨-, hH, hal, hlive⟩
              · exact absurd h0 hne
              · rw [hnn] at hH hal hlive
                have hz' := (hzero hne).2
                rw [hnn] at hz'
                exact ⟨σ'', Fr.RtNow.alloc he.ok hrt1 hkm hpost hH hlive hh, hz',
                  handed_new hrt1 (b := (reg st2.data .rax, 4 * nc)) hH (by show 0 < 4 * nc; omega),
                  hal 2 (by decide) (by omega)⟩ }
    · exact gC_gok [] [(.rax, 168)] [] (c1137.envAt k g st.data) st2.data j (by
        have : j ≠ 168 := by omega
        simpa [exOf] using this)

/-- **1145's step**: null, an allocation failed; else to 1153. -/
theorem c1145_step (hp : Placed code k) (he : Entry c) (hM : HeldM c bl M)
    (hA : AtD k c D c1145 (PCntR c g0 bl M u h pt pg n used cells nc) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ g', (∀ j, g' j = g j) ∧
      AtD k c D c1153 (PMem c g0 (hsBlk nc (g' 168) ++ bl) (CntM M (g' 168) nc) u h pt pg n used cells) g' st' ∧
        g' 168 ≠ 0 ∧ (g' 168).toNat % 4 = 0) st := by
  have hP : PCntR c g0 bl M u h pt pg n used cells nc g st.data := hA.p
  refine At2.walk hp hA wk1145 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (.of_raw hpc.1 (by rw [show reg st'.data .rdi = 4#64 from hm.regs .rdi (.lit 4) (by decide +kernel)]; decide) (hP.null (by
  have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 168) (.var 168)) (.lit 0)).eval
      (c1145.envAt k g st.data) = true := by
    simpa only [SBool.eval, Bool.not_eq_false'] using hc.1
  exact of_decide_eq_true (zE.symm.trans h1))))), trivial⟩
  have h168 : g 168 ≠ 0 := fun h0 ↦ by
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 168) (.var 168)) (.lit 0)).eval
        (c1145.envAt k g st.data) = false := by
      simpa only [SBool.eval, Bool.not_eq_true'] using hc.1
    exact absurd h0 (of_decide_eq_false (zE.symm.trans h1))
  obtain ⟨σ', hrt, hzr, hnew, hal⟩ := hP.rt h168
  have hB : hsBlk nc (g 168) = [(g 168, 4 * nc)] := hsBlk_pos hP.nz _
  have hper : (memBlk pt pg n h u ++ (hsBlk nc (g 168) ++ bl)).Perm
      ((g 168, 4 * nc) :: (memBlk pt pg n h u ++ bl)) := by
    rw [hB]
    exact List.perm_middle
  have hQ : PMem c g0 (hsBlk nc (g 168) ++ bl) (CntM M (g 168) nc) u h pt pg n used cells g st.data :=
    { df := hP.df
      ghosts := hP.ghosts
      rt := ⟨σ', rtNow_mem hrt fun _ ↦ hper.mem_iff⟩
      mem := ⟨hP.mem, hzr⟩
      s := hP.s
      nd := hper.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnew, hP.nd⟩)
      ptCap := hP.ptCap
      ptForm := hP.ptForm }
  exact .done _ (.inr ⟨_, fun _ ↦ rfl, keep_edge he (A := c1145) (B := c1153) (mA := []) (mB := []) rfl rfl rfl rfl rfl
    rfl (σ := []) (by decide) ok_count.2.2 (cntM_held hM) { hA with p := hQ } hm hpc
    (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq), h168, hal⟩)

/-- **1137 to 1153**: `bytecode_count` a block of `nc` zeros, or an allocation fails. -/
theorem count_run (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hcal : CallocSpec c.rt c.S)
    (hM : HeldM c bl M) (h31 : g 31 = BitVec.ofNat 64 nc) (hnc : 4 * nc < 2 ^ 64)
    (hA : AtD k c D c1137 (PMem c g0 bl M u h pt pg n used cells) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ g', (∀ j < 163, g' j = g j) ∧
      AtD k c D c1153 (PMem c g0 (hsBlk nc (g' 168) ++ bl) (CntM M (g' 168) nc) u h pt pg n used cells) g' st' ∧
        g' 168 ≠ 0 ∧ (g' 168).toNat % 4 = 0) st :=
  (c1137_step hp he hl hcal hM h31 hnc hA).bind fun _ hh ↦ hh.elim (fun hh ↦ .done _ (.inr hh)) fun ⟨_, k1, h1⟩ ↦
    (c1145_step hp he hM h1).mono fun _ hh ↦ hh.imp_right fun ⟨g2, k2, h2⟩ ↦ ⟨g2, fun j hj ↦ (k2 j).trans (k1 j hj), h2⟩

#guard_axioms count_run

end

end ProverX64V3Clmul.Execute.ExecOnce
