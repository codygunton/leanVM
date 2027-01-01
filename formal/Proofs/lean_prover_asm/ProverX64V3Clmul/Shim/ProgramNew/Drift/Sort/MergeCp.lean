module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.MergeQs

/-!
# `drift::sort`'s physical merge: its start

`cp_step`: from `cp`, the right run not empty. The left run empty, the merge is done. The scratch too
short for the shorter run cannot happen: the shorter run has at most half of the slice's entries, the
scratch at least `len - len / 2`. Else `memcpy` copies the shorter run into the scratch (`mc`, `PMc`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64 (ult_toNat)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

/-- **The facts at `mc`**: both runs not empty, the shorter one's entries (ghost 56 their count) in the
scratch, the right run's start (57). -/
def PMc (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 xs eager g d.dmem fun W X Y =>
    0 < X.length ∧ 0 < Y.length ∧ StartAt m0 g W ∧ (g 56).toNat = min X.length Y.length ∧
    g 57 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + X.length)) ∧
    ElemsAt EntAt 32 d.dmem (reg m0 .rdx) (if Y.length < X.length then Y else X)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `cp`**: the shorter run copied into the scratch (`mc`), or, the left run empty, the merge
done. -/
theorem cp_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    (hcpy : MemcpySpec rt (S - F)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mc (Pq rt σ S m0 mc (PMc m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧ ToMh g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have hb := pre_base hpre
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have hhalf : xs.length - xs.length / 2 ≤ (reg m0 .rcx).toNat := hpre.2.2.2.2.2.2.2.1
  have hend := hb.v_end
  obtain ⟨-, -, -, -, -, hmg, h49, hM⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := cp) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (cp.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h52, h53, h54, hY0,
    h55⟩ := id hM
  have hlen := hperm.length_eq
  have hlen' := hlen
  simp only [List.length_append] at hlen'
  have hrcx : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have eshort : (shortS.eval (cp.envAt k g st.data)).toNat = min X.length Y.length := by
    show (if CmpOp.apply .ult .W64 (g 53) (g 52) = true then g 53 else g 52).toNat = _
    rw [ult_toNat, h52, h53]
    by_cases h : Y.length < X.length
    · simp only [h, decide_true, ↓reduceIte]
      rw [h53, Nat.min_eq_right h.le]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [h52, Nat.min_eq_left (by omega)]
  -- the scratch is long enough
  have hfit : CmpOp.apply .ult .W64 (g 2) (shortS.eval (cp.envAt k g st.data)) = true → False := fun h => by
    rw [ult_toNat, eshort, hrcx, decide_eq_true_eq] at h
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s0, s1, s2, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCp
    ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (done_ps hpre hS hA frameCut_cp rfl hr0 e18 hmg h49
        hM.done hm hpc okCpPs s0 (of_decide_eq_true (le1_eq (x := g 50) hc.1).symm)))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl (done_mh hpre hS hA frameCut_cp rfl hr0 e18 hmg h49
        hM.done hm hpc okCpMh s1 (Nat.lt_of_not_le (of_decide_eq_false (le1_eq (x := g 50) hc.1).symm))))),
      fun s ⟨_, hc, _⟩ => (hfit hc.2.1).elim, fun s ⟨_, hc, _⟩ => (hfit hc.2.1).elim,
      fun s ⟨hm, hc, hpc⟩ => Eventually.mono ?_ fun _ h => .inl h, trivial⟩
  -- the shorter run's `memcpy` into the scratch
  have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 52) (g 52)) (BitVec.ofNat 64 0) = false := hc.2.1
  rw [and_self_eq0, decide_eq_false_iff_not] at h0
  obtain ⟨hrsp, hrdi, hrsi, hrdx⟩ := wCp_call
  have hap : Apart (reg m0 .rdi) (32 * xs.length) (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
  have hv1 := Kit.v_leaf hb hS hA frameCut_cp rfl hm (Kit.ww_of_callOk2 okCpMc).1 hlen hv
  have hst1 := stackAt_leaf hm hr0 s2 hst hds
  have e57 : rightS.eval (cp.envAt k g st.data) = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + X.length)) :=
    rightS_eval (E := cp.envAt k g st.data) h55 h52 (by omega)
  have hsel : (!(CmpOp.apply .ult .W64 (g 52) (g 53)) && !(CmpOp.apply .eq .W64 (g 52) (g 53))) =
      decide (Y.length < X.length) := by rw [gt_iff, h52, h53]
  -- the copy of `ys`, the entries of the slice from `P.length` on
  have go : ∀ {P ys Q : List Ent}, W ++ X ++ Y = P ++ ys ++ Q → ys.length = min X.length Y.length →
      (if Y.length < X.length then Y else X) = ys →
      reg s.data .rsi = reg m0 .rdi + BitVec.ofNat 64 (32 * P.length) →
      Eventually (step1 Host.exe) (fun st2 =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mc (Pq rt σ S m0 mc (PMc m0 xs eager)) g' st2 ∧ KeepM g g') s := by
    intro P ys Q hPQ hys hsel' hrsi'
    have hl := congrArg List.length hPQ
    simp only [List.length_append] at hl
    have e : W ++ X ++ Y ++ N ++ R = P ++ ys ++ (Q ++ N ++ R) := by
      rw [hPQ]; simp only [List.append_assoc]
    have hv2 : ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) (P ++ ys ++ (Q ++ N ++ R)) := by
      rw [← e]; exact hv1
    have hvP := (Kit.elems_split (Kit.elems_split hv2).1).2
    have hW32 : (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length)).toNat = (reg m0 .rdi).toNat + 32 * P.length :=
      toNat_add_ofNat _ _ (by omega)
    have hsW : Kit.Within (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length), 32 * ys.length)
        (reg m0 .rdi, 32 * xs.length) := by
      unfold Kit.Within; simp only; rw [hW32]; omega
    have htW : Kit.Within (reg m0 .rdx, 32 * ys.length) (reg m0 .rdx, 32 * (reg m0 .rcx).toNat) := by
      unfold Kit.Within; simp only; omega
    have hst' : Apart (reg m0 .rdx) (32 * ys.length) (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length))
        (32 * ys.length) := by
      have := Kit.Within.apart hsW htW hap
      unfold Apart at this ⊢
      simp only at this
      omega
    refine Eventually.mono (Kit.memcpy_at (Stp := fun _ => False)
      (Q' := fun g' d => PMc m0 xs eager g' d ∧ KeepM g g') hb hS (by decide) hcpy hA frameCut_cp frameCut_mc (by decide) rfl
      hm hrsp hpc rfl okCpMc (fun r _ _ _ hr => by cases hr) (fun a ⟨q, hq, _⟩ => by cases hq)
      (.inr (.inl hsW)) (.inr htW) hst'
      (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]; exact hA.fixed.regs .rdx) hrsi'
      (by
        show s.data.regs.get64 .rdx = _
        rw [hm.regs .rdx _ hrdx, hys]
        exact shl5_eval (E := cp.envAt k g st.data) (a := shortS) eshort (by omega))
      hvP (rs0_regsOk hb (B := mc) (g := gOf σMc (cp.envAt k g st.data)) rfl rfl rfl e17 e18).1
      (rs0_regsOk hb (B := mc) (g := gOf σMc (cp.envAt k g st.data)) rfl rfl rfl e17 e18).2
      (fun _ _ q hq => by cases hq) fun d2 hys2 hvs hfr _ => ?_)
      fun _ h => h.elim (fun ⟨g', h⟩ => ⟨g', at2_and h⟩) False.elim
    refine ⟨⟨hmg, h49, W, X, Y, N, R, rs, ds, ?_, hperm, hW, hhd, stackAt_frame hb hS hst1 hds hfr, hds, hN, hNR,
      hN49, h23, h50, h52, h53, h54, by omega, hY0, h55, eshort, e57, by rw [hsel']; exact hys2⟩, rfl, rfl⟩
    refine ElemsAt.of_eq entAt_local hv1 fun i hi => ?_
    simp only [List.length_append] at hi
    have hi' : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    refine hvs _ (.inl ?_) fun h => Kit.slice_not_scr hb (j := i) (by omega) ?_
    · rw [inRange_iff (by rw [hb.2.2.1]; omega), hi', hb.2.2.1]
      omega
    · have hnws := hb.s_region.1.1
      unfold NoWrap at hnws
      rw [inRange_iff (by omega)] at h ⊢
      omega
  by_cases hlt : Y.length < X.length
  · refine go (P := W ++ X) (ys := Y) (Q := []) (by simp) (by omega) (by simp [hlt]) ?_
    show s.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show (if (!(CmpOp.apply .ult .W64 (g 52) (g 53)) && !(CmpOp.apply .eq .W64 (g 52) (g 53))) = true
      then rightS.eval (cp.envAt k g st.data) else g 55) = _
    rw [hsel]
    simp only [hlt, decide_true, ↓reduceIte]
    rw [e57, List.length_append]
  · refine go (P := W) (ys := X) (Q := Y) (by simp) (by omega) (by simp [hlt]) ?_
    show s.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show (if (!(CmpOp.apply .ult .W64 (g 52) (g 53)) && !(CmpOp.apply .eq .W64 (g 52) (g 53))) = true
      then rightS.eval (cp.envAt k g st.data) else g 55) = _
    rw [hsel]
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact h55

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
