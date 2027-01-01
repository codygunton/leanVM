module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Leaf

/-!
# `drift::sort`: `find_existing_run`

`f_step`: from the rest's first two entries (`f`): two entries, the sorted run of them (`dp`) or
their reverse (`rv`); more, the scans (`a0`, non-descending; `d0`, strictly descending).
`a0_step`, `d0_step`: the scan's next entry, or the run found (`rn`), or, shorter than the good
run's length, the short run (`sh`); `a0_run`, `d0_run` by induction on the entries left. `rn_step`:
the run found, non-descending: the sorted run of it (`dp`); else its reverse (`rv`). Only the
lengths matter: the runs are permutations.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `f`**: two entries, their sorted run or their reverse; more, a scan. -/
theorem f_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) f (Pq rt σ S m0 f (PF m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) a0 (Pq rt σ S m0 a0 (PScan m0 xs eager)) g' st' ∧
        g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) d0 (Pq rt σ S m0 d0 (PScan m0 xs eager)) g' st' ∧
        g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, h14, -, -, -, -, -, -⟩ := id hpre
  obtain ⟨-, -, -, -, -, hmg, W, R, rs, ds, hl, h23, h24, hR2, -, h26, h28⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen0 : (W ++ R).length = xs.length := hperm.length_eq
  have hlen := hlen0
  rw [List.length_append] at hlen
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := f) (r := 1) (j := 18) (n := 8) rfl] at this
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hr0 : (f.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by rw [← e17]; rfl
  have keep : ∀ {s : MachineState} {Sy : SState}, Match (f.envAt k g st.data) Sy s.data → writesWithin Sy [(0, 0, F)] = true →
      StackKept Sy = true → Loop m0 xs eager W R rs ds (g 25).toNat s.data.dmem := fun hm hww hsk =>
    ⟨v_frame hb hS hA frameCut_f hm hww hlen0 hv, hperm, hruns, hbot, stackAt_leaf hm hr0 hsk hst hds, hds⟩
  have c2 : (SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval (f.envAt k g st.data) = decide (R.length = 2) :=
    cmpEq (E := (f.envAt k g st.data)) (a := .var 24) (b := .lit 2) h24 rfl
  have e38 : (key2.eval (f.envAt k g st.data)) = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + 2) + 24) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 ((f.envAt k g st.data).vars 5) (BitVec.ofNat 64 88)) ((shl5 (.var 23)).eval (f.envAt k g st.data)) = _
    rw [shl5_eval (E := (f.envAt k g st.data)) (a := .var 23) h23 (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (f.envAt k g st.data).vars 5 = reg m0 .rdi from e5, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 88 + 32 * W.length = 32 * (W.length + 2) + 24 by omega]
  have h35 : (gOf σScan0 (f.envAt k g st.data) 35).toNat = 2 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- two entries, in order
    have h1 : (SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval (f.envAt k g st.data) = true := hc.1
    rw [c2, decide_eq_true_iff] at h1
    have h33 : (gOf σTwo (f.envAt k g st.data) 33).toNat = 2 * R.length + 1 := by rw [h1]; rfl
    refine .done _ (.inl ⟨_, leaf0 hb hS hA frameCut_f frameCut_dp rfl rfl rfl rfl rfl (by decide) hm hpc okFDp
      e17 e18 ⟨hmg, W, R, [], rs, ds, by rw [List.append_nil]; exact keep hm wScan_frame.1 wRun_stack.2.2.2.1,
        by rw [h33]; exact runOk_sorted R, fun _ => rfl, h23, h26, by omega⟩, rfl⟩)
  · -- more, non-descending
    have h1 : (SBool.cmp .eq .W64 (.var 24) (.lit 2)).eval (f.envAt k g st.data) = false := hc.1
    rw [c2, decide_eq_false_iff_not] at h1
    exact .done _ (.inr (.inl ⟨_, leaf1 hb hS hA frameCut_f frameCut_a0 (j := 38) (n := 8) rfl rfl rfl rfl rfl
      (by decide) hm hpc okFA0 e17 e18 e38 (by decide) (by omega)
      ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.1 wRun_stack.2.2.2.2.1, h23, h24, h26, h28, by omega,
        by omega, by rw [h35]; exact e38⟩, rfl⟩))
  · -- more, strictly descending
    have h1 : (SBool.not (.cmp .eq .W64 (.var 24) (.lit 2))).eval (f.envAt k g st.data) = true := hc.1
    rw [ev_not, c2, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact .done _ (.inr (.inr (.inl ⟨_, leaf1 hb hS hA frameCut_f frameCut_d0 (j := 38) (n := 8) rfl rfl rfl rfl
      rfl (by decide) hm hpc okFD0 e17 e18 e38 (by decide) (by omega)
      ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.1 wRun_stack.2.2.2.2.1, h23, h24, h26, h28, by omega,
        by omega, by rw [h35]; exact e38⟩, rfl⟩)))
  · -- two entries, strictly descending: their reverse
    have h1 : (SBool.not (.cmp .eq .W64 (.var 24) (.lit 2))).eval (f.envAt k g st.data) = false := hc.1
    rw [ev_not, c2, Bool.not_eq_false', decide_eq_true_iff] at h1
    have e41 : gOf σRv2 (f.envAt k g st.data) 41 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + 1)) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) ((f.envAt k g st.data).vars 5))
        (BinOp.apply .add .W64 ((shl5 (.var 23)).eval (f.envAt k g st.data)) (BitVec.ofNat 64 64)) = _
      rw [shl5_eval (E := (f.envAt k g st.data)) (a := .var 23) h23 (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (f.envAt k g st.data).vars 5 = reg m0 .rdi from e5, ← BitVec.ofNat_add, BitVec.add_assoc]
      exact addr_m32 (by omega)
    have h35' : (gOf σRv2 (f.envAt k g st.data) 35).toNat = 2 := rfl
    have h42' : (gOf σRv2 (f.envAt k g st.data) 42).toNat = 1 := rfl
    exact .done _ (.inr (.inr (.inr ⟨_, leafRv hb hS hA frameCut_f hm hpc okFRv e17 e18 (o1 := 32 * W.length)
      h28 e41 (by omega) (by omega) (.inl (by omega))
      ⟨hmg, W, R, rs, ds, 0, keep hm wScan_frame.2.2.1 wRun_stack.2.2.2.2.2.1, h23, h26, by omega, by omega,
        by omega, by omega, by rw [Nat.add_zero]; exact h28, e41⟩, rfl⟩)))

/-- The facts of a scan's step, shared by `a0` and `d0`: the run found, the short run, or the next
entry. -/
theorem scan_leaf (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0) {A : Cut2}
    (hcA : FrameCut A) (hrsA : A.rs = rs0 ++ [(38, 8)])
    (hlab : List.lookup "memcpy@GOTPCREL" A.S.labels = some 1)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A (PScan m0 xs eager)) g st) :
    ∃ W R rs ds, (∀ {s : MachineState} {Sy : SState}, Match (A.envAt k g st.data) Sy s.data →
      writesWithin Sy [(0, 0, F)] = true → StackKept Sy = true →
        Loop m0 xs eager W R rs ds (g 25).toNat s.data.dmem) ∧ MgOk m0 g ∧
      (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ (g 26).toNat = rs.length ∧
      g 28 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) ∧ 2 ≤ (g 35).toNat ∧ (g 35).toNat < R.length ∧
      g 38 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + (g 35).toNat) + 24) ∧
      W.length + R.length = xs.length ∧ xs.length ≤ 2 ^ 14 ∧ g 18 = gotAddr "memcpy" := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, h14, -, -, -, -, -, -⟩ := id hpre
  obtain ⟨-, -, -, -, -, hmg, W, R, rs, ds, hl, h23, h24, h26, h28, h35a, h35b, h38⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen0 : (W ++ R).length = xs.length := hperm.length_eq
  have e17 := Kit.base17 hA
  have hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; show (A.regions g)[0]? = _; rw [Cut.regions_get, hrsA]; rfl
  refine ⟨W, R, rs, ds, fun hm hww hsk => ⟨v_frame hb hS hA hcA hm hww hlen0 hv, hperm, hruns, hbot,
    stackAt_leaf hm hr0 hsk hst hds, hds⟩, hmg, h23, h24, h26, h28, h35a, h35b, h38,
    by rw [← hlen0, List.length_append], h14, ?_⟩
  have := hA.m.labels "memcpy@GOTPCREL" 1 hlab
  rwa [Kit.base_of (B := A) (r := 1) (j := 18) (n := 8) (by rw [hrsA]; rfl)] at this

/-- **From `a0`**, the non-descending scan: the next entry, the run found or the short run. -/
theorem a0_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) a0 (Pq rt σ S m0 a0 (PScan m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) a0 (Pq rt σ S m0 a0 (PScan m0 xs eager)) g' st' ∧
        (g 24).toNat - (g' 35).toNat < (g 24).toNat - (g 35).toNat ∧ g' 24 = g 24 ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 xs eager)) g' st' ∧ g' 23 = g 23))
      st := by
  have hb := pre_base hpre
  obtain ⟨W, R, rs, ds, keep, hmg, h23, h24, h26, h28, h35a, h35b, h38, hlen, h14, e18⟩ :=
    scan_leaf hS hpre frameCut_a0 rfl rfl hA
  have e17 := Kit.base17 hA
  have c1 : (SBool.cmp .eq .W64 (.var 24) (add64 (.var 35) (.lit 1))).eval (a0.envAt k g st.data) =
      decide (R.length = (g 35).toNat + 1) :=
    cmpEq (E := (a0.envAt k g st.data)) (a := .var 24) h24 (add1_toNat (E := (a0.envAt k g st.data)) (a := .var 35) rfl (by omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wA0 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inr (.inl ⟨_, leaf0 hb hS hA frameCut_a0 frameCut_sh rfl rfl rfl rfl rfl (by decide) hm hpc
      okA0Sh e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.1 wRun_stack.2.2.2.2.2.2.1, h23, h24,
        by omega, h26, h28⟩, rfl⟩))
  · exact .done _ (.inr (.inr ⟨_, leaf0 hb hS hA frameCut_a0 frameCut_rn rfl rfl rfl rfl rfl (by decide) hm hpc
      okA0Rn e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.1 wRun_stack.2.2.2.2.2.2.1, h23, h24,
        h26, h28, h35a, (by omega : (g 35).toNat ≤ R.length)⟩, rfl⟩))
  · -- the next entry
    have h1 : (SBool.not (.cmp .eq .W64 (.var 24) (add64 (.var 35) (.lit 1)))).eval (a0.envAt k g st.data) = true := hc.1
    rw [ev_not, c1, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have h35' : (gOf σScanN (a0.envAt k g st.data) 35).toNat = (g 35).toNat + 1 := add1_toNat (E := (a0.envAt k g st.data)) (a := .var 35) rfl (by omega)
    have e38 : gOf σScanN (a0.envAt k g st.data) 38 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + ((g 35).toNat + 1)) + 24) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 38) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h38]
      exact addr_c (by ring)
    exact .done _ (.inl ⟨_, leaf1 hb hS hA frameCut_a0 frameCut_a0 (j := 38) (n := 8) rfl rfl rfl rfl rfl
      (by decide) hm hpc okA0A0 e17 e18 e38 (by decide) (by omega)
      ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.1 wRun_stack.2.2.2.2.2.2.2.1, h23, h24, h26, h28,
        by omega, by omega, by rw [h35']; exact e38⟩, by omega, rfl, rfl⟩)
  · exact .done _ (.inr (.inl ⟨_, leaf0 hb hS hA frameCut_a0 frameCut_sh rfl rfl rfl rfl rfl (by decide) hm hpc
      okA0Sh2 e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.2.1 wRun_stack.2.2.2.2.2.2.2.2.1, h23,
        h24, by omega, h26, h28⟩, rfl⟩))
  · exact .done _ (.inr (.inr ⟨_, leaf0 hb hS hA frameCut_a0 frameCut_rn rfl rfl rfl rfl rfl (by decide) hm hpc
      okA0Rn2 e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.2.1 wRun_stack.2.2.2.2.2.2.2.2.1, h23,
        h24, h26, h28, by show 2 ≤ (g 24).toNat; omega, by show (g 24).toNat ≤ R.length; omega⟩, rfl⟩))

/-- **From `d0`**, the strictly descending scan: the next entry, the run found or the short run. -/
theorem d0_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) d0 (Pq rt σ S m0 d0 (PScan m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) d0 (Pq rt σ S m0 d0 (PScan m0 xs eager)) g' st' ∧
        (g 24).toNat - (g' 35).toNat < (g 24).toNat - (g 35).toNat ∧ g' 24 = g 24 ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 xs eager)) g' st' ∧ g' 23 = g 23))
      st := by
  have hb := pre_base hpre
  obtain ⟨W, R, rs, ds, keep, hmg, h23, h24, h26, h28, h35a, h35b, h38, hlen, h14, e18⟩ :=
    scan_leaf hS hpre frameCut_d0 rfl rfl hA
  have e17 := Kit.base17 hA
  have c1 : (SBool.cmp .eq .W64 (.var 24) (add64 (.var 35) (.lit 1))).eval (d0.envAt k g st.data) =
      decide (R.length = (g 35).toNat + 1) :=
    cmpEq (E := (d0.envAt k g st.data)) (a := .var 24) h24 (add1_toNat (E := (d0.envAt k g st.data)) (a := .var 35) rfl (by omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD0 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inr (.inl ⟨_, leaf0 hb hS hA frameCut_d0 frameCut_sh rfl rfl rfl rfl rfl (by decide) hm hpc
      okD0Sh e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.2.2.1 wRun_stack.2.2.2.2.2.2.2.2.2.1, h23,
        h24, by omega, h26, h28⟩, rfl⟩))
  · exact .done _ (.inr (.inr ⟨_, leaf0 hb hS hA frameCut_d0 frameCut_rn rfl rfl rfl rfl rfl (by decide) hm hpc
      okD0Rn e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.2.2.1 wRun_stack.2.2.2.2.2.2.2.2.2.1, h23,
        h24, h26, h28, h35a, (by omega : (g 35).toNat ≤ R.length)⟩, rfl⟩))
  · -- the next entry
    have h1 : (SBool.not (.cmp .eq .W64 (.var 24) (add64 (.var 35) (.lit 1)))).eval (d0.envAt k g st.data) = true := hc.1
    rw [ev_not, c1, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have h35' : (gOf σScanN (d0.envAt k g st.data) 35).toNat = (g 35).toNat + 1 := add1_toNat (E := (d0.envAt k g st.data)) (a := .var 35) rfl (by omega)
    have e38 : gOf σScanN (d0.envAt k g st.data) 38 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + ((g 35).toNat + 1)) + 24) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 38) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h38]
      exact addr_c (by ring)
    exact .done _ (.inl ⟨_, leaf1 hb hS hA frameCut_d0 frameCut_d0 (j := 38) (n := 8) rfl rfl rfl rfl rfl
      (by decide) hm hpc okD0D0 e17 e18 e38 (by decide) (by omega)
      ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.2.2.2.1 wRun_stack.2.2.2.2.2.2.2.2.2.2.1, h23, h24, h26,
        h28, by omega, by omega, by rw [h35']; exact e38⟩, by omega, rfl, rfl⟩)
  · exact .done _ (.inr (.inl ⟨_, leaf0 hb hS hA frameCut_d0 frameCut_sh rfl rfl rfl rfl rfl (by decide) hm hpc
      okD0Sh2 e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.2.2.2.2 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.1,
        h23, h24, by omega, h26, h28⟩, rfl⟩))
  · exact .done _ (.inr (.inr ⟨_, leaf0 hb hS hA frameCut_d0 frameCut_rn rfl rfl rfl rfl rfl (by decide) hm hpc
      okD0Rn2 e17 e18 ⟨hmg, W, R, rs, ds, keep hm wScan_frame.2.2.2.2.2.2.2.2 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.1,
        h23, h24, h26, h28, by show 2 ≤ (g 24).toNat; omega, by show (g 24).toNat ≤ R.length; omega⟩, rfl⟩))

/-- **The non-descending scan runs** to the run found or the short run. -/
theorem a0_run (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 24).toNat - (g 35).toNat = n →
      At2 k m0 F (Out σ S m0) (Hv m0) a0 (Pq rt σ S m0 a0 (PScan m0 xs eager)) g st →
      Eventually (step1 Host.exe) (fun st' =>
        (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
        (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 xs eager)) g' st' ∧
          g' 23 = g 23)) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    refine Eventually.bind (a0_step hp hS hpre hA) fun s h => ?_
    rcases h with ⟨g', hA', hlt, e24, e23⟩ | h | h
    · exact (ih _ (by rw [e24]; omega) rfl hA').mono fun _ h => h.elim
        (fun ⟨g2, h2, e2⟩ => .inl ⟨g2, h2, e2.trans e23⟩) fun ⟨g2, h2, e2⟩ => .inr ⟨g2, h2, e2.trans e23⟩
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)

/-- **The strictly descending scan runs** to the run found or the short run. -/
theorem d0_run (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 24).toNat - (g 35).toNat = n →
      At2 k m0 F (Out σ S m0) (Hv m0) d0 (Pq rt σ S m0 d0 (PScan m0 xs eager)) g st →
      Eventually (step1 Host.exe) (fun st' =>
        (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
        (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 xs eager)) g' st' ∧
          g' 23 = g 23)) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    refine Eventually.bind (d0_step hp hS hpre hA) fun s h => ?_
    rcases h with ⟨g', hA', hlt, e24, e23⟩ | h | h
    · exact (ih _ (by rw [e24]; omega) rfl hA').mono fun _ h => h.elim
        (fun ⟨g2, h2, e2⟩ => .inl ⟨g2, h2, e2.trans e23⟩) fun ⟨g2, h2, e2⟩ => .inr ⟨g2, h2, e2.trans e23⟩
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)

/-- **From `rn`**, the run found: non-descending, its sorted run; else its reverse. -/
theorem rn_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) rv (Pq rt σ S m0 rv (PRv m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, h14, -, -, -, -, -, -⟩ := id hpre
  obtain ⟨-, -, -, -, -, hmg, W, R, rs, ds, hl, h23, h24, h26, h28, h35a, h35b⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen0 : (W ++ R).length = xs.length := hperm.length_eq
  have hlen := hlen0
  rw [List.length_append] at hlen
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := rn) (r := 1) (j := 18) (n := 8) rfl] at this
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hr0 : (rn.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by rw [← e17]; rfl
  set i := (g 35).toNat with hi
  have keep : ∀ {s : MachineState} {Sy : SState}, Match (rn.envAt k g st.data) Sy s.data → writesWithin Sy (writable rn) = true →
      StackKept Sy = true → Loop m0 xs eager W R rs ds (g 25).toNat s.data.dmem := fun hm hww hsk =>
    ⟨Kit.v_leaf hb hS hA frameCut_rn rfl hm hww hlen0 hv, hperm, hruns, hbot, stackAt_leaf hm hr0 hsk hst hds, hds⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRn ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- non-descending: the sorted run
    have hN : (R.take i).length = i := List.length_take_of_le h35b
    have h33 : (gOf σRnSorted (rn.envAt k g st.data) 33).toNat = 2 * (R.take i).length + 1 := by
      rw [hN]; exact sorted2_toNat (E := (rn.envAt k g st.data)) (x := .var 35) rfl (by omega)
    refine .done _ (.inl ⟨_, leaf0 hb hS hA frameCut_rn frameCut_dp rfl rfl rfl rfl rfl (by decide) hm hpc okRnDp
      e17 e18 ⟨hmg, W, R.take i, R.drop i, rs, ds, ?_, by rw [h33]; exact runOk_sorted _,
        fun h => absurd h (List.ne_nil_of_length_pos (by omega)), h23, h26, by omega⟩, rfl⟩)
    rw [List.take_append_drop]
    exact keep hm (Kit.ww_of_edgeOkF okRnDp).1 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.2.1
  · -- dead: two entries or more
    have h1 : (SBool.cmp .eq .W64 (shr1 (.var 35)) (.lit 0)).eval (rn.envAt k g st.data) = true := hc.1
    rw [cmpEq (E := (rn.envAt k g st.data)) (x := i / 2) (y := 0)
      (shr1_toNat (E := (rn.envAt k g st.data)) (a := .var 35) (i := i) rfl) rfl, decide_eq_true_iff] at h1
    omega
  · -- strictly descending: its reverse
    have e41 : gOf σRv (rn.envAt k g st.data) 41 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + (i - 1))) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) ((rn.envAt k g st.data).vars 5))
        (BinOp.apply .add .W64 ((shl5 (.var 23)).eval (rn.envAt k g st.data)) ((shl5 (.var 35)).eval (rn.envAt k g st.data))) = _
      rw [shl5_eval (E := (rn.envAt k g st.data)) (a := .var 23) h23 (by omega), shl5_eval (E := (rn.envAt k g st.data)) (a := .var 35) (i := i) rfl (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (rn.envAt k g st.data).vars 5 = reg m0 .rdi from e5, ← BitVec.ofNat_add, BitVec.add_assoc]
      exact addr_m32 (by omega)
    have h35r : (gOf σRv (rn.envAt k g st.data) 35).toNat = i := rfl
    have h42 : (gOf σRv (rn.envAt k g st.data) 42).toNat = i / 2 := shr1_toNat (E := (rn.envAt k g st.data)) (a := .var 35) (i := i) rfl
    exact .done _ (.inr ⟨_, leafRv hb hS hA frameCut_rn hm hpc okRnRv e17 e18 (o1 := 32 * W.length) h28 e41
      (by omega) (by omega) (.inl (by omega))
      ⟨hmg, W, R, rs, ds, 0, keep hm (Kit.ww_of_edgeOkF okRnRv).1 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h23,
        h26, h35a, h35b, by omega, by omega, by rw [Nat.add_zero]; exact h28,
        by rw [Nat.sub_zero]; exact e41⟩, rfl⟩)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
