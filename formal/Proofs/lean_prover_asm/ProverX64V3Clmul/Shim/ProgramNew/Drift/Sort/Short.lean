module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Create
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit.Window
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `drift::sort`: a short run

`sh_step`: from `sh`, the rest's first entries as a run shorter than the good run's length. In lazy
mode (the eager byte, R8's low byte, zero) the unsorted run of `min |R| mg` entries, which fits the
scratch (`MgOk`); in eager mode `quicksort` of the first `min |R| 32` entries by its contract
(`QsSpecLe` on at most `32` entries, limit `0`), then the sorted run of them (`q1r_step`). Each ends at the run's depth (`dp`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64 (ult_toNat)
open Kit (Base Hv RegsOk BornApart CallFoot)

set_option Elab.async false

@[expose] public section

theorem frameCut_q1r : FrameCut q1r := ⟨rfl, fun q hq => by simpa [q1r, mcut] using hq⟩

/-- **The facts at `q1r`**, after the eager `quicksort` of the rest's first `|Z|` entries (ghost 34). -/
def PQ1r (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ ∃ W Z R rs ds, Loop m0 xs eager W (Z ++ R) rs ds (g 25).toNat d.dmem ∧
    (g 34).toNat = Z.length ∧ 0 < Z.length ∧ Z.length ≤ 32 ∧ (g 23).toNat = W.length ∧
    (g 26).toNat = rs.length

section
variable [Kraken.Labels] {E : Env}

/-- `min a b`, as the code computes it. -/
theorem min_eval {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (Sym.ite (.not (.cmp .ult .W64 a b)) b a).eval E = BitVec.ofNat 64 (min x y) := by
  show (if !(CmpOp.apply .ult .W64 (a.eval E) (b.eval E)) = true then b.eval E else a.eval E) = _
  rw [ha, hb, ult_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : x < y
  · simp [h, Nat.min_eq_left h.le]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

omit [Kraken.Labels] in
/-- The eager byte, R8's low byte, is zero. -/
theorem eagerB_eq (x : BitVec 64) :
    CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W32 x)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 256 = 0) := by
  simp only [CmpOp.apply, UnOp.apply, Sym.bytesOf, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `q1r`**: the sorted run of the entries `quicksort` sorted. -/
theorem q1r_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) q1r (Pq rt σ S m0 q1r (PQ1r m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, hmg, W, Z, R, rs, ds, hl, h34, hZ0, hZ32, h23, h26⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := q1r) (r := 1) (j := 18) (n := 8) rfl] at this
  let E := q1r.envAt k g st.data
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by rw [← e17]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ1r ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨gOf σQ1r E, ?_, rfl⟩, trivial⟩
  obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF okQ1rDp
  obtain ⟨hreg, hba⟩ := rs0_regsOk hb (B := dp) (g := gOf σQ1r E) rfl rfl rfl e17 e18
  have h33 : (gOf σQ1r E 33).toNat = 2 * Z.length + 1 := by
    refine sorted2_toNat (x := .un .trunc .W32 (.var 34)) ?_ (by omega)
    show (UnOp.apply .trunc .W32 (g 34)).toNat = _
    have ht : (UnOp.apply .trunc .W32 (g 34)).toNat = (g 34).toNat % 2 ^ 32 := by
      simp [UnOp.apply, ext, low, Width.bits]
      omega
    rw [ht, h34]
    omega
  exact Kit.next_at hb hS hA frameCut_q1r frameCut_dp (by decide) hm hpc okQ1rDp hreg hba
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    ⟨hmg, W, Z, R, rs, ds, ⟨Kit.v_leaf hb hS hA frameCut_q1r rfl hm hww hperm.length_eq hv, hperm, hruns, hbot,
      stackAt_leaf hm hr0 wRun_stack.2.2.1 hst hds, hds⟩, by rw [h33]; exact runOk_sorted Z,
      fun h => absurd h (List.ne_nil_of_length_pos hZ0), h23, h26, hZ0⟩

/-- **From `sh`**: the lazy unsorted run, or eager `quicksort` of the first `min |R| 32` entries. -/
theorem sh_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq L : Nat} (hqs : QsSpecLe rt Sq L 32) (hSq : Sq + F ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) q1r (Pq rt σ S m0 q1r (PQ1r m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, hn, -, h14, hms, -, h32, heager, -, hend⟩ := id hpre
  obtain ⟨hdf, hinv, -, -, -, hmg, W, R, rs, ds, hl, h23, h24, hR0, h26, h28⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen0 : (W ++ R).length = xs.length := hperm.length_eq
  have hlen := hlen0
  rw [List.length_append] at hlen
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := sh) (r := 1) (j := 18) (n := 8) rfl] at this
  have e8 : g 8 = reg m0 .r8 := hA.fixed.regs .r8
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have e2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  let E := sh.envAt k g st.data
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by rw [← e17]; rfl
  have e24 : g 24 = BitVec.ofNat 64 R.length := ofNat_of_toNat h24
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSh ⟨trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- lazy: the unsorted run of `min |R| mg` entries
    have hz : (g 8).toNat % 256 = 0 := by
      have h : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W32 (g 8)))
        (BitVec.ofNat 64 0) = true := hc.1
      rw [eagerB_eq] at h; simpa using h
    have he : eager = false := by
      cases eager
      · rfl
      · exact absurd (by rw [← e8]; exact hz) (heager rfl)
    subst he
    set m := min R.length (g 27).toNat with hm_def
    have hmin : minMg.eval E = BitVec.ofNat 64 m :=
      min_eval (E := E) (a := .var 24) (b := .var 27) e24 (ofNat_of_toNat rfl) (by omega) (BitVec.isLt _)
    have h33 : (gOf σLazy E 33).toNat = 2 * (R.take m).length := by
      show (BinOp.apply .add .W64 (minMg.eval E) (minMg.eval E)).toNat = _
      rw [hmin, List.length_take_of_le (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      omega
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF okShDp
    obtain ⟨hreg, hba⟩ := rs0_regsOk hb (B := dp) (g := gOf σLazy E) rfl rfl rfl e17 e18
    have hN : 0 < (R.take m).length := by rw [List.length_take_of_le (by omega)]; have := hmg.1; omega
    refine .done _ (.inl ⟨_, Kit.next_at hb hS hA frameCut_sh frameCut_dp (by decide) hm hpc okShDp hreg hba
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨hmg, W, R.take m, R.drop m, rs, ds, by rw [List.take_append_drop]; exact
        ⟨Kit.v_leaf hb hS hA frameCut_sh rfl hm hww hlen0 hv, hperm, hruns, hbot,
          stackAt_leaf hm hr0 wRun_stack.1 hst hds, hds⟩,
        by rw [h33]; exact runOk_unsorted (by rw [List.length_take_of_le (by omega)]; have := hmg.2; omega),
        fun h => absurd h (List.ne_nil_of_length_pos hN), h23, h26, hN⟩, rfl⟩)
  · -- eager: `quicksort` of the first `min |R| 32` entries
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := wSh_call
    set m := min R.length 32 with hm_def
    have hmin : min32.eval E = BitVec.ofNat 64 m :=
      min_eval (E := E) (a := .var 24) (b := .lit 32) e24 rfl (by omega) (by decide)
    obtain ⟨hww, -⟩ := Kit.ww_of_callOk2 okShQ
    have hrsp := Kit.rsp_at hA frameCut_sh hm r1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hbv : Kit.BornVS m0 sh g := fun r hr => by simp [sh, mcut] at hr
    have hkeep1 := Kit.keeps_leaf hb hS hA frameCut_sh hbv hm hww
    have hinv1 := Kit.inv_leaf hb hS hA frameCut_sh hbv hm hww hinv
    have hv1 := Kit.v_leaf hb hS hA frameCut_sh rfl hm hww hlen0 hv
    have hst1 := stackAt_leaf hm hr0 wRun_stack.2.1 hst hds
    have hZ : (R.take m).length = m := List.length_take_of_le (by omega)
    rw [← List.take_append_drop m R, ← List.append_assoc] at hv1
    have hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) := (hm.regs .rdi _ r2).trans h28
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (R.take m).length := by
      rw [hZ]; exact (hm.regs .rsi _ r3).trans hmin
    have hrdx : reg st1.data .rdx = reg m0 .rdx := (hm.regs .rdx _ r4).trans e3
    have hrcx : reg st1.data .rcx = reg m0 .rcx := (hm.regs .rcx _ r5).trans e2
    have hnw := hb.v_end
    have hw : Kit.Within (reg m0 .rdi + BitVec.ofNat 64 (32 * W.length), 32 * (R.take m).length)
        (reg m0 .rdi, 32 * xs.length) := by
      unfold Kit.Within
      simp only
      rw [toNat_add_ofNat _ _ (by omega), hZ]
      omega
    have hwin : Kit.InVS m0 xs (reg m0 .rdi + BitVec.ofNat 64 (32 * W.length), 32 * (R.take m).length) :=
      .inl hw
    have hscr : Kit.InVS m0 xs (reg m0 .rdx, 32 * (reg m0 .rcx).toNat) := .inr ⟨le_rfl, le_rfl⟩
    have hap : Apart (reg m0 .rdi + BitVec.ofNat 64 (32 * W.length)) (32 * (R.take m).length)
        (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) :=
      Kit.Within.apart hw
        ⟨le_rfl, le_rfl⟩ (List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..))
    have hPc : QsPre rt Sq σ L (R.take m) st1.data := by
      have hZv := (Kit.elems_split (Kit.elems_split hv1).1).2
      rw [off] at hZv
      refine ⟨Kit.callee_rtPre hb hSq hrsp hk01 hkeep1 hinv1, (by call_rule (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf),
        by rw [hrdi]; exact hZv, by rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hZ]; omega)],
        by rw [hZ]; omega, by rw [hrdx, hrcx]; exact fun i hi => hk01 _ (hms i hi),
        by rw [hrcx, hZ]; omega, ?_, .inl ⟨hm.regs .r9 _ r7, ?_⟩, by rw [hrdi]; rw [toNat_add_ofNat _ _ (by omega)]; rw [hZ]; omega⟩
      · rw [show reg st1.data .r8 = 0#64 from hm.regs .r8 _ r6]; simp
      · rw [hrdi, hrdx, hrcx]
        exact Kit.callee_regions hb hrsp hSq
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact (Kit.InVS.ok hb hwin).1
            · exact (Kit.InVS.ok hb hscr).1)
          (List.pairwise_pair.mpr hap)
    refine Eventually.mono (Kit.call_at (Stp := fun _ => False) hb hS hSq hA frameCut_sh frameCut_q1r (by decide)
      rfl hm hrsp hpc (Pc := QsPre rt Sq σ L (R.take m)) (Qc := SortBcPost rt Sq σ (R.take m))
      (fun m1 h => (hqs σ (R.take m) (by rw [hZ]; omega) m1 h).mono fun _ h => .inl h) hPc rfl okShQ
      (G := SlScr st1.data (R.take m).length)
      (fun a h => h.elim (fun h => Kit.InVS.vs hb hwin (by rwa [hrdi] at h))
        fun h => .inr (by rwa [hrdx, hrcx] at h))
      (fun r b n hr hbn => by simp [sh, mcut] at hbn) (fun a ⟨q, hq, _⟩ => by cases hq)
      (fun _ ⟨_, hpost, _, _, hdf2, hh2⟩ => ⟨hpost, hdf2, hh2⟩)
      (rs0_regsOk hb (B := q1r) (g := gOf σQ1 E) rfl rfl rfl e17 e18).1
      (rs0_regsOk hb (B := q1r) (g := gOf σQ1 E) rfl rfl rfl e17 e18).2
      (fun _ _ q hq => by cases hq)
      (Q' := fun g' d => PQ1r m0 xs eager g' d ∧ g' 23 = g 23) ?_)
      fun s' h => h.elim (fun ⟨g', h⟩ => .inr ⟨g', { h with p := ⟨h.p.1, h.p.2.1, h.p.2.2.1, h.p.2.2.2.1,
        h.p.2.2.2.2.1, h.p.2.2.2.2.2.1⟩ }, h.p.2.2.2.2.2.2⟩) False.elim
    intro d2 ⟨ys, hpost, hys, hperm', hdf2, hh2⟩ hkeep2 hso
    have hso' : SameOutside st1.data.dmem d2.dmem
        (CallFoot σ Sq m0 st1.data (reg m0 .rdi + BitVec.ofNat 64 (32 * W.length)) (32 * (R.take m).length)) :=
      hso.mono fun a h => by
        rcases h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · rcases h with h | h
          · exact .inr (.inr (.inl (.inl (by rwa [hrdi] at h))))
          · exact .inr (.inr (.inl (.inr (by rwa [hrdx, hrcx] at h))))
        · exact .inr (.inr (.inr h))
    have hv2 := Kit.window_after hb hSq hrsp
      (by rw [List.append_assoc, List.take_append_drop]; exact hlen0) hv1 hso'
      (by rw [← hrdi]; exact hys) hperm'.length_eq
    refine ⟨⟨hmg, W, ys, R.drop m, rs, ds, ⟨by rw [← List.append_assoc]; exact hv2, ?_, hruns, hbot,
      stackAt_of_eq hst1 (by rw [← hst1.1]; exact hds.length_le) fun o h1 h2 => Kit.frame_after hb hS hSq hrsp
        hk01 (fun a h => Kit.InVS.vs hb hwin h) hso' (by
          have hF : F = 784 := rfl
          have hst := hb.stack
          unfold Kit.FrameByte
          rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
            ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
          omega), hds⟩, ?_, ?_, ?_, h23, h26⟩, rfl⟩
    · exact ((hperm'.append_right (R.drop m)).append_left W).trans
        (by rw [List.take_append_drop]; exact hperm : (W ++ (R.take m ++ R.drop m)).Perm xs)
    · show (min32.eval E).toNat = ys.length
      rw [hmin, hperm'.length_eq, hZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [hperm'.length_eq, hZ]; omega
    · rw [hperm'.length_eq, hZ]; omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
