module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Entry

/-!
# `drift::sort`: a run's creation

`hd_step`: from `hd` (`create_run`), the rest `R` not empty:
- the rest shorter than the good run's length: to `sh` (`PSh`), the short run;
- one entry left: the sorted run of it, at the run's depth (`dp`);
- else `find_existing_run` from the rest's first two entries (`f`, `PF`).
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

theorem frameCut_sh : FrameCut sh := ⟨rfl, fun q hq => by simpa [sh, mcut] using hq⟩
theorem frameCut_f : FrameCut f := ⟨rfl, fun q hq => by simpa [f, mcut] using hq⟩
theorem frameCut_dp : FrameCut dp := ⟨rfl, fun q hq => by simpa [dp, mcut] using hq⟩

/-- **The facts at `sh`**, a short run from the rest's first entries: the loop's state, the run's start
(ghost 28) at the rest. -/
def PSh (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ ∃ W R rs ds, Loop m0 xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ 0 < R.length ∧ (g 26).toNat = rs.length ∧
    g 28 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length)

/-- **The facts at `f`**, `find_existing_run` from the rest's first two entries: as at `sh`, the rest
at least two entries and the good run's length. -/
def PF (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ ∃ W R rs ds, Loop m0 xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ 2 ≤ R.length ∧ (g 27).toNat ≤ R.length ∧
    (g 26).toNat = rs.length ∧ g 28 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length)

/-! ## The arithmetic -/

theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; simp

/-- `32 x` of an entry count, by the code's shift. -/
theorem shl5_toNat {x : BitVec 64} (h : x.toNat ≤ 2 ^ 20) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 5)).toNat = 32 * x.toNat := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [Kraken.Labels] {E : Env}

theorem ult_true {a b : Sym} (h : (SBool.cmp .ult .W64 a b).eval E = true) :
    (a.eval E).toNat < (b.eval E).toNat := by
  rw [ev_ult] at h; simpa using h

theorem ult_false {a b : Sym} (h : (SBool.cmp .ult .W64 a b).eval E = false) :
    (b.eval E).toNat ≤ (a.eval E).toNat := by
  rw [ev_ult] at h; simpa using h

/-- `v + 32 scan`, as the code computes it. -/
theorem startR_eval {v : BitVec 64} {W : Nat} (h5 : E.vars 5 = v) (h23 : (E.vars 23).toNat = W)
    (hW : W ≤ 2 ^ 20) : startR.eval E = v + BitVec.ofNat 64 (32 * W) := by
  show BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .shl .W64 (E.vars 23) (BitVec.ofNat 64 5)) = _
  rw [h5, ofNat_of_toNat (shl5_toNat (by omega) : (BinOp.apply .shl .W64 (E.vars 23) (BitVec.ofNat 64 5)).toNat = _), h23]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- A sorted run of `x` entries, encoded. -/
theorem sorted2_toNat {x : Sym} {n : Nat} (h : (x.eval E).toNat = n) (hn : n ≤ 2 ^ 20) :
    ((sorted2 x).eval E).toNat = 2 * n + 1 := by
  show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (x.eval E) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1)).toNat = _
  rw [ofNat_of_toNat h]
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

end

/-! ## `hd` -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `hd`**: a run's creation: the short run (`sh`), one entry (`dp`) or `find_existing_run`
(`f`). -/
theorem hd_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) f (Pq rt σ S m0 f (PF m0 xs eager)) g' st' ∧ g' 23 = g 23)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, h14, -, -, -, -, -, hend⟩ := id hpre
  obtain ⟨-, -, -, -, -, hmg, W, R, rs, ds, hl, h23, h24, hR0, h26⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen0 : (W ++ R).length = xs.length := hperm.length_eq
  have hlen := hlen0
  rw [List.length_append] at hlen
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := hd) (r := 1) (j := 18) (n := 8) rfl] at this
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := hd.envAt k g st.data
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  have hstart : startR.eval E = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) :=
    startR_eval e5 h23 (by omega)
  have keep : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → writesWithin Sy (writable hd) = true →
      StackKept Sy = true → Loop m0 xs eager W R rs ds (g 25).toNat s.data.dmem := fun hm hww hsk =>
    ⟨Kit.v_leaf hb hS hA frameCut_hd rfl hm hww hlen0 hv, hperm, hruns, hbot,
      stackAt_leaf hm hr0 hsk hst hds, hds⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHd ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `find_existing_run`
    have c1 : 2 ≤ (g 24).toNat := ult_false (E := E) (a := .var 24) (b := .lit 2) (by simpa using hc.1)
    have c2 : (g 27).toNat ≤ (g 24).toNat := ult_false (E := E) (a := .var 24) (b := .var 27) (by simpa using hc.2.1)
    rw [h24] at c1 c2
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF okHdF
    have e28 : gOf σF E 28 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) := hstart
    have hreg : RegsOk F σ S m0 f (gOf σF E) := fun r b n hbr => by
      rw [Cut.regions_get] at hbr
      match r, hbr with
      | 0, hbr =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
        show Kit.RegionOk F σ S m0 f 0 (g 17) (F + 8)
        rw [e17]; exact Kit.frame_regionOk (B := f) (by decide) (by decide)
      | 1, hbr =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
        show Kit.RegionOk F σ S m0 f 1 (g 18) 8
        rw [e18]; exact Kit.got_ok hb (B := f) (by decide) (by decide)
      | 2, hbr =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
        rw [e28]
        exact Kit.vwin_regionOk hb (by decide) (by decide) (by decide) (by rw [← hlen]; omega)
      | r + 3, hbr => cases hbr
    refine .done _ (.inr (.inr ⟨_, Kit.next_at hb hS hA frameCut_hd frameCut_f (by decide) hm hpc okHdF hreg
      (fun r r2 _ _ _ _ hne hr hr2 => by simp [f, mcut] at hr hr2; omega) (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨hmg, W, R, rs, ds, keep hm hww wHd_stack.1, h23, h24, c1, c2, h26, e28⟩, rfl⟩))
    simp only [f, mcut, List.mem_singleton] at hq
    subst hq
    show gOf σF E 28 = (f.envAt k (gOf σF E) s.data).base 2 + BitVec.ofInt 64 0
    rw [Kit.base_of (B := f) (r := 2) (j := 28) (n := 64) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  · -- one entry left: its sorted run
    have c1 : (g 24).toNat < 2 := ult_true (E := E) (a := .var 24) (b := .lit 2) (by simpa using hc.1)
    rw [h24] at c1
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF okHdDp
    obtain ⟨hreg, hba⟩ := rs0_regsOk hb (B := dp) (g := gOf σOne E) rfl rfl rfl e17 e18
    have hR1 : R.length = 1 := by omega
    have e33 : (gOf σOne E 33).toNat = 2 * R.length + 1 := sorted2_toNat (x := .var 24) h24 (by omega)
    refine .done _ (.inr (.inl ⟨_, Kit.next_at hb hS hA frameCut_hd frameCut_dp (by decide) hm hpc okHdDp
      hreg hba (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨hmg, W, R, [], rs, ds, by rw [List.append_nil]; exact keep hm hww wHd_stack.2.1,
        by rw [e33]; exact runOk_sorted R, fun h => rfl, h23, h26, by omega⟩, rfl⟩))
  · -- the rest shorter than the good run
    obtain ⟨hww, -⟩ := Kit.ww_of_edgeOkF okHdSh
    obtain ⟨hreg, hba⟩ := rs0_regsOk hb (B := sh) (g := gOf σF E) rfl rfl rfl e17 e18
    exact .done _ (.inl ⟨_, Kit.next_at hb hS hA frameCut_hd frameCut_sh (by decide) hm hpc okHdSh hreg hba
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨hmg, W, R, rs, ds, keep hm hww wHd_stack.2.2, h23, h24, hR0, h26, hstart⟩, rfl⟩)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
