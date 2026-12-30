module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs.Walks
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Contract
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Err
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
import Mathlib.Tactic.IntervalCases
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64), to the puts: the entry

The handler's path to its loop is a `PutKit` piece (`ObsKit.X`) over the cell `t = fp + value`,
the hint's fields its ghosts `60` to `63` (`fs`). From the entry (`ObsKit.entry_at`):

- `t < MAX_CELLS`: the own test (`own1`), the cell `t` in ghost 33;
- `t ≥ MAX_CELLS`: `ExecError::new` (`OutOfMemory`), then the error exit 9593, the error's first
  12 bytes in RAX and EBX (`entry_run`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt wordAt_lt niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre ExOk)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (OPre EntryShape)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Prover

@[expose] public section

/-- **The hint's fields**: `value` (`4`, ghost 60), `base` (`8`, 61), `len` (`12`, 62), each a
`u32`. -/
def fs (value base len : Nat) : List (Nat × Nat × Nat) := [(4, 4, value), (8, 4, base), (12, 4, len)]

/-- **The piece**: the handler's context, the cell `fp + value`, the hint's fields. -/
def X (c : HCtx) (value : Nat) (base len : Nat) : PCtx :=
  ObsKit.X c (c.fp + value) (fs value base len)

end

public section

/-- **The entry is an entry cut** of `ObsKit`'s shape. -/
theorem entry_shape (value base len : Nat) :
    EntryShape entry 16 (fs value base len) [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [Kraken.Labels] {env : Env}

/-- **The cell `fp + value`**, both `u32`s. -/
theorem cellT_eval {fp v : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp)
    (h60 : env.vars 60 = BitVec.ofNat 64 v) (hfp : fp < 2 ^ 32) (hv : v < 2 ^ 32) :
    cellT.eval env = BitVec.ofNat 64 (fp + v) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 v) 0 4 = BitVec.ofNat 64 v := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show v < 2 ^ (8 * 4) by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, h55, h60, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, hb]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value base len : Nat}

/-- The piece's frame ranges: the handler's writes. -/
abbrev fr : List (Nat × Nat) := fwRs

omit [Host] in
theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide +kernel

omit [Host] in
theorem limErr_ok : ∀ q ∈ limErr, q.1 = 0 ∧ q.2.2 ≤ 2808 := by decide +kernel

omit [Host] in
/-- The handler's paths' dirty ranges are its writes. -/
theorem dirty_ok : ObsKit.DirtyIn dirtyRs fwRs = true := by decide +kernel

omit [Host] in
theorem exit_dirty : ObsKit.DirtyIn exitErr.dirty fwRs = true := dirty_ok

/-- The numbers the entry tests: `fp` and `value`, `u32`s. -/
theorem nums (H : OPre c 16 (fs value base len)) : c.fp < 2 ^ 32 ∧ value < 2 ^ 32 := by
  refine ⟨H.locals.fpLt, ?_⟩
  have := wordAt_lt (H.fields _ List.mem_cons_self).1
  simpa using this

/-- **The copy's facts** from the handler's, the cell below `MAX_CELLS`. -/
theorem lpre (H : OPre c 16 (fs value base len)) (ht : c.fp + value < maxCells) :
    LPre (X c value base len) fr [] where
  toHFrame := H.toHFrame
  ex := ObsKit.X_exOk
  tlt := by simp only [X, ObsKit.X, maxCells] at ht ⊢; omega
  frIn := PutKit.frIn_of H.toHFrame fr_ok
  osOk := by simp

/-- The entry's regions are data memory at the entry. -/
theorem entry_mapped (H : OPre c 16 (fs value base len)) {g : Nat → BitVec 64}
    (hg : Gh (X c value base len) g) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.envAt k g d).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hr i hi
  have hreg := PutKit.regions_eq (k := k) (B := entry) (rest := [(50, 16)]) rfl hg (d := d)
  rw [hreg] at hr
  simp only [List.map_cons, List.map_nil] at hr
  rw [(ObsKit.ogh hg).q] at hr
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr).1
  interval_cases r <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl⟩ := hr
  · exact H.frame.mapped i hi
  · exact H.on.held.mapped (c.sa, segBytes) List.mem_cons_self i hi
  · exact H.hint.mapped i (by have := H.nLe; omega)

/-- **From the entry**: the cell `fp + value` below `MAX_CELLS`, the own test (`own1`) with the
entry's machine; past it, `ExecError::new` and the error exit 9593 (`OutOfMemory`), the error's
first 12 bytes in RAX and EBX; or a stop entry in the call; `1 ≤ len ≤ 3` refutes the panic. -/
theorem entry_run (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : OPre c 16 (fs value base len)) (hlen : 1 ≤ len ∧ len ≤ 3) :
    Eventually ρ.tr (fun st ↦
      (maxCells ≤ c.fp + value ∧ st.pc = Host.addrOf (k + 9593) ∧
        ErrOut c (fw c) PutEach.kept c.s (ErrStored c FrameAddress.outOfMemoryTag) st.data ∧
        PutEach.ErrRegs9593 c st.data) ∨
      (c.fp + value < maxCells ∧
        AtP k (X c value base len) own1 (PF (X c value base len) fr c.s fun _ ↦ True) st) ∨
      ρ.Stp st) ⟨c.m0, Host.addrOf (k + 843)⟩ := by
  set gE' := PutKit.gE (X c value base len)
  have hA : At2 k c.m0 8 (Out c) NoH entry (ObsKit.PE c (c.fp + value) (fs value base len) fr) gE'
      ⟨c.m0, Host.addrOf (k + 843)⟩ :=
    ObsKit.entry_at (k := k) H (by simp) (entry_shape value base len)
  obtain ⟨hg, -, -⟩ := hA.p
  have ho := ObsKit.ogh hg
  obtain ⟨hfp, hv⟩ := nums H
  have h60 : gE' 60 = BitVec.ofNat 64 value := ho.field 0 (by simp [fs])
  have hlt : (SBool.cmp .ult .W64 cellT (.lit 268435456)).eval (entry.envAt k gE' c.m0) =
      decide (c.fp + value < 268435456) :=
    CellsKit.cellLt_eval (cellT_eval ho.fp h60 hfp hv) (by omega)
  refine hp.walk hA (On.hintC hg ho.q hp rfl (by decide) _) wEntry ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- `len - 1 < 3`: no panic.
    have hc := hl.2.1.1
    have hw : gE' 62 = BitVec.ofNat 64 len := ho.field 2 (by simp [fs])
    change (!CmpOp.apply .ult .W32 (BinOp.apply .sub .W32 (Sym.bytesOf (gE' 62) 0 4) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = true at hc
    rw [hw] at hc
    have h3 : len = 1 ∨ len = 2 ∨ len = 3 := by omega
    rcases h3 with h3 | h3 | h3 <;> rw [h3] at hc <;> exact absurd hc (by decide)
  all_goals obtain ⟨hm, hcd, hpc⟩ := hl
  all_goals
    simp only [CondsOk, AllOf, hlt, decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- `t < MAX_CELLS`: the own test.
    have ht : c.fp + value < maxCells := hcd.1
    have hg' : Gh (X c value base len) (gOf σT (entry.envAt k gE' c.m0)) := by
      refine PutKit.Gh.of_eq hg (fun j _ ↦ ?_) ObsKit.X_exOk
      by_cases hj : j = 33
      · subst hj
        show (rg wEntry.S1 .rbx).eval _ = gE' 33
        rw [ok_entry_rbx, cellT_eval ho.fp h60 hfp hv]
        exact hg.t.symm
      · have hj' : (j == 33) = false := by simpa using hj
        have e : sv σT j = .var j := by simp [sv, σT, List.lookup, hj']
        show (sv σT j).eval _ = gE' j
        rw [e]
        rfl
    exact .done _ (.inr (.inl ⟨ht, _, PutKit.frame_leaf (lpre H ht) (A := entry) (B := own1)
      (restA := [(50, 16)]) rfl rfl hA (P' := PF (X c value base len) fr c.s fun _ ↦ True) id rfl
      (σ := σT) (lim := []) (p := 2) ok_entryOwn.1 (by rw [List.append_nil]; exact ok_entryOwn.2)
      (fun q hq ↦ by cases hq) hg' hm hpc (fresh2_none (by decide))
      (fun q hq ↦ by simp [own1, mkCut] at hq) (fun q hq ↦ by simp [own1, mkCut] at hq) id⟩))
  · -- `t ≥ MAX_CELLS`: `ExecError::new`, then the error exit 9593.
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := ok_entryErr
    refine (ObsKit.err_leaf hp.ok hp.full hp.hin (X := X c value base len) (fr := fr) (B := afterErr)
      (restA := [(50, 16)]) (tag := 6) hE H.toPieceCore (PutKit.frIn_of H.toHFrame fr_ok)
      rfl rfl rfl hA (entry_mapped H hg) hA.p rfl hm hpc rfl hok hlim limErr_ok hcov hrsp hrdi
      hrcx hrsi ho.prog ok_entryErr_tag (by decide) (by decide) rfl rfl rfl).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine hp.walk h2 (obs_cut hp h2.p) wAfterErr ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm3, -, hpc3⟩ := hl
        obtain ⟨hB, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr) (E := exitErr) H.toHFrame h2 hm3 hpc3 ok_afterErr.1
          ok_afterErr.2 rfl rfl rfl rfl rfl exit_dirty
        have h0 : (exitErr.envAt k (gOf [] (afterErr.envAt k (gC [] [] errRes (entry.envAt k gE' c.m0) st2.data) st2.data)) st3.data).regions[0]? =
            some (c.R - 8#64, FrameAddress.frameBytes + 8) := by
          rw [PutKit.regions_rs (k := k) (B := exitErr) (rest := []) rfl]
          exact congrArg (fun x ↦ some (x, 2808)) hB.p.1
        have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide)
          rfl rfl
        exact .done _ (.inl ⟨by simpa [maxCells] using hcd.1, hpc3, hEo, hR⟩)
      · obtain ⟨-, hc, -⟩ := hl
        have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
            (afterErr.envAt k (gC [] [] errRes (entry.envAt k gE' c.m0) st2.data) st2.data) = false := hc.1
        rw [niche_ne h2.p.2.2.1] at h0
        exact absurd h0 (by decide)
    · exact .done _ (.inr (.inr h2))

end

#guard_axioms entry_run

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs
