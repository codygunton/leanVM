module

public import ProverX64V3Clmul.Execute.ExecOnce.Glue0
public import ProverAsm.Model.Shim.Basic
public import ProverX64V3Clmul.Hints.Words

/-!
# `execute_once` (x86-64): part P0's steps

From each cut of part P0, the run reaches the next cut with its facts (`Facts0`), or a stop:

- `entry_step`: `errNew` (`OutOfMemory`), `ok` (fewer than two streams) or `headI` at `i = 1`;
- `headI_step`: `headJ` at `j = 0`; the `slice_index_fail` leaf (2790) is dead (`i < n`);
- `headJ_step`, `cmp_step`: `ok` (no stream given twice), `headI` at `i + 1`, `headJ` at `j + 1`,
  `bcmp`'s return at `cmp`, `format_inner`'s at `fmt` (a name given twice), or a stop;
- `fmt_step`: `errNew` (`Witness`); `errNew_step`: `ExecError::new`'s return at `errRet`, or a stop;
- `errRet_step`: the return's cut `ret`, the result holding the error;
- `ret_step`: the return, as the contract asks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : Call}

/-- The entry's test `main_frame > 268435455`, as the walk forms it. -/
@[expose] def mfBig : SBool :=
  (SBool.cmp .ult .W64 (.load 2 120 4) (.lit 268435455)).not.and
    (SBool.cmp .eq .W64 (.load 2 120 4) (.lit 268435455)).not

/-- The entry's test `len < 2`. -/
@[expose] def lenSmall : SBool := SBool.cmp .ult .W64 (.var 2) (.lit 2)

/-- At cut `B` with facts `P`, ghosts `g`. -/
abbrev AtC (k : Nat) (c : Call) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize c.fr.Out (heap c) B P g st

omit [Host] in
/-- `16 x + 2 (16 x)`, as the code forms `48 x`. -/
theorem off48 (x : BitVec 64) : x <<< 4 + (x <<< 4) * 2#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [show ∀ x : Nat, x * 2 ^ 4 + x * 2 ^ 4 * 2 = 48 * x from fun x => by omega]

/-- `48 v` as the code forms it, evaluated. -/
theorem eval_off48 (v : Sym) (env : Env) :
    (Sym.bin .add .W64 (.bin .shl .W64 v (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 v (.lit 4))
      (.lit 2))).eval env = BitVec.ofNat 64 (48 * (v.eval env).toNat) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  exact off48 _

omit [Host] in
theorem edgeOk2_within {σ : List (Nat × Sym)} {A0 B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A0 B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Host] in
/-- `y` is not `x + 1` when `1 ≤ y < x`. -/
theorem ne_add_one {w : Nat} {x y : BitVec w} (h1 : 1 ≤ y.toNat) (h2 : y.toNat < x.toNat) :
    y ≠ x + 1#w := by
  intro h
  have hx := x.isLt
  rcases Nat.lt_or_ge (x.toNat + 1) (2 ^ w) with hlt | hge
  · have : y.toNat = x.toNat + 1 := by
      rw [h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]
    omega
  · have hM : x.toNat + 1 = 2 ^ w := by omega
    have : y.toNat = 0 := by
      rw [h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, hM, Nat.mod_self]
    omega

/-- **The entry's step**: `errNew` (`OutOfMemory`), `ok`, or `headI` at `i = 1`. -/
theorem entry_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c entry (Pe c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c errNew (PE c) g' st') ∨
      (∃ g', AtC k c ok (POk c) g' st') ∨
      ∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = 1) st := by
  have hd : st.data = c.m0 := hA.p
  obtain ⟨hok0, hok1, hok2⟩ := ok_ent
  obtain ⟨hcv0, hcv1, hcv2, hw0, hw1, hw2⟩ := cov_ent
  set E := entry.envAt k g st.data with hE
  have hfx := hA.fixed
  have hmem : E.mem0 = c.m0.dmem := by rw [← hd]; rfl
  have hprog : E.base 2 = c.prog := by
    rw [Env.base_eq (show E.regions[2]? = some (g Reg64.rsi.idx, 216) from rfl)]
    exact hfx.regs .rsi
  have hmf : E.load 2 120 4 = BitVec.ofNat 64 c.mf := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hprog, hmem, he.mf.2]
  have hmf32 : c.mf < 2 ^ 32 := by
    have := ProverAsm.Runtime.wordOf_lt_pow c.m0.dmem (c.prog + 120#64) 4
    rw [he.mf.2] at this
    simpa using this
  have hbig : mfBig.eval E = decide (maxCells ≤ c.mf) := by
    have hlt : (BitVec.ofNat 64 c.mf).toNat = c.mf := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hult : (BitVec.ofNat 64 c.mf).ult (BitVec.ofNat 64 268435455) = decide (c.mf < 268435455) := by
      simp only [BitVec.ult, hlt, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have heq : (BitVec.ofNat 64 c.mf == BitVec.ofNat 64 268435455) = decide (c.mf = 268435455) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, hlt,
        BitVec.toNat_ofNat]
    simp only [mfBig, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hmf, hult, heq, maxCells]
    rcases Nat.lt_or_ge c.mf 268435456 with h | h
    · rcases (by omega : c.mf < 268435455 ∨ c.mf = 268435455) with h1 | h1
      · simp [h1, show ¬ 268435456 ≤ c.mf by omega]
      · simp [h1]
    · simp [show ¬ c.mf < 268435455 by omega, show c.mf ≠ 268435455 by omega, h]
  have hrcx : (reg c.m0 .rcx).toNat = c.n := he.len
  have hsmall : lenSmall.eval E = decide (c.n < 2) := by
    simp only [lenSmall, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [show E.vars 2 = reg c.m0 .rcx from hfx.regs .rcx]
    simp only [BitVec.ult, BitVec.toNat_ofNat, hrcx]
    rfl
  have hrt0 : c.fr.RtNow c.σ [] st.data := hd ▸ he.ok.rtNow
  have hdf : E.df = false := by rw [hE, ← he.df, ← hd]; rfl
  refine At2.walk hp hA wEnt ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `main_frame ≥ MAX_CELLS`: the fault `OutOfMemory`
    have hc0 : mfBig.eval E = true := hc.1
    rw [hbig] at hc0
    have hrt1 := rtNow_leaf hA hrt0 hm hw0 (frame_writes he rfl hA hrt0)
    have hpc' : st'.pc = Host.addrOf (k + errNew.i) := hpc
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hok0 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (fun _ _ => rfl) hcv0 fun _ h => h)
      ⟨hm.df.trans hdf, c.σ, [], hrt1, .inl ⟨rfl, of_decide_eq_true hc0, rfl⟩⟩⟩)
  · -- fewer than two streams: none given twice
    have hc0 : lenSmall.eval E = true := hc.1
    have hc1 : mfBig.eval E = false := hc.2.1
    rw [hsmall] at hc0
    rw [hbig] at hc1
    have hn2 := of_decide_eq_true hc0
    have hrt1 := rtNow_leaf hA hrt0 hm hw1 (frame_writes he rfl hA hrt0)
    have hpc' : st'.pc = Host.addrOf (k + ok.i) := hpc
    refine .done _ (.inr (.inl ⟨_, At2.next hA hm hpc' hok1 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (fun _ _ => rfl) hcv1 fun _ h => h)
      ⟨hm.df.trans hdf, hrt1, by have := of_decide_eq_false hc1; simp only [maxCells] at this ⊢; omega,
        ?_⟩⟩))
    rintro ⟨i, hi, j, hj, -⟩
    omega
  · -- on to stream `i = 1`
    have hc0 : lenSmall.eval E = false := hc.1
    have hc1 : mfBig.eval E = false := hc.2.1
    rw [hsmall] at hc0
    rw [hbig] at hc1
    have hn2 : 2 ≤ c.n := by have := of_decide_eq_false hc0; omega
    have hrt1 := rtNow_leaf hA hrt0 hm hw2 (frame_writes he rfl hA hrt0)
    have hpc' : st'.pc = Host.addrOf (k + headI.i) := hpc
    have h23 : gOf (σMf ++ σI1) E 23 = 1#64 := rfl
    have h23n : (gOf (σMf ++ σI1) E 23).toNat = 1 := by rw [h23]; rfl
    have h24 : gOf (σMf ++ σI1) E 24 = 48#64 := rfl
    have hwit : E.vars Reg64.rdx.idx = c.wit := hfx.regs .rdx
    have h25 : gOf (σMf ++ σI1) E 25 = c.entryAt 1 := by
      show (Sym.bin .add .W64 (.var Reg64.rdx.idx) _).eval E = _
      rw [Sym.eval, eval_off48]
      simp only [BinOp.apply, low_W64, ext_W64, Sym.eval, hwit, Call.entryAt]
      rfl
    have hfr : Fresh2 c.m0 st'.data c.fr.Out headI (gOf (σMf ++ σI1) E) 10 := by
      refine fresh_win he (B := headI) (g' := gOf (σMf ++ σI1) E) (p := 10) rfl (fun j hj => ?_) rfl le_rfl (hfx.base_eq.trans rfl)
        (hfx.regs .rdi) (hfx.regs .r9) (fun r hr b n hb => ?_) (hA.kept.trans (hm.kept_ro hA.wf))
      · show j ∈ baseRo ++ [10]
        rcases hj with hj | hj
        · exact List.mem_append_left _ hj
        · obtain ⟨h1, h2⟩ := hj
          obtain rfl : j = 10 := by simp [headI, baseRs, winRs] at h2; omega
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · rw [Cut.regions_get] at hb
        rcases Nat.lt_or_ge r 11 with h | h
        · obtain rfl : r = 10 := by omega
          simp only [headI, baseRs, winRs, List.cons_append, List.nil_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact ⟨1, by omega, h25, rfl⟩
        · rw [List.getElem?_eq_none (by simp [headI, baseRs, winRs]; omega)] at hb
          cases hb
    have hal : ∀ q ∈ headI.aliases, q.1.eval (headI.envAt k (gOf (σMf ++ σI1) E) st'.data) =
        (headI.envAt k (gOf (σMf ++ σI1) E) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      simp only [headI, iAlias, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (show (headI.envAt k (gOf (σMf ++ σI1) E) st'.data).regions[10]? =
        some (gOf (σMf ++ σI1) E 25, 48) from rfl), h25]
      show (Sym.bin .add .W64 (.var Reg64.rdx.idx) iOff).eval
        (headI.envAt k (gOf (σMf ++ σI1) E) st'.data) = _
      rw [Sym.eval, iOff, eval_off48]
      simp only [BinOp.apply, low_W64, ext_W64, Sym.eval, Call.entryAt]
      rw [show (headI.envAt k (gOf (σMf ++ σI1) E) st'.data).vars 23 = gOf (σMf ++ σI1) E 23 from rfl,
        show (headI.envAt k (gOf (σMf ++ σI1) E) st'.data).vars Reg64.rdx.idx = c.wit from hwit,
        h23n]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hPI : PI c (gOf (σMf ++ σI1) E) st'.data :=
      ⟨hm.df.trans hdf, hrt1, by have := of_decide_eq_false hc1; simp only [maxCells] at this ⊢; omega,
        by rw [h23n], by rw [h23n]; exact hn2, by rw [h24, h23n], by rw [h25, h23n],
        fun i hi ⟨j, hj, _⟩ => by rw [h23n] at hi; omega⟩
    exact .done _ (.inr (.inr ⟨_, At2.next hA hm hpc' hok2 hfr hal (fun q hq => by cases hq)
      (covered_cov (fun _ _ => rfl) hcv2 fun _ h => h) hPI, h23n⟩))


/-- **`headI`'s step**: `headJ` at `j = 0`; `slice_index_fail` is dead. -/
theorem headI_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c headI (PI c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧
      (g' 26).toNat = 0) st := by
  have hI : PI c g st.data := hA.p
  have hok1 := ok_headI
  have hfx := hA.fixed
  have hwit : g Reg64.rdx.idx = c.wit := hfx.regs .rdx
  refine At2.walk hp hA wHeadI ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `i = len + 1`: `slice_index_fail`, dead (`i < len`)
    exfalso
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq] at hc1
    have hrcx : g 2 = reg c.m0 .rcx := hfx.regs .rcx
    exact ne_add_one (x := reg c.m0 .rcx) (y := g 23) hI.ge (by rw [he.len]; exact hI.lt)
      (by rw [← hrcx]; exact hc1)
  · -- on to stream `j = 0`
    set E := headI.envAt k g st.data with hE
    have hm : Match E wHeadI.S1 st'.data := hm
    have hpc' : st'.pc = Host.addrOf (k + headJ.i) := hpc
    have hi := hI.lt
    have h23 : gOf σJ0 E 23 = g 23 := rfl
    have h24 : gOf σJ0 E 24 = g 24 := rfl
    have h25 : gOf σJ0 E 25 = g 25 := rfl
    have h26 : gOf σJ0 E 26 = 0#64 := rfl
    have h27 : gOf σJ0 E 27 = c.entryAt 0 := by
      show (Sym.bin .add .W64 (.var Reg64.rdx.idx) (.lit 0)).eval E = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Call.entryAt]
      rw [show E.vars Reg64.rdx.idx = c.wit from hwit]
    have hlen : E.load 10 16 8 = BitVec.ofNat 64 (c.nm (g 23).toNat).utf8ByteSize := by
      have hb10 : E.base 10 = c.entryAt (g 23).toNat := by
        rw [Env.base_eq (show E.regions[10]? = some (g 25, 48) from rfl), hI.g25]
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb10]
      have harea := (he.wit _ hi).1
      have hsame : ∀ t < 8, st.data.dmem.get? (c.entryAt (g 23).toNat + BitVec.ofNat 64 16 +
          BitVec.ofNat 64 t) = c.m0.dmem.get? (c.entryAt (g 23).toNat + BitVec.ofNat 64 16 +
          BitVec.ofNat 64 t) := fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact area_same he (more := winRs 25) rfl rfl hA harea (by omega)
      rw [show E.mem0 = st.data.dmem from rfl, wordOf_congr hsame]
      obtain ⟨_, -, hw, -⟩ := (he.names _ hi).1
      rw [show c.entryAt (g 23).toNat + BitVec.ofNat 64 16 = c.entryAt (g 23).toNat + 8#64 + 8#64 by
        rw [BitVec.add_assoc]; rfl, hw.2]
      simp only [Call.nm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have h28 : gOf σJ0 E 28 = BitVec.ofNat 64 (c.nm (g 23).toNat).utf8ByteSize := hlen
    have hrt1 := rtNow_leaf hA hI.rt hm (edgeOk2_within hok1) (frame_writes he rfl hA hI.rt)
    have hfr : Fresh2 c.m0 st'.data c.fr.Out headJ (gOf σJ0 E) 11 := by
      refine fresh_win he (B := headJ) (g' := gOf σJ0 E) (p := 11) rfl (fun j hj => ?_) rfl (by decide) (hfx.base_eq.trans rfl)
        (hfx.regs .rdi) (hfx.regs .r9) (fun r hr b n hb => ?_) (hA.kept.trans (hm.kept_ro hA.wf))
      · show j ∈ baseRo ++ [10, 11]
        rcases hj with hj | ⟨h1, h2⟩
        · exact List.mem_append_left _ hj
        · have h2' : j < 12 := by simpa [headJ, baseRs, winRs] using h2
          rcases (by omega : j = 10 ∨ j = 11) with rfl | rfl <;> simp
      · rw [Cut.regions_get] at hb
        rcases Nat.lt_or_ge r 12 with h | h
        · obtain rfl : r = 11 := by omega
          simp only [headJ, baseRs, winRs, List.cons_append, List.nil_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact ⟨0, by omega, h27, rfl⟩
        · rw [List.getElem?_eq_none (by simp [headJ, baseRs, winRs]; omega)] at hb
          cases hb
    have hal : ∀ q ∈ headJ.aliases, q.1.eval (headJ.envAt k (gOf σJ0 E) st'.data) =
        (headJ.envAt k (gOf σJ0 E) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      simp [headJ, iAlias] at hq
      rcases hq with rfl | rfl
      · rw [Env.base_eq (show (headJ.envAt k (gOf σJ0 E) st'.data).regions[10]? =
          some (gOf σJ0 E 25, 48) from rfl), h25, hI.g25]
        show (Sym.bin .add .W64 (.var Reg64.rdx.idx) iOff).eval
          (headJ.envAt k (gOf σJ0 E) st'.data) = _
        rw [Sym.eval, iOff, eval_off48]
        simp only [BinOp.apply, low_W64, ext_W64, Sym.eval, Call.entryAt]
        rw [show (headJ.envAt k (gOf σJ0 E) st'.data).vars 23 = g 23 from rfl,
          show (headJ.envAt k (gOf σJ0 E) st'.data).vars Reg64.rdx.idx = c.wit from hwit]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · rw [Env.base_eq (show (headJ.envAt k (gOf σJ0 E) st'.data).regions[11]? =
          some (gOf σJ0 E 27, 48) from rfl), h27]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Call.entryAt]
        rw [show (headJ.envAt k (gOf σJ0 E) st'.data).vars 26 = 0#64 from h26,
          show (headJ.envAt k (gOf σJ0 E) st'.data).vars Reg64.rdx.idx = c.wit from hwit]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact (BitVec.add_zero _).symm
    have hPJ : PJ c (gOf σJ0 E) st'.data :=
      { df := hm.df.trans hI.df, rt := hrt1, mf := hI.mf, ge := hI.ge, lt := hI.lt, g24 := hI.g24,
        g25 := hI.g25, none := hI.none
        j48 := by rw [h26]; rfl
        jlt := by rw [h26, h23]; have := hI.ge; show 0 < _; omega
        g27 := by rw [h27, h26]; rfl
        g28 := by rw [h28, h23]
        below := fun j hj => by rw [h26] at hj; exact absurd hj (by simp) }
    exact .done _ ⟨_, At2.next hA hm hpc' hok1 hfr hal (fun q hq => by cases hq)
      (frame_cov (c := c) (g := g) (g' := gOf σJ0 E) rfl rfl rfl rfl rfl) hPJ, h23, by rw [h26]; rfl⟩


/-- **The aliases of a cut with both windows** (`headJ`, `cmp`): entry `i`'s and entry `j`'s
bases. -/
theorem hal_IJ {B : Cut2} (hal : B.aliases = headJ.aliases)
    (hrs : B.rs = baseRs ++ winRs 25 ++ winRs 27) {g' : Nat → BitVec 64} {d : MachineData}
    (hw : g' Reg64.rdx.idx = c.wit) (h25 : g' 25 = c.entryAt (g' 23).toNat)
    (h27 : g' 27 = c.entryAt ((g' 26).toNat / 48)) (h48 : (g' 26).toNat % 48 = 0) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) =
      (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal] at hq
  simp [headJ, iAlias] at hq
  have hr : ∀ r, (B.envAt k g' d).regions[r]? = (B.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    fun r => Cut.regions_get _ _ _
  rcases hq with rfl | rfl
  · rw [Env.base_eq (show (B.envAt k g' d).regions[10]? = some (g' 25, 48) by rw [hr, hrs]; rfl),
      h25]
    show (Sym.bin .add .W64 (.var Reg64.rdx.idx) iOff).eval (B.envAt k g' d) = _
    rw [Sym.eval, iOff, eval_off48]
    simp only [BinOp.apply, low_W64, ext_W64, Sym.eval, Call.entryAt]
    rw [show (B.envAt k g' d).vars 23 = g' 23 from rfl,
      show (B.envAt k g' d).vars Reg64.rdx.idx = c.wit from hw,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [Env.base_eq (show (B.envAt k g' d).regions[11]? = some (g' 27, 48) by rw [hr, hrs]; rfl),
      h27]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Call.entryAt]
    rw [show (B.envAt k g' d).vars 26 = g' 26 from rfl,
      show (B.envAt k g' d).vars Reg64.rdx.idx = c.wit from hw,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have := (g' 26).isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The loops' leaves back to a cut

From `headJ` and from `cmp` (after `bcmp`), when stream `j`'s name is not stream `i`'s: on to
`j + 1` (`to_headJ`), to `i + 1` (`to_headI`), or, at the last stream, no name given twice
(`to_ok`). -/

/-- `i`'s name is no earlier stream's when `j = i - 1` is the last compared. -/
theorem not_twice {g : Nat → BitVec 64} {d : MachineData} (hJ : PJ c g d)
    (hne : c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat)
    (hlast : (g 26).toNat + 48 = 48 * (g 23).toNat) : ¬ c.Twice (g 23).toNat := by
  rintro ⟨j, hj, hjeq⟩
  have heq : c.nm j = c.nm (g 23).toNat := by
    simp only [Call.nm, List.getD_eq_getElem?_getD, hjeq]
  rcases Nat.lt_or_ge j ((g 26).toNat / 48) with h | h
  · exact hJ.below j h heq
  · have hj48 := hJ.j48
    obtain rfl : j = (g 26).toNat / 48 := by omega
    exact hne heq

/-- No stream below `i + 1` is given twice. -/
theorem none_succ {g : Nat → BitVec 64} {d : MachineData} (hJ : PJ c g d)
    (hne : c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat)
    (hlast : (g 26).toNat + 48 = 48 * (g 23).toNat) : c.NoTwiceBelow ((g 23).toNat + 1) :=
  fun i' hi' => by
    rcases Nat.lt_or_ge i' (g 23).toNat with h | h
    · exact hJ.none i' h
    · obtain rfl : i' = (g 23).toNat := by omega
      exact not_twice hJ hne hlast

/-- `48 n` bytes of entries: `48 n < 2^64 + 1`. -/
theorem Entry.n48 (he : Entry c) : 48 * c.n ≤ 2 ^ 64 := by
  have := he.witNw
  unfold NoWrap at this
  omega

/-- The comparisons of a leaf from `headJ` or `cmp`, as numbers. -/
theorem eq_i1 {g : Nat → BitVec 64} {d : MachineData} (he : Entry c) (hJ : PJ c g d)
    (h2 : g 2 = reg c.m0 .rcx) : g 23 + 1#64 = g 2 ↔ (g 23).toNat + 1 = c.n := by
  have hi := hJ.lt
  have hn := he.n48
  rw [← BitVec.toNat_inj, BitVec.toNat_add, h2, he.len, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt (by omega)]

theorem eq_j48 {g : Nat → BitVec 64} {d : MachineData} (he : Entry c) (hJ : PJ c g d) :
    g 24 = 48#64 + g 26 ↔ (g 26).toNat + 48 = 48 * (g 23).toNat := by
  have hi := hJ.lt
  have hn := he.n48
  have hjl := hJ.jlt
  rw [hJ.g24, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 48) (by decide), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **To `ok`**: the last stream compared, no name given twice. -/
theorem to_ok (he : Entry c) {A : Cut2} (hrsA : A.rs = baseRs ++ winRs 25 ++ winRs 27)
    (hdA : A.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtC k c A P g st) (hJ : PJ c g st.data)
    (hne : c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + ok.i))
    (hok : edgeOk2 [] A ok 10 S lim0 = true) (hc1 : g 23 + 1#64 = g 2)
    (hc2 : g 24 = 48#64 + g 26) : AtC k c ok (POk c) (gOf [] (A.envAt k g st.data)) st' := by
  have hn := (eq_i1 he hJ (show g 2 = reg c.m0 .rcx from hA.fixed.regs .rcx)).1 hc1
  have hl := (eq_j48 he hJ).1 hc2
  refine At2.next hA hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (frame_cov (B := ok) (g := g) (g' := gOf [] (A.envAt k g st.data)) (mA := winRs 25 ++ winRs 27)
      (mB := []) (by rw [hrsA, List.append_assoc]) rfl hdA rfl rfl)
    ⟨hm.df.trans hJ.df, rtNow_leaf hA hJ.rt hm (edgeOk2_within hok)
      (frame_writes he (by rw [hrsA, List.append_assoc]) hA hJ.rt), hJ.mf, ?_⟩
  rintro ⟨i', hi', htw⟩
  have := none_succ hJ hne hl i' (by omega)
  exact this htw

/-- **To `headI` at `i + 1`**. -/
theorem to_headI (he : Entry c) {A : Cut2} (hrsA : A.rs = baseRs ++ winRs 25 ++ winRs 27)
    (hdA : A.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtC k c A P g st) (hJ : PJ c g st.data)
    (hne : c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + headI.i))
    (hok : edgeOk2 σINext A headI 10 S lim0 = true) (hc1 : g 23 + 1#64 ≠ g 2)
    (hc2 : g 24 = 48#64 + g 26) :
    AtC k c headI (PI c) (gOf σINext (A.envAt k g st.data)) st' ∧
      (gOf σINext (A.envAt k g st.data) 23).toNat = (g 23).toNat + 1 := by
  set E := A.envAt k g st.data with hE
  have hi := hJ.lt
  have hn48 := he.n48
  have hn : (g 23).toNat + 1 ≠ c.n := fun h =>
    hc1 ((eq_i1 he hJ (show g 2 = reg c.m0 .rcx from hA.fixed.regs .rcx)).2 h)
  have hl := (eq_j48 he hJ).1 hc2
  have hwit : g Reg64.rdx.idx = c.wit := hA.fixed.regs .rdx
  have h23 : (gOf σINext E 23).toNat = (g 23).toNat + 1 := by
    show (BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by decide),
      Nat.mod_eq_of_lt (by omega)]
  have h24 : gOf σINext E 24 = BitVec.ofNat 64 (48 * ((g 23).toNat + 1)) := by
    show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 48) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hJ.g24, ← BitVec.ofNat_add]
    congr 1
  have h25 : gOf σINext E 25 = c.entryAt ((g 23).toNat + 1) := by
    show (Sym.bin .add .W64 (.var Reg64.rdx.idx) _).eval E = _
    rw [Sym.eval, eval_off48]
    simp only [BinOp.apply, low_W64, ext_W64, Sym.eval, Call.entryAt]
    rw [show E.vars Reg64.rdx.idx = c.wit from hwit, show (addc (.var 23) 1).eval E = gOf σINext E 23
      from rfl, h23]
  refine ⟨At2.next hA hm hpc hok ?_ ?_ (fun q hq => by cases hq)
    (frame_cov (B := headI) (g := g) (g' := gOf σINext E) (mA := winRs 25 ++ winRs 27) (mB := winRs 25)
      (by rw [hrsA, List.append_assoc]) rfl
      hdA rfl rfl)
    ⟨hm.df.trans hJ.df, rtNow_leaf hA hJ.rt hm (edgeOk2_within hok)
      (frame_writes he (by rw [hrsA, List.append_assoc]) hA hJ.rt), hJ.mf,
      by rw [h23]; omega, by rw [h23]; omega, by rw [h24, h23], by rw [h25, h23],
      by rw [h23]; exact none_succ hJ hne hl⟩, h23⟩
  · refine fresh_win he (B := headI) (g' := gOf σINext E) (p := 10) rfl (fun j hj => ?_) rfl le_rfl
      (hA.fixed.base_eq.trans rfl) (hA.fixed.regs .rdi) (hA.fixed.regs .r9) (fun r hr b n hb => ?_)
      (hA.kept.trans (hm.kept_ro hA.wf))
    · show j ∈ baseRo ++ [10]
      rcases hj with hj | ⟨h1, h2⟩
      · exact List.mem_append_left _ hj
      · obtain rfl : j = 10 := by simp [headI, baseRs, winRs] at h2; omega
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [Cut.regions_get] at hb
      rcases Nat.lt_or_ge r 11 with h | h
      · obtain rfl : r = 10 := by omega
        simp only [headI, baseRs, winRs, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨_, by omega, h25, rfl⟩
      · rw [List.getElem?_eq_none (by simp [headI, baseRs, winRs]; omega)] at hb
        cases hb
  · intro q hq
    simp only [headI, iAlias, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (show (headI.envAt k (gOf σINext E) st'.data).regions[10]? =
      some (gOf σINext E 25, 48) from rfl), h25]
    show (Sym.bin .add .W64 (.var Reg64.rdx.idx) iOff).eval
      (headI.envAt k (gOf σINext E) st'.data) = _
    rw [Sym.eval, iOff, eval_off48]
    simp only [BinOp.apply, low_W64, ext_W64, Sym.eval, Call.entryAt]
    rw [show (headI.envAt k (gOf σINext E) st'.data).vars 23 = gOf σINext E 23 from rfl,
      show (headI.envAt k (gOf σINext E) st'.data).vars Reg64.rdx.idx = c.wit from hwit, h23]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **To `headJ` at `j + 1`**. -/
theorem to_headJ (he : Entry c) {A : Cut2} (hrsA : A.rs = baseRs ++ winRs 25 ++ winRs 27)
    (hdA : A.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtC k c A P g st) (hJ : PJ c g st.data)
    (hne : c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + headJ.i))
    (hok : edgeOk2 σJNext A headJ 11 S lim0 = true) (hc2 : g 24 ≠ 48#64 + g 26) :
    AtC k c headJ (PJ c) (gOf σJNext (A.envAt k g st.data)) st' ∧
      gOf σJNext (A.envAt k g st.data) 23 = g 23 ∧
      (gOf σJNext (A.envAt k g st.data) 26).toNat = (g 26).toNat + 48 := by
  set E := A.envAt k g st.data with hE
  have hi := hJ.lt
  have hn48 := he.n48
  have hjl := hJ.jlt
  have hj48 := hJ.j48
  have hl : (g 26).toNat + 48 ≠ 48 * (g 23).toNat := fun h => hc2 ((eq_j48 he hJ).2 h)
  have hwit : g Reg64.rdx.idx = c.wit := hA.fixed.regs .rdx
  have h26 : (gOf σJNext E 26).toNat = (g 26).toNat + 48 := by
    show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 48)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 48) (by decide),
      Nat.mod_eq_of_lt (by omega)]
  have hjdiv : ((g 26).toNat + 48) / 48 = (g 26).toNat / 48 + 1 := by omega
  have h27 : gOf σJNext E 27 = c.entryAt ((gOf σJNext E 26).toNat / 48) := by
    show BinOp.apply .add .W64 (E.vars Reg64.rdx.idx) (gOf σJNext E 26) = _
    simp only [BinOp.apply, low_W64, ext_W64, Call.entryAt]
    rw [show E.vars Reg64.rdx.idx = c.wit from hwit, h26]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [h26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hPJ : PJ c (gOf σJNext E) st'.data :=
    { df := hm.df.trans hJ.df
      rt := rtNow_leaf hA hJ.rt hm (edgeOk2_within hok)
        (frame_writes he (by rw [hrsA, List.append_assoc]) hA hJ.rt)
      mf := hJ.mf, ge := hJ.ge, lt := hJ.lt, g24 := hJ.g24, g25 := hJ.g25, none := hJ.none
      j48 := by rw [h26]; omega
      jlt := by rw [h26]; show (g 26).toNat + 48 < 48 * (g 23).toNat; omega
      g27 := h27
      g28 := hJ.g28
      below := fun j hj => by
        rw [h26, hjdiv] at hj
        rcases Nat.lt_or_ge j ((g 26).toNat / 48) with h | h
        · exact hJ.below j h
        · obtain rfl : j = (g 26).toNat / 48 := by omega
          exact hne }
  refine ⟨At2.next hA hm hpc hok ?_ ?_ (fun q hq => by cases hq)
    (frame_cov (B := headJ) (g := g) (g' := gOf σJNext E) (mA := winRs 25 ++ winRs 27)
      (mB := winRs 25 ++ winRs 27) (by rw [hrsA, List.append_assoc]) (List.append_assoc _ _ _) hdA rfl
      rfl) hPJ, rfl, h26⟩
  · refine fresh_win he (B := headJ) (g' := gOf σJNext E) (p := 11) rfl (fun j hj => ?_) rfl
      (by decide) (hA.fixed.base_eq.trans rfl) (hA.fixed.regs .rdi) (hA.fixed.regs .r9)
      (fun r hr b n hb => ?_) (hA.kept.trans (hm.kept_ro hA.wf))
    · show j ∈ baseRo ++ [10, 11]
      rcases hj with hj | ⟨h1, h2⟩
      · exact List.mem_append_left _ hj
      · have h2' : j < 12 := by simpa [headJ, baseRs, winRs] using h2
        rcases (by omega : j = 10 ∨ j = 11) with rfl | rfl <;> simp
    · rw [Cut.regions_get] at hb
      rcases Nat.lt_or_ge r 12 with h | h
      · obtain rfl : r = 11 := by omega
        simp only [headJ, baseRs, winRs, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨_, by rw [h26]; omega, h27, rfl⟩
      · rw [List.getElem?_eq_none (by simp [headJ, baseRs, winRs]; omega)] at hb
        cases hb
  · exact hal_IJ (B := headJ) rfl rfl hwit hPJ.g25 hPJ.g27 hPJ.j48

/-- The comparisons of a leaf, from the walk's conditions. -/
theorem cmpEq (E : Env) (a b : Sym) (v : Bool) :
    (SBool.cmp .eq .W64 a b).eval E = v ↔ (a.eval E == b.eval E) = v := by
  simp only [SBool.eval, CmpOp.apply, low_W64]

/-- **The length word of entry `i`'s name**, at `16` of its window (region `r`), as at the entry. -/
theorem len_load (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c B P g st) {r : Nat} {i : Nat} (hi : i < c.n)
    (hb : (B.envAt k g st.data).base r = c.entryAt i) :
    (B.envAt k g st.data).load r 16 8 = BitVec.ofNat 64 (c.nm i).utf8ByteSize := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb]
  have harea := (he.wit _ hi).1
  have hsame : ∀ t < 8, st.data.dmem.get? (c.entryAt i + BitVec.ofNat 64 16 + BitVec.ofNat 64 t) =
      c.m0.dmem.get? (c.entryAt i + BitVec.ofNat 64 16 + BitVec.ofNat 64 t) := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact area_same he hrs hd hA harea (by omega)
  rw [show (B.envAt k g st.data).mem0 = st.data.dmem from rfl, wordOf_congr hsame]
  obtain ⟨_, -, hw, -⟩ := (he.names _ hi).1
  rw [show c.entryAt i + BitVec.ofNat 64 16 = c.entryAt i + 8#64 + 8#64 by
    rw [BitVec.add_assoc]; rfl, hw.2]
  simp only [Call.nm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Names of different lengths differ: the walk's test `16(%r13,%rbp) ≠ R14`. -/
theorem lens_ne (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c headJ (PJ c) g st) (hJ : PJ c g st.data)
    (h : ((SBool.cmp .eq .W64 (.load 11 16 8) (.var 28)).not).eval (headJ.envAt k g st.data) = true) :
    c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat := by
  intro heq
  have hi := hJ.lt
  have hjl := hJ.jlt
  have hj : (g 26).toNat / 48 < c.n := by omega
  have hl := len_load he (more := winRs 25 ++ winRs 27) rfl rfl hA hj
    (by rw [Env.base_eq (show (headJ.envAt k g st.data).regions[11]? = some (g 27, 48) from rfl),
      hJ.g27])
  have h' : ((headJ.envAt k g st.data).load 11 16 8 == (headJ.envAt k g st.data).vars 28) = false := by
    simpa only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_true'] using h
  rw [hl, show (headJ.envAt k g st.data).vars 28 = g 28 from rfl, hJ.g28, heq, beq_self_eq_true] at h'
  cases h'

/-! ## `bcmp` on two names of one length -/

omit [Host] in
/-- A string is decided by its UTF-8 bytes. -/
theorem utf8_inj {s t : String} (h : s.toUTF8.toList = t.toUTF8.toList) : s = t := by
  rw [ProverAsm.Model.Shim.ByteArray.toList_eq, ProverAsm.Model.Shim.ByteArray.toList_eq] at h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

omit [Host] in
theorem utf8_len (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [ProverAsm.Model.Shim.length_toUTF8_toList]
  rfl

omit [Host] in
/-- The bytes `BytesAt` gives. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

omit [Host] in
theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d a n = NativeRustcX64.bytesOf d' a n :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- **Entry `i`'s name** at the entry: the pointer at `8`, the length at `16`, the bytes UTF-8, a
read-only area. -/
theorem name_ptr (he : Entry c) {i : Nat} (hi : i < c.n) :
    ∃ p : BitVec 64, wordOf c.m0.dmem (c.entryAt i + 8#64) 8 = p.toNat ∧
      BytesAt c.m0.dmem p (c.nm i).toUTF8.toList ∧ c.fr.Area p (c.nm i).utf8ByteSize ∧
      wordOf c.m0.dmem (c.entryAt i + 8#64 + 8#64) 8 = (c.nm i).utf8ByteSize := by
  have hnm : c.nm i = c.names[i] := by
    simp only [Call.nm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨⟨p, hw, hl, hb, -⟩, harea⟩ := he.names i hi
  rw [hnm]
  exact ⟨p, hw.2, hb, harea p hw, hl.2⟩

/-- A byte of an area is outside the frame's range. -/
theorem not_frame (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (h17 : g 17 = c.fr.base) {d : MachineData} {a : BitVec 64} {n : Nat}
    (ha : c.fr.Area a n) {i : Nat} (hi : i < n) :
    ¬InLim (B.envAt k g d) lim0 (a + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  rw [lim0, List.mem_singleton] at hq
  subst hq
  rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq, h17] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hcl := he.ok.clean_of_area ha
  have hap := he.ok.area_frame ha
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  exact Apart.not_inRange (Apart.symm' hap) hcl.1 hfn hi
    (by rw [inRange_iff hfn]; dsimp only at h1 h2; omega)

/-- **An area's bytes after a leaf** that writes only the frame, as at the entry. -/
theorem area_leaf (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : AtC k c B P g st) {S : SState}
    (hm : Match (B.envAt k g st.data) S st1.data) (hW : writesWithin S lim0 = true) {a : BitVec 64}
    {n : Nat} (ha : c.fr.Area a n) {i : Nat} (hi : i < n) :
    st1.data.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  rw [hm.sameOutside_within hA.wf hW _ (not_frame he hrs (hA.fixed.base_eq.trans rfl) ha hi)]
  exact area_same he hrs hd hA ha hi

/-- **A word of entry `i`** at a cut where its window is region `r`, as at the entry. -/
theorem ent_load (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hd : B.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c B P g st) {r i : Nat} (hi : i < c.n)
    (hb : (B.envAt k g st.data).base r = c.entryAt i) {o : Nat} (ho : o + 8 ≤ 48) :
    (B.envAt k g st.data).load r o 8 =
      BitVec.ofNat 64 (wordOf c.m0.dmem (c.entryAt i + BitVec.ofNat 64 o) 8) := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb]
  have harea := (he.wit _ hi).1
  congr 1
  apply wordOf_congr
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact area_same he hrs hd hA harea (by omega)

omit [Host] in
theorem callOk2_within {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A0 B : Cut2} {p : Nat} {S : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A0 B p S lim clim cp = true) :
    writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- A contract keeps its precondition's direction flag on a host whose steps keep it. -/
theorem spec_df (hdk : DfKept) {l : Int64} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (h : Spec l Pc Qc) :
    Spec l Pc (fun m m' ↦ Qc m m' ∧ m'.df = m.df) := fun m hm =>
  (Eventually.dfKept hdk (h m hm)).mono fun _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩

/-- **`bcmp`'s call from `headJ`**: two names of one length, then `cmp` with `bcmp`'s result
(ghost 29), zero exactly when the names are equal. -/
theorem bcmp_leaf (he : Entry c) (hbcmp : BcmpSpec c.S) (hdk : DfKept) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : AtC k c headJ (PJ c) g st)
    (hrsp : wHeadJ.S2.reg .rsp = some (.ptr 0 0)) (hrdi : wHeadJ.S2.reg .rdi = some (.load 11 8 8))
    (hrsi : wHeadJ.S2.reg .rsi = some (.load 10 8 8)) (hrdx : wHeadJ.S2.reg .rdx = some (.var 28))
    (hm : Match (headJ.envAt k g st.data) wHeadJ.S2 st1.data)
    (hpc : Stop.Ok (headJ.envAt k g st.data) k st1 (.call "bcmp" 59))
    (hc : ((SBool.cmp .eq .W64 (.load 11 16 8) (.var 28)).not).eval (headJ.envAt k g st.data) =
      false) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtC k c cmp (PC c) g' st2 ∧ g' 23 = g 23 ∧
      g' 26 = g 26) st1 := by
  have hJ : PJ c g st.data := hA.p
  set E := headJ.envAt k g st.data with hE
  obtain ⟨-, -, -, hok⟩ := ok_headJ
  have hfx := hA.fixed
  have hi := hJ.lt
  have hjl := hJ.jlt
  have hj : (g 26).toNat / 48 < c.n := by omega
  have hrs : headJ.rs = baseRs ++ (winRs 25 ++ winRs 27) := List.append_assoc _ _ _
  have hb10 : E.base 10 = c.entryAt (g 23).toNat := by
    rw [Env.base_eq (show E.regions[10]? = some (g 25, 48) from rfl), hJ.g25]
  have hb11 : E.base 11 = c.entryAt ((g 26).toNat / 48) := by
    rw [Env.base_eq (show E.regions[11]? = some (g 27, 48) from rfl), hJ.g27]
  obtain ⟨pi, hwi, hbi, hai, hsi⟩ := name_ptr he hi
  obtain ⟨pj, hwj, hbj, haj, hsj⟩ := name_ptr he hj
  have hszi : (c.nm (g 23).toNat).utf8ByteSize < 2 ^ 64 := by
    have := ProverAsm.Runtime.wordOf_lt_pow c.m0.dmem (c.entryAt (g 23).toNat + 8#64 + 8#64) 8
    rw [hsi] at this
    simpa using this
  have hszj : (c.nm ((g 26).toNat / 48)).utf8ByteSize < 2 ^ 64 := by
    have := ProverAsm.Runtime.wordOf_lt_pow c.m0.dmem
      (c.entryAt ((g 26).toNat / 48) + 8#64 + 8#64) 8
    rw [hsj] at this
    simpa using this
  -- the lengths are equal
  have hleq : (c.nm ((g 26).toNat / 48)).utf8ByteSize = (c.nm (g 23).toNat).utf8ByteSize := by
    have h1 : (E.load 11 16 8 == E.vars 28) = true := by
      simpa only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_false'] using hc
    rw [beq_iff_eq, len_load he (more := winRs 25 ++ winRs 27) hrs rfl hA hj hb11,
      show E.vars 28 = g 28 from rfl, hJ.g28] at h1
    have h2 := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hszj, Nat.mod_eq_of_lt hszi] at h2
  have hW := callOk2_within hok
  have hkm : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (show E.regions[0]? = some (g 17, frameSize + 8) from rfl), hfx.base_eq,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hptr : ∀ {p : BitVec 64} {w : Nat}, w = p.toNat → BitVec.ofNat 64 w = p := fun {p w} h => by
    subst h
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.isLt])
  have hdi : reg st1.data .rdi = pj := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show E.load 11 8 8 = pj
    rw [ent_load he (more := winRs 25 ++ winRs 27) hrs rfl hA hj hb11 (o := 8) (by decide)]
    exact hptr hwj
  have hsi' : reg st1.data .rsi = pi := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show E.load 10 8 8 = pi
    rw [ent_load he (more := winRs 25 ++ winRs 27) hrs rfl hA hi hb10 (o := 8) (by decide)]
    exact hptr hwi
  have hdx : (reg st1.data .rdx).toNat = (c.nm (g 23).toNat).utf8ByteSize := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (g 28).toNat = _
    rw [hJ.g28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hszi]
  have hrt1 : c.fr.RtNow c.σ [] st1.data := rtNow_leaf hA hJ.rt hm hW (frame_writes he rfl hA hJ.rt)
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
  have hPc : BcmpPre c.S st1.data := by
    refine ⟨hpre.1, ?_, ?_, ?_, ?_⟩
    · rw [hdi, hdx, ← hleq]; exact mapped_kept hkm haj.1
    · rw [hsi', hdx]; exact mapped_kept hkm hai.1
    · rw [hdi, hdx, ← hleq]; exact haj.2.1
    · rw [hsi', hdx]; exact hai.2.1
  -- the names' bytes at the call
  have hbytes : ∀ {p : BitVec 64} {s : String}, c.fr.Area p s.utf8ByteSize →
      BytesAt c.m0.dmem p s.toUTF8.toList →
        NativeRustcX64.bytesOf st1.data.dmem p s.utf8ByteSize = s.toUTF8.toList :=
    fun {p s} ha hb => by
      rw [bytesOf_congr (d' := c.m0.dmem) fun t ht => area_leaf he hrs rfl hA hm hW ha ht,
        ← utf8_len, bytesOf_of_bytesAt hb]
  refine (At2.call (B := cmp) (P' := PC c) (H' := heap c) hA hm hpc (spec_df hdk hbcmp) hPc rfl
    (σ := []) (res := [(.rax, 29)]) (resM := []) (p := 12) (lim := lim0) (clim := []) (cp := [])
    (Rc := scratch st1.data c.S) hok fun st2 ⟨⟨hiff, hso, hsaved⟩, hdf2⟩ => ?_).mono
    fun st2 h => ⟨_, h, rfl, rfl⟩
  have hrt2 : c.fr.RtNow c.σ [] st2.data := hrt1.keep hso hsaved.2 fun a h =>
    he.ok.safe_scratch hrt1.own hrsp1 (show scratchRet st1.data c.S a by
      unfold scratchRet; unfold scratch InRange at h; unfold InRange; omega)
  refine ⟨⟨fun a ha => hso a fun h => ha (.inr (.inl h)), fun a h => .inl (he.ok.scratch_out hrsp1 h),
      fun r b n hr i hi h => hA.outer r b n hr (by simp [headJ]) i hi (he.ok.scratch_out hrsp1 h),
      hsaved.2, hsaved.1⟩, (fun x hx => by cases hx), fresh2_none (B := cmp) (p := 12) (by decide),
    hal_IJ (B := cmp) rfl rfl (hfx.regs .rdx) hJ.g25 hJ.g27 hJ.j48, (fun q hq => by cases hq),
    fun a h => ?_, ?_⟩
  · rw [List.append_nil] at h
    exact (frame_cov (B := cmp) (g := g) (g' := gC [] [(.rax, 29)] [] E st2.data)
      (mA := winRs 25 ++ winRs 27) (mB := winRs 25 ++ winRs 27) hrs hrs rfl rfl rfl a h).elim .inl
      fun h => .inr (.inl h)
  · refine ⟨{ hJ with df := hdf2.trans (hm.df.trans hJ.df), rt := hrt2 }, hleq, ?_⟩
    show (reg st2.data .rax).setWidth 32 = 0 ↔ _
    rw [hiff, hdi, hsi', hdx, ← hleq, hbytes haj hbj, hleq, hbytes hai hbi]
    exact ⟨utf8_inj, fun h => h ▸ rfl⟩

/-- **`headJ`'s step**: `ok`, `headI` at `i + 1`, `headJ` at `j + 1`, or `bcmp`'s return. -/
theorem headJ_step (hp : Placed code k) (he : Entry c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c headJ (PJ c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨
      (∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) ∨
      (∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧ (g' 26).toNat = (g 26).toNat + 48) ∨
      ∃ g', AtC k c cmp (PC c) g' st' ∧ g' 23 = g 23 ∧ g' 26 = g 26) st := by
  have hJ : PJ c g st.data := hA.p
  obtain ⟨hk0, hk1, hk2, -⟩ := ok_headJ
  refine At2.walk hp hA wHeadJ ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals set E := headJ.envAt k g st.data with hE
  · obtain ⟨c1, c2, c3, -⟩ := hc
    rw [cmpEq, beq_iff_eq] at c1 c2
    have hne := lens_ne he hA hJ c3
    exact .done _ (.inl ⟨_, to_ok he rfl rfl hA hJ hne hm hpc hk0 c1 c2⟩)
  · obtain ⟨c1, c2, c3, -⟩ := hc
    rw [cmpEq, beq_eq_false_iff_ne] at c1
    rw [cmpEq, beq_iff_eq] at c2
    have hne := lens_ne he hA hJ c3
    exact .done _ (.inr (.inl ⟨_, to_headI he rfl rfl hA hJ hne hm hpc hk1 c1 c2⟩))
  · obtain ⟨c2, c3, -⟩ := hc
    rw [cmpEq, beq_eq_false_iff_ne] at c2
    have hne := lens_ne he hA hJ c3
    exact .done _ (.inr (.inr (.inl ⟨_, to_headJ he rfl rfl hA hJ hne hm hpc hk2 c2⟩)))
  · obtain ⟨c1, -⟩ := hc
    exact (bcmp_leaf he hbcmp hdk hA bcmp_rsp bcmp_rdi bcmp_rsi bcmp_rdx hm hpc c1).mono
      fun _ h => .inr (.inr (.inr h))

/-- **`cmp`'s step**: `ok`, `headI` at `i + 1`, `headJ` at `j + 1`, `format_inner`'s return, or a
stop. -/
theorem cmp_step (hp : Placed code k) (he : Entry c) (hfmt : TwiceFormatSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c cmp (PC c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨
      (∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) ∨
      (∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧ (g' 26).toNat = (g 26).toNat + 48) ∨
      (∃ g', AtC k c fmt (PF c) g' st') ∨ AtStop st') st := by
  have hC : PC c g st.data := hA.p
  have hJ : PJ c g st.data := hC.toPJ
  obtain ⟨hk0, hk1, hk2, -⟩ := ok_cmp
  have hne : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 29) (.var 29)) (.lit 0)).not.eval
      (cmp.envAt k g st.data) = true → c.nm ((g 26).toNat / 48) ≠ c.nm (g 23).toNat := by
    intro h heq
    have h0 := hC.cmp.2 heq
    have h1 : (low .W32 (BinOp.apply .and .W32 ((cmp.envAt k g st.data).vars 29)
        ((cmp.envAt k g st.data).vars 29)) == low .W32 (BitVec.ofNat 64 0)) = false := by
      simpa only [SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_true'] using h
    rw [show (cmp.envAt k g st.data).vars 29 = g 29 from rfl] at h1
    have h0' : low .W32 (g 29) = 0 := h0
    simp only [BinOp.apply, BitVec.and_self, h0'] at h1
    revert h1
    decide
  refine At2.walk hp hA wCmp ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨c1, c2, c3, -⟩ := hc
    rw [cmpEq, beq_iff_eq] at c1 c2
    exact .done _ (.inl ⟨_, to_ok he rfl rfl hA hJ (hne c3) hm hpc hk0 c1 c2⟩)
  · obtain ⟨c1, c2, c3, -⟩ := hc
    rw [cmpEq, beq_eq_false_iff_ne] at c1
    rw [cmpEq, beq_iff_eq] at c2
    exact .done _ (.inr (.inl ⟨_, to_headI he rfl rfl hA hJ (hne c3) hm hpc hk1 c1 c2⟩))
  · obtain ⟨c2, c3, -⟩ := hc
    rw [cmpEq, beq_eq_false_iff_ne] at c2
    exact .done _ (.inr (.inr (.inl ⟨_, to_headJ he rfl rfl hA hJ (hne c3) hm hpc hk2 c2⟩)))
  · trace_state
    sorry

/-- A byte of the frame outside `[lo, hi)` is outside the cut's range `(0, lo, hi)`. -/
theorem frame_out (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (h17 : g 17 = c.fr.base) {d : MachineData} {lo hi t : Nat}
    (ht : t < frameSize + 8) (hout : t < lo ∨ hi ≤ t) :
    ¬InLim (B.envAt k g d) [(0, lo, hi)] (c.fr.base + BitVec.ofNat 64 t) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  rw [List.mem_singleton] at hq
  subst hq
  rw [env_region0 hrs, Option.some.injEq, Prod.mk.injEq, h17] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  unfold NoWrap at hfn
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t) (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1 h2
  dsimp only at h1 h2
  omega

/-- A word of the frame at `o`, `n` bytes clear of `[lo, hi)`, survives a leaf writing only there. -/
theorem frame_word (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (h17 : g 17 = c.fr.base) {d d' : DataMem} {e : MachineData} {lo hi : Nat}
    (hs : SameOutside d d' (InLim (B.envAt k g e) [(0, lo, hi)])) {o n v : Nat}
    (ho : o + n ≤ frameSize + 8) (hout : o + n ≤ lo ∨ hi ≤ o)
    (hw : WordAt d (c.fr.base + BitVec.ofNat 64 o) n v) :
    WordAt d' (c.fr.base + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (frame_out he hrs h17 (by omega) (by omega))

/-- **`fmt`'s step**: `errNew` with the `Witness` fault. -/
theorem fmt_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c fmt (PF c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c errNew (PE c) g' st') st := by
  have hF : PF c g st.data := hA.p
  obtain ⟨σ', eb, hrt, cap, ptr, hw1, hcap, hw2, heb⟩ := hF.rt
  refine At2.walk hp hA wFmt ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hm : Match (fmt.envAt k g st.data) wFmt.S0 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + errNew.i) := hpc
  have hrs : fmt.rs = baseRs ++ [] := (List.append_nil _).symm
  have h17 : g 17 = c.fr.base := hA.fixed.base_eq.trans rfl
  have hs := hm.sameOutside_within hA.wf fmt_writes
  have hrt' := rtNow_leaf hA hrt hm (edgeOk2_within ok_fmt) (frame_writes he rfl hA hrt)
  have h8 : c.fr.base + 1504#64 + 8#64 = c.fr.base + BitVec.ofNat 64 1512 := by
    rw [BitVec.add_assoc]; rfl
  have hw1' := frame_word he hrs h17 hs (o := 1504) (n := 8) (by decide) (by decide) hw1
  have hw2' := frame_word he hrs h17 hs (o := 1512) (n := 8) (by decide) (by decide) (h8 ▸ hw2)
  have hw2'' : WordAt st'.data.dmem (c.fr.base + 1504#64 + 8#64) 8 ptr := by rw [h8]; exact hw2'
  have hns : ProverX64V3Clmul.Execute.SegWalk.NewStringAt st'.data.dmem (c.fr.base + 1504#64) eb := ⟨cap, ptr, hw1', hcap, hw2'', heb⟩
  have h29 : gOf [(29, .lit 5)] (fmt.envAt k g st.data) 29 = 5#64 := rfl
  have hPE : PE c (gOf [(29, .lit 5)] (fmt.envAt k g st.data)) st'.data :=
    ⟨hm.df.trans hF.df, σ', eb, hrt', .inr ⟨h29, hF.mf, hF.twice, hns⟩⟩
  exact .done _ ⟨_, At2.next hA hm hpc ok_fmt (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (frame_cov (B := errNew) (g := g) (g' := gOf [(29, .lit 5)] (fmt.envAt k g st.data)) (mA := [])
      (mB := []) hrs (List.append_nil _).symm rfl rfl rfl) hPE⟩

/-- **`errNew`'s step**: `ExecError::new`'s return at `errRet`, or a stop. -/
theorem errNew_step (hp : Placed code k) (he : Entry c) (hnew : ExecErrorNewSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c errRet (PR c) g' st') ∨ AtStop st') st := by
  refine At2.walk hp hA wErrNew ⟨rfl, trivial⟩
    ⟨fun st' h => ?_, trivial⟩
  all_goals (have hc := h.2.1; try simp only [CondsOk] at hc; trace_state; sorry)

omit [Host] in
/-- `ErrAtRes` reads `112` bytes from its address. -/
theorem errAtRes_of_agree {a : BitVec 64} {e : ProverAsm.Model.Execute.ExecError} {d d' : DataMem}
    {bl : List Region} (h : ErrAtRes a e d bl)
    (hs : ∀ t < 112, d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    ErrAtRes a e d' bl := by
  have hw : ∀ {o n v : Nat}, o + n ≤ 112 → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun {o n v} ho hw' => hw'.of_agree fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)
  obtain ⟨el, f, ⟨cap, ptr, h1, hcap, h2, heb, hf, hpc⟩, htag, hmsg⟩ := h
  refine ⟨el, f, ⟨cap, ptr, ?_, hcap, hw (o := 8) (n := 8) (by decide) h2, heb, fun i hi => ?_,
    hw (o := 96) (n := 4) (by decide) hpc⟩, htag, ?_⟩
  · have := hw (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact h1)
    rwa [BitVec.add_zero] at this
  · rw [hs _ (by unfold ProverX64V3Clmul.Execute.SegWalk.faultBytes at hi; omega)]
    exact hf i hi
  · revert hmsg
    split
    · rintro ⟨sb, ⟨cap', ptr', w1, hc', w2, heb'⟩, hbl⟩
      have h40 : a + 32#64 + 8#64 = a + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
      refine ⟨sb, ⟨cap', ptr', hw (o := 32) (n := 8) (by decide) w1, hc', ?_, heb'⟩, hbl⟩
      rw [h40] at w2 ⊢
      exact hw (o := 40) (n := 8) (by decide) w2
    · exact id

/-- A byte of the result from `8` on is outside `errRet`'s writes (the frame, the result's first
word). -/
theorem res_out (he : Entry c) {g : Nat → BitVec 64} (h17 : g 17 = c.fr.base)
    (hrdi : g Reg64.rdi.idx = c.res) {d : MachineData} {t : Nat} (h8 : 8 ≤ t) (ht : t < 296) :
    ¬InLim (errRet.envAt k g d) limR (c.res + BitVec.ofNat 64 t) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hnw : NoWrap c.res 296 := he.res.2.1
  unfold NoWrap at hnw
  have ha : (c.res + BitVec.ofNat 64 t).toNat = c.res.toNat + t := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [env_region0 (more := []) (List.append_nil _).symm, Option.some.injEq, Prod.mk.injEq, h17] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hap := he.ok.area_frame he.res
    have hF : c.fr.F = frameSize := rfl
    unfold Apart at hap
    dsimp only at h1 h2
    rw [ha] at h1 h2
    omega
  · have hb' : (errRet.envAt k g d).regions[1]? = some (c.res, 296) := by
      show (errRet.regions g)[1]? = _
      rw [Cut.regions_get]
      show some (g Reg64.rdi.idx, 296) = _
      rw [hrdi]
    rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    rw [ha] at h2
    omega

/-- **`errRet`'s step**: the return's cut, the result holding the error, which `Res` accepts. -/
theorem errRet_step (hp : Placed code k) (he : Entry c) {Res : DataMem → List Region → Prop}
    (hres : ∀ d bl e, P0Err c e → ErrOut c e d bl → Res d bl)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errRet (PR c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c ret (PRet Res c) g' st') st := by
  have hP : PR c g st.data := hA.p
  obtain ⟨σ', bl, e, hrt, he0, hea⟩ := hP.rt
  obtain ⟨hok, hcv, hwr⟩ := ok_errRet
  refine At2.walk hp hA wErrRet ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hm : Match (errRet.envAt k g st.data) wErrRet.S0 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + ret.i) := hpc
  have hW := edgeOk2_within hok
  have h17 : g 17 = c.fr.base := hA.fixed.base_eq.trans rfl
  have hrdi : g Reg64.rdi.idx = c.res := hA.fixed.regs .rdi
  have hb1 : (errRet.envAt k g st.data).regions[1]? = some (c.res, 296) := by
    show (errRet.regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g Reg64.rdi.idx, 296) = _
    rw [hrdi]
  have hw0 : WordAt st'.data.dmem c.res 8 (2 ^ 64 - 2) := by
    have h := ProverX64V3Clmul.Hints.wordAt_of_kword (hm.bytesAt_write hb1 (o := 0) (n := 8) (by decide) hwr)
    rw [BitVec.add_zero] at h
    exact h
  have hs := hm.sameOutside_within hA.wf hW
  have hea' : ErrAtRes (c.res + 8#64) e st'.data.dmem bl := errAtRes_of_agree hea fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (res_out he h17 hrdi (by omega) (by omega))
  have hrt' : c.fr.RtNow σ' bl st'.data := by
    refine rtNow_leaf hA hrt hm hW fun q hq b n hb => ?_
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact frame_writes he rfl hA hrt _ (List.mem_singleton_self _) b n hb
    · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨by decide, fun i hi => ⟨Fr.not_own_clean hrt.own (he.ok.clean_of_area he.res) hi,
        fun ⟨l, hl, j, hj, heq⟩ => he.resGot l hl j hj ?_⟩⟩
      rw [← heq]
      show ((c.res + BitVec.ofNat 64 i) - c.res).toNat < 296
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
  exact .done _ ⟨_, At2.next hA hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (covered_cov (fun _ _ => rfl) hcv fun _ h => h)
    ⟨hm.df.trans hP.df, σ', bl, hrt', hres _ bl e he0 ⟨hw0, hea'⟩⟩⟩

/-- **The return**: `ret` to the caller, RSP 8 above the entry's, the callee-saved registers kept,
memory changed only in the frame, the result, the `Vec`, the heap and the outer memory, the facts of
the return. -/
theorem ret_step (hp : Placed code k) (he : Entry c) {Res : DataMem → List Region → Prop}
    (hstab : ∀ d d' bl, SameOutside d d' (InRange c.fr.base (frameSize + 8)) → Res d bl → Res d' bl)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c ret (PRet Res c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧ Saved c.m0 st'.data ∧
      SameOutside c.m0.dmem st'.data.dmem (fun q ↦ InLim (ret.envAt k g st.data) (ret.dirty ++ lim0) q ∨
        c.fr.Heapish q ∨ c.fr.Out q ∨ Unm c.m0 q) ∧ PRet Res c g st'.data) st := by
  have hR : PRet Res c g st.data := hA.p
  obtain ⟨σ', bl, hrt, hres⟩ := hR.rt
  have hW : writesWithin wRet.S0 lim0 = true := by
    have h := ok_ret
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  refine At2.walk hp hA wRet ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hm : Match (ret.envAt k g st.data) wRet.S0 st'.data := hm
  obtain ⟨h1, h2, h3, h4⟩ := At2.exit hA hm hpc ok_ret
  have hfr : ∀ a, InLim (ret.envAt k g st.data) lim0 a → InRange c.fr.base (frameSize + 8) a := by
    rintro a ⟨q, hq, b, sz, hb, q1, q2⟩
    rw [lim0, List.mem_singleton] at hq
    subst hq
    rw [env_region0 (more := []) (List.append_nil _).symm, Option.some.injEq, Prod.mk.injEq,
      (hA.fixed.base_eq.trans rfl : g 17 = c.fr.base)] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
    rw [inRange_iff hfn]
    dsimp only at q1 q2
    exact ⟨q1, by omega⟩
  exact .done _ ⟨h1, h2, h3, h4, hm.df.trans hR.df, σ', bl,
    rtNow_leaf hA hrt hm hW (frame_writes he rfl hA hrt),
    hstab _ _ bl ((hm.sameOutside_within hA.wf hW).mono hfr) hres⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
