module

public import ProverX64V3Clmul.Execute.SegRun.Args.Edge
public import ProverAsm.Field.Clmul

/-!
# `Prediction::args` (x86-64): the argument's cell

- `load_arg`: a word of argument `i`, read from its window; `eval_keyS`: the key, `start(k).fp + o` as a `u32`;
- `cell_step`: from the power done to the cell's lanes, its products and the key's hash's halves (`CellG`). The room
  reserved first is never used up, so `reserve_rehash(1)` is not called.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (predArgs)

public section

variable {c : Call}

/-! ## The model's words -/

/-- Seed `i`, by the argument. -/
theorem seed_eq {i : Nat} (hi : i < c.nArgs) :
    seed c i = ((c.p.start c.kk).fp + c.p.args[i].1, { c.p.args[i].2.1 with
      word := c.p.args[i].2.1.word * LeanVM.Parameters.ofK (c.p.args[i].2.2 ^ (c.kk - 2)) }) := by
  have hl : i < (predArgs c.p c.kk).length := by rw [predArgs_length]; exact hi
  rw [seed, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact predArgs_get c.p c.kk i hi

theorem argCell_eq {i : Nat} (hi : i < c.nArgs) : argCell c i = c.p.args[i].2.1 := by
  simp [argCell, List.getElem?_eq_getElem hi]

theorem ratio_eq {i : Nat} (hi : i < c.nArgs) : ratio c i = c.p.args[i].2.2 := by
  simp [ratio, List.getElem?_eq_getElem hi]

theorem stateCode_lt (s : ProverAsm.Model.Execute.CellState) : stateCode s < 256 := by cases s <;> decide

section
variable [Kraken.Labels] {E : Env}

/-- **The key**: `start(k).fp` as a `u32` plus the offset, in `u32` arithmetic. -/
theorem eval_keyS {f o : Nat} (h24 : E.vars 24 = BitVec.ofNat 64 (f % 2 ^ 32)) (ho : E.load 7 32 4 = BitVec.ofNat 64 o)
    (hlt : f + o < 2 ^ 32) : keyS.eval E = BitVec.ofNat 64 (f + o) := by
  simp only [keyS, Sym.eval, BinOp.apply, h24, ho]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_add, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-- A byte read by `movzbl` and stored. -/
theorem eval_stateS {v : Nat} (h : E.load 7 28 1 = BitVec.ofNat 64 v) (hv : v < 256) :
    stateS.eval E = BitVec.ofNat 64 v := by
  simp only [stateS, Sym.eval, UnOp.apply, h]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, toNat_ext, BitVec.toNat_setWidth, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

variable [Host] {k : Nat}

/-- **A word of argument `i`**, read from its window (region 7 at `argAddr c i`). -/
theorem load_arg (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hdA : A.dirty = [(0, 0, frameSize)]) {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c (heap c j) A P g st)
    (hb : BaseG c g) {i : Nat} (hi : i < c.nArgs) (h7 : (A.envAt k g st.data).base 7 = argAddr c i) {o n v : Nat}
    (hon : o + n ≤ 48) (hw : WordAt c.m0.dmem (argAddr c i + BitVec.ofNat 64 o) n v) :
    (A.envAt k g st.data).load 7 o n = BitVec.ofNat 64 v := by
  obtain ⟨hcl, hf, -, -⟩ := argWin he hi
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h7, ← hw.2]
  exact congrArg _ (wordOf_congr fun q hq => by
    rw [addr_add]
    exact At2.clean_eq hrs hdA hA hb hcl hf _ (by omega))

/-- **The argument's cell**: its lanes, the products with the power, the key's hash. -/
theorem cell_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 5) cell (Pc c) g st) : Goal k c 5 g st := by
  obtain ⟨hok, -⟩ := ok_cell
  obtain ⟨i, t, σ', hit, h26, hpow⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(26, 48)]) rfl rfl hA
  obtain ⟨s1, s2, s3, -⟩ := hit.tbl.small
  have hroom := hit.tbl.room
  have hi := hit.lt
  have hg0 : g 36 ≠ 0 := fun h0 => by
    have h1 := congrArg BitVec.toNat (hit.tbl.growth.symm.trans h0)
    rw [ofNat_toNat_lt (by omega)] at h1
    have h2 : t.growth = 0 := h1
    omega
  refine At2.walkA hr hp hA (in_arg he hr rfl rfl hbg h26 hit.lt) wCell ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · refine absurd ?_ hg0
    have hc1 : (SBool.cmp .eq .W64 (.var 36) (.lit 0)).eval (cell.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at hc1
    exact hc1
  set E := cell.envAt k g st.data with hE
  have hm : Match E wCell.S1 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + scaled.i) := hpc
  have hkp := gOf_keeps (σ := σCell) (js := [22, 23, 24, 25, 30, 34, 35, 36, 37]) rfl E
  have hit' := Iter.leaf he (more := [(26, 48)]) rfl hA hm (edgeOk2_within hok) hit
    (g' := gOf σCell E) fun j hj => hkp j (by simp at hj ⊢; omega)
  have h7 : E.base 7 = argAddr c i := by
    have hb7 : E.regions[7]? = some (g 26, 48) := by
      show (cell.regions g)[7]? = _
      rw [regions_tail (more := [(26, 48)]) rfl hbg (le_refl _)]; rfl
    rw [Env.base_eq hb7, h26]
  have ld := fun {o n v : Nat} => load_arg he (more := [(26, 48)]) rfl rfl hA hbg hi h7 (o := o) (n := n) (v := v)
  have hcell := he.args.cell i hi
  have ea : argAddr c i = c.ha.ptr + BitVec.ofNat 64 (48 * i) := rfl
  rw [← ea] at hcell
  have w0 : E.load 7 0 8 = c.p.args[i].2.1.word.c0.lane.toBitVec := by
    rw [ld (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)]; simp
  have w8 : E.load 7 8 8 = c.p.args[i].2.1.word.c1.lane.toBitVec := by rw [ld (by decide) hcell.c1]; simp
  have w16 : E.load 7 16 8 = c.p.args[i].2.1.word.c2.lane.toBitVec := by rw [ld (by decide) hcell.c2]; simp
  have wo : E.load 7 32 4 = BitVec.ofNat 64 c.p.args[i].1 := ld (by decide) (by
    rw [ea, addr_add]; exact he.args.off i hi)
  have hfit := he.fits c.p.args[i] (List.getElem_mem _)
  have hkey : keyS.eval E = BitVec.ofNat 64 (keyN c i) := by
    rw [show keyN c i = _ from congrArg Prod.fst (seed_eq hi)]
    exact eval_keyS hit.base.g24 wo hfit
  have hklt : keyN c i < 2 ^ 32 := by rw [show keyN c i = _ from congrArg Prod.fst (seed_eq hi)]; exact hfit
  have hG : CellG c (gOf σCell E) i := by
    refine ⟨hkey, ?_, ?_, ?_, ?_, ?_, ?_, ?_, eval_mulK E hkey hklt, eval_mulhiK E hkey hklt⟩
    · rw [argCell_eq hi]; exact ld (by decide) hcell.count
    · rw [argCell_eq hi]; exact eval_stateS (ld (by decide) hcell.state) (stateCode_lt _)
    · rw [argCell_eq hi]; exact w0
    · rw [argCell_eq hi]; exact w8
    · rw [hkp 30 (by decide)]; exact hpow
    · rw [argCell_eq hi, ← w16, hkp 30 (by decide), ProverAsm.Field.clmul_comm]
      exact ProverX64V3Clmul.Field.Powers.eval_cl_lo E _ _
    · rw [argCell_eq hi, ← w16, hkp 30 (by decide), ProverAsm.Field.clmul_comm]
      exact ProverX64V3Clmul.Field.Powers.eval_cl_hi E _ _
  have hB := blkEdge (B := scaled) (mB := []) (j' := 6) he (mA := [(26, 48)]) rfl rfl (fun _ _ => Iff.rfl)
    (fun r h1 h2 => by simp at h2; omega) (by decide) rfl hA hbg hm hpc hok (by decide) lim0_ok hit'.tbl.rt
    (fun _ h => nomatch h) (.inr (.inl (Nat.zero_le _))) (fun _ h => nomatch h) (fun _ h => .inl h) (P' := Ps c)
    ⟨i, t, σ', hit', hG⟩
  refine .done _ (.inr ⟨6, _, hB, ?_⟩)
  show (c.nArgs - (gOf σCell E 25).toNat) * itW + 3 * phW < (c.nArgs - (E.vars 25).toNat) * itW + 4 * phW
  rw [hkp 25 (by decide)]
  have := phW_big
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Args
