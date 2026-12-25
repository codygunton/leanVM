module

public import ProverAsm.Bus.X64.Sort.SmallE.Merge

/-!
# `small_sort_general<(usize, F192)>`: the merge's end

`od_step`: after `h` steps from each end, for an odd length the front's next element (the left run's when it is not
spent, `odd_next`) is the output's middle; the ends meet (`meet`), so the checks that they did pass, the panic is ruled
out, and the slice holds the merge's output, a sorted permutation of the elements (`out_sorted_perm`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {E : Env}

/-- The length's parity, as `test $1` of its low byte. -/
theorem ev_odd {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 4)) (.lit 1)) (.lit 0)).eval E =
      decide (n % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (bytesOf (E.vars 4) 0 1) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [h4]
  simp only [BinOp.apply, CmpOp.apply, low, ext, Sym.bytesOf, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMul,
    Nat.reduceMod, Nat.div_one, Nat.and_one_is_mod]
  omega

end

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- **From the merge's end**: the odd element, the ends' check, the return with the slice sorted. -/
theorem od_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 od (POd rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 11 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, h1, W, a, b, p, q, V, ⟨hWl, hWlp, hWls, hWrp, hWrs, hW⟩, hE, g50, g51, g52, g53, g54⟩ :=
    hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  have hV := hE.2.2.2.2.2.2.2.2.2
  obtain ⟨hab, hpq, hev, hodd⟩ := od_lists ueKey.key hWl h1 (by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := hE
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩)
  have ha := hE.1
  have hpp := hE.2.1
  have hb := hE.2.2.1
  have hq := hE.2.2.2.1
  have hVl := hE.2.2.2.2.2.2.1
  obtain ⟨hop, hos⟩ := out_sorted_perm ueKey.key hWl hWlp hWls hWrp hWrs
  -- the cut's regions and values
  let E := od.envAt k g st.data
  have hR : ∀ r, E.regions[r]? = (od.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) := Cut.regions_get od.toCut g
  have r2 : E.regions[2]? = some (el (sp m0) a, 32) := by rw [hR]; show some (g 50, 32) = _; rw [g50]
  have r3 : E.regions[3]? = some (el (sp m0) (hl xs + b), 32) := by rw [hR]; show some (g 51, 32) = _; rw [g51]
  have r4 : E.regions[4]? = some (el (reg m0 .rdi) (hl xs), 32) := by rw [hR]; show some (g 54, 32) = _; rw [g54]
  have hr4 : E.vars 4 = BitVec.ofNat 64 xs.length := (fixed45 hpre hA).1
  have v50 : (Sym.var 50).eval E = el (sp m0) a := g50
  have v51 : (Sym.var 51).eval E = el (sp m0) (hl xs + b) := g51
  have lend : (Sym.bin .add .W64 (.lit 32) (.var 52)).eval E = el (sp m0) p := by
    rw [ev_add, ev_lit, ev_var, BitVec.add_comm]; exact g52
  have rend : (Sym.bin .add .W64 (.lit 32) (.var 53)).eval E = el (sp m0) (hl xs + q) := by
    rw [ev_add, ev_lit, ev_var, BitVec.add_comm]; exact g53
  have elN : ∀ {i : Nat}, i ≤ 48 → (el (sp m0) i).toNat = (lc m0).toNat + (64 + 32 * i) := fun hi => by
    rw [el_sp, lc_add_toNat (by omega) (by omega)]
  have hsl : ∀ {i j : Nat}, i ≤ 47 → j ≤ 47 → (el (sp m0) i = el (sp m0) j ↔ i = j) := fun hi hj => by
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [elN (by omega), elN (by omega)] at this
      omega
    · rintro rfl; rfl
  have hcO : cO.eval E = decide (a < p) := by
    show (SBool.cmp .ult .W64 (.var 50) (.bin .add .W64 (.lit 32) (.var 52))).eval E = _
    rw [ev_ult, v50, lend, elN (by omega), elN (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have nl : (Sym.bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 50)
      (.bin .add .W64 (.lit 32) (.var 52))) (.lit 1) (.lit 0))) (.lit 5)) (.var 50)).eval E =
        el (sp m0) (if a < p then a + 1 else a) := by
    show (Sym.bin .add .W64 (o32 cO) (.var 50)).eval E = _
    rw [ev_add, ev_o32, hcO, v50]
    by_cases hap : a < p <;> simp only [hap, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [el_succ']
    · rw [BitVec.zero_add]
  have nr : (Sym.bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 (.var 50)
      (.bin .add .W64 (.lit 32) (.var 52)))) (.lit 1) (.lit 0))) (.lit 5)) (.var 51)).eval E =
        el (sp m0) (if a < p then hl xs + b else hl xs + b + 1) := by
    show (Sym.bin .add .W64 (o32 (.not cO)) (.var 51)).eval E = _
    rw [ev_add, ev_o32, ev_not, hcO, v51]
    by_cases hap : a < p <;> simp only [hap, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    · rw [BitVec.zero_add]
    · rw [el_succ']
  -- the ends meet
  have meetO : xs.length % 2 = 1 →
      el (sp m0) (if a < p then a + 1 else a) = el (sp m0) p ∧
        el (sp m0) (if a < p then hl xs + b else hl xs + b + 1) = el (sp m0) (hl xs + q) := fun ho => by
    have := (hodd ho).1
    by_cases hap : a < p <;> simp only [hap, ↓reduceIte] at this ⊢ <;> constructor <;> congr 1 <;> omega
  have meetE : xs.length % 2 = 0 → el (sp m0) a = el (sp m0) p ∧ el (sp m0) (hl xs + b) = el (sp m0) (hl xs + q) :=
    fun he => by obtain ⟨e1, e2, -⟩ := hev he; rw [e1, e2]; exact ⟨rfl, rfl⟩
  -- the return
  have ret : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval E) → exitOk 48 od.toCut Sy (.var 16) (limR 4 0 32) = true →
      rt.Inv σ st'.data.dmem → EAt st'.data (reg m0 .rdi) (out ueKey.key W (hl xs)) →
      Next k S rt σ xs m0 11 g st.data st' := by
    intro st' Sy hm hpc hok hinv' hv'
    obtain ⟨e1, e2, e3, e5⟩ := hA.exit hm hpc hok
    refine .inl (.inl ⟨e1, e2, post_of hpre.1 (show 48 ≤ S by omega) hA rfl rfl (lim := [(4, 0, 32)])
      (fun a h => rest_sl hpre r4 (by omega) h g) e3 ((Coarsen.df_leaf hm).trans hdf)
      (hA.kept.trans (hm.kept_ro hA.wf)) (e5.mono fun a h => h.imp_left fun h => ?_) hinv' hv' hop hos⟩)
    rcases inLim_append.mp h with h | h
    · exact inLim_append.mpr (.inl h)
    rcases inLim_append.mp h with h | h
    · exact inLim_append.mpr (.inl h)
    · exact inLim_append.mpr (.inr h)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOd
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    dsimp only at c1 c2 c3
  · -- odd, the right end missed: ruled out
    rw [ev_not, ev_odd hr4, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    rw [ev_not, ev_testc, Bool.not_not, ev_not, ev_eq, nr, rend, (meetO (by omega)).2] at c1
    simp at c1
  · -- odd: the middle element, the return
    rw [ev_not, ev_odd hr4, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨-, hlt, hset⟩ := hodd (by omega)
    have hx : UsizeEAt E.mem0 (E.base (if cO.eval E then 2 else 3) + BitVec.ofNat 64 0)
        (W.getD (if a < p then a else hl xs + b) default) := by
      rw [hcO]
      by_cases hap : a < p <;> simp only [hap, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      · rw [Env.base_eq r2, ofNat0, getD_eq (by omega)]
        exact hW _ (by omega)
      · rw [Env.base_eq r3, ofNat0, getD_eq (by omega)]
        exact hW _ (by omega)
    have px := put_at hm r4 cOd1 (by omega) (fun w _ => ev_iteLoad cO 2 3 (8 * w)) hx
    rw [ofNat0] at px
    obtain ⟨hinv', hv', -, -⟩ := leaf_two hpre hSt hA rfl hm r4 r4 wwOd1 hVl (by omega) (by omega) hinv hV px px
      (M := W) (by omega) hW
    rw [List.set_set, hset] at hv'
    exact .done _ (ret hm hpc okOdRet1 hinv' hv')
  · -- odd, the left end missed: ruled out
    rw [ev_test1] at c1
    cases c1
  · rw [ev_not, ev_odd hr4, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    rw [ev_eq, nl, lend, (meetO (by omega)).1] at c2
    simp at c2
  · rw [ev_test1] at c1
    cases c1
  · rw [ev_not, ev_odd hr4, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, ev_eq, v50, lend, (meetE c3).1] at c2
    simp at c2
  · rw [ev_not, ev_odd hr4, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, ev_testc, Bool.not_not, ev_not, ev_eq, v51, rend, (meetE c3).2] at c1
    simp at c1
  · -- even: the return
    rw [ev_not, ev_odd hr4, Bool.not_eq_false', decide_eq_true_eq] at c3
    obtain ⟨-, -, hVo⟩ := hev c3
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre.1 (show 48 ≤ S by omega) usizeEAt_local hA rfl hm wwOd7 (by decide) hinv
      hVl hV
    rw [hVo] at hv'
    exact .done _ (ret hm hpc okOdRet7 hinv' hv')

end

end

end ProverAsm.Bus.X64.Sort.SmallE
