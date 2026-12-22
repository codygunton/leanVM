module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Scan

/-!
# `quicksort`'s first partition: from the pivot's choice

`pk_step`: the limit less one saved; with an ancestor pivot to its comparison (`an`); without, the
scan from `cur`'s word `0` to the pivot: its unrolled loop (`a0`, at least four words before the
pivot), its single-word loop (`b0`), or the pivot's turn (`pv`, the pivot `cur`'s word `0`). The
pivot's bounds check, the scratch's (`k ≥ n`) and the copy at `pp = n` are refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The ghosts the loop's facts read. -/
abbrev lfJ : List Nat := [22, 23, 24, 25, 26, 18, 19, 20, 21, 42]

/-- **The loop's facts at other ghosts** that agree on `lfJ`. -/
theorem LF.ghosts {ℓ : Nat} {A cur B : List Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : LF L ℓ m0 sizes xs A cur B e c g d) (f : ∀ j, j ∈ lfJ → g' j = g j) :
    LF L ℓ m0 sizes xs A cur B e c g' d := by
  obtain ⟨⟨e18, e19, e20, e21, e42⟩, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩ := h
  refine ⟨⟨by rw [f 18 (by simp)]; exact e18, by rw [f 19 (by simp)]; exact e19,
    by rw [f 20 (by simp)]; exact e20, by rw [f 21 (by simp)]; exact e21,
    by rw [f 42 (by simp)]; exact e42⟩,
    ⟨by rw [f 22 (by simp)]; exact e22, by rw [f 23 (by simp)]; exact e23, hv, hperm, hks⟩, h33,
    by rw [f 25 (by simp)]; exact e25, hℓ, hℓL, ?_⟩
  unfold Anc; rw [f 24 (by simp)]; exact hanc

/-- An edge's ghosts outside `σ'` kept, on `lfJ`. -/
theorem fix_of {σ' : List (Nat × Sym)} {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (h : lfJ.all (fun j => decide (sv σ' j = .var j)) = true) :
    ∀ j, j ∈ lfJ → gOf σ' (B.envAt k g d) j = g j := fun j hj => by
  have := List.all_eq_true.mp h j hj
  simp only [decide_eq_true_eq] at this
  show (sv σ' j).eval _ = _
  rw [this]
  rfl

omit [Host] in
/-- The pivot at other ghosts that agree on `lfJ`. -/
theorem Piv.ghosts {cur : List Nat} {pp : Nat} {g g' : Nat → BitVec 64} (h : Piv cur pp g)
    (f : ∀ j, j ∈ lfJ → g' j = g j) : Piv cur pp g' :=
  ⟨h.1, by rw [f 26 (by simp), f 22 (by simp)]; exact h.2⟩

/-- **The scan's start** from `pk`: the scan's ghosts at `cur`'s word `0`, its end `pp`. -/
theorem pk_scan (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) pk (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c)) g st)
    (hlf : LF L ℓ m0 sizes xs A cur B e c g d) (hℓ0 : 1 ≤ ℓ) (hpv : Piv cur pp g)
    {σ' : List (Nat × Sym)}
    (e28 : gOf σ' (pk.envAt k g st.data) 28 = BitVec.ofNat 64 (cur.getD pp 0))
    (e43 : gOf σ' (pk.envAt k g st.data) 43 = sp)
    (e44 : gOf σ' (pk.envAt k g st.data) 44 = BitVec.ofNat 64 sizes.length)
    (e30 : gOf σ' (pk.envAt k g st.data) 30 = (pk.envAt k g st.data).vars 22)
    (e31 : gOf σ' (pk.envAt k g st.data) 31 =
      (add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8))).eval (pk.envAt k g st.data))
    (e32 : gOf σ' (pk.envAt k g st.data) 32 = 0#64)
    (e34 : gOf σ' (pk.envAt k g st.data) 34 = ppS.eval (pk.envAt k g st.data))
    (hfix : ∀ j, j ∈ lfJ → gOf σ' (pk.envAt k g st.data) j = g j) :
    Scan L ℓ m0 sizes xs A cur B e c sp pp 0 pp (gOf σ' (pk.envAt k g st.data)) d := by
  set E := pk.envAt k g st.data
  obtain ⟨-, ⟨-, e23, -, hperm, -⟩, -⟩ := _root_.id hlf
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  refine ⟨hlf.ghosts hfix, hℓ0, hpv.ghosts hfix, e28, e43, e44,
    by rw [e30, hfix 22 (by simp)]; simp; rfl, ?_, by rw [e32]; simp, ?_, Nat.zero_le _, .inl rfl,
    parts_nil⟩
  · rw [e31, ev_add, ev_mulLit (E := E) (a := .var 23) (y := cur.length) e23, Nat.sub_zero, Nat.mul_comm]
    exact congrArg (· + _) (hA.fixed.regs .rdx)
  · have := hpv.1
    rw [e34]
    exact ev_ppS (E := E) hpv.2 (by omega)

omit [Host] in
/-- `a < a + x` when `a + x` does not wrap: `x` is positive. -/
theorem ult_add_ofNat {a : BitVec 64} {x : Nat} (h : a.toNat + x < 2 ^ 64) :
    decide (a.toNat < (a + BitVec.ofNat 64 x).toNat) = decide (0 < x) := by
  rw [toNat_add_ofNat _ _ h]
  by_cases hx : 0 < x <;> simp [hx]

/-- **The pivot's choice** (`pk`): with an ancestor pivot to its comparison (`an`); without, the
scan's start at the unrolled loop (`a0`, at least four words before the pivot), the single-word loop
(`b0`) or the pivot's turn (`pv`, the pivot `cur`'s word `0`). The scratch's bounds check, the
pivot's and the copy at `pp = n` refuted. -/
theorem pk_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) pk (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c))
      g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ pp g, At2 k m0 128 (Out σ S m0) (Hv m0) an
        (Pq rt σ S m0 an (PAN L ℓ m0 sizes xs A cur B e c pp)) g st) ∨
      (∃ pp t g, At2 k m0 128 (Out σ S m0) (Hv m0) a0
        (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp 0 t)) g st) ∨
      (∃ pp t g, At2 k m0 128 (Out σ S m0) (Hv m0) b0
        (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp 0 t)) g st) ∨
      (∃ pp g, At2 k m0 128 (Out σ S m0) (Hv m0) pv
        (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st) ∨
      AtStop st) st := by
  obtain ⟨-, -, hreg, -, ⟨hlf, hℓ0, pp, hpv⟩⟩ := hA.p
  obtain ⟨hclo, ⟨e22, e23, hv, hperm, -⟩, -, -, -, -, hanc⟩ := _root_.id hlf
  obtain ⟨-, -, hn, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hend := v_end hpre
  have hpp := hpv.1
  have hkeep := keeps_at hpre hS hA frameCut_pk
  set E := pk.envAt k g st.data with hE
  have h23 : E.vars 23 = BitVec.ofNat 64 cur.length := e23
  have h22 : (E.vars 22).toNat = (reg m0 .rdi).toNat + 8 * A.length := by
    show (g 22).toNat = _
    rw [e22, toNat_add_ofNat _ _ (by omega)]
  have h26 : E.vars 26 = E.vars 22 + BitVec.ofNat 64 (8 * pp) := hpv.2
  have hppS : ppS.eval E = BitVec.ofNat 64 pp := ev_ppS h26 (by omega)
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD pp 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * pp), 8) by
      rw [← hpv.2]; rfl) hvc hpp
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl hclo.2.2.2.1 hkeep
  have hw := cur_word hpre hperm (getD_mem hpp)
  have hslen := slen_lt hpre
  have hfr : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true → LF L ℓ m0 sizes xs A cur B e c g st'.data :=
    fun hm hw => hlf.keep hpre fun a ha => frame_kept hpre hS hA frameCut_pk hm hw (a := a) ha
  have hP0 : (SBool.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64 ppS (.lit 8)))).eval E =
      decide (0 < 8 * pp) := by
    rw [ev_ult, ev_vAt hppS]; exact ult_add_ofNat (by show (E.vars 22).toNat + _ < _; rw [h22]; omega)
  have hP3 : (SBool.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64
      (Sym.ite (.not (.cmp .ult .W64 ppS (.lit 3))) (.bin .sub .W64 ppS (.lit 3)) (.lit 0)) (.lit 8)))).eval E =
      decide (0 < 8 * (pp - 3)) := by
    rw [ev_ult, ev_vAt (ev_sat3 hppS (by omega))]
    exact ult_add_ofNat (by show (E.vars 22).toNat + _ < _; rw [h22]; omega)
  have hpanic : (E.load 5 0 8).toNat < (E.load 4 8 8).toNat := by
    rw [L5, Lsl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt hslen]
    exact hw.1
  have e28 : (Sym.load 5 0 8).eval E = BitVec.ofNat 64 (cur.getD pp 0) := L5
  have e43 : (Sym.load 4 0 8).eval E = sp := load_sp hpre rfl hclo.2.2.2.1 hkeep
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPk
    ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the scratch's bounds check: refuted, `n ≤ |xs|` words
    have c := hc.1
    change (SBool.cmp .ult .W64 (.var 2) (.var 23)).eval E = true at c
    rw [ev_ult, show (Sym.var 2).eval E = reg m0 .rcx from hA.fixed.regs .rcx,
      show (Sym.var 23).eval E = E.vars 23 from rfl, h23, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at c
    exact absurd (of_decide_eq_true c) (by omega)
  · -- the copy at `pp = n`: refuted
    have c := hc.1
    change (SBool.cmp .eq .W64 ppS (.var 23)).eval E = true at c
    rw [ev_eq64, hppS, show (Sym.var 23).eval E = E.vars 23 from rfl, h23] at c
    have := congrArg BitVec.toNat (of_decide_eq_true c)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by omega)
  · -- the pivot `cur`'s word `0`: its turn (`pv`)
    have c := hc.2.1
    change (!(SBool.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64 ppS (.lit 8)))).eval E)
      = true at c
    rw [hP0] at c
    obtain rfl : pp = 0 := by simp at c; omega
    have hw' := wrPk.2.2.1
    have hk' := keeps_leaf hpre hS hA frameCut_pk hreg.bornVS hm (ww_of_edgeOkF okPkPv).1
    refine .done _ (.inr (.inr (.inr (.inl ⟨0, _, to_pv hpre hS hA frameCut_pk hm hpc okPkPv hk'
      ⟨pk_scan (σ' := σPkPv) hpre hA (hfr hm hw') hℓ0 hpv e28 e43 Lsl rfl rfl rfl rfl
        (fix_of (by decide)),
        ?_⟩⟩))))
    show (add64 (add64 (add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.lit 0)
      (.lit 8))) (.lit 18446744073709551608)).eval E = _
    rw [ev_add, ev_add, ev_add, ev_mulLit (a := .var 23) h23, ev_mulLit (a := .lit 0) (y := 0) rfl,
      show (Sym.var 3).eval E = reg m0 .rdx from hA.fixed.regs .rdx, List.take_zero, List.filter_nil,
      List.length_nil, Nat.sub_zero, Nat.zero_mul, BitVec.add_zero,
      show cur.length * 8 = 8 * (cur.length - 1) + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_assoc,
      show (Sym.lit 18446744073709551608).eval E = BitVec.ofNat 64 18446744073709551608 from rfl,
      show BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 = 0#64 by decide, BitVec.add_zero]
  · -- the pivot's bounds check: refuted
    exact (panic_false hc.1 hpanic).elim
  · -- fewer than four words before the pivot: the single-word loop (`b0`)
    have c := hc.2.1
    change (!(SBool.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64 ppS (.lit 8)))).eval E)
      = false at c
    rw [hP0] at c
    have h0 : 0 < pp := by simp at c; omega
    have hk' := keeps_leaf hpre hS hA frameCut_pk hreg.bornVS hm (ww_of_edgeOkF okPkB0).1
    refine .done _ (.inr (.inr (.inl ⟨pp, pp, _, to_b0 hpre hS hA frameCut_pk hm hpc okPkB0 hk'
      ⟨pk_scan (σ' := σPkB0) hpre hA (hfr hm wrPk.2.2.2.2.1) hℓ0 hpv e28 e43 Lsl rfl rfl rfl rfl
        (fix_of (by decide)),
        ev_vAt hppS, h0⟩⟩)))
  · -- the pivot's bounds check: refuted
    exact (panic_false hc.1 hpanic).elim
  · -- at least four words before the pivot: the unrolled loop (`a0`)
    have c := hc.2.1
    change (!(SBool.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64
      (Sym.ite (.not (.cmp .ult .W64 ppS (.lit 3))) (.bin .sub .W64 ppS (.lit 3)) (.lit 0))
      (.lit 8)))).eval E) = false at c
    rw [hP3] at c
    have h4 : 4 ≤ pp := by simp at c; omega
    have hk' := keeps_leaf hpre hS hA frameCut_pk hreg.bornVS hm (ww_of_edgeOkF okPkA0).1
    refine .done _ (.inr (.inl ⟨pp, pp, _, to_a0 hpre hS hA frameCut_pk hm hpc okPkA0 hk'
      ⟨pk_scan (σ' := σPkA0) hpre hA (hfr hm wrPk.2.2.2.2.2.2.1) hℓ0 hpv e28 e43 Lsl rfl rfl rfl rfl
        (fix_of (by decide)),
        ev_vAt (ev_sat3 hppS (by omega)), h4⟩⟩))
  · -- an ancestor pivot (`an`)
    have c := hc.1
    change (SBool.cmp .eq .W64 (.var 24) (.lit 0)).eval E = false at c
    rw [ev_eq64] at c
    have h24 : g 24 ≠ 0 := fun h => by
      simp only [decide_eq_false_iff_not] at c
      exact c (by rw [show (Sym.var 24).eval E = g 24 from rfl, h]; rfl)
    obtain ⟨e24, -⟩ := hanc.resolve_left h24
    have hk' := keeps_leaf hpre hS hA frameCut_pk hreg.bornVS hm (ww_of_edgeOkF okPkAn).1
    have f : ∀ j, j ∈ lfJ → gOf σPkAn E j = g j := fix_of (by decide)
    exact .done _ (.inl ⟨pp, _, to_an hpre hS hA frameCut_pk hm hpc okPkAn hk'
      ⟨(hfr hm wrPk.2.2.2.2.2.2.2).ghosts f, hℓ0, hpv.ghosts f, e28, e24, e24 ▸ h24⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
