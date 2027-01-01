module

public import ProverAsm.Bus.X64.LeafFill.RowLoop

/-!
# `LeafBlock::fill`: all the rows

- `uv_step`: a row's end, back to the loop's head;
- `sh_step`: the loop's head, which at the first row skips the slots that the lanes did; `rows_loop`: all the rows, to the return (`Fin`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (srcVal colAt Source)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

public section

theorem end_iff' {a : BitVec 64} {u v : Nat} (h1 : u ≤ v) (h3 : v < 2 ^ 64) :
    (a + BitVec.ofNat 64 u).toNat = (a + BitVec.ofNat 64 v).toNat ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  omega

/-- **The slots left**, as the code counts them: the bytes by `8`, then by `3` through its inverse. -/
theorem left_eval {a b : BitVec 64} {n : Nat} (hn : n < 4096) (h : a = b + BitVec.ofNat 64 (24 * n)) :
    BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 a b) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 12297829382473034411) =
      BitVec.ofNat 64 n := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  rw [sub64, show a - b = BitVec.ofNat 64 (24 * n) by rw [h]; bv_omega, mul64']
  have e : BinOp.apply .shr .W64 (BitVec.ofNat 64 (24 * n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (3 * n) := by
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (24 * n) >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nat64 (by omega), nat64 (by omega)]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, nat64 (by omega), nat64 (by decide), nat64 (by omega)]
  omega

section
variable [Host] {k : Nat} {x : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- **A row's end.** -/
theorem uv_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {j : Nat} (hA : At k x none uv (UvQ x j) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none sh (ShQ x (j + 1) 0) g' st') st := by
  obtain ⟨-, hL, hS⟩ := hA.p
  have hlt := hL.lt
  have hfl : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 154) (.var 154)) (.lit 0)).eval (uv.envAt k g st.data) = !x.lb.onto := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 154) (g 154)) (BitVec.ofNat 64 0) = _
    rw [hL.g154]
    cases x.lb.onto <;> decide
  have next : ∀ {S : SState} {st' : MachineState}, Match (uv.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + sh.i) →
      eOk sUvS uv sh [] 8 [] S [(8, 0, 24)] = true → rowOk S x.lb.onto = true → ∃ g', At k x none sh (ShQ x (j + 1) 0) g' st' :=
    fun {S st'} hm hpc hok ho ↦ by
      obtain ⟨hsl, hou⟩ := uv_writes hx hA hm (eOk_parts hok).1 ho
      refine ⟨gOf sUvS (uv.envAt k g st.data), edge (B := sh) (Q' := ShQ x (j + 1) 0) hx hA hm hpc hok (fun a h ↦ .inl (hou a h)) (flat_reg rfl)
        (fun r hr _ ↦ flat_reg₂ rfl r hr) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
        ⟨hL.g4, hL.g30, hL.tm, hL.kg, hL.g150, hL.g153, hL.g154, .inl rfl, by omega, rfl, ?_, ?_, ?_, hsl⟩⟩
      · show BinOp.apply .add .W64 (g 151) (BitVec.ofNat 64 1) = _
        rw [hL.g151, add64, ← BitVec.ofNat_add]; rfl
      · show (uv.envAt k g st.data).base 8 + BitVec.ofNat 64 24 = _
        rw [env_base (A := uv) (r := 8) (j := 155) (n := 24) rfl, hL.g155, add_ofNat]; rfl
      · have h := gS_eval (env := uv.envAt k g st.data) (v := .var 152) (n := x.zr j) hL.g152
        exact h.trans (congrArg gWord (by show x.z0 + (x.dn + j) + 1 = x.z0 + x.dn + (j + 1); omega))
  refine hA.walk hr hp hx wUv ⟨trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h1 : x.lb.onto = false := by simpa using hfl.symm.trans (holds_cond h (b := true) (by decide +kernel))
    exact .done _ (next h.1 h.2.2 eUvS0 (by rw [h1]; exact vUvN))
  · have h1 : x.lb.onto = true := by simpa using hfl.symm.trans (holds_cond h (b := false) (by decide +kernel))
    exact .done _ (next h.1 h.2.2 eUvS1 (by rw [h1]; exact vUvO))

/-- What a row's start keeps of the loop's head. -/
theorem ShQ.rg (hx : Ok x) {j w : Nat} (hA : At k x none sh (ShQ x j w) g st) (hlt : x.dn + j < x.n) {G : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ i, rKept i = true → i ≠ 151 → i ≠ 155 → G i = g i) (h151 : G 151 = BitVec.ofNat 64 (x.dn + j))
    (h155 : G 155 = x.op + BitVec.ofNat 64 (24 * (x.dn + j))) (hS : Same x st.data d) : RG x j G d := by
  have h := hA.p.2
  have m := fun i (a : rKept i = true) (b : i ≠ 151) (c : i ≠ 155) ↦ hg i a b c
  exact ⟨(m 4 (by decide) (by decide) (by decide)).trans h.g4, (m 8 (by decide) (by decide) (by decide)).trans (hA.fixed.regs .r8),
    (m 9 (by decide) (by decide) (by decide)).trans ((hA.fixed.regs .r9).trans (BitVec.eq_of_toNat_eq (by
      rw [hx.ncols, nat64 (by rw [← hx.ncols]; exact BitVec.isLt _)]))),
    (m 30 (by decide) (by decide) (by decide)).trans h.g30,
    ⟨(m 35 (by decide) (by decide) (by decide)).trans h.tm.1, (m 36 (by decide) (by decide) (by decide)).trans h.tm.2⟩,
    ⟨(m 71 (by decide) (by decide) (by decide)).trans h.kg.1, (m 72 (by decide) (by decide) (by decide)).trans h.kg.2.1,
      (m 73 (by decide) (by decide) (by decide)).trans h.kg.2.2.1, by rw [m 49 (by decide) (by decide) (by decide)]; exact h.kg.2.2.2⟩,
    inp_move hx (fun a ha ↦ hA.rd_kept hx (by decide) (by decide) (.inl ha)) hS, (m 150 (by decide) (by decide) (by decide)).trans h.g150,
    (m 153 (by decide) (by decide) (by decide)).trans h.g153, (m 154 (by decide) (by decide) (by decide)).trans h.g154, hlt, h151, h155,
    ((m 152 (by decide) (by decide) (by decide)).trans h.g152).trans (congrArg gWord (Nat.add_assoc _ _ _)), hS.slots hx (rowsA_lt x j) h.sl⟩

/-- **The return.** -/
theorem fin_of (hx : Ok x) {j w : Nat} (hA : At k x none sh (ShQ x j w) g st) (hj : x.dn + j = x.n) {S : SState} {st' : MachineState}
    (hm : Match (sh.envAt k g st.data) S st'.data) (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (sh.envAt k g st.data)))
    (hok : exitOk 320 sh.toCut S (.var 16) [(0, 0, 320)] = true) (ha : S.reg .rax = some (.var 3)) (hd : S.reg .rdx = some (.var 2)) :
    Fin x st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  obtain ⟨⟨-, σ, hn, hb⟩, hQ⟩ := hA.p
  have hw : writesWithin S [(0, 0, 320)] = true := by
    have h := hok
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hS := same_of hA hm hw (by decide)
  refine ⟨h1, h2, h3, h4.mono fun q hq ↦ ?_, ⟨σ, hS.core hx hm.df hA.kept hn hb⟩, (hm.regs .rax _ ha).trans (g3_eq hA),
    (hm.regs .rdx _ hd).trans (g2_eq hA), ?_⟩
  · rcases hq with hq | hq | hq | hq
    · refine .inl ?_
      obtain ⟨q', hq', b, n, hr, h1, h2⟩ := hq
      have e : q' = (0, 0, 320) := by
        rcases List.mem_append.mp hq' with h | h <;> exact List.mem_singleton.mp h
      subst e
      have hr0 : (sh.envAt k g st.data).regions[0]? = some (x.fb, 328) := by rw [env_reg (A := sh) (r := 0) (j := 17) (n := 328) rfl, hA.g17]
      rw [hr0] at hr
      cases hr
      exact ⟨by simpa using h1, by simpa using h2⟩
    · exact hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
  · rw [fill_eq, show x.n - x.dn = j by omega]
    exact hS.slots hx (rowsA_lt x j) hQ.sl

/-- **The loop's head**: the return, or a row's start. -/
theorem sh_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {j w : Nat} (hA : At k x none sh (ShQ x j w) g st) :
    Eventually ρ.tr (fun st' ↦ Fin x st' ∨ (x.dn + j < x.n ∧ ∃ g', At k x none uv (UvQ x j) g' st')) st := by
  obtain ⟨-, hQ⟩ := hA.p
  have hsm := hx.small
  have hfew := hx.few
  have hle := hQ.le
  have hnN : x.n ≤ x.N := Nat.min_le_right _ _
  have hop : x.op.toNat + 24 * x.N ≤ 2 ^ 64 := hx.slots.1
  have hwn : w ≤ x.dn + j := by rcases hQ.skip with h | h <;> omega
  have c36 := zero_eval (env := sh.envAt k g st.data) (v := .var 36) (n := x.T) (by omega) hQ.tm.2
  have cw := zero_eval (env := sh.envAt k g st.data) (v := .var 156) (n := w) (by omega) hQ.g156
  have cn : ∀ {c : SBool} {b : Bool} {env : Env}, (SBool.not c).eval env = b → c.eval env = !b := fun {c b env} h ↦ by
    rw [← h]; exact (Bool.not_not _).symm
  have cend : (SBool.cmp .eq .W64 (.var 155) (.var 150)).eval (sh.envAt k g st.data) = decide (x.dn + j - w = x.n) := by
    show CmpOp.apply .eq .W64 (g 155) (g 150) = _
    rw [hQ.g155, hQ.g150, eq64]
    congr 1
    rw [end_iff' (by omega) (by omega)]
    exact propext ⟨fun h ↦ by omega, fun h ↦ by rw [h]⟩
  have crem : w ≠ 0 → (SBool.not (.cmp .ult .W64 (.var 156) (.bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 150) (.var 155)) (.lit 3))
      (.lit 12297829382473034411)))).eval (sh.envAt k g st.data) = decide (x.n ≤ x.dn) := fun hw ↦ by
    have hs := hQ.skip.resolve_left hw
    show (!(CmpOp.apply .ult .W64 (g 156) (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (g 150) (g 155)) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 12297829382473034411)))) = _
    rw [left_eval (n := x.n) (by omega) (by
      rw [hQ.g150, hQ.g155, show x.dn + j - w = 0 by omega]
      exact congrArg (· + BitVec.ofNat 64 (24 * x.n)) (BitVec.add_zero x.op).symm), hQ.g156, nlt_eval (by omega) (by omega), hs.1]
  -- the registers of a row's start
  have h1 : BinOp.apply .add .W64 (g 156) (g 151) = BitVec.ofNat 64 (x.dn + j) := by
    rw [hQ.g156, hQ.g151, add64, ← BitVec.ofNat_add]; congr 1; omega
  have h5 : BinOp.apply .add .W64 (g 155) (BinOp.apply .mul .W64 ((tri (.var 156)).eval (sh.envAt k g st.data)) (BitVec.ofNat 64 8)) =
      x.op + BitVec.ofNat 64 (24 * (x.dn + j)) := by
    have e3 : (tri (.var 156)).eval (sh.envAt k g st.data) = BitVec.ofNat 64 (3 * w) := tri_eval hQ.g156
    rw [e3, hQ.g155, add64, mul64', ← BitVec.ofNat_mul, add_ofNat]
    congr 2; omega
  have hz : ∀ {v : BitVec 64}, v = BitVec.ofNat 64 (x.dn + j) → BinOp.apply .add .W64 v (g 4) = BitVec.ofNat 64 (x.zr j) := fun {v} h ↦ by
    rw [h, hQ.g4, add64, ← BitVec.ofNat_add, Nat.add_comm]
  have zs : ∀ {G : Nat → BitVec 64}, (∀ i, 160 ≤ i → i < 166 → G i = 0) → USum x j 0 G := fun h c hc ↦ by
    rw [h _ (by omega) (by omega), h _ (by omega) (by omega), psum_zero, lm_zero, red_def]
    simp
  have keep : ∀ {σ : List (Nat × Sym)}, σ.all (fun q ↦ decide (q.1 = 151 ∨ q.1 = 155) || !rKept q.1) = true → ∀ {env : Env} (i : Nat),
      rKept i = true → i ≠ 151 → i ≠ 155 → gOf σ env i = env.vars i := fun {σ} hσ {env} i hi h1 h2 ↦ gOf_none fun q hq he ↦ by
    have := List.all_eq_true.mp hσ q hq
    rw [he, hi] at this
    simp at this
    omega
  have toUt : ∀ {S : SState} {st' : MachineState} {σ : List (Nat × Sym)}, Match (sh.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + ut.i) →
      eOk σ sh ut [.out, .rd] 8 [] S [] = true → RG x j (gOf σ (sh.envAt k g st.data)) st'.data → USum x j 0 (gOf σ (sh.envAt k g st.data)) →
      gOf σ (sh.envAt k g st.data) 157 = BitVec.ofNat 64 (x.zr j) → gOf σ (sh.envAt k g st.data) 158 = g 35 → 0 < x.T →
      Eventually ρ.tr (fun st' ↦ ∃ g', At k x none uv (UvQ x j) g' st') st' := fun {S st' σ} hm hpc hok hR hU h7 h8 hT ↦ by
    have h8' : gOf σ (sh.envAt k g st.data) 158 = x.tp + BitVec.ofNat 64 (48 * 0) := (h8.trans hQ.tm.1).trans (BitVec.add_zero _).symm
    refine ut_loop hr hp hx rfl (edgeF (B := ut) (Q' := UtQ x j 0) hx hA hm hpc hok (l := [(155, 24), (158, 48)]) rfl (by decide) (fun r q hq ↦ ?_)
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun _ ↦ ⟨hR, hU, hT, h7, h8'⟩)
    rcases r with _ | _ | r
    · cases hq
      exact ⟨hR.out1 hx, fun h ↦ by cases h⟩
    · cases hq
      exact ⟨by show InK x .rd (gOf σ (sh.envAt k g st.data) 158) 48; rw [h8']; exact inK_tm hx (by omega) (by decide), fun h ↦ by cases h⟩
    · cases hq
  have toUv : ∀ {S : SState} {st' : MachineState} {σ : List (Nat × Sym)}, Match (sh.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + uv.i) →
      eOk σ sh uv [.out] 8 [] S [] = true → RG x j (gOf σ (sh.envAt k g st.data)) st'.data → USum x j 0 (gOf σ (sh.envAt k g st.data)) → x.T = 0 →
      ∃ g', At k x none uv (UvQ x j) g' st' := fun {S st' σ} hm hpc hok hR hU hT ↦
    ⟨_, edgeF (B := uv) (Q' := UvQ x j) hx hA hm hpc hok (l := [(155, 24)]) rfl (by decide) (out_reg1 hx hR rfl) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) fun _ ↦ ⟨hR, by rw [hT]; exact hU⟩⟩
  refine hA.walk hr hp hx wSh ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have a := cw.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 156))) (b := true) (by decide +kernel)))
    have hw : w ≠ 0 := by simpa using a
    have b := (crem hw).symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at b
    exact .done _ (.inl (fin_of hx hA (by omega) h.1 h.2.2 xSh0 rSh.1 rSh.2.1))
  · have a := cw.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 156))) (b := true) (by decide +kernel)))
    have hw : w ≠ 0 := by simpa using a
    have b := (crem hw).symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at b
    have t := c36.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 36))) (b := true) (by decide +kernel)))
    have hT : x.T ≠ 0 := by simpa using t
    have hj0 := (hQ.skip.resolve_left hw).2
    have hlt : x.dn + j < x.n := by omega
    have hR := ShQ.rg hx hA hlt (G := gOf sShT1 (sh.envAt k g st.data)) (keep (by decide)) h1 h5 (same_of hA h.1 (eOk_parts eShT1).1 (by decide))
    exact (toUt h.1 h.2.2 eShT1 hR (zs fun i h1 h2 ↦ by interval_cases i <;> rfl) (hz h1) rfl (by omega)).monoR fun _ h ↦ .inr ⟨hlt, h⟩
  · have a := cw.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 156))) (b := true) (by decide +kernel)))
    have hw : w ≠ 0 := by simpa using a
    have b := (crem hw).symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at b
    have t := c36.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 36))) (b := false) (by decide +kernel)))
    have hT : x.T = 0 := by simpa using t
    have hj0 := (hQ.skip.resolve_left hw).2
    have hlt : x.dn + j < x.n := by omega
    have hR := ShQ.rg hx hA hlt (G := gOf (skip ++ sU0) (sh.envAt k g st.data)) (keep (by decide)) h1 h5 (same_of hA h.1 (eOk_parts eShV1).1 (by decide))
    exact .done _ (.inr ⟨hlt, toUv h.1 h.2.2 eShV1 hR (zs fun i h1 h2 ↦ by interval_cases i <;> rfl) hT⟩)
  · have a := cw.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 156))) (b := false) (by decide +kernel)))
    have hw : w = 0 := by simpa using a
    have b := cend.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at b
    exact .done _ (.inl (fin_of hx hA (by omega) h.1 h.2.2 xSh3 rSh.2.2.1 rSh.2.2.2))
  · have a := cw.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 156))) (b := false) (by decide +kernel)))
    have hw : w = 0 := by simpa using a
    have b := cend.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at b
    have t := c36.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at t
    have hlt : x.dn + j < x.n := by omega
    have hR := ShQ.rg hx hA hlt (G := gOf sU0 (sh.envAt k g st.data)) (keep (by decide)) (by rw [← Nat.sub_zero (x.dn + j), ← hw]; exact hQ.g151)
      (by rw [← Nat.sub_zero (x.dn + j), ← hw]; exact hQ.g155) (same_of hA h.1 (eOk_parts eShV0).1 (by decide))
    exact .done _ (.inr ⟨hlt, toUv h.1 h.2.2 eShV0 hR (zs fun i h1 h2 ↦ by interval_cases i <;> rfl) t⟩)
  · have a := cw.symm.trans (cn (holds_cond h (c := .not (zeroS (.var 156))) (b := false) (by decide +kernel)))
    have hw : w = 0 := by simpa using a
    have b := cend.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at b
    have t := c36.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at t
    have hlt : x.dn + j < x.n := by omega
    have h151 : g 151 = BitVec.ofNat 64 (x.dn + j) := by rw [hQ.g151, hw, Nat.sub_zero]
    have hR := ShQ.rg hx hA hlt (G := gOf sShT0 (sh.envAt k g st.data)) (keep (by decide)) h151
      (by rw [← Nat.sub_zero (x.dn + j), ← hw]; exact hQ.g155) (same_of hA h.1 (eOk_parts eShT0).1 (by decide))
    exact (toUt h.1 h.2.2 eShT0 hR (zs fun i h1 h2 ↦ by interval_cases i <;> rfl) (hz h151) rfl (by omega)).monoR fun _ h ↦ .inr ⟨hlt, h⟩

/-- **All the rows**, to the return. -/
theorem rows_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {n : Nat} : ∀ {j w : Nat} {g : Nat → BitVec 64} {st : MachineState}, x.n - (x.dn + j) = n →
    At k x none sh (ShQ x j w) g st → Eventually ρ.tr (Fin x) st := by
  induction n with
  | zero =>
    intro j w g st hn hA
    refine (sh_step hr hp hx hA).monoR fun _ h ↦ h.elim id fun ⟨h, _⟩ ↦ absurd h (by omega)
  | succ n ih =>
    intro j w g st hn hA
    refine (sh_step hr hp hx hA).bindR fun st1 h ↦ ?_
    rcases h with h | ⟨-, g1, h1⟩
    · exact .done _ h
    · exact (uv_step hr hp hx h1).bindR fun st2 ⟨g2, h2⟩ ↦ ih (by omega) h2

end

end

end ProverAsm.Bus.X64.LeafFill
