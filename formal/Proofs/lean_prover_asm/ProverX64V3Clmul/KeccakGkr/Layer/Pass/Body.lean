module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Calls
import ProverAsm.Heavy

/-!
# `Round::pass`'s claim closures: numbers, and a claim's body between two walks (x86-64)

- `tn_add` and the rest: a symbolic value as a number, and a condition as a statement on numbers. The tactic `ev` rewrites with them, and with facts on the atoms, so that
  `omega` decides the leaves of a walk.
- `Body`: the claim with its buffer at `a` and the sums `v`, the tasks below `t` done. `BufRows`: the first rows of a task in the buffer.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW)
open ProverX64V3Clmul.KeccakGkr.Value (Win)

public section

/-! ## Numbers -/

section
variable [Kraken.Labels] {E : Env} {a b c : Sym}

theorem tn_lit (n : Nat) : ((Sym.lit n).eval E).toNat = n % 18446744073709551616 := BitVec.toNat_ofNat _ _

theorem tn_add : ((Sym.bin .add .W64 a b).eval E).toNat = ((a.eval E).toNat + (b.eval E).toNat) % 18446744073709551616 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; exact BitVec.toNat_add _ _

theorem tn_sub : ((Sym.bin .sub .W64 a b).eval E).toNat = (18446744073709551616 - (b.eval E).toNat + (a.eval E).toNat) % 18446744073709551616 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; exact BitVec.toNat_sub _ _

theorem tn_mul : ((Sym.bin .mul .W64 a b).eval E).toNat = ((a.eval E).toNat * (b.eval E).toNat) % 18446744073709551616 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; exact BitVec.toNat_mul _ _

theorem tn_trunc : ((Sym.un .trunc .W32 a).eval E).toNat = (a.eval E).toNat % 4294967296 := by
  simp only [Sym.eval, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem tn_ite {c : SBool} : ((Sym.ite c a b).eval E).toNat = if c.eval E = true then (a.eval E).toNat else (b.eval E).toNat := by
  rw [Sym.eval]; split <;> rfl

theorem cv_ult : (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]; exact BitVec.ult_eq_decide

theorem cv_eq : (SBool.cmp .eq .W64 a b).eval E = decide ((a.eval E).toNat = (b.eval E).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  exact (beq_eq_decide _ _).trans (decide_eq_decide.2 BitVec.toNat_inj.symm)

theorem cv_not {c : SBool} : (SBool.not c).eval E = !c.eval E := by rw [SBool.eval]
theorem cv_and {c c' : SBool} : (SBool.and c c').eval E = (c.eval E && c'.eval E) := by rw [SBool.eval]
theorem cv_or {c c' : SBool} : (SBool.or c c').eval E = (c.eval E || c'.eval E) := by rw [SBool.eval]

theorem tn_test : ((Sym.bin .and .W64 a a).eval E).toNat = (a.eval E).toNat := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]

/-- The test before a division: both numbers fit in 32 bits. -/
theorem tn_fit : (((Sym.bin .shr .W64 (.bin .or .W64 a b) (.lit 32)).eval E).toNat = 0) ↔ (a.eval E).toNat < 4294967296 ∧ (b.eval E).toNat < 4294967296 := by
  have h := ProverAsm.Commit.X64.Absorb.shr_or_eq_zero (n := (a.eval E).toNat) (w := (b.eval E).toNat) (BitVec.isLt _) (BitVec.isLt _)
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq] at h
  have e : CmpOp.apply .eq .W64 ((Sym.bin .shr .W64 (.bin .or .W64 a b) (.lit 32)).eval E) (BitVec.ofNat 64 0) =
      decide (((Sym.bin .shr .W64 (.bin .or .W64 a b) (.lit 32)).eval E).toNat = 0) := by
    simp only [CmpOp.apply, low_W64]
    exact (beq_eq_decide _ _).trans (decide_eq_decide.2 BitVec.toNat_inj.symm)
  simp only [Sym.eval] at e ⊢
  rw [h] at e
  exact (decide_eq_decide.1 e).symm

end

/-- `ev [facts] at h`: the symbolic conditions of `h` as statements on numbers, with the facts on the atoms. -/
macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [CondsOk, AllOf, cv_ult, cv_eq, cv_not, cv_and, cv_or, tn_test, tn_fit, tn_add, tn_sub, tn_mul, tn_trunc, tn_ite, tn_lit, Nat.reduceMod, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, and_true, $ts,*] at $h:ident)

/-- The leaves of a walk that stop at a directive ask nothing of the return address. -/
macro "ats" : tactic => `(tactic| repeat' first | exact trivial | apply And.intro)

end

@[expose] public section

/-! ## The body -/

/-- **The claim between two walks**: its memory with the words `l`, its slot full with the buffer `a` and the sums `v`, the rows of its tasks below `t` in the table. -/
structure Body [Kraken.Labels] (x : Cx) (a : BitVec 64) (l : List (Nat × BitVec 64)) (v : Fin 8 → ℕ → ℕ) (t : Nat) (d : DataMem) : Prop where
  mem : Mem x (some a) l d
  slot : SlotAt x a v d
  tab : RowsUpTo x t d

/-- The first `j` rows of the task `t` are in the buffer. -/
def BufRows (x : Cx) (a : BitVec 64) (t j : Nat) (d : DataMem) : Prop :=
  ∀ i < j, ∀ w < 4800, WordAt d (a + BitVec.ofNat 64 (38400 * i + 8 * w)) 8 (x.M.row t i w)

end

public section

section
variable [Kraken.Labels] {x : Cx} {WInv : DataMem → Prop} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {l l' : List (Nat × BitVec 64)} {v : Fin 8 → ℕ → ℕ} {t : Nat}

theorem Buf.opt (h : Buf x bs a) : BufO x bs (some a) := fun _ e ↦ by cases e; exact h

/-- **The body after a walk** that writes only locals off the words `l'`. -/
theorem Body.walk (hx : x.Ok WInv) (hb : Buf x bs a) {m m' : MachineData} (h : Body x a l v t m.dmem) (ht : t ≤ x.c.stop) {rs : List (Kd × BitVec 64 × Nat)} {ro : List Nat}
    {ret : BitVec 64} (hr : AllOf (Rg x (some a)) ((.loc, x.B, x.F) :: rs)) (hwf : (wenv m ((x.B, x.F) :: rs.map (·.2)) ro ret).WFRo) {S : SState}
    (hm : Match (wenv m ((x.B, x.F) :: rs.map (·.2)) ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true)
    (hz : limOk ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim l' = true) (hsub : ∀ w ∈ l', w ∈ l) (hlF : ∀ w ∈ l', w.1 + 8 ≤ x.F)
    (hs : ∀ κ, κ ≠ .loc → spares ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim κ = true) :
    Body x a l' v t m'.dmem ∧ ∀ κ, κ ≠ .loc → ∀ q, x.In (some a) κ q → m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨m1, m2⟩ := h.mem.walk hx hb.opt hr hwf hm hl hz hsub hlF
  exact ⟨⟨m1, h.slot.agree hx (m2 .slot (hs _ (by decide))), h.tab.agree hx ht (m2 .tab (hs _ (by decide)))⟩, fun κ hκ ↦ m2 κ (hs κ hκ)⟩

/-- A walk that writes nothing. -/
theorem quiet {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hwf : (wenv m rs ro ret).WFRo) {S : SState}
    (hm : Match (wenv m rs ro ret) S m') (hl : writesWithin S [] = true) (q : BitVec 64) : m'.dmem.get? q = m.dmem.get? q :=
  Value.Win.byte hwf hm hl fun _ h ↦ absurd h List.not_mem_nil

theorem Mem.same {p : Option (BitVec 64)} {d d' : DataMem} (h : Mem x p l d) (hd : ∀ q, d'.get? q = d.get? q) : Mem x p l d' :=
  h.step (fun q hq ↦ by rw [hd]; exact hq) (fun _ _ _ _ ↦ hd _) (fun _ h ↦ h) fun _ _ _ _ ↦ hd _

theorem Body.same (hx : x.Ok WInv) (ht : t ≤ x.c.stop) {d d' : DataMem} (h : Body x a l v t d) (hd : ∀ q, d'.get? q = d.get? q) : Body x a l v t d' :=
  ⟨h.mem.same hd, h.slot.agree (p := some a) hx fun _ _ ↦ hd _, h.tab.agree (p := some a) hx ht fun _ _ ↦ hd _⟩

/-- The registers `rs` are as at the walk's start. -/
@[expose] def stays (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ decide (S.reg r = some (.reg r))

theorem stays_at {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState} (hm : Match (wenv m rs ro ret) S m') {L : List Reg64}
    (h : stays S L = true) : ∀ r ∈ L, reg m' r = reg m r := fun r hr ↦ hm.regs r _ (of_decide_eq_true (List.all_eq_true.1 h r hr))

/-- Word `w` of row `i` is in the buffer. -/
theorem buf_in (hx : x.Ok WInv) {i w o : Nat} (hi : i < x.M.group) (hw : w < 4800) (ho : o < 8) :
    x.In (some a) .buf (a + BitVec.ofNat 64 (38400 * i + 8 * w) + BitVec.ofNat 64 o) := by
  have h1 := (bufBytes_pos hx).2
  refine ⟨a, rfl, ?_⟩
  rw [add_off]
  refine LibcWitness.inRange_ofNat ?_ (by omega)
  show _ < 38400 * x.M.group
  have : 38400 * (i + 1) ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ hi
  omega

theorem BufRows.agree (hx : x.Ok WInv) {j : Nat} (hj : j ≤ x.M.group) {d d' : DataMem} (h : BufRows x a t j d) (hd : ∀ q, x.In (some a) .buf q → d'.get? q = d.get? q) :
    BufRows x a t j d' := fun i hi w hw ↦ (h i hi w hw).of_agree fun _ ho ↦ hd _ (buf_in hx (by omega) hw ho)

/-- A word of the locals, as a number. -/
theorem Mem.loadN {p : Option (BitVec 64)} {m : MachineData} (h : Mem x p l m.dmem) {o n : Nat} (hp : (o, BitVec.ofNat 64 n) ∈ l) (hn : n < 2 ^ 64) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} : ((Sym.load 0 o 8).eval (wenv m ((x.B, x.F) :: rs) ro ret)).toNat = n := by
  rw [h.load hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- A word of a region that the walk loads, as a number. -/
theorem loadN {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {r o n k : Nat} {b : BitVec 64} (hr : rs[r]? = some (b, k))
    (h : WordAt m.dmem (b + BitVec.ofNat 64 o) 8 n) : ((Sym.load r o 8).eval (wenv m rs ro ret)).toNat = n := by
  have hn : n < 2 ^ 64 := by rw [← h.2]; exact wordOf_lt_pow _ _ 8
  have hb : (wenv m rs ro ret).base r = b := by
    show ((rs[r]?).map (·.1)).getD 0 = b
    rw [hr]; rfl
  rw [show (Sym.load r o 8).eval (wenv m rs ro ret) = _ from SlotSlices.ld hb h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

end

/-! ## A task's numbers -/

section
variable [Kraken.Labels] {x : Cx} {WInv : DataMem → Prop} {t : Nat}

/-- **The numbers of a task** of the claim. -/
theorem Cx.Ok.task (hx : x.Ok WInv) (h1 : t < x.c.stop) : x.M.seg t < x.M.segments ∧ x.M.r0 t < x.M.live ∧ x.M.r0 t + x.M.n t ≤ x.M.live ∧ 0 < x.M.n t ∧ x.M.n t ≤ x.M.group ∧
    0 < x.M.tasks ∧ x.M.nTasks < 2 ^ 64 ∧ x.M.live < 2 ^ 64 ∧ x.M.tasks < 2 ^ 64 := by
  have h2 := hx.task_lt h1
  obtain ⟨r1, r2, r3⟩ := x.M.r0_le hx.inp.group.1 hx.inp.tasks h2
  have s := x.M.seg_lt h2
  have f := hx.inp.fit.1
  have g := hx.inp.group
  unfold dstBytes rowBytes at f
  have hl : x.M.live ≤ x.M.live * x.M.segments := Nat.le_mul_of_pos_right _ (by omega)
  have ht : x.M.tasks ≤ x.M.live := by
    rw [hx.inp.tasks]
    refine Nat.div_le_of_le_mul ?_
    have := Nat.le_mul_of_pos_left x.M.live g.1
    have : x.M.group + x.M.live ≤ x.M.group * x.M.live + 1 := by
      obtain ⟨g', hg⟩ : ∃ g', x.M.group = g' + 1 := ⟨x.M.group - 1, by omega⟩
      obtain ⟨l', hl⟩ : ∃ l', x.M.live = l' + 1 := ⟨x.M.live - 1, by omega⟩
      rw [hg, hl, Nat.succ_mul, Nat.mul_succ]
      omega
    omega
  have hn : x.M.nTasks ≤ x.M.live * x.M.segments := by
    unfold PassModel.nTasks
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ht
  exact ⟨s, r1, r2, r3, Nat.min_le_right _ _, x.M.pos h2, by omega, by omega, by omega⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
