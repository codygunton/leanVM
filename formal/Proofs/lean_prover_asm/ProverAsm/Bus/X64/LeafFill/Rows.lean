module

public import ProverAsm.Bus.X64.LeafFill.Extract

/-!
# `LeafBlock::fill`: a term at one row

The rows' loop over the terms, as the lanes' (`Terms`), one row a turn: `RG` is what a turn keeps, `USum` the unreduced sums of the first `i`
terms; `ut_step` goes from the head of the loop over the terms to the accumulation, `ut_loop` over all the terms.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (srcVal colAt Source)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

@[expose] public section

/-- Row `j` after the lanes, in the block. -/
abbrev Ctx.zr (x : Ctx) (j : Nat) : Nat := x.z0 + (x.dn + j)

/-- **What a turn of the rows' loop keeps.** -/
structure RG (x : Ctx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g4 : g 4 = BitVec.ofNat 64 x.z0
  g8 : g 8 = reg x.m0 .r8
  g9 : g 9 = BitVec.ofNat 64 x.cols.length
  g30 : g 30 = BitVec.ofNat 64 x.n
  tm : TmG x g
  kg : KG x g
  inp : ∀ a, x.inputs a → d.dmem.get? a = x.m0.dmem.get? a
  g150 : g 150 = x.op + BitVec.ofNat 64 (24 * x.n)
  g153 : g 153 = x.tp + BitVec.ofNat 64 (48 * x.T)
  g154 : g 154 = BitVec.ofNat 64 (if x.lb.onto then 1 else 0)
  lt : x.dn + j < x.n
  g151 : g 151 = BitVec.ofNat 64 (x.dn + j)
  g155 : g 155 = x.op + BitVec.ofNat 64 (24 * (x.dn + j))
  g152 : g 152 = gWord (x.zr j)
  sl : SlotsAt d.dmem x.op (x.rowsA j).1

/-- The unreduced sums of the first `i` terms. -/
def USum (x : Ctx) (j i : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ c < 3, red (g (160 + 2 * c)) (g (161 + 2 * c)) = lm (x.psum (x.zr j) i) c

/-- The term's coefficient. -/
def UCo (x : Ctx) (i : Nat) (g : Nat → BitVec 64) : Prop := ∀ c < 3, g (170 + c) = lm (x.tm i).2 c

def UtQ (x : Ctx) (j i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RG x j g d ∧ USum x j i g ∧ i < x.T ∧ g 157 = BitVec.ofNat 64 (x.zr j) ∧ g 158 = x.tp + BitVec.ofNat 64 (48 * i)

def UcQ (x : Ctx) (j i c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RG x j g d ∧ USum x j i g ∧ i < x.T ∧ g 157 = BitVec.ofNat 64 (x.zr j) ∧ UCo x i g ∧ g 159 = x.tp + BitVec.ofNat 64 (48 * i) ∧
    (x.tm i).1 = .col c ∧ g 86 = BitVec.ofNat 64 c ∧ g 88 = x.ent c ∧ g 140 = x.cw c (x.zr j)

def UpQ (x : Ctx) (j i c c' : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RG x j g d ∧ USum x j i g ∧ i < x.T ∧ g 157 = BitVec.ofNat 64 (x.zr j) ∧ UCo x i g ∧ g 158 = x.tp + BitVec.ofNat 64 (48 * i) ∧
    (x.tm i).1 = .prod c c' ∧ g 86 = BitVec.ofNat 64 c ∧ g 88 = x.ent c ∧ g 89 = x.ent c' ∧ g 140 = x.cw c (x.zr j) ∧ g 141 = x.cw c' (x.zr j)

def UkQ (x : Ctx) (j i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RG x j g d ∧ USum x j i g ∧ i < x.T ∧ g 157 = BitVec.ofNat 64 (x.zr j) ∧ UCo x i g ∧ g 159 = x.tp + BitVec.ofNat 64 (48 * i) ∧
    g 173 = (x.tv (x.zr j) i).lane.toBitVec

def UvQ (x : Ctx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := RG x j g d ∧ USum x j x.T g

/-- The ghosts that a turn keeps. -/
def rKept (i : Nat) : Bool := decide (i < 86) || (decide (150 ≤ i) && decide (i < 156))

end

public section

/-- The product of two words of `K`. -/
theorem mul64_k (a b : K) : ProverAsm.FieldE.mul64 a.lane.toBitVec b.lane.toBitVec = (a * b).lane.toBitVec := by
  have h := ProverAsm.FieldE.kOf_mul64 a.lane.toBitVec b.lane.toBitVec
  have e : ∀ c : K, ProverAsm.FieldE.kOf c.lane.toBitVec = c := fun c ↦ by
    unfold ProverAsm.FieldE.kOf; rw [UInt64.ofBitVec_toBitVec]
  rw [e, e] at h
  rw [← h]
  exact (UInt64.toBitVec_ofBitVec _).symm

theorem rowsA_lt (x : Ctx) (j : Nat) : (x.rowsA j).1.size = x.N := rowsA_size j

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

theorem RG.move (hx : Ok x) {j : Nat} {g' : Nat → BitVec 64} {d d' : MachineData} (h : RG x j g d) (hg : ∀ i, rKept i = true → g' i = g i)
    (hS : Same x d d') : RG x j g' d' :=
  ⟨(hg 4 (by decide)).trans h.g4, (hg 8 (by decide)).trans h.g8, (hg 9 (by decide)).trans h.g9, (hg 30 (by decide)).trans h.g30,
    ⟨(hg 35 (by decide)).trans h.tm.1, (hg 36 (by decide)).trans h.tm.2⟩,
    ⟨(hg 71 (by decide)).trans h.kg.1, (hg 72 (by decide)).trans h.kg.2.1, (hg 73 (by decide)).trans h.kg.2.2.1,
      by rw [hg 49 (by decide)]; exact h.kg.2.2.2⟩, inp_move hx h.inp hS, (hg 150 (by decide)).trans h.g150, (hg 153 (by decide)).trans h.g153,
    (hg 154 (by decide)).trans h.g154, h.lt, (hg 151 (by decide)).trans h.g151, (hg 155 (by decide)).trans h.g155, (hg 152 (by decide)).trans h.g152,
    hS.slots hx (rowsA_lt x j) h.sl⟩

omit [Host] in
theorem USum.move {j i : Nat} {g' : Nat → BitVec 64} (h : USum x j i g) (hg : ∀ m, 160 ≤ m → m < 166 → g' m = g m) : USum x j i g' :=
  fun c hc ↦ by rw [hg _ (by omega) (by omega), hg _ (by omega) (by omega)]; exact h c hc

omit [Host] in
/-- The ghosts that an edge leaves. -/
theorem gOf_keep [Kraken.Labels] {σ : List (Nat × Sym)} {p : Nat → Bool} (h : σ.all (fun q ↦ !p q.1) = true) {env : Env} :
    ∀ i, p i = true → gOf σ env i = env.vars i := fun i hi ↦ gOf_none fun q hq he ↦ by
  have := List.all_eq_true.mp h q hq
  rw [he, hi] at this
  cases this

theorem RG.rows (hx : Ok x) {j : Nat} {d : MachineData} (h : RG x j g d) : x.n ≤ x.N ∧ x.zr j < 2 ^ 64 ∧ x.dn + j < x.n := by
  have h1 := h.lt
  have h2 : x.n = min (x.lb.rows - x.z0) x.N := rfl
  have h3 : x.lb.rows < 2 ^ 64 := hx.blk.2.2.2.2.1.1
  refine ⟨by omega, ?_, h1⟩
  show x.z0 + (x.dn + j) < _
  omega

theorem RG.out1 (hx : Ok x) {j : Nat} {d : MachineData} (h : RG x j g d) : InK x .out (g 155) 24 := by
  have := h.rows hx
  rw [h.g155]
  exact inK_out hx (by omega) (by decide)

theorem out_reg1 (hx : Ok x) {j : Nat} {d d' : MachineData} (hL : RG x j g d) {g' : Nat → BitVec 64} (h : g' 155 = g 155) :
    ∀ (i : Nat) (q : Nat × Nat), [(155, 24)][i]? = some q → InK x ([Kd.out].getD i .frm) (g' q.1) q.2 ∧
      ([Kd.out].getD i .frm = .heap → HeapIn x bf d'.dmem (g' q.1) q.2) := fun i q hq ↦ by
  rcases i with _ | i
  · cases hq
    exact ⟨by show InK x .out (g' 155) 24; rw [h]; exact hL.out1 hx, fun h ↦ by cases h⟩
  · cases hq

theorem col_of1 (hx : Ok x) {j i c : Nat} {d : MachineData} (hL : RG x j g d) (hi : i < x.T) (hc : c ∈ srcCols (x.tm i).1) :
    ∃ h : c < x.cols.length, x.zr j < x.cols[c].length ∧ x.cols[c].length < 2 ^ 64 := by
  obtain ⟨h, h'⟩ := cover hx hi hc (z := x.dn + j) hL.lt
  exact ⟨h, h', (hx.cols.2.2 c h).2.1.1⟩

/-- **A column's word, loaded.** -/
theorem load_col1 (hx : Ok x) {env : Env} {r n i z : Nat} (hr : env.regions[r]? = some (x.cw i z, n)) (h : i < x.cols.length)
    (hz : z < x.cols[i].length) (hd : ∀ a, x.inputs a → env.mem0.get? a = x.m0.dmem.get? a) :
    (Sym.load r 0 8).eval env = (colAt x.colsA i z).lane.toBitVec :=
  load_bytes hr fun t ht ↦ by rw [Nat.zero_add]; exact col_word hx h hz hd ht

theorem uc_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {j i c : Nat} (hA : At k x bf uc (UcQ x j i c) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf uk (UkQ x j i) g' st') st := by
  obtain ⟨-, hL, hS, hi, h157, hC, h159, hsrc, h86, h88, h140⟩ := hA.p
  have hro := hL.rows hx
  obtain ⟨hc, hlen, hl64⟩ := col_of1 hx hL hi (c := c) (by rw [hsrc]; exact List.mem_singleton_self _)
  have hnc : x.cols.length < 2 ^ 64 := by rw [← hx.ncols]; exact BitVec.isLt _
  have hl : (Sym.load 9 8 8).eval (uc.envAt k g st.data) = BitVec.ofNat 64 x.cols[c].length :=
    load_nat (by rw [env_reg (A := uc) (r := 9) (j := 88) (n := 16) rfl, h88]) (col_entry hx hc hL.inp).2
  have c1 : (SBool.not (.cmp .ult .W64 (.var 86) (.var 9))).eval (uc.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 86) (g 9))) = false
    rw [h86, hL.g9, nlt_eval (by omega) hnc]; exact decide_eq_false (by omega)
  have c2 : (SBool.not (.cmp .ult .W64 (.var 157) (.load 9 8 8))).eval (uc.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 157) ((Sym.load 9 8 8).eval (uc.envAt k g st.data)))) = false
    rw [h157, hl, nlt_eval hro.2.1 hl64]; exact decide_eq_false (by omega)
  refine hA.walk hr hp hx wUc ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · exact absurd (c1.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · exact absurd (c2.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · have hg := gOf_ge (n := 173) (σ := sUcK) (by decide) (env := uc.envAt k g st.data)
    refine .done _ ⟨gOf sUcK (uc.envAt k g st.data), edgeF (B := uk) (Q' := UkQ x j i) hx hA h.1 h.2.2 eUcK (l := [(155, 24)]) rfl (by decide)
      (out_reg1 hx hL (hg 155 (by decide))) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hSm ↦
      ⟨hL.move hx (gOf_keep (by decide)) hSm, hS.move fun m _ h2 ↦ hg m (by omega), hi, h157, fun c hc ↦ (hg _ (by omega)).trans (hC c hc), h159, ?_⟩⟩
    show (Sym.load 10 0 8).eval (uc.envAt k g st.data) = _
    rw [load_col1 hx (by rw [env_reg (A := uc) (r := 10) (j := 140) (n := 8) rfl, h140]) hc hlen hL.inp]
    unfold Ctx.tv
    rw [hsrc]
    rfl

theorem up_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {j i c c' : Nat} (hA : At k x bf up (UpQ x j i c c') g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf uk (UkQ x j i) g' st') st := by
  obtain ⟨-, hL, hS, hi, h157, hC, h158, hsrc, h86, h88, h89, h140, h141⟩ := hA.p
  have hro := hL.rows hx
  obtain ⟨hc, hlen, hl64⟩ := col_of1 hx hL hi (c := c) (by rw [hsrc]; exact List.mem_cons_self ..)
  obtain ⟨hc', hlen', hl64'⟩ := col_of1 hx hL hi (c := c') (by rw [hsrc]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hnc : x.cols.length < 2 ^ 64 := by rw [← hx.ncols]; exact BitVec.isLt _
  have hl : (Sym.load 10 8 8).eval (up.envAt k g st.data) = BitVec.ofNat 64 x.cols[c].length :=
    load_nat (by rw [env_reg (A := up) (r := 10) (j := 88) (n := 16) rfl, h88]) (col_entry hx hc hL.inp).2
  have hl' : (Sym.load 11 8 8).eval (up.envAt k g st.data) = BitVec.ofNat 64 x.cols[c'].length :=
    load_nat (by rw [env_reg (A := up) (r := 11) (j := 89) (n := 16) rfl, h89]) (col_entry hx hc' hL.inp).2
  have ht2 : (Sym.load 9 16 8).eval (up.envAt k g st.data) = BitVec.ofNat 64 c' := by
    have := load_term hx hA (by decide) (by decide) (r := 9) (w := 158) (n := 48) rfl h158 hi
    rw [hsrc] at this
    exact this.2.2
  have c1 : (SBool.not (.cmp .ult .W64 (.var 86) (.var 9))).eval (up.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 86) (g 9))) = false
    rw [h86, hL.g9, nlt_eval (by omega) hnc]; exact decide_eq_false (by omega)
  have c2 : (SBool.not (.cmp .ult .W64 (.var 157) (.load 10 8 8))).eval (up.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 157) ((Sym.load 10 8 8).eval (up.envAt k g st.data)))) = false
    rw [h157, hl, nlt_eval hro.2.1 hl64]; exact decide_eq_false (by omega)
  have c3 : (SBool.not (.cmp .ult .W64 (.load 9 16 8) (.var 9))).eval (up.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 ((Sym.load 9 16 8).eval (up.envAt k g st.data)) (g 9))) = false
    rw [ht2, hL.g9, nlt_eval (by omega) hnc]; exact decide_eq_false (by omega)
  have c4 : (SBool.not (.cmp .ult .W64 (.var 157) (.load 11 8 8))).eval (up.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 157) ((Sym.load 11 8 8).eval (up.envAt k g st.data)))) = false
    rw [h157, hl', nlt_eval hro.2.1 hl64']; exact decide_eq_false (by omega)
  refine hA.walk hr hp hx wUp ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · exact absurd (c1.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · exact absurd (c2.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · exact absurd (c3.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · exact absurd (c4.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · have hg : ∀ m, m ≠ 159 → m ≠ 173 → gOf sUpK (up.envAt k g st.data) m = g m := fun m h1 h2 ↦ gOf_none fun q hq he ↦ by
      simp only [sUpK, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at he <;> omega
    refine .done _ ⟨gOf sUpK (up.envAt k g st.data), edgeF (B := uk) (Q' := UkQ x j i) hx hA h.1 h.2.2 eUpK (l := [(155, 24)]) rfl (by decide)
      (out_reg1 hx hL (hg 155 (by decide) (by decide))) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hSm ↦
      ⟨hL.move hx (gOf_keep (by decide)) hSm, hS.move fun m _ h2 ↦ hg m (by omega) (by omega), hi, h157, fun c hc ↦ (hg _ (by omega) (by omega)).trans (hC c hc), ?_, ?_⟩⟩
    · show (up.envAt k g st.data).base 9 + BitVec.ofInt 64 0 = _
      rw [env_base (A := up) (r := 9) (j := 158) (n := 48) rfl, h158]
      exact BitVec.add_zero _
    · show (prodS (.load 12 0 8) (.load 13 0 8)).eval (up.envAt k g st.data) = _
      rw [prodS_eval, load_col1 hx (by rw [env_reg (A := up) (r := 12) (j := 140) (n := 8) rfl, h140]) hc hlen hL.inp,
        load_col1 hx (by rw [env_reg (A := up) (r := 13) (j := 141) (n := 8) rfl, h141]) hc' hlen' hL.inp]
      unfold Ctx.tv
      rw [hsrc]
      exact mul64_k _ _

end

end

end ProverAsm.Bus.X64.LeafFill
