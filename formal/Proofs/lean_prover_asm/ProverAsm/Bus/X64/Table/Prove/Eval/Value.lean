module

public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Eval.Walks
import all ProverAsm.Bus.X64.Table.Prove.Eval.Walks
import ProverX64V3Clmul.Field.Powers.Mul
import ProverAsm.FieldE.Equiv
import ProverAsm.Field.Clmul
import ProverAsm.Heavy

/-!
# The round polynomial at the challenge: the steps of a product

- `V2`: a register has two words and zeros above. `Chal`: the challenge in the four registers of a product. `Acc`: an element in `mm3` and RAX. `Red3`: the three double words of a product.
- `mul_step`: an element times the challenge, to the double words. `red_step`: their reduction, and the next coefficient added. `first_step`: the first product, of zero. `last_step`: the last reduction, with the product for `k`.
- The double words are those of `FieldE.mulUnreduced`, the result that of its `reduce`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Eval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverX64V3Clmul.Field.Powers (xr cl sp tq zS cT c2T tableLanes gSpillLo gSpillHi lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi eval_xr eval_cT eval_c2T eval_tq eval_zS mul8_eq reduce_asm)
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Bus.TableSumcheckProve (jumpTargets)

set_option Elab.async false

/-! ## The registers -/

/-- The register `r` has the words `x` and `y`, and zeros above. -/
def V2 (m : MachineData) (r : RegMm) (x y : BitVec 64) : Prop := ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 r) j = ([x, y] : List (BitVec 64)).getD j 0

/-- The challenge `b` in the four registers of a product. -/
structure Chal (b : F192) (m : MachineData) : Prop where
  lo : V2 m .mm10 b.c0 b.c1
  hi : V2 m .mm0 b.c2 b.c2
  mid : V2 m .mm1 b.c2 (b.c0 ^^^ b.c1)
  cross : V2 m .mm2 (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2)

/-- The table of the reduction. -/
def Tab (m : MachineData) : Prop := V2 m .mm9 (BitVec.ofNat 64 gSpillLo) (BitVec.ofNat 64 gSpillHi)

/-- **A product's three double words**, in the registers `l`, `h`, `t`. -/
structure Red3 (l h t : RegMm) (u : F192Unreduced) (m : MachineData) : Prop where
  lo : V2 m l (lo64 u.d0) (lo64 u.d1)
  hi : V2 m h (hi64 u.d0) (hi64 u.d1)
  third : V2 m t (lo64 u.d2) (hi64 u.d2)

/-- The element `x`. -/
def Acc (x : E) (m : MachineData) : Prop := V2 m .mm3 (F192.ofE x).c0 (F192.ofE x).c1 ∧ reg m .rax = (F192.ofE x).c2

/-- The ghosts of the templates. -/
abbrev gs (t : BitVec 64) (b a : F192) (u : F192Unreduced) (h : F192) (xs : List (BitVec 64)) : List (BitVec 64) :=
  [t, 0, 0, b.c0, b.c1, b.c2, a.c0, a.c1, a.c2, 0, 0, 0, lo64 u.d0, lo64 u.d1, hi64 u.d0, hi64 u.d1, lo64 u.d2, hi64 u.d2, h.c0, h.c1, h.c2] ++ xs

/-- The register `r` of a symbolic state has the lanes `a` and `b`, and zeros above. -/
def two (S : SState) (r : RegMm) (a b : Sym) : Bool := match S.vreg r with
  | some ls => decide (vlaneAt ls 0 = a) && decide (vlaneAt ls 1 = b) && (List.range 8).all fun j ↦ decide (j < 2 ∨ vlaneAt ls j = .lit 0)
  | none => false

theorem v2_of [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : RegMm} {a b : Sym} (h : two S r a b = true) {x y : BitVec 64} (ha : a.eval env = x) (hb : b.eval env = y) : V2 m r x y := fun j hj ↦ by
  unfold two at h
  split at h
  · rename_i ls hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    rw [hm.vregs r ls hl j hj]
    match j, hj with
    | 0, _ => rw [h0, ha]; rfl
    | 1, _ => rw [h1, hb]; rfl
    | j + 2, hj =>
      rw [(h2 (j + 2) (by omega)).resolve_left (by omega)]
      rfl
  · cases h

theorem vecOk_two [Kraken.Labels] {env : Env} {a b : Sym} {m : MachineData} {r : RegMm} {x y : BitVec 64} (h : V2 m r x y) (ha : a.eval env = x) (hb : b.eval env = y) : VecOk env [a, b] (m.zmms.get512 r) := fun j hj ↦ by
  rw [h j hj]
  match j with
  | 0 => exact ha.symm
  | 1 => exact hb.symm
  | j + 2 => rfl

/-! ## The values -/

/-- A product's double words, low or high, as the code leaves them: the first two in one order and in another, and the third. -/
def e0 (op : BinOp) : Sym := xr (xr (cl op (xr (.var 26) (.var 27)) (xr (.var 23) (.var 24))) (cl op (.var 25) (.var 22))) (xr (cl op (.var 27) (.var 24)) (cl op (.var 26) (.var 23)))
def e1 (op : BinOp) : Sym := xr (xr (cl op (xr (.var 26) (.var 27)) (xr (.var 23) (.var 24))) (cl op (.var 25) (.var 22))) (cl op (xr (.var 25) (.var 26)) (xr (.var 22) (.var 23)))
def e2 (op : BinOp) : Sym := xr (xr (cl op (.var 25) (.var 22)) (cl op (.var 26) (.var 23))) (cl op (xr (.var 25) (.var 27)) (xr (.var 22) (.var 24)))
def f0 (op : BinOp) : Sym := xr (xr (cl op (.var 27) (.var 24)) (cl op (.var 26) (.var 23))) (xr (cl op (xr (.var 26) (.var 27)) (xr (.var 23) (.var 24))) (cl op (.var 25) (.var 22)))
def f1 (op : BinOp) : Sym := xr (cl op (xr (.var 25) (.var 26)) (xr (.var 22) (.var 23))) (xr (cl op (xr (.var 26) (.var 27)) (xr (.var 23) (.var 24))) (cl op (.var 25) (.var 22)))

/-- The same with the factor zero. -/
def z0 (op : BinOp) : Sym := xr (xr (cl op (.lit 0) (.var 24)) (cl op (.lit 0) (.var 23))) (xr (cl op (.lit 0) (xr (.var 23) (.var 24))) (cl op (.lit 0) (.var 22)))
def z1 (op : BinOp) : Sym := xr (cl op (.lit 0) (xr (.var 23) (.var 22))) (xr (cl op (.lit 0) (xr (.var 23) (.var 24))) (cl op (.lit 0) (.var 22)))
def z2 (op : BinOp) : Sym := xr (xr (cl op (.lit 0) (.var 22)) (cl op (.lit 0) (.var 23))) (cl op (.lit 0) (xr (.var 22) (.var 24)))

/-- A reduced word with a word added, and the third one. -/
def rT (j : Nat) : Sym := xr (xr (xr (.var (31 + j)) (sp j)) (.bin .shl .W64 (zS (.var (33 + j))) (.lit 3))) (xr (zS (.var (33 + j))) (.var (37 + j)))
def rA : Sym := xr (xr (.var 39) (zS (.var 36))) (xr (xr (.var 35) (tq 0)) (.bin .mul .W64 (zS (.var 36)) (.lit 8)))

section
variable [Kraken.Labels] (env : Env)

/-- The two factors of a product. -/
abbrev fA : F192 := ⟨env.vars 25, env.vars 26, env.vars 27⟩
abbrev fB : F192 := ⟨env.vars 22, env.vars 23, env.vars 24⟩

theorem eval_lo : (e0 .clmul).eval env = lo64 (mulUnreduced (fA env) (fB env)).d0 ∧ (e1 .clmul).eval env = lo64 (mulUnreduced (fA env) (fB env)).d1 ∧ (e2 .clmul).eval env = lo64 (mulUnreduced (fA env) (fB env)).d2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [e0, e1, e2, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval] <;> ac_rfl

theorem eval_hi : (e0 .clmulhi).eval env = hi64 (mulUnreduced (fA env) (fB env)).d0 ∧ (e1 .clmulhi).eval env = hi64 (mulUnreduced (fA env) (fB env)).d1 ∧ (e2 .clmulhi).eval env = hi64 (mulUnreduced (fA env) (fB env)).d2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [e0, e1, e2, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval] <;> ac_rfl

theorem eval_f (op : BinOp) : (f0 op).eval env = (e0 op).eval env ∧ (f1 op).eval env = (e1 op).eval env := by
  constructor <;> simp only [f0, f1, e0, e1, eval_xr] <;> ac_rfl

theorem eval_zero (s : Sym) : (cl .clmul (.lit 0) s).eval env = 0#64 ∧ (cl .clmulhi (.lit 0) s).eval env = 0#64 := by
  have h : BitVec.clmul ((Sym.lit 0).eval env) (s.eval env) = 0#(2 * 64) := ProverAsm.Field.zero_clmul _
  rw [eval_cl_lo, eval_cl_hi, h]
  exact ⟨rfl, rfl⟩

theorem eval_z : ((z0 .clmul).eval env = 0#64 ∧ (z1 .clmul).eval env = 0#64 ∧ (z2 .clmul).eval env = 0#64) ∧ (z0 .clmulhi).eval env = 0#64 ∧ (z1 .clmulhi).eval env = 0#64 ∧ (z2 .clmulhi).eval env = 0#64 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [z0, z1, z2, eval_xr, (eval_zero env _).1, (eval_zero env _).2, BitVec.xor_self]

theorem eval_rT {j : Nat} (hj : j < 2) : (rT j).eval env = ProverAsm.Field.reduceHalves (env.vars (31 + j)) (env.vars (33 + j)) ^^^ env.vars (37 + j) := by
  rw [← eval_cT env hj]
  show BinOp.xor.apply .W64 _ (BinOp.xor.apply .W64 _ _) = BinOp.xor.apply .W64 _ _ ^^^ _
  rw [xor64, xor64, xor64, BitVec.xor_assoc]
  rfl

theorem eval_rA : rA.eval env = ProverAsm.Field.reduceHalves (env.vars 35) (env.vars 36) ^^^ env.vars 39 := by
  rw [← eval_c2T env]
  simp only [rA, c2T, eval_xr, Sym.eval, xor64]
  ac_rfl

end

/-- The reduction of a product, by words. -/
theorem reduce_words (u : F192Unreduced) : u.reduce = ⟨ProverAsm.Field.reduceHalves (lo64 u.d0) (hi64 u.d0), ProverAsm.Field.reduceHalves (lo64 u.d1) (hi64 u.d1), ProverAsm.Field.reduceHalves (lo64 u.d2) (hi64 u.d2)⟩ := by
  have h (p : BitVec 128) : ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (lo64 p) (hi64 p) := by rw [reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]
  rw [F192Unreduced.reduce_eq, h, h, h]

/-- The product of two elements, reduced. -/
theorem reduce_mul (x y : E) : (mulUnreduced (F192.ofE x) (F192.ofE y)).reduce = F192.ofE (x * y) := by
  have h : (FieldE.mul (F192.ofE x) (F192.ofE y)).toE = x * y := toE_mul _ _
  rw [← h]
  rfl

theorem reduce_zero : (⟨0, 0, 0⟩ : F192Unreduced).reduce = F192.ofE 0 := by
  have h : ProverAsm.Field.reduceHalves 0#64 0#64 = 0#64 := by decide +kernel
  rw [reduce_words]
  show (⟨ProverAsm.Field.reduceHalves 0#64 0#64, ProverAsm.Field.reduceHalves 0#64 0#64, ProverAsm.Field.reduceHalves 0#64 0#64⟩ : F192) = ⟨0#64, 0#64, 0#64⟩
  rw [h]

/-! ## The steps -/

/-- The challenge's registers at a leaf are those of the template. -/
def chalOk (S : SState) : Bool := two S .mm10 (.var 22) (.var 23) && two S .mm0 (.var 24) (.var 24) && two S .mm1 (.var 24) (xr (.var 22) (.var 23)) && two S .mm2 (xr (.var 22) (.var 24)) (xr (.var 23) (.var 24))
def tabOk (S : SState) : Bool := two S .mm9 (.lit gSpillLo) (.lit gSpillHi)

def redOk (S : SState) : Bool := QuietAt S 8 [] && chalOk S && tabOk S && two S .mm3 (rT 0) (rT 1) && decide (S.reg .rax = some rA)
def mulOk (S : SState) : Bool := QuietAt S 8 [] && chalOk S && tabOk S && two S .mm6 (e0 .clmul) (e1 .clmul) && two S .mm4 (e0 .clmulhi) (e1 .clmulhi) && two S .mm3 (e2 .clmul) (e2 .clmulhi)

section
variable [Host] {c : TCall} {k : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} {st : MachineState} {b : F192}

/-- **Between two products**: nothing in memory has changed since `m`. -/
structure Mid (c : TCall) (k : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) (i : Nat) (X : MachineData → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  kept : KeptC c (depth c.m0) σ' lines own st.data
  stay : Stay c [] own m st.data
  rbp : reg st.data .rbp = rspOf c.m0 - 8#64
  val : X st.data

theorem chal_of {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m') (h : chalOk S = true) (hb : fB env = b) : Chal b m' := by
  subst hb
  simp only [chalOk, Bool.and_eq_true] at h
  exact ⟨v2_of hm h.1.1.1 rfl rfl, v2_of hm h.1.1.2 rfl rfl, v2_of hm h.1.2 rfl (eval_xr env _ _), v2_of hm h.2 (eval_xr env _ _) (eval_xr env _ _)⟩

theorem chal_in {env : Env} {m' : MachineData} (h : Chal b m') (hb : fB env = b) : AllOf (fun p : RegMm × List Sym ↦ VecOk env p.2 (m'.zmms.get512 p.1)) chalV := by
  subst hb
  exact ⟨vecOk_two h.lo rfl rfl, vecOk_two h.hi rfl rfl, vecOk_two h.mid rfl (eval_xr env _ _), vecOk_two h.cross (eval_xr env _ _) (eval_xr env _ _), trivial⟩

/-- **A reduction**, and the next coefficient added. -/
theorem red_step (H : HomeC c) (hp : Placed tableCode k) {i j o o2 : Nat} {l h : RegMm} {S : SState} (hw : run tableCode jumpTargets [j] i (redT i l h o o2).S = some [⟨[], S, .at j⟩]) (hS : redOk S = true) {u : F192Unreduced} {x y : E}
    (hu : u.reduce = F192.ofE x) (M : Mid c k σ' lines own m i (fun m ↦ Chal b m ∧ Tab m ∧ Red3 l h .mm3 u m) st) (hy : SplitAt st.data.dmem (tf c.m0 o) (tf c.m0 o2) y) :
    Eventually (step1 Host.exe) (Mid c k σ' lines own m j fun m ↦ Chal b m ∧ Tab m ∧ Acc (x + y) m) st := by
  obtain ⟨hC, hT, hR⟩ := M.val
  let vs := gs 0 b ⟨0, 0, 0⟩ u (F192.ofE y) []
  have hrs : (redT i l h o o2).regions (gh c vs) = frameReg c.m0 :: [] := rfl
  simp only [redOk, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩ := hS
  have y1 : ProverAsm.Runtime.WordAt st.data.dmem (gf c.m0 (o + 8)) 8 (F192.ofE y).c1.toNat := by rw [gf_add]; exact hy.1.2
  refine table_walk (A := redT i l h o o2) (lv := [⟨[], S, .at j⟩]) H M.kept M.rbp hp hw hrs trivial trivial M.pc rfl trivial ⟨frame_in H hrs (.of hy.1.1 rfl), frame_in H hrs (.of y1 rfl), frame_in H hrs (.of hy.2 rfl), trivial⟩ trivial trivial
    (fun p hp ↦ ?_) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, s1, by omega, fun st1 hl1 _ k1 s ↦ .done _ ⟨hl1.2.2, k1, M.stay.trans s fun _ h ↦ h, s.rbp.trans M.rbp, chal_of hl1.1 s2 rfl, v2_of hl1.1 s3 rfl rfl, ?_⟩⟩, trivial⟩
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact mem_of_allOf (chal_in (env := (redT i l h o o2).envAt k (gh c vs) st.data) hC rfl) hp
      · exact mem_of_allOf (l := [(l, [.var 31, .var 32]), (h, [.var 33, .var 34]), (.mm3, [.var 35, .var 36])]) (P := fun p : RegMm × List Sym ↦ VecOk _ p.2 (st.data.zmms.get512 p.1))
          ⟨vecOk_two hR.lo rfl rfl, vecOk_two hR.hi rfl rfl, vecOk_two hR.third rfl rfl, trivial⟩ hp
    · rw [List.mem_singleton.mp hp]
      exact vecOk_two hT rfl rfl
  · obtain ⟨a0, a1, a2⟩ := limbs_add x y
    rw [reduce_words] at hu
    unfold Acc
    rw [a0, a1, a2, ← hu]
    exact ⟨v2_of hl1.1 s4 (eval_rT _ (j := 0) (by decide)) (eval_rT _ (j := 1) (by decide)), (hl1.1.regs _ _ s5).trans (eval_rA _)⟩

/-- **A product by the challenge.** -/
theorem mul_step (H : HomeC c) (hp : Placed tableCode k) {i j : Nat} {S : SState} (hw : run tableCode jumpTargets [j] i (mulT i).S = some [⟨[], S, .at j⟩]) (hS : mulOk S = true) {x rk : E}
    (M : Mid c k σ' lines own m i (fun m ↦ Chal (F192.ofE rk) m ∧ Tab m ∧ Acc x m) st) :
    Eventually (step1 Host.exe) (Mid c k σ' lines own m j fun m ↦ Chal (F192.ofE rk) m ∧ Tab m ∧ Red3 .mm6 .mm4 .mm3 (mulUnreduced (F192.ofE x) (F192.ofE rk)) m) st := by
  obtain ⟨hC, hT, hA⟩ := M.val
  let vs := gs 0 (F192.ofE rk) (F192.ofE x) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ []
  have hrs : (mulT i).regions (gh c vs) = frameReg c.m0 :: [] := rfl
  simp only [mulOk, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := hS
  refine table_walk (A := mulT i) (lv := [⟨[], S, .at j⟩]) H M.kept M.rbp hp hw hrs trivial trivial M.pc rfl ⟨hA.2, trivial⟩ trivial trivial trivial
    (fun p hp ↦ ?_) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, s1, by omega, fun st1 hl1 _ k1 s ↦ .done _ ⟨hl1.2.2, k1, M.stay.trans s fun _ h ↦ h, s.rbp.trans M.rbp, chal_of hl1.1 s2 rfl, v2_of hl1.1 s3 rfl rfl,
      v2_of hl1.1 s4 (eval_lo _).1 (eval_lo _).2.1, v2_of hl1.1 s5 (eval_hi _).1 (eval_hi _).2.1, v2_of hl1.1 s6 (eval_lo _).2.2 (eval_hi _).2.2⟩⟩, trivial⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact mem_of_allOf (chal_in (env := (mulT i).envAt k (gh c vs) st.data) hC rfl) hp
  · exact mem_of_allOf (l := [(.mm3, [.var 25, .var 26]), (.mm9, tableLanes)]) (P := fun p : RegMm × List Sym ↦ VecOk _ p.2 (st.data.zmms.get512 p.1)) ⟨vecOk_two hA.1 rfl rfl, vecOk_two hT rfl rfl, trivial⟩ hp

end

end ProverAsm.Bus.X64.Table.Prove.Eval
