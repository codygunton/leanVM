module

public import ProverAsm.Bus.X64.Products.Build.Place
public import ProverAsm.Bus.X64.Products.Build.Disp
public import ProverAsm.Bus.X64.Products.Build.Into
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A tree's levels: the next level's block and its full rows (641 to 861 or 992)

- `capOf N`: the capacity that the code asks for, for the next level of a level of `N` scalars.
- `Rows`: the block is there and has the products of the full rows; the last row is still to come (861), or there is none (992).
- `climb_rows`: from the loop's head to there.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Whether `N` scalars have a last row that is not full, as a number. -/
def moreN (N : Nat) : Nat := if N % 4 = 0 then 0 else 1

/-- The capacity for the next level. -/
def capOf (N : Nat) : Nat := 4 * ((3 + (N / 4 + moreN N)) / 4)

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- **The full rows are computed** into the block at `q`, from the level `i` of `N` scalars. -/
structure Rows (k : Nat) (B : Bufs) (u : Fin 3) (P : BitVec 64) (h0 : MachineData) (lines : Nat → BitVec 64 × Nat) (i : Nat) (lv : Nat → Buf) (xs : Nat → List E) (q : BitVec 64) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + if (xs i).length % 4 = 0 then 992 else 861)
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0) ((q, 24 * capOf (xs i).length) :: (lvOwn g.D P lv ++ restO B g u)) σ' st.data
  lev : Lev g.D st.data.dmem P lv xs
  q8 : q.toNat % 8 = 0
  rows : EsAt st.data.dmem q (rowsOf (xs i))
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((xs i).length / 4)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (((xs i).length + 3) / 4)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (xs i).length
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = (lv i).ptr
  r10 : reg st.data .r10 = BitVec.ofNat 64 ((xs i).length % 4)
  w96 : FW m0 st.data 96 (capOf (xs i).length)
  w160 : FW m0 st.data 160 q.toNat
  w224 : FW m0 st.data 224 (i + 2)
  w1440 : FW m0 st.data 1440 576460752303423484

end

end

public section

theorem cap_facts {N : Nat} (h : 0 < N) : (N + 3) / 4 ≤ capOf N ∧ N / 4 ≤ capOf N ∧ 0 < capOf N ∧ capOf N ≤ N / 4 + 4 ∧ N / 4 + moreN N = (N + 3) / 4 := by
  unfold capOf moreN; split <;> omega

theorem and3 {N : Nat} (h : N < 2 ^ 64) : BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (N % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : N % 4 < 2 ^ 64), show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A mask without its two lowest bits rounds down to a multiple of four. -/
theorem and_low {x a : Nat} (h : x < 2 ^ (a + 2)) : x &&& ((2 ^ a - 1) <<< 2) = 4 * (x / 4) := by
  have e2 : 4 * (x / 4) = (x >>> 2) <<< 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  rw [e2]
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hj : 2 ≤ j
  · rw [show 2 + (j - 2) = j by omega]
    by_cases h57 : j - 2 < a
    · simp [hj, h57]
    · have : x.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hj]

/-- The length of the slice that `products_into` gets. -/
theorem slice_len {N : Nat} (h : N ≤ 8191) : (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 N)) (BitVec.ofNat 64 8188)).toNat = 4 * (N / 4) := by
  have e : BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 N)) (BitVec.ofNat 64 8188) = BitVec.ofNat 64 (N &&& 8188) := Begin.and32 (by omega) (by decide)
  rw [e, show (8188 : Nat) = (2 ^ 11 - 1) <<< 2 from rfl, and_low (a := 11) (by omega), BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The full rows alone have the same products. -/
theorem rowsOf_take (xs : List E) : rowsOf (xs.take (4 * (xs.length / 4))) = rowsOf xs := by
  have hl : (xs.take (4 * (xs.length / 4))).length = 4 * (xs.length / 4) := by rw [List.length_take]; omega
  have e : xs.take (4 * (xs.length / 4)) = (xs.toArray.extract (4 * 0) (4 * (0 + xs.length / 4))).toList := by simp
  rw [rowsOf_eq, e, Array.toArray_toList, vals_eq xs (by omega)]
  simp [rowsOf]

/-- The code's rounding down to a multiple of four. -/
theorem andm {x : Nat} (h : x < 2 ^ 59) : BinOp.and.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 576460752303423484) = BitVec.ofNat 64 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide : 576460752303423484 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact and_low (a := 57) h

/-- The values of the code's numbers for a level of `N` scalars. -/
theorem nums [Kraken.Labels] {env : Env} {v N : Nat} (hv : env.vars v = BitVec.ofNat 64 N) (h0 : 0 < N) (hN : N < 2 ^ 60) : (fullS v).eval env = BitVec.ofNat 64 (N / 4) ∧ (restS v).eval env = BitVec.ofNat 64 (N % 4) ∧ (moreS v).eval env = BitVec.ofNat 64 (moreN N) ∧
    (capS v).eval env = BitVec.ofNat 64 (capOf N) ∧ (bytesS v).eval env = BitVec.ofNat 64 (24 * capOf N) := by
  have e1 : (fullS v).eval env = BitVec.ofNat 64 (N / 4) := by
    show BinOp.shr.apply .W64 (env.vars v) (BitVec.ofNat 64 2) = _
    rw [hv, Two.shr_ofNat (by omega) (by decide)]; rfl
  have e2 : (restS v).eval env = BitVec.ofNat 64 (N % 4) := by
    show BinOp.and.apply .W64 (env.vars v) (BitVec.ofNat 64 3) = _
    rw [hv, and3 (by omega)]
  have e3 : (moreS v).eval env = BitVec.ofNat 64 (moreN N) := by
    show BinOp.merge.apply .W8 (BitVec.ofNat 64 0) (if (!CmpOp.eq.apply .W64 ((restS v).eval env) (BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [e2, cmp_eq (by omega) (by decide) rfl]
    unfold moreN
    by_cases h : N % 4 = 0
    · rw [ite_eq_left h, decide_eq_true h]; decide
    · rw [ite_eq_right h, decide_eq_false h]; decide
  have hm : moreN N ≤ 1 := by unfold moreN; split <;> omega
  have e4 : (capS v).eval env = BitVec.ofNat 64 (capOf N) := by
    show BinOp.and.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 3) (BinOp.add.apply .W64 ((fullS v).eval env) ((moreS v).eval env))) (BitVec.ofNat 64 576460752303423484) = _
    rw [e1, e3, Lin.add_apply, Lin.add_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_add, andm (by omega)]; rfl
  refine ⟨e1, e2, e3, e4, ?_⟩
  show BinOp.add.apply .W64 (BinOp.mul.apply .W64 ((capS v).eval env) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 ((capS v).eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [e4, Lin.mul_apply, Lin.mul_apply, Lin.add_apply, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  exact congrArg _ (by omega)

/-- The code's `a > b`. -/
theorem above_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : ((!CmpOp.ult.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) && (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))) = decide (b < a) := by
  rw [cmp_ult ha hb rfl, cmp_eq ha hb rfl, ← decide_not, ← decide_not, ← Bool.decide_and, decide_eq_decide]
  omega

theorem rowPtr (P : BitVec 64) (i : Nat) : BinOp.add.apply .W64 P (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BinOp.mul.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = off P (24 * i) := by
  rw [Lin.mul_apply, Lin.mul_apply, Lin.add_apply, Lin.add_apply, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (i + i * 2) * 8 = 24 * i by omega]

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {B : Bufs} {R : MachineState → Prop} {u : Fin 3} {P : BitVec 64} {i : Nat} {lv : Nat → Buf} {xs : Nat → List E}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Top'" => Top rt S σ T pool wp tb cell sc g m0 k
local notation "Rows'" => Rows rt S σ T pool wp tb cell sc g m0 k

set_option maxHeartbeats 2000000 in
/-- **The next level's block, and the products of the full rows.** -/
theorem climb_rows (X : Cx') (D : Dx rt S Sd cell sc.off) (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre rt Sr cur) (ProductsIntoPost Sr cur)) (t : Top' B u P h0 lines i lv xs σ' st) (hi : i + 2 ≤ g.D)
    (b464 : FW m0 h0 464 P.toNat) (b72 : FW m0 h0 72 (tb + addrOf inTaskDtpoffLabel).toNat) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' lines' q, Rows' B u P h0 lines' i lv xs q σ'' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have hsy : "malloc" ∈ runtimeSyms := by decide
  have hpc : st.pc = Host.addrOf (k + 641) := by rw [t.pc, ite_eq_left hi]
  have Q := t.hold
  have hnd := own_nodup Q.kept
  have hv := t.lev.hdr i (by omega)
  have hx0 : 0 < (xs i).length := ((t.has i (by omega)).1 ⟨t.even, le_rfl⟩).1
  have hle := hv.le
  have hpb : (P, 24 * (g.D + 1)) ∈ lvOwn g.D P lv ++ restO B g u := List.mem_append_left _ List.mem_cons_self
  have hcb : ((lv i).ptr, 24 * (lv i).cap) ∈ lvOwn g.D P lv := lv_mem (i := i) (by omega) (by rw [block_one (by omega)]; exact List.mem_cons_self)
  have hcb' := List.mem_append_left (restO B g u) hcb
  have l1 := own_live Q.kept hcb'
  simp only at l1
  have hcnt0 : ∀ {c : Nat} {q : BitVec 64}, 0 < c → MallocAligned (24 * c) q → q.toNat % 8 = 0 := fun h0 h ↦ h 3 (by decide) (by omega)
  generalize hN : (xs i).length = N at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := cap_facts hx0
  have hN60 : N < 2 ^ 60 := by omega
  -- the walk to `malloc`
  let vs : List (BitVec 64) := [off P (24 * i), gotAddr "malloc", BitVec.ofNat 64 i, BitVec.ofNat 64 g.D, P, (lv i).ptr, BitVec.ofNat 64 N]
  have hrs : climb.regions (ghosts m0 vs) = frameReg m0 :: [(off P (24 * i), 24), (gotAddr "malloc", 8)] := rfl
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums (env := climb.envAt k (ghosts m0 vs) st.data) (v := 24) rfl hx0 hN60
  refine Q.walk H X.placed climb_ok (fs := [(464, .var 22)]) (ms := [⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩, ⟨2, 0, 8, .label "malloc"⟩]) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ ?_) (List.pairwise_pair.mpr ?_) hpc
    ⟨t.r14, t.rax, t.r15, trivial⟩ ⟨Q.frame.word rfl (by decide) b464, trivial⟩ (fun w hw ↦ ?_) ⟨base_at (i := 1) hrs rfl, trivial⟩ ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl)
    (fun w hw p hp ↦ by simp only [wClimb, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> cases hp) hs ⟨fun st1 G1 _ _ ↦ ?_, fun st1 G1 _ _ ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [(own_seen H Q.kept hpb).part (by simp only; omega) (by decide), got_seen H Q.kept hsy]
  · have := got_own Q.kept hsy hpb
    have l2 := own_live Q.kept hpb
    have e : (off P (24 * i)).toNat = P.toNat + 24 * i := toNat_add_ofNat _ _ (by have := l2.2.2.2.2.2; simp only at this; omega)
    unfold Apart at this ⊢
    simp only at this ⊢
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact at_word (i := 0) hrs rfl (.of (wordAt_of_usizeAt hv.ptr) rfl) rfl
    · exact at_word (i := 0) hrs rfl (.ofNat (wordAt_of_usizeAt hv.len)) rfl
    · exact at_word (i := 1) hrs rfl (by rw [BitVec.add_zero]; exact got_label Q.kept hsy) rfl
  · refine (rowPtr P i).trans ?_
    rw [base_at (i := 0) hrs rfl]
    exact (BitVec.add_zero _).symm
  · have := (above_ofNat (a := i) (b := g.D) (by omega) (by omega)).symm.trans G1.conds.1
    have := of_decide_eq_true this
    omega
  · have h : CmpOp.eq.apply .W64 ((capS 24).eval (climb.envAt k (ghosts m0 vs) st.data)) (BitVec.ofNat 64 0) = true := G1.conds.1
    rw [n4] at h
    have := of_decide_eq_true (cmp_eq (by omega) (by decide) h).symm
    omega
  obtain ⟨Q1, sm1⟩ := hlv1 rfl
  obtain ⟨-, f1, -, r1, w1, -⟩ := G1.live rfl
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := r1
  obtain ⟨v1, v2, v3, v4, v5, -⟩ := w1
  rw [n5] at a1 a5; rw [n3] at a2; rw [n1] at v2; rw [n2] at v3; rw [n4] at v4
  have so1 := same_of H Q.kept fun q hq ↦ sm1 q hq fun h ↦ absurd rfl h
  have hst1 := G1.stop _ rfl
  refine Q1.malloc H X.mal X.room hst1.1 (n := 24 * capOf N) (by rw [a1]; exact nat64 (by omega)) (by omega) hs1 fun st2 σ2 own2 hc Q2 ha ↦ ?_
  have hpc2 : st2.pc = Host.addrOf (k + 670) := ha.pc.trans hst1.2
  have cs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := ha.regs
  -- `malloc`'s answer
  let vs2 : List (BitVec 64) := [tb + addrOf inTaskDtpoffLabel, 0, reg st2.data .rax, BitVec.ofNat 64 N, BitVec.ofNat 64 (N / 4), BitVec.ofNat 64 (capOf N), BitVec.ofNat 64 (moreN N), P, (lv i).ptr, BitVec.ofNat 64 (N % 4), BitVec.ofNat 64 (24 * capOf N)]
  have hrs2 : block.regions (ghosts m0 vs2) = frameReg m0 :: [(tb + addrOf inTaskDtpoffLabel, 1)] := rfl
  have vlen : lenS.eval (block.envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 ((N + 3) / 4) := by
    show (if (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (N / 4)) (BitVec.ofNat 64 (moreN N))) (BitVec.ofNat 64 (capOf N))) = true then BitVec.ofNat 64 (capOf N) else BinOp.add.apply .W64 (BitVec.ofNat 64 (N / 4)) (BitVec.ofNat 64 (moreN N))) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add, c5, cmp_ult (by omega) (by omega) rfl]
    by_cases h : (N + 3) / 4 < capOf N
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_false h, show capOf N = (N + 3) / 4 by omega]; rfl
  have vfew : ∀ {b : Bool}, fewC.eval (block.envAt k (ghosts m0 vs2) st2.data) = b → b = decide (N ≤ 8191) := fun h ↦ by
    have h : (CmpOp.ult.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8191) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8191)) = _ := h
    rw [cmp_ult (by omega) (by decide) rfl, cmp_eq (by omega) (by decide) rfl, ← Bool.decide_or] at h
    rw [← h, decide_eq_decide]; omega
  have fr : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st2.data o v := fun h1 h2 ↦ ha.frame.word rfl h1 h2
  refine Q2.walk H X.placed block_ok (fs := [(48, .var 22), (96, .var 23), (40, .var 26), (56, .var 27), (72, .ptr 1 0)]) (ms := [⟨1, 0, 1, .lit 0⟩]) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact task_seen H Q2.kept) (List.pairwise_singleton _ _) hpc2 ⟨rfl, (cs .r12 rfl).trans a2, (cs .r13 rfl).trans a3, (cs .r14 rfl).trans a4, (cs .r15 rfl).trans a5, trivial⟩
    ⟨fr (by decide) v2, fr (by decide) v4, fr (by decide) v1, fr (by decide) v3, at_ptr (i := 0) hrs2 rfl (Q2.frame.word rfl (by decide) b72), trivial⟩
    (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact at_word (i := 0) hrs2 rfl (by rw [BitVec.add_zero]; exact ByteWord.of Q2.kept.inTask rfl) rfl) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl)
    (fun w hw p hp ↦ by simp only [wBlock, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> cases hp) (Reaches.refl _) ⟨fun st3 G3 _ _ ↦ ?_, fun st3 G3 hs3 hlv3 ↦ ?_, fun st3 G3 hs3 hlv3 ↦ ?_, fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
  · have := of_decide_eq_true (cmp_ult (a := capOf N) (b := N / 4) (by omega) (by omega) G3.conds.1).symm
    omega
  · -- refused
    have h : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false := G3.conds.1
    have hz := of_decide_eq_true ((and_self_zero _ rfl).symm.trans (by rwa [Bool.not_eq_false'] at h))
    obtain ⟨Q3, -⟩ := hlv3 rfl
    have hrs3 : nil.regions (ghosts m0 []) = frameReg m0 :: [] := rfl
    refine Q3.walk H X.placed nil_ok (fs := []) (ms := []) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs3 (fun _ h ↦ by cases h) .nil (G3.stop _ rfl) trivial trivial (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by rw [List.mem_singleton.mp hw] at hp; cases hp) hs3 ⟨fun st4 G4 hs4 _ ↦ .done _ (stop _ (refusedAt (i := 669) G4 rfl rfl (.head _) ha hst1.2 hz (cause_of_null hc hz) hs4 (by decide +kernel))), trivial⟩
  all_goals
    have hne : reg st2.data .rax ≠ 0 := fun e ↦ by
      have h : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true := G3.conds.1
      rw [and_self_zero _ rfl, decide_eq_true e] at h
      cases h
    obtain ⟨-, hal, rfl⟩ := hc.resolve_left fun h ↦ hne h.1
    obtain ⟨Q3, sm3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
    have so3 := same_of H Q2.kept fun q hq ↦ sm3 q hq fun h ↦ absurd rfl h
    have hqb : (reg st2.data .rax, 24 * capOf N) ∈ (reg st2.data .rax, 24 * capOf N) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_self
    have hnd3 := List.nodup_cons.mp (own_nodup Q3.kept)
    have hcb3 := List.mem_cons_of_mem (reg st2.data .rax, 24 * capOf N) hcb'
    have hne3 : ((lv i).ptr, 24 * (lv i).cap) ≠ (reg st2.data .rax, 24 * capOf N) := fun e ↦ hnd3.1 (e ▸ hcb')
    have lk := own_live Q3.kept hqb
    simp only at lk
    have so13 : OwnSame (lvOwn g.D P lv) st.data.dmem st3.data.dmem := (so1.trans (ha.blocks.trans (so3.sub fun _ h ↦ List.mem_cons_of_mem _ h))).sub fun b hb ↦ List.mem_append_left _ hb
    have lev3 := t.lev.keep so13
    have f13 : ∀ {o v : Nat}, clear [(160, 168), (992, 1000), (1728, 1744), (1808, 1832), (2336, 2352), (2944, 2952)] o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st3.data o v := fun h1 h2 h3 ↦
      (f3.mono (by decide)).word h1 h2 (fr h2 h3)
    have g224 : FW m0 st3.data 224 (i + 2) := f13 rfl (by decide) (f1.word rfl (by decide) (t.w224 hi))
    have hhq : (reg st2.data .rax, 24 * capOf N) ∉ restO B g u := fun h ↦ hnd3.1 (List.mem_append_right _ h)
  · -- one call
    have hfew : N ≤ 8191 := of_decide_eq_true (vfew G3.conds.2.1).symm
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, -⟩ := r3
    rw [vlen] at e6
    let cur := (xs i).take (4 * ((xs i).length / 4))
    have hl : cur.length = 4 * (N / 4) := by rw [List.length_take, hN]; omega
    have es : EsAt st3.data.dmem (lv i).ptr cur := by
      have h := lev3.val i (by omega)
      refine esAt_of_words (by have := h.1; rw [hl]; rw [hN] at this; unfold NoWrap at this ⊢; omega) fun e he m hm ↦ ?_
      have he' : e < 4 * ((xs i).length / 4) := by rw [hN, ← hl]; exact he
      have h1 := esAt_words h (e := e) (m := m) (by omega) hm
      have e1 : cur.getD e 0 = (xs i).getD e 0 := by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt he']
      rw [e1]; exact h1
    refine into_call X hpi Q3 (G3.stop _ rfl).1 (nq := 24 * capOf N) (nc := 24 * (lv i).cap) (cur := cur) hqb hhq hcb3 hne3 (by omega) (by omega) es e1 (by rw [e2, hl]; exact slice_len hfew) e3
      (by rw [e4, hl]; exact (nat64 (by omega)).trans (by omega)) (ha.reach.trans hs3) fun st4 Q4 er ha4 ↦ ?_
    have hrw : rowsOf cur = rowsOf (xs i) := rowsOf_take (xs i)
    rw [hrw] at er
    have lev4 := lev3.keep (ha4.blocks.sub fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hb), decide_eq_true fun e ↦ hnd3.1 (e ▸ List.mem_append_left _ hb)⟩)
    have cs4 : ∀ r, calleeSaved r = true → reg st4.data r = reg st3.data r := ha4.regs
    have f14 : ∀ {o v : Nat}, clear [(160, 168), (992, 1000), (1728, 1744), (1808, 1832), (2336, 2352), (2944, 2952)] o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st4.data o v := fun h1 h2 h3 ↦ ha4.frame.word rfl h2 (f13 h1 h2 h3)
    let vs4 : List (BitVec 64) := [0, 0, 0, BitVec.ofNat 64 N, BitVec.ofNat 64 (N / 4), 0, BitVec.ofNat 64 ((N + 3) / 4), P, (lv i).ptr, BitVec.ofNat 64 (N % 4)]
    have hrs4 : called.regions (ghosts m0 vs4) = frameReg m0 :: [] := rfl
    refine Q4.walk H X.placed called_ok (fs := [(56, .var 27)]) (ms := []) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs4 (fun _ h ↦ by cases h) .nil (ha4.pc.trans (G3.stop _ rfl).2)
      ⟨(cs4 .rbx rfl).trans e5, (cs4 .r15 rfl).trans e9, (cs4 .r12 rfl).trans e6, (cs4 .r13 rfl).trans e7, (cs4 .r14 rfl).trans e8, trivial⟩ ⟨f14 rfl (by decide) v3, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by simp only [wCalled, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) ha4.reach ⟨fun st5 G5 hs5 hlv5 ↦ ?_, fun st5 G5 hs5 hlv5 ↦ ?_, trivial⟩
    all_goals
      have hz : (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (N % 4)) (BitVec.ofNat 64 (N % 4))) (BitVec.ofNat 64 0)) = _ := G5.conds.1
      rw [zero_num (n := N % 4) (by omega) rfl] at hz
      obtain ⟨Q5, sm5⟩ := hlv5 rfl
      obtain ⟨-, f5, -, r5, -, -⟩ := G5.live rfl
      have so5 := same_of H Q4.kept fun q hq ↦ sm5 q hq fun h ↦ absurd rfl h
      refine cont st5 σ2 lines _ ⟨?_, by rw [hN]; exact Q5, lev4.keep (so5.sub fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hcnt0 c3 hal, Ag.es er fun j hj ↦ so5 _ hqb _ (inRange_lt' (by rw [length_rowsOf, hN] at hj; omega)), by rw [hN]; exact r5.1,
        by rw [hN]; exact r5.2.1, by rw [hN]; exact r5.2.2.1, r5.2.2.2.1, r5.2.2.2.2.1, by rw [hN]; exact r5.2.2.2.2.2.1, by rw [hN]; exact f5.word rfl (by decide) (f14 rfl (by decide) (by rw [nat64 (by omega)] at v4; exact v4)),
        f5.word rfl (by decide) (ha4.frame.word rfl (by decide) w3.1), f5.word rfl (by decide) (ha4.frame.word rfl (by decide) g224), f5.word rfl (by decide) (f14 rfl (by decide) v5)⟩ hs5
      rw [hN]
    · rw [ite_eq_left (by simpa using hz)]; exact G5.stop _ rfl
    · rw [ite_eq_right (by simpa using hz)]; exact G5.stop _ rfl
  · -- the dispatch
    have hbig : 8191 < N := by have := of_decide_eq_false (vfew G3.conds.2.1).symm; omega
    obtain ⟨e1, e6, e7, e8, -⟩ := r3
    rw [vlen] at e6
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, -⟩ := w3
    have gp : ∀ {o : Nat}, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (block.envAt k (ghosts m0 vs2) st2.data) = gf m0 o := fun {o} ↦ frame_ptr H hrs2 o
    have num : ∀ {o n : Nat}, n < 2 ^ 64 → Runtime.WordAt st3.data.dmem (gf m0 o) 8 (BitVec.ofNat 64 n).toNat → FW m0 st3.data o n := fun h1 h2 ↦ by rw [nat64 h1] at h2; exact h2
    have V : LevelEnv m0 (reg st2.data .rax) (lv i).ptr (xs i).length st3.data := by
      rw [hN]
      refine ⟨?_, ?_, y5, num (by decide) y6, num (by omega) y7, ?_, ?_, y3, num (by omega) y4⟩
      · have := y2; rw [gp] at this; exact this
      · have := y9; rw [gp] at this; exact this
      · have := y8; rw [gp] at this; exact this
      · have := y10; rw [gp] at this; exact this
    refine level_disp X D Q3 (G3.stop _ rfl) (e1.trans (ptr0 (i := 0) hrs2 rfl)) hqb hhq hcb3 hne3 (q := reg st2.data .rax) (cp := (lv i).ptr) (cur := xs i) (P14 := P) (fun x hx ↦ Nat.lt_of_lt_of_le hx (by show 24 * ((xs i).length / 4) ≤ 24 * capOf N; rw [hN]; omega))
      (fun x hx ↦ Nat.lt_of_lt_of_le hx (by show 24 * (xs i).length ≤ 24 * (lv i).cap; rw [hN]; omega)) (by rw [hN]; omega) (hcnt0 c3 hal) V (lev3.val i (by omega)) (by rw [hN]; exact hbig) (by rw [hN]; omega)
      (by rw [hN]; exact f13 rfl (by decide) (by rw [nat64 (by omega)] at v2; exact v2)) (Q3.frame.word rfl (by decide) b72) e8 (Q3.frame.word rfl (by decide) b464) (ha.reach.trans hs3) fun st4 σ4 lines4 p4 Q4 f4 o4 r4 er hs4 ↦ ?_
    have lev4 := lev3.keep fun b hb ↦ o4 b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) fun e ↦ hnd3.1 (e ▸ List.mem_append_left _ hb)
    have f14 : ∀ {o v : Nat}, clear [(160, 168), (992, 1000), (1728, 1744), (1808, 1832), (2336, 2352), (2944, 2952)] o = true → clear (siteRanges levelSite) o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st4.data o v := fun h1 h0 h2 h3 ↦ f4.word h0 h2 (f13 h1 h2 h3)
    let vs4 : List (BitVec 64) := [0, 0, 0, BitVec.ofNat 64 N, BitVec.ofNat 64 (N / 4), 0, BitVec.ofNat 64 ((N + 3) / 4), P, (lv i).ptr, BitVec.ofNat 64 (N % 4)]
    have hrs4 : cleared.regions (ghosts m0 vs4) = frameReg m0 :: [] := rfl
    refine Q4.walk H X.placed cleared_ok (fs := [(48, .var 22), (40, .var 26), (56, .var 27)]) (ms := []) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs4 (fun _ h ↦ by cases h) .nil p4
      ⟨(r4 .r12 (.head _)).trans e6, (r4 .r13 (.tail _ (.head _))).trans e7, (r4 .r14 (.tail _ (.tail _ (.head _)))).trans e8, trivial⟩ ⟨f14 rfl rfl (by decide) v2, f14 rfl rfl (by decide) v1, f14 rfl rfl (by decide) v3, trivial⟩ (fun _ h ↦ by cases h) trivial trivial
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by simp only [wCalled, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) hs4 ⟨fun st5 G5 hs5 hlv5 ↦ ?_, fun st5 G5 hs5 hlv5 ↦ ?_, trivial⟩
    all_goals
      have hz : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (N % 4)) (BitVec.ofNat 64 (N % 4))) (BitVec.ofNat 64 0) = _ := G5.conds.1
      rw [zero_num (n := N % 4) (by omega) rfl] at hz
      obtain ⟨Q5, sm5⟩ := hlv5 rfl
      obtain ⟨-, f5, -, r5, -, -⟩ := G5.live rfl
      have so5 := same_of H Q4.kept fun q hq ↦ sm5 q hq fun h ↦ absurd rfl h
      refine cont st5 σ4 lines4 _ ⟨?_, by rw [hN]; exact Q5, lev4.keep (so5.sub fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hcnt0 c3 hal, Ag.es er fun j hj ↦ so5 _ hqb _ (inRange_lt' (by rw [length_rowsOf, hN] at hj; omega)), by rw [hN]; exact r5.1,
        by rw [hN]; exact r5.2.1, by rw [hN]; exact r5.2.2.1, r5.2.2.2.1, r5.2.2.2.2.1, by rw [hN]; exact r5.2.2.2.2.2.1, by rw [hN]; exact f5.word rfl (by decide) (f14 rfl rfl (by decide) (by rw [nat64 (by omega)] at v4; exact v4)),
        f5.word rfl (by decide) (f4.word rfl (by decide) y1), f5.word rfl (by decide) (f4.word rfl (by decide) g224), f5.word rfl (by decide) (f14 rfl rfl (by decide) v5)⟩ hs5
      rw [hN]
    · rw [ite_eq_left (by simpa using hz)]; exact G5.stop _ rfl
    · rw [ite_eq_right (by simpa using hz)]; exact G5.stop _ rfl

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.climb_rows
