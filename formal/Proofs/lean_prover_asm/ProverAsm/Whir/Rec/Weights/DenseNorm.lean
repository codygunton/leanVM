module

public import ProverAsm.Whir.Rec.Weights.DenseTable
public import ProverAsm.Whir.Rec.Weights.DenseLoopWalks
public import ProverAsm.Whir.Rec.Weights.DenseStart
import all ProverAsm.Whir.Rec.Weights.DenseLoopWalks
public import ProverX64V3Clmul.Whir.EvalSk.Facts
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the subspace polynomials at a query (x86-64)

- `put_leaf`: a walk's leaf that writes words of one held block.
- `norm_loop`: from directive 5214 to directive 5240 the code writes the subspace polynomials at the query, each from the one before it.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.FieldE (mul64)
open ProverX64V3Clmul.Whir.EvalSk (sh ev_xor)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

/-- `next_s(s, v) = s·s + v·s`, as the code has it here. -/
@[expose] public def nxD (v s : NativeRustcX64.Sym) : NativeRustcX64.Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .clmul .W64 s s) (sh s s)) (.bin .clmul .W64 (.bin .clmulhi .W64 s s) (.lit 27))) (.bin .clmul .W64 v s))
    (.bin .clmul .W64 (.bin .clmulhi .W64 v s) (.lit 27))) (sh v s)

public section

theorem xor_six (p q r s t u : BitVec 64) : p ^^^ r ^^^ q ^^^ s ^^^ t ^^^ u = (p ^^^ q ^^^ r) ^^^ (s ^^^ t ^^^ u) := by ac_rfl

theorem eval_nxD [Kraken.Labels] (env : Env) (v s : NativeRustcX64.Sym) : (nxD v s).eval env = mul64 (s.eval env) (s.eval env) ^^^ mul64 (v.eval env) (s.eval env) := by
  have hm : ∀ a b : NativeRustcX64.Sym, mul64 (a.eval env) (b.eval env) = (NativeRustcX64.Sym.bin .clmul .W64 a b).eval env ^^^ (NativeRustcX64.Sym.bin .clmul .W64 (.bin .clmulhi .W64 a b) (.lit 27)).eval env ^^^ (sh a b).eval env :=
    fun a b ↦ (ProverAsm.Commit.X64.Standard.eval_mulT env a b).symm.trans ((ev_xor env _ _).trans (congrArg (· ^^^ (sh a b).eval env) (ev_xor env _ _)))
  rw [hm s s, hm v s]
  unfold nxD
  rw [ev_xor, ev_xor, ev_xor, ev_xor, ev_xor]
  exact xor_six _ _ _ _ _ _

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st' : MachineState}

/-- **A leaf that writes `n` bytes of the block `c`** from `o` on, region `i + 1` of the walk, and the frame at `lim`. -/
theorem put_leaf (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {es : List (BitVec 64 × Nat)} {A : Cut2} {g : Nat → BitVec 64} (hA : WideAt m0 recFrame es A g)
    (hEx : Extra S m0 st.data es) (hsub : ∀ b ∈ own1, b ∈ own) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) {c : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1)
    {i o n : Nat} (hi : es[i]? = some (off c.1 o, n)) (ho : o + n ≤ c.2) {lim : List (Nat × Nat × Nat)} (hlim : (lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) recFrame) = true)
    (hw : writesWithin lf.S (lim ++ [(i + 1, 0, n)]) = true) :
    Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own1 recFrame σ' lines' own (frOf (lim ++ [(i + 1, 0, n)])) st'.data ∧
      ∀ q, ¬ scratchRet m0 S q → ¬ InRange (off c.1 o) n q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hp1 := part H hk hc ho
  have hL : ∀ p ∈ lim ++ [(i + 1, 0, n)], (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ p = (i + 1, 0, n) := fun p hp ↦ (List.mem_append.mp hp).imp (fun h ↦ by
    have := List.all_eq_true.mp hlim p h
    rw [Bool.and_eq_true] at this
    exact ⟨eq_of_beq this.1, Nat.le_of_ble_eq_true this.2⟩) List.mem_singleton.mp
  obtain ⟨h1, -⟩ := seg_leaf H hAr hS hk hA hEx hsub hl (f' := recFrame) (o := 8) hsp (by omega) hw fun p hp ↦ (hL p hp).imp_right (by rintro rfl; exact ⟨i, _, rfl, hi, Nat.le_refl _, c, hc, hc1, hp1.2.2.1⟩)
  obtain ⟨-, -, h2⟩ := wide_leaf H hAr hk (by decide) hS hA hEx hl hsp (by omega : 8 + recFrame = recFrame + 8) hw fun p hp ↦ (hL p hp).imp_right (by rintro rfl; exact ⟨i, _, rfl, hi, Nat.le_refl _, fun q hq ↦ .inr ⟨c, hc, hp1.2.2.1 q hq⟩⟩)
  refine ⟨h1, fun x hx hn ↦ h2 x hx fun p hp j r e1 e2 hh ↦ ?_⟩
  rcases hL p hp with ⟨h, -⟩ | rfl
  · omega
  · obtain rfl : i = j := by have : i + 1 = j + 1 := e1; omega
    obtain rfl := Option.some.inj (hi.symm.trans e2)
    exact hn ((inRange_iff hp1.2.1).mpr (by simpa using hh))

/-- The step of the subspace polynomials, as the numbers of field elements. -/
theorem nextS_word (v s : K) : mul64 (BitVec.ofNat 64 (kn v)) (BitVec.ofNat 64 (kn v)) ^^^ mul64 (BitVec.ofNat 64 (kn s)) (BitVec.ofNat 64 (kn v)) = BitVec.ofNat 64 (kn (ProverAsm.Model.Whir.Induce.nextS v s)) := by
  have hk : ∀ w : BitVec 64, BitVec.ofNat 64 (kn (ProverAsm.FieldE.kOf w)) = w := fun w ↦ by rw [kn_kOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← hk (_ ^^^ _), ProverAsm.FieldE.kOf_xor, ProverAsm.FieldE.kOf_mul64, ProverAsm.FieldE.kOf_mul64, kOf_kn, kOf_kn]
  rfl

set_option maxHeartbeats 800000 in
/-- **The loop of the subspace polynomials**: `V j` the values at the query, in the block `c` of `mu` words; `b` the block of the normalization's values `G`. -/
theorem norm_loop (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {c b : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hb : b ∈ own1) {mu : Nat} (hmu : mu < 31) (hcn : c.2 = 8 * mu) (hbn : 8 * mu ≤ b.2) {G V : Nat → K}
    (hV : ∀ j, V (j + 1) = ProverAsm.Model.Whir.Induce.nextS (V j) (G j)) (w128 : FrWord m0 128 b.1.toNat m1) (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (hG : Has mu (fun j ↦ kn (G j)) b.1 m1) {ip x12 x15 : BitVec 64}
    {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data → st'.pc = Host.addrOf (k + 5240) → reg st'.data .r13 = c.1 → reg st'.data .rcx = ip →
      reg st'.data .rbx = BitVec.ofNat 64 (mu + 1) → reg st'.data .r12 = x12 → reg st'.data .r15 = x15 → Has mu (fun j ↦ kn (V j)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u j : Nat), j + u + 1 = mu → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st.data → st.pc = Host.addrOf (k + 5214) →
      Reaches s0 st → reg st.data .r14 = BitVec.ofNat 64 j → reg st.data .rax = BitVec.ofNat 64 (kn (V j)) → reg st.data .r13 = c.1 → reg st.data .rcx = ip → reg st.data .rbx = BitVec.ofNat 64 (mu + 1) →
      reg st.data .rdx = BitVec.ofNat 64 (mu - 1) → reg st.data .r12 = x12 → reg st.data .r15 = x15 → Has (j + 1) (fun j ↦ kn (V j)) c.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  intro u
  induction u with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro j hju _ st hM hpc hr r14 rax r13 rcx rbx rdx r12 r15 hH
    have hk := hM.kept
    have hbo := hM.sub _ hb
    have hne : b ≠ c := fun e ↦ hc1 (e ▸ hb)
    have hG' : Has mu (fun j ↦ kn (G j)) b.1 st.data := hG.same fun i hi ↦ hM.same _ hb _ (inRange_lt' (by omega))
    have hT := red_region hE hI htb hk (by decide) (by omega)
    have hE1 := extra_one H hk hbo (o := 8 * j) (n := 8) (by decide) (by omega)
    have hE2 := extra_one H hk hc (o := 8 * (j + 1)) (n := 8) (by decide) (by omega)
    have hEx := hT.cons (hE1.cons hE2 fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact parts_apart H hk hbo hc hne (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) (by omega) (by omega)) fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨b, hbo, (part H hk hbo (o := 8 * j) (n := 8) (by omega)).2.2.1⟩
        · exact ⟨c, hc, (part H hk hc (o := 8 * (j + 1)) (n := 8) (by omega)).2.2.1⟩
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 j, BitVec.ofNat 64 (kn (V j)), c.1, ip, BitVec.ofNat 64 (mu + 1), BitVec.ofNat 64 (mu - 1), b.1, off b.1 (8 * j), off c.1 (8 * (j + 1)), redP]
    have hA : WideAt m0 recFrame [(off b.1 (8 * j), 8), (off c.1 (8 * (j + 1)), 8), (redP, 16)] qaP g := rfl
    have ev : (Sym.load 1 0 8).eval (qaP.envAt k g st.data) = BitVec.ofNat 64 (kn (G j)) := by
      have hv := hG' j (by omega)
      dsimp only at hv
      rw [← hv]
      exact load_num (by rw [wide_base' hA (i := 0) rfl, BitVec.add_zero])
    have eV : (nxD (.load 1 0 8) (.var 19)).eval (qaP.envAt k g st.data) = BitVec.ofNat 64 (kn (V (j + 1))) := by
      rw [eval_nxD, ev, hV]
      exact nextS_word (V j) (G j)
    have leaf : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (qaP.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S ([] ++ [(1 + 1, 0, 8)]) = true →
        hasWord qaP lf.S 2 0 (nxD (.load 1 0 8) (.var 19)) = true →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data ∧ Has (j + 1 + 1) (fun j ↦ kn (V j)) c.1 st'.data := fun hl h1 h2 h3 ↦ by
      obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hEx hM.sub hl h1 hc hc1 (i := 1) rfl (by omega) (lim := []) rfl h2
      have hv := wide_word hA hl (i := 1) (o := 0) h3 rfl
      rw [BitVec.add_zero, eV, nat64 (kn_lt _)] at hv
      exact ⟨(hM.trans_keep hm).norm (by decide), has_put H hk hc (w := j + 1) (by omega) h3' (fun _ _ h ↦ h) (by omega) hv hH (fun i hi hne ↦ ⟨by omega, rfl⟩) rfl⟩
    have ec : ∀ {x y : Nat} {z : Bool}, x < 2 ^ 64 → y < 2 ^ 64 → CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = z → z = decide (x = y) := fun h1 h2 h ↦ by
      rw [← h]
      exact ProverAsm.Commit.X64.Keep.eq_nat h1 h2
    have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := ProverAsm.Commit.X64.Keep.add_nat _ _
    refine seg_walk H hS hp hk qwP hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial, trivial⟩ hr
      ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
    · simp only [qaP, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr r14)
      · exact .inr (.inr rax)
      · exact .inr (.inr r13)
      · exact .inr (.inr rcx)
      · exact .inr (.inr rbx)
      · exact .inr (.inr rdx)
    · simp only [qaP, redW, tabW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w128 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w48 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w56 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w0⟩⟩
      · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w1⟩⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨2, _, rfl, rfl, rfl⟩
    · simp only [qaP, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine ⟨0, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 b.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) = off b.1 (8 * j) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
      · refine ⟨1, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8) = off c.1 (8 * (j + 1)) + BitVec.ofInt 64 0
        rw [mulN, add_assoc64, ProverAsm.Commit.X64.Keep.add_nat, ofInt0, show j * 8 + 8 = 8 * (j + 1) by omega]
    · simp only [qaP, frA, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
      · exact red_bound (wide_base' hA (i := 2) rfl) hT
    · exact absurd (of_decide_eq_true (ec (by omega) (by omega) hl.2.1.1).symm) (by omega)
    · obtain ⟨h1, h2⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
      have hz : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (mu - 1)) (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1))) = true := hl.2.1.1
      rw [e1, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at hz
      have hne : mu - 1 ≠ j + 1 := by simpa using hz
      exact ih (j + 1) (by omega) (by omega) h1 hl.2.2 hr1 ((hl.1.regs .r14 (.bin .add .W64 (.var 18) (.lit 1)) rfl).trans e1)
        ((hl.1.regs .rax (nxD (.load 1 0 8) (.var 19)) (by decide +kernel)).trans eV) (hl.1.regs .r13 (.var 20) rfl) (hl.1.regs .rcx (.var 21) rfl) (hl.1.regs .rbx (.var 22) rfl)
        (hl.1.regs .rdx (.var 23) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2
    · obtain ⟨h1, h2⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
      have hz : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (mu - 1)) (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1))) = false := hl.2.1.1
      rw [e1, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at hz
      have he : mu - 1 = j + 1 := by simpa using hz
      exact cont s1 h1 hl.2.2 (hl.1.regs .r13 (.var 20) rfl) (hl.1.regs .rcx (.var 21) rfl) (hl.1.regs .rbx (.var 22) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15)
        (by rwa [show j + 1 + 1 = mu by omega] at h2) hr1

#guard_axioms norm_loop

end

end ProverAsm.Whir.Rec.Weights
