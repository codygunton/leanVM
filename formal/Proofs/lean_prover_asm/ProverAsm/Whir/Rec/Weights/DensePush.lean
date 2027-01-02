module

public import ProverAsm.Whir.Rec.Weights.DenseScale
import all ProverAsm.Whir.Rec.Weights.DenseLoopWalks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: a factor of a tensor (x86-64)

A tensor of `2 ^ t` entries behind the first `B` words of its buffer is extended by a factor: each entry times the factor is pushed. `push_low` is the loop at directive 5335 (`B = 0`), `push_high` the one at 5424.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.FieldE (mul64)
open ProverX64V3Clmul.Whir.EvalSk (sh ev_xor)
open ProverAsm.Commit.X64.Standard (mulT eval_mulT)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The tensor of the first `t` factors**: entry `i` is the product of the factors at the set bits of `i`. -/
def tens (X : Nat → K) : Nat → Nat → K
  | 0, _ => 1
  | t + 1, i => if i < 2 ^ t then tens X t i else tens X t (i - 2 ^ t) * X t

/-- The buffer with the tensor behind its first `B` words. -/
def pushed (X : Nat → K) (O : Nat → Nat) (B t i : Nat) : Nat := if i < B then O i else kn (tens X t (i - B))

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st' : MachineState}

set_option maxHeartbeats 1600000 in
/-- **A factor of the low tensor**, from directive 5335 on. -/
theorem push_low (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {c : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) {B t cap : Nat} (hcap : 8 * cap ≤ c.2) (hcap64 : cap < 2 ^ 60) (hBt : B + 2 ^ (t + 1) ≤ cap) {X : Nat → K} {O : Nat → Nat}
    (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (w288 : FrWord m0 288 cap m1) (w296 : FrWord m0 296 c.1.toNat m1) {x13 x12 x15 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (304, 312)] st'.data → (st'.pc = Host.addrOf (k + 5345) ∧ x13 = x12) ∨ (st'.pc = Host.addrOf (k + 5310) ∧ x13 ≠ x12) → reg st'.data .rax = c.1 → reg st'.data .rbx = BitVec.ofNat 64 (B + 2 ^ (t + 1)) → FrWord m0 304 (B + 2 ^ (t + 1)) st'.data →
      reg st'.data .r13 = x13 → reg st'.data .r12 = x12 → reg st'.data .r15 = x15 → Has (B + 2 ^ (t + 1)) (pushed X O B (t + 1)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u j : Nat), j + u = 2 ^ t → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (304, 312)] st.data → st.pc = Host.addrOf (k + 5335) → Reaches s0 st →
      reg st.data .r14 = BitVec.ofNat 64 (B + j) → reg st.data .rbx = BitVec.ofNat 64 (B + 2 ^ t + j) → reg st.data .rbp = BitVec.ofNat 64 (B + 2 ^ t) → reg st.data .rax = c.1 → FrWord m0 96 (kn (X t)) st.data → FrWord m0 104 0 st.data →
      reg st.data .r13 = x13 → reg st.data .r12 = x12 → reg st.data .r15 = x15 → Has (B + 2 ^ t + j) (pushed X O B (t + 1)) c.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h2t : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
  intro u
  induction u with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro j hju _ st hM hpc hr r14 rbx rbp rax w96 w104 r13 r12 r15 hH
    have hk := hM.kept
    have hT := red_region hE hI htb hk (by decide) (by omega)
    have hp1 := part H hk hc (o := 8 * (B + j)) (n := 8) (by omega)
    have hp2 := part H hk hc (o := 8 * (B + 2 ^ t + j)) (n := 8) (by omega)
    have hE1 := extra_one H hk hc (o := 8 * (B + j)) (n := 8) (by decide) (by omega)
    have hE2 := extra_one H hk hc (o := 8 * (B + 2 ^ t + j)) (n := 8) (by decide) (by omega)
    have hc64 : c.1.toNat + c.2 < 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ hc)).2.2.2.2.2
    have hEx := hT.cons (hE1.cons hE2 fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega) fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨c, hc, hp1.2.2.1⟩
        · exact ⟨c, hc, hp2.2.2.1⟩
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (B + j), BitVec.ofNat 64 (B + 2 ^ t + j), BitVec.ofNat 64 (B + 2 ^ t), c.1, BitVec.ofNat 64 (kn (X t)), BitVec.ofNat 64 cap, x13, x12, off c.1 (8 * (B + j)), off c.1 (8 * (B + 2 ^ t + j)), redP]
    have hA : WideAt m0 recFrame [(off c.1 (8 * (B + j)), 8), (off c.1 (8 * (B + 2 ^ t + j)), 8), (redP, 16)] qaW g := rfl
    have ev : (Sym.load 1 0 8).eval (qaW.envAt k g st.data) = BitVec.ofNat 64 (kn (tens X t j)) := by
      have hv := hH (B + j) (by omega)
      rw [pushed, ite_eq_right (by omega), Nat.add_sub_cancel_left, tens, ite_eq_left (by omega)] at hv
      rw [← hv]
      exact load_num (by rw [wide_base' hA (i := 0) rfl, BitVec.add_zero])
    have eb : BinOp.apply .add .W64 (BitVec.ofNat 64 (B + 2 ^ t + j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (B + 2 ^ t + (j + 1)) := ProverAsm.Commit.X64.Keep.add_nat _ _
    have ej : BinOp.apply .add .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (B + (j + 1)) := ProverAsm.Commit.X64.Keep.add_nat _ _
    have leaf : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (qaW.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S ([(0, 24, 40), (0, 312, 320)] ++ [(1 + 1, 0, 8)]) = true →
        hasWord qaW lf.S 2 0 (mulT (.load 1 0 8) (.var 22)) = true → hasWord qaW lf.S 0 (304 + 8) (.bin .add .W64 (.var 19) (.lit 1)) = true →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (304, 312)] st'.data ∧ Has (B + 2 ^ t + (j + 1)) (pushed X O B (t + 1)) c.1 st'.data ∧ FrWord m0 304 (B + 2 ^ t + (j + 1)) st'.data ∧ FrWord m0 96 (kn (X t)) st'.data ∧ FrWord m0 104 0 st'.data := fun hl h1 h2 h3 h4 ↦ by
      obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hEx hM.sub hl h1 hc hc1 (i := 1) rfl (by omega) (lim := [(0, 24, 40), (0, 312, 320)]) rfl h2
      have hv := wide_word hA hl (i := 1) (o := 0) h3 rfl
      rw [BitVec.add_zero, eval_mulT, ev, show (Sym.var 22).eval (qaW.envAt k g st.data) = BitVec.ofNat 64 (kn (X t)) from rfl, mulK_word, nat64 (kn_lt _)] at hv
      have hf := wide_fr hA hl h4
      rw [show (Sym.bin .add .W64 (.var 19) (.lit 1)).eval (qaW.envAt k g st.data) = _ from eb, nat64 (by omega)] at hf
      refine ⟨(hM.trans_keep hm).norm (by decide), has_put H hk hc (w := B + 2 ^ t + j) (by omega) h3' (fun _ _ h ↦ h) (by omega) hv hH (fun i hi hne ↦ ⟨by omega, rfl⟩) ?_, hf, hm.word w96 (by decide) (by decide), hm.word w104 (by decide) (by decide)⟩
      rw [pushed, ite_eq_right (by omega), show B + 2 ^ t + j - B = 2 ^ t + j by omega, tens, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have hj1 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (B + 2 ^ t)) (BinOp.apply .add .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 1)) = decide (B + 2 ^ t = B + (j + 1)) := by
      rw [ej, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)]
    refine seg_walk H hS hp hk qwW hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ hr
      ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
    · simp only [qaW, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr r14)
      · exact .inr (.inr rbx)
      · exact .inr (.inr rbp)
      · exact .inr (.inr rax)
      · exact .inr (.inr r13)
      · exact .inr (.inr r12)
    · simp only [qaW, redW, tabW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w96⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, w104⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM.word w288 (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w296 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w48 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w56 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w0⟩⟩
      · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w1⟩⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨2, _, rfl, rfl, rfl⟩
    · simp only [qaW, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine ⟨0, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 8)) = off c.1 (8 * (B + j)) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
      · refine ⟨1, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (B + 2 ^ t + j)) (BitVec.ofNat 64 8)) = off c.1 (8 * (B + 2 ^ t + j)) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
    · simp only [qaW, frA, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
      · exact red_bound (wide_base' hA (i := 2) rfl) hT
    · have hz : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 (B + 2 ^ t + j))) = true := hl.2.1.1
      rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by omega)] at hz
      rw [decide_eq_true (by have := Nat.two_pow_pos t; omega)] at hz
      cases hz
    · obtain ⟨h1, h2, h3, -, -⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hz := of_decide_eq_true (hj1.symm.trans hl.2.1.2.1)
      have he : B + 2 ^ t + (j + 1) = B + 2 ^ (t + 1) := by omega
      rw [he] at h2 h3
      exact cont s1 h1 (.inl ⟨hl.2.2, (is_eq hl.2.1.1).mpr rfl⟩) (hl.1.regs .rax (.var 21) rfl) ((hl.1.regs .rbx (.bin .add .W64 (.var 19) (.lit 1)) rfl).trans (eb.trans (congrArg _ he))) h3 (hl.1.regs .r13 (.var 24) rfl) (hl.1.regs .r12 (.var 25) rfl) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2 hr1
    · obtain ⟨h1, h2, h3, -, -⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hz := of_decide_eq_true (hj1.symm.trans hl.2.1.2.1)
      have he : B + 2 ^ t + (j + 1) = B + 2 ^ (t + 1) := by omega
      rw [he] at h2 h3
      exact cont s1 h1 (.inr ⟨hl.2.2, fun h ↦ absurd ((is_eq hl.2.1.1).mp h) (by decide)⟩) (hl.1.regs .rax (.var 21) rfl) ((hl.1.regs .rbx (.bin .add .W64 (.var 19) (.lit 1)) rfl).trans (eb.trans (congrArg _ he))) h3 (hl.1.regs .r13 (.var 24) rfl) (hl.1.regs .r12 (.var 25) rfl) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2 hr1
    · obtain ⟨h1, h2, -, h4, h5⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hz := of_decide_eq_false (hj1.symm.trans hl.2.1.1)
      exact ih (j + 1) (by omega) (by omega) h1 hl.2.2 hr1 ((hl.1.regs .r14 (.bin .add .W64 (.var 18) (.lit 1)) rfl).trans ej) ((hl.1.regs .rbx (.bin .add .W64 (.var 19) (.lit 1)) rfl).trans eb) (hl.1.regs .rbp (.var 20) rfl)
        (hl.1.regs .rax (.var 21) rfl) h4 h5 (hl.1.regs .r13 (.var 24) rfl) (hl.1.regs .r12 (.var 25) rfl) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2
    · have hz : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (B + 2 ^ t + j)) (BitVec.ofNat 64 cap)) = false := hl.2.1.1
      rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at hz
      have hz : B + 2 ^ t + j = cap := by simpa using hz
      omega

set_option maxHeartbeats 1600000 in
/-- **A factor of the high tensor**, from directive 5424 on. -/
theorem push_high (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {c : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) {B t cap : Nat} (hcap : 8 * cap ≤ c.2) (hcap64 : cap < 2 ^ 60) (hBt : B + 2 ^ (t + 1) ≤ cap) {X : Nat → K} {O : Nat → Nat}
    (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (w136 : FrWord m0 136 cap m1) (w144 : FrWord m0 144 c.1.toNat m1) {x13 x12 x15 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (152, 160)] st'.data → st'.pc = Host.addrOf (k + 5393) → reg st'.data .rax = c.1 → reg st'.data .rbx = BitVec.ofNat 64 (B + 2 ^ (t + 1)) → FrWord m0 152 (B + 2 ^ (t + 1)) st'.data →
      reg st'.data .r13 = x13 → reg st'.data .r12 = x12 → reg st'.data .r15 = x15 → Has (B + 2 ^ (t + 1)) (pushed X O B (t + 1)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u j : Nat), j + u = 2 ^ t → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (152, 160)] st.data → st.pc = Host.addrOf (k + 5424) → Reaches s0 st →
      reg st.data .r14 = BitVec.ofNat 64 (B + j) → reg st.data .rbx = BitVec.ofNat 64 (B + 2 ^ t + j) → reg st.data .rbp = BitVec.ofNat 64 (B + 2 ^ t) → reg st.data .rax = c.1 → FrWord m0 96 (kn (X t)) st.data → FrWord m0 104 0 st.data →
      reg st.data .r13 = x13 → reg st.data .r12 = x12 → reg st.data .r15 = x15 → Has (B + 2 ^ t + j) (pushed X O B (t + 1)) c.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h2t : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
  intro u
  induction u with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro j hju _ st hM hpc hr r14 rbx rbp rax w96 w104 r13 r12 r15 hH
    have hk := hM.kept
    have hT := red_region hE hI htb hk (by decide) (by omega)
    have hp1 := part H hk hc (o := 8 * (B + j)) (n := 8) (by omega)
    have hp2 := part H hk hc (o := 8 * (B + 2 ^ t + j)) (n := 8) (by omega)
    have hE1 := extra_one H hk hc (o := 8 * (B + j)) (n := 8) (by decide) (by omega)
    have hE2 := extra_one H hk hc (o := 8 * (B + 2 ^ t + j)) (n := 8) (by decide) (by omega)
    have hc64 : c.1.toNat + c.2 < 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ hc)).2.2.2.2.2
    have hEx := hT.cons (hE1.cons hE2 fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega) fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨c, hc, hp1.2.2.1⟩
        · exact ⟨c, hc, hp2.2.2.1⟩
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (B + j), BitVec.ofNat 64 (B + 2 ^ t + j), BitVec.ofNat 64 (B + 2 ^ t), c.1, BitVec.ofNat 64 (kn (X t)), BitVec.ofNat 64 cap, 0, 0, off c.1 (8 * (B + j)), off c.1 (8 * (B + 2 ^ t + j)), redP]
    have hA : WideAt m0 recFrame [(off c.1 (8 * (B + j)), 8), (off c.1 (8 * (B + 2 ^ t + j)), 8), (redP, 16)] qaG g := rfl
    have ev : (Sym.load 1 0 8).eval (qaG.envAt k g st.data) = BitVec.ofNat 64 (kn (tens X t j)) := by
      have hv := hH (B + j) (by omega)
      rw [pushed, ite_eq_right (by omega), Nat.add_sub_cancel_left, tens, ite_eq_left (by omega)] at hv
      rw [← hv]
      exact load_num (by rw [wide_base' hA (i := 0) rfl, BitVec.add_zero])
    have eb : BinOp.apply .add .W64 (BitVec.ofNat 64 (B + 2 ^ t + j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (B + 2 ^ t + (j + 1)) := ProverAsm.Commit.X64.Keep.add_nat _ _
    have ej : BinOp.apply .add .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (B + (j + 1)) := ProverAsm.Commit.X64.Keep.add_nat _ _
    have leaf : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (qaG.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S ([(0, 24, 40), (0, 160, 168)] ++ [(1 + 1, 0, 8)]) = true →
        hasWord qaG lf.S 2 0 (mulT (.load 1 0 8) (.var 22)) = true → hasWord qaG lf.S 0 (152 + 8) (.bin .add .W64 (.var 19) (.lit 1)) = true →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (152, 160)] st'.data ∧ Has (B + 2 ^ t + (j + 1)) (pushed X O B (t + 1)) c.1 st'.data ∧ FrWord m0 152 (B + 2 ^ t + (j + 1)) st'.data ∧ FrWord m0 96 (kn (X t)) st'.data ∧ FrWord m0 104 0 st'.data := fun hl h1 h2 h3 h4 ↦ by
      obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hEx hM.sub hl h1 hc hc1 (i := 1) rfl (by omega) (lim := [(0, 24, 40), (0, 160, 168)]) rfl h2
      have hv := wide_word hA hl (i := 1) (o := 0) h3 rfl
      rw [BitVec.add_zero, eval_mulT, ev, show (Sym.var 22).eval (qaG.envAt k g st.data) = BitVec.ofNat 64 (kn (X t)) from rfl, mulK_word, nat64 (kn_lt _)] at hv
      have hf := wide_fr hA hl h4
      rw [show (Sym.bin .add .W64 (.var 19) (.lit 1)).eval (qaG.envAt k g st.data) = _ from eb, nat64 (by omega)] at hf
      refine ⟨(hM.trans_keep hm).norm (by decide), has_put H hk hc (w := B + 2 ^ t + j) (by omega) h3' (fun _ _ h ↦ h) (by omega) hv hH (fun i hi hne ↦ ⟨by omega, rfl⟩) ?_, hf, hm.word w96 (by decide) (by decide), hm.word w104 (by decide) (by decide)⟩
      rw [pushed, ite_eq_right (by omega), show B + 2 ^ t + j - B = 2 ^ t + j by omega, tens, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have hj1 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (B + 2 ^ t)) (BinOp.apply .add .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 1)) = decide (B + 2 ^ t = B + (j + 1)) := by
      rw [ej, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)]
    refine seg_walk H hS hp hk qwG hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial, rfl, trivial⟩ hr
      ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
    · simp only [qaG, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr r14)
      · exact .inr (.inr rbx)
      · exact .inr (.inr rbp)
      · exact .inr (.inr rax)
    · simp only [qaG, redW, tabW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w96⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, w104⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM.word w136 (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w144 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w48 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w56 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w0⟩⟩
      · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w1⟩⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨2, _, rfl, rfl, rfl⟩
    · simp only [qaG, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine ⟨0, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 8)) = off c.1 (8 * (B + j)) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
      · refine ⟨1, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (B + 2 ^ t + j)) (BitVec.ofNat 64 8)) = off c.1 (8 * (B + 2 ^ t + j)) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
    · simp only [qaG, frA, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
      · exact red_bound (wide_base' hA (i := 2) rfl) hT
    · have hz : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (B + j)) (BitVec.ofNat 64 (B + 2 ^ t + j))) = true := hl.2.1.1
      rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by omega)] at hz
      rw [decide_eq_true (by have := Nat.two_pow_pos t; omega)] at hz
      cases hz
    · obtain ⟨h1, h2, h3, -, -⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hz := of_decide_eq_true (hj1.symm.trans hl.2.1.1)
      have he : B + 2 ^ t + (j + 1) = B + 2 ^ (t + 1) := by omega
      rw [he] at h2 h3
      exact cont s1 h1 hl.2.2 (hl.1.regs .rax (.var 21) rfl) ((hl.1.regs .rbx (.bin .add .W64 (.var 19) (.lit 1)) rfl).trans (eb.trans (congrArg _ he))) h3 ((hl.1.regs .r13 (.reg .r13) rfl).trans r13) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2 hr1
    · obtain ⟨h1, h2, -, h4, h5⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hz := of_decide_eq_false (hj1.symm.trans hl.2.1.1)
      exact ih (j + 1) (by omega) (by omega) h1 hl.2.2 hr1 ((hl.1.regs .r14 (.bin .add .W64 (.var 18) (.lit 1)) rfl).trans ej) ((hl.1.regs .rbx (.bin .add .W64 (.var 19) (.lit 1)) rfl).trans eb) (hl.1.regs .rbp (.var 20) rfl)
        (hl.1.regs .rax (.var 21) rfl) h4 h5 ((hl.1.regs .r13 (.reg .r13) rfl).trans r13) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2
    · have hz : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (B + 2 ^ t + j)) (BitVec.ofNat 64 cap)) = false := hl.2.1.1
      rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at hz
      have hz : B + 2 ^ t + j = cap := by simpa using hz
      omega

#guard_axioms push_low
#guard_axioms push_high

end

end ProverAsm.Whir.Rec.Weights
