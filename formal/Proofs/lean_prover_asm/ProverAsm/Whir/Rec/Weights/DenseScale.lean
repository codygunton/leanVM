module

public import ProverAsm.Whir.Rec.Weights.DenseNorm
import all ProverAsm.Whir.Rec.Weights.DenseLoopWalks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the normalization of a query's values (x86-64)

`scale_all`: from directive 5240 to directive 5287 the code multiplies each of the `mu` values by its factor, two at a time and the last alone.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.FieldE (mul64)
open ProverX64V3Clmul.Whir.EvalSk (sh ev_xor)
open ProverAsm.Commit.X64.Standard (mulT eval_mulT)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st' : MachineState}

/-- **Words `w` to `w + n` of a list are written.** -/
theorem has_set (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) {m m' : MachineData} {f : Nat} (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m)
    {c : BitVec 64 × Nat} (hc : c ∈ own) {N w n : Nat} {F F' : Nat → Nat} (hn : 8 * N ≤ c.2) (hw : w + n ≤ N)
    (h3 : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (off c.1 (8 * w)) (8 * n) q → m'.dmem.get? q = m.dmem.get? q) (hv : ∀ t < n, WordAt m'.dmem (off c.1 (8 * (w + t))) 8 (F' (w + t)))
    (h : Has N F c.1 m) (ho : ∀ j < N, j < w ∨ w + n ≤ j → F' j = F j) : Has N F' c.1 m' := fun j hj ↦ by
  by_cases hjw : w ≤ j ∧ j < w + n
  · have := (hv (j - w) (by omega)).2
    rwa [show w + (j - w) = j by omega] at this
  · rw [ho j hj (by omega), ← h j hj]
    have hc64 : c.1.toNat + c.2 < 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ hc)).2.2.2.2.2
    refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_
    have e : c.1 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i = c.1 + BitVec.ofNat 64 (8 * j + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    refine h3 _ (hk.own_stk H hc (inRange_lt' (by omega))) fun hx ↦ ?_
    have e1 : (off c.1 (8 * w)).toNat = c.1.toNat + 8 * w := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1, toNat_add_ofNat _ _ (by omega)] at hx
    omega

theorem mulK_word (x y : K) : mul64 (BitVec.ofNat 64 (kn x)) (BitVec.ofNat 64 (kn y)) = BitVec.ofNat 64 (kn (x * y)) := by
  have hk : ∀ w : BitVec 64, BitVec.ofNat 64 (kn (ProverAsm.FieldE.kOf w)) = w := fun w ↦ by rw [kn_kOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← hk (mul64 _ _), ProverAsm.FieldE.kOf_mul64, kOf_kn, kOf_kn]

/-- A known vector of numbers, for another walk. -/
theorem vec_lit [Kraken.Labels] {env env' : Env} {ls ls' : List NativeRustcX64.Sym} {x : BitVec 512} (h : VecOk env ls x) (e : ∀ j < 8, (vlaneAt ls j).eval env = (vlaneAt ls' j).eval env') : VecOk env' ls' x :=
  fun j hj ↦ (h j hj).trans (e j (by omega))

theorem odd_bit : ∀ mu < 31, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 mu)) 1#64) 0#64 = decide (mu % 2 = 0) := by decide +kernel

/-- The values after `j` products. -/
@[expose] def part' (V I : Nat → K) (j i : Nat) : Nat := kn (if i < j then V i * I i else V i)

/-- **The last value.** -/
theorem scale_last (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {c b : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hb : b ∈ own1) {mu : Nat} (hcn : c.2 = 8 * mu) (hbn : 8 * mu ≤ b.2) {V I : Nat → K}
    (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (hG : Has mu (fun j ↦ kn (I j)) b.1 m1) {x12 x15 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data → st'.pc = Host.addrOf (k + 5287) → reg st'.data .r13 = c.1 → reg st'.data .r12 = x12 → reg st'.data .r15 = x15 →
      Has mu (fun j ↦ kn (V j * I j)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    {j : Nat} (hj : j + 1 = mu) {st : MachineState} (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st.data) (hpc : st.pc = Host.addrOf (k + 5276)) (hr : Reaches s0 st)
    (rax : reg st.data .rax = BitVec.ofNat 64 j) (r13 : reg st.data .r13 = c.1) (rcx : reg st.data .rcx = b.1) (r12 : reg st.data .r12 = x12) (r15 : reg st.data .r15 = x15) (hH : Has mu (part' V I j) c.1 st.data) :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hk := hM.kept
  have hbo := hM.sub _ hb
  have hne : b ≠ c := fun e ↦ hc1 (e ▸ hb)
  have hG' : Has mu (fun j ↦ kn (I j)) b.1 st.data := hG.same fun i hi ↦ hM.same _ hb _ (inRange_lt' (by omega))
  have hT := red_region hE hI htb hk (by decide) (by omega)
  have hE1 := extra_one H hk hc (o := 8 * j) (n := 8) (by decide) (by omega)
  have hE2 := extra_one H hk hbo (o := 8 * j) (n := 8) (by decide) (by omega)
  have hEx := hT.cons (hE1.cons hE2 fun r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    exact parts_apart H hk hc hbo (Ne.symm hne) (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) (by omega) (by omega)) fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨c, hc, (part H hk hc (o := 8 * j) (n := 8) (by omega)).2.2.1⟩
      · exact ⟨b, hbo, (part H hk hbo (o := 8 * j) (n := 8) (by omega)).2.2.1⟩
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 j, c.1, b.1, 0, 0, off c.1 (8 * j), off b.1 (8 * j), redP]
  have hA : WideAt m0 recFrame [(off c.1 (8 * j), 8), (off b.1 (8 * j), 8), (redP, 16)] qaMr g := rfl
  have e1 : (Sym.load 1 0 8).eval (qaMr.envAt k g st.data) = BitVec.ofNat 64 (kn (V j)) := by
    have hv := hH j (by omega)
    rw [part', ite_eq_right (Nat.lt_irrefl j)] at hv
    rw [← hv]
    exact load_num (by rw [wide_base' hA (i := 0) rfl, BitVec.add_zero])
  have e2 : (Sym.load 2 0 8).eval (qaMr.envAt k g st.data) = BitVec.ofNat 64 (kn (I j)) := by
    have hv := hG' j (by omega)
    dsimp only at hv
    rw [← hv]
    exact load_num (by rw [wide_base' hA (i := 1) rfl, BitVec.add_zero])
  refine seg_walk H hS hp hk qwMr hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [qaMr, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr r13)
    · exact .inr (.inr rcx)
  · simp only [qaMr, redW, tabW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w48 (by decide) (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w56 (by decide) (by decide)⟩⟩
    · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w0⟩⟩
    · exact ⟨rfl, .inr ⟨2, _, rfl, rfl, hT.w1⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨2, _, rfl, rfl, rfl⟩
  · simp only [qaMr, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine ⟨0, _, rfl, rfl, ?_⟩
      show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) = off c.1 (8 * j) + BitVec.ofInt 64 0
      rw [mulN, addP, ofInt0, Nat.mul_comm]
    · refine ⟨1, _, rfl, rfl, ?_⟩
      show BinOp.apply .add .W64 b.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) = off b.1 (8 * j) + BitVec.ofInt 64 0
      rw [mulN, addP, ofInt0, Nat.mul_comm]
  · simp only [qaMr, frA, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
    · exact red_bound (wide_base' hA (i := 2) rfl) hT
  obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hEx hM.sub hl rfl hc hc1 (i := 0) (n := 8) rfl (by omega) (lim := []) rfl (by decide +kernel)
  have hv := wide_word hA hl (i := 0) (o := 0) (v := mulT (.load 1 0 8) (.load 2 0 8)) (by decide +kernel) rfl
  rw [BitVec.add_zero, eval_mulT, e1, e2, mulK_word, nat64 (kn_lt _)] at hv
  refine cont s1 ((hM.trans_keep hm).norm (by decide)) hl.2.2 (hl.1.regs .r13 (.var 19) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) ?_ hr1
  refine has_set H hk hc (w := j) (n := 1) (by omega) (by omega) h3' (fun t ht ↦ ?_) hH fun i hi hio ↦ ?_
  · obtain rfl : t = 0 := by omega
    exact hv
  · rw [part', ite_eq_left (by omega)]

set_option maxHeartbeats 1600000 in
/-- **The products two at a time.** -/
theorem scale_loop (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {c b : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hb : b ∈ own1) {mu : Nat} (hmu : mu < 31) (hcn : c.2 = 8 * mu) (hbn : 8 * mu ≤ b.2) {V I : Nat → K}
    (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (w528 : FrWord m0 528 mu m1) (hG : Has mu (fun j ↦ kn (I j)) b.1 m1) {x12 x15 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data → st'.pc = Host.addrOf (k + 5287) → reg st'.data .r13 = c.1 → reg st'.data .r12 = x12 → reg st'.data .r15 = x15 →
      Has mu (fun j ↦ kn (V j * I j)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u j : Nat), j + 2 * u = mu / 2 * 2 → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st.data → st.pc = Host.addrOf (k + 5252) → Reaches s0 st →
      reg st.data .rax = BitVec.ofNat 64 j → reg st.data .r13 = c.1 → reg st.data .rcx = b.1 → reg st.data .rdx = BitVec.ofNat 64 (mu / 2 * 2) → reg st.data .r12 = x12 → reg st.data .r15 = x15 →
      (∀ env : Env, VecOk env [.lit 4709207666867968768, .lit 11061596826530399192] (st.data.zmms.get512 .mm4)) → (∀ env : Env, VecOk env [.lit 27, .lit 0] (st.data.zmms.get512 .mm5)) →
      Has mu (part' V I j) c.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  intro u
  induction u with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro j hju _ st hM hpc hr rax r13 rcx rdx r12 r15 z4 z5 hH
    have hk := hM.kept
    have hbo := hM.sub _ hb
    have hne : b ≠ c := fun e ↦ hc1 (e ▸ hb)
    have hG' : Has mu (fun j ↦ kn (I j)) b.1 st.data := hG.same fun i hi ↦ hM.same _ hb _ (inRange_lt' (by omega))
    have hE1 := extra_one H hk hc (o := 8 * j) (n := 16) (by decide) (by omega)
    have hE2 := extra_one H hk hbo (o := 8 * j) (n := 16) (by decide) (by omega)
    have hEx := hE1.cons hE2 fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact parts_apart H hk hc hbo (Ne.symm hne) (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) (by omega) (by omega)
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 j, c.1, b.1, BitVec.ofNat 64 (mu / 2 * 2), BitVec.ofNat 64 mu, off c.1 (8 * j), off b.1 (8 * j)]
    have hA : WideAt m0 recFrame [(off c.1 (8 * j), 16), (off b.1 (8 * j), 16)] qaMl g := rfl
    have e1 : ∀ t < 2, (Sym.load 1 (8 * t) 8).eval (qaMl.envAt k g st.data) = BitVec.ofNat 64 (kn (V (j + t))) := fun t ht ↦ by
      have hv := hH (j + t) (by omega)
      rw [part', ite_eq_right (by omega)] at hv
      rw [← hv]
      exact load_num (by rw [wide_base' hA (i := 0) rfl, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc])
    have e2 : ∀ t < 2, (Sym.load 2 (8 * t) 8).eval (qaMl.envAt k g st.data) = BitVec.ofNat 64 (kn (I (j + t))) := fun t ht ↦ by
      have hv := hG' (j + t) (by omega)
      dsimp only at hv
      rw [← hv]
      exact load_num (by rw [wide_base' hA (i := 1) rfl, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc])
    have leaf : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (qaMl.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S ([] ++ [(0 + 1, 0, 16)]) = true →
        (hasWord qaMl lf.S 1 0 (mulT (.load 1 0 8) (.load 2 0 8)) && hasWord qaMl lf.S 1 8 (mulT (.load 1 8 8) (.load 2 8 8))) = true →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data ∧ Has mu (part' V I (j + 2)) c.1 st'.data := fun hl h1 h2 h3 ↦ by
      rw [Bool.and_eq_true] at h3
      obtain ⟨hm, h3'⟩ := put_leaf H hAr hS hk hA hEx hM.sub hl h1 hc hc1 (i := 0) rfl (by omega) (lim := []) rfl h2
      have v0 := wide_word hA hl (i := 0) (o := 0) h3.1 rfl
      have v1 := wide_word hA hl (i := 0) (o := 8) h3.2 rfl
      rw [BitVec.add_zero, eval_mulT, e1 0 (by decide), e2 0 (by decide), mulK_word, nat64 (kn_lt _)] at v0
      rw [eval_mulT, e1 1 (by decide), e2 1 (by decide), mulK_word, nat64 (kn_lt _), BitVec.add_assoc, ← BitVec.ofNat_add] at v1
      refine ⟨(hM.trans_keep hm).norm (by decide), has_set H hk hc (w := j) (n := 2) (by omega) (by omega) h3' (fun t ht ↦ ?_) hH fun i hi hio ↦ ?_⟩
      · rw [part', ite_eq_left (by omega)]
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact v0
        · exact v1
      · unfold part'
        congr 1
        by_cases h : i < j
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    have ea : BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (j + 2) := by rw [ProverAsm.Commit.X64.Keep.add_nat, Nat.add_comm]
    have ec : ∀ {z : Bool}, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (mu / 2 * 2)) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 j))) = z → z = !decide (mu / 2 * 2 = j + 2) := fun h ↦ by
      rw [← h, ea, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)]
    refine seg_walk H hS hp hk qwMl hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial, trivial⟩ hr
      ⟨fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
    · simp only [qaMl, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rax)
      · exact .inr (.inr r13)
      · exact .inr (.inr rcx)
      · exact .inr (.inr rdx)
    · simp only [qaMl, redW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM.word w528 (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w48 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w56 (by decide) (by decide)⟩⟩
    · simp only [qaMl, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine ⟨0, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 c.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) = off c.1 (8 * j) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
      · refine ⟨1, _, rfl, rfl, ?_⟩
        show BinOp.apply .add .W64 b.1 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) = off b.1 (8 * j) + BitVec.ofInt 64 0
        rw [mulN, addP, ofInt0, Nat.mul_comm]
    · simp only [qaMl, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact z4 _
      · exact z5 _
    · obtain rfl := List.mem_singleton.mp hp'
      · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
    · obtain ⟨h1, h2⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
      have hz : mu / 2 * 2 ≠ j + 2 := by simpa using ec hl.2.1.1
      exact ih (j + 2) (by omega) (by omega) h1 hl.2.2 hr1 ((hl.1.regs .rax (.bin .add .W64 (.lit 2) (.var 18)) rfl).trans ea) (hl.1.regs .r13 (.var 19) rfl) (hl.1.regs .rcx (.var 20) rfl) (hl.1.regs .rdx (.var 21) rfl)
        ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) (fun env ↦ vec_lit (hl.1.vregs .mm4 _ rfl) fun i hi ↦ by interval_cases i <;> rfl)
        (fun env ↦ vec_lit (hl.1.vregs .mm5 _ rfl) fun i hi ↦ by interval_cases i <;> rfl) h2
    · obtain ⟨h1, h2⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
      have hz : mu / 2 * 2 = j + 2 := by simpa using ec hl.2.1.2.1
      have ho : mu % 2 = 0 := of_decide_eq_true ((odd_bit mu hmu).symm.trans hl.2.1.1)
      refine cont s1 h1 hl.2.2 (hl.1.regs .r13 (.var 19) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) (fun i hi ↦ ?_) hr1
      rw [h2 i hi, part', ite_eq_left (by omega)]
    · obtain ⟨h1, h2⟩ := leaf hl rfl (by decide +kernel) (by decide +kernel)
      have hz : mu / 2 * 2 = j + 2 := by simpa using ec hl.2.1.2.1
      have ho : mu % 2 ≠ 0 := of_decide_eq_false ((odd_bit mu hmu).symm.trans hl.2.1.1)
      exact scale_last hp hE hI htb hS hc hc1 hb hcn hbn w48 w56 hG cont (j := j + 2) (by omega) h1 hl.2.2 hr1 ((hl.1.regs .rax (.bin .add .W64 (.lit 2) (.var 18)) rfl).trans ea) (hl.1.regs .r13 (.var 19) rfl)
        (hl.1.regs .rcx (.var 20) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) h2

/-- **The values times their factors**, from directive 5240 to 5287. -/
theorem scale_all (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {c b : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hb : b ∈ own1) {mu : Nat} (hmu0 : 0 < mu) (hmu : mu < 31) (hcn : c.2 = 8 * mu) (hbn : 8 * mu ≤ b.2) {V I : Nat → K}
    (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (w528 : FrWord m0 528 mu m1) (w520 : FrWord m0 520 (mu / 2 * 2) m1) (hG : Has mu (fun j ↦ kn (I j)) b.1 m1) {x12 x15 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st'.data → st'.pc = Host.addrOf (k + 5287) → reg st'.data .r13 = c.1 → reg st'.data .r12 = x12 → reg st'.data .r15 = x15 →
      Has mu (fun j ↦ kn (V j * I j)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    {st : MachineState} (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [] st.data) (hpc : st.pc = Host.addrOf (k + 5240)) (hr : Reaches s0 st)
    (rbx : reg st.data .rbx = BitVec.ofNat 64 (mu + 1)) (r13 : reg st.data .r13 = c.1) (rcx : reg st.data .rcx = b.1) (r12 : reg st.data .r12 = x12) (r15 : reg st.data .r15 = x15) (hH : Has mu (fun j ↦ kn (V j)) c.1 st.data) :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hk := hM.kept
  have hT := red_region hE hI htb hk (by decide) (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (mu + 1), c.1, b.1, BitVec.ofNat 64 mu, BitVec.ofNat 64 (mu / 2 * 2), redP]
  have hA : WideAt m0 recFrame [(redP, 16)] qaM g := rfl
  have hH0 : Has mu (part' V I 0) c.1 st.data := fun i hi ↦ by rw [hH i hi, part', ite_eq_right (Nat.not_lt_zero i)]
  refine seg_walk H hS hp hk qwM hA hT.extra hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial, trivial⟩ hr
    ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [qaM, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rbx)
    · exact .inr (.inr r13)
    · exact .inr (.inr rcx)
  · simp only [qaM, redW, tabW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM.word w528 (by decide) (by decide))⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM.word w520 (by decide) (by decide))⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w48 (by decide) (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, hM.word w56 (by decide) (by decide)⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hT.w0⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hT.w1⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · simp only [qaM, frA, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
    · exact red_bound (wide_base' hA (i := 0) rfl) hT
  · have h := congrArg BitVec.toNat ((and_same _).symm.trans ((is_eq hl.2.1.1).mpr rfl))
    rw [show ((Sym.var 18).eval (qaM.envAt k g st.data)).toNat = mu + 1 from nat64 (by omega)] at h
    exact absurd h (Nat.succ_ne_zero mu)
  all_goals
    obtain ⟨hm, -⟩ := seg_leaf H hAr hS hk hA hT.extra hM.sub hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    have hm := (hM.trans_keep hm).norm (L' := []) (by decide)
    have hz : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 mu) (BitVec.ofNat 64 1)) = _ := hl.2.1.1
    rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at hz
    have hs : Has mu (part' V I 0) c.1 s1.data := hH0.same fun i hi ↦ by
      obtain ⟨-, -, h3⟩ := wide_leaf H hAr hk (by decide) hS hA hT.extra hl rfl (by omega : 8 + recFrame = recFrame + 8) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
      exact h3 _ (hk.own_stk H hc (inRange_lt' (by omega))) fun p hp' ↦ absurd hp' List.not_mem_nil
  · have hz : mu ≠ 1 := by simpa using hz
    exact scale_loop hp hE hI htb hS hc hc1 hb hmu hcn hbn w48 w56 w528 hG cont (mu / 2) 0 (by omega) (by omega) hm hl.2.2 hr1 (hl.1.regs .rax (.lit 0) rfl) (hl.1.regs .r13 (.var 19) rfl) (hl.1.regs .rcx (.var 20) rfl)
      (hl.1.regs .rdx (.var 22) rfl) ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) (fun env ↦ vec_lit (hl.1.vregs .mm4 _ rfl) fun i hi ↦ by interval_cases i <;> rfl)
      (fun env ↦ vec_lit (hl.1.vregs .mm5 _ rfl) fun i hi ↦ by interval_cases i <;> rfl) hs
  · have hz : mu = 1 := by simpa using hz
    exact scale_last hp hE hI htb hS hc hc1 hb hcn hbn w48 w56 hG cont (j := 0) (by omega) hm hl.2.2 hr1 (hl.1.regs .rax (.lit 0) rfl) (hl.1.regs .r13 (.var 19) rfl) (hl.1.regs .rcx (.var 20) rfl)
      ((hl.1.regs .r12 (.reg .r12) rfl).trans r12) ((hl.1.regs .r15 (.reg .r15) rfl).trans r15) hs

#guard_axioms scale_all

end

end ProverAsm.Whir.Rec.Weights
