module

public import ProverAsm.Whir.Rec.Weights.DensePush
import all ProverAsm.Whir.Rec.Weights.DenseLoopWalks
import ProverAsm.Whir.Rec.Weights.SegTac
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the two tensors of a query (x86-64)

- `low_loop`: from directive 5310 to directive 5345, the factors of the low tensor.
- `high_loop`: from directive 5398 to directive 5194, those of the high one.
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

theorem pushed_succ {X : Nat → K} {O : Nat → Nat} {B t i : Nat} (h : i < B + 2 ^ t) : pushed X O B (t + 1) i = pushed X O B t i := by
  unfold pushed
  by_cases hi : i < B
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi, tens, ite_eq_left (by omega)]

theorem add8 (p : BitVec 64) (a : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 8) (off p a) = off p (a + 8) := by
  simp only [BinOp.apply, low_W64, ext_W64, off, BitVec.ofNat_add]
  rw [BitVec.add_comm, BitVec.add_assoc]

theorem off_off (p : BitVec 64) (a b : Nat) : off (off p a) b = off p (a + b) := by simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

theorem off_inj {p : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : off p a = off p b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h := congrArg BitVec.toNat (BitVec.add_right_inj p |>.mp h)
  rwa [nat64 ha, nat64 hb] at h

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st' : MachineState}

set_option maxHeartbeats 1600000 in
/-- **The factors of the low tensor**, from the one of number `t` on: `n` the block of the values, `c` the tensor's. -/
theorem low_loop (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {n c : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hn : n ∈ own1) {lo mu : Nat} (hlo : lo ≤ mu) (hmu : mu < 31) (hnn : n.2 = 8 * mu) (hcc : c.2 = 8 * 2 ^ lo) {X : Nat → K}
    (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (w288 : FrWord m0 288 (2 ^ lo) m1) (w296 : FrWord m0 296 c.1.toNat m1) (hX : Has mu (fun j ↦ kn (X j)) n.1 m1) {x15 : BitVec 64} {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (304, 312)] st'.data → st'.pc = Host.addrOf (k + 5345) → reg st'.data .rax = c.1 → reg st'.data .rbx = BitVec.ofNat 64 (2 ^ lo) →
      reg st'.data .r15 = x15 → Has (2 ^ lo) (fun j ↦ kn (tens X lo j)) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u t : Nat), t + u = lo → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (304, 312)] st.data → st.pc = Host.addrOf (k + 5310) → Reaches s0 st →
      reg st.data .r13 = off n.1 (8 * t) → reg st.data .rbx = BitVec.ofNat 64 (2 ^ t) → reg st.data .r12 = off n.1 (8 * lo) → reg st.data .rax = c.1 → reg st.data .r15 = x15 →
      Has (2 ^ t) (pushed X (fun _ ↦ 0) 0 t) c.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h30 : 2 ^ lo ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  intro u
  induction u with
  | zero => intro t _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro t htu _ st hM hpc hr r13 rbx r12 rax r15 hH
    have hk := hM.kept
    have h2t : 2 ^ (t + 1) ≤ 2 ^ lo := Nat.pow_le_pow_right (by decide) (by omega)
    have h2s : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
    have hE1 := extra_one H hk (hM.sub _ hn) (o := 8 * t) (n := 8) (by decide) (by omega)
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off n.1 (8 * t), BitVec.ofNat 64 (2 ^ t), BitVec.ofNat 64 (kn (X t))]
    have hA : WideAt m0 recFrame [(off n.1 (8 * t), 8)] qaV g := rfl
    have hXw : WordAt st.data.dmem (off n.1 (8 * t) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (kn (X t))).toNat := by
      have h := word_self (hE1.map _ List.mem_cons_self).1
      have e : wordOf st.data.dmem (off n.1 (8 * t)) 8 = kn (X t) := (hX.same fun y hy ↦ hM.same _ hn _ (inRange_lt' (by omega))) t (by omega)
      rw [e] at h
      rwa [BitVec.add_zero]
    refine seg_walk H hS hp hk qwV hA hE1 hpc (by seg_regs qaV) (by seg_words qaV [List.nil_append] [hXw]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, trivial⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨0, _, rfl, rfl, (ofInt0 _).symm⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
    · obtain ⟨hm, fw, rg, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA hE1 (fun _ h ↦ h) hl (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 104, 120)]) (by decide +kernel) fun p hp' ↦ by
        obtain rfl := List.mem_singleton.mp hp'
        exact .inl ⟨rfl, by decide⟩
      have f1 := fw (o := 96) (v := .var 20) (by decide +kernel)
      have f2 := fw (o := 104) (v := .lit 0) (by decide +kernel)
      rw [show ((Sym.var 20).eval (qaV.envAt k g st.data)).toNat = kn (X t) from nat64 (kn_lt _)] at f1
      rw [show ((Sym.lit 0).eval (qaV.envAt k g st.data)).toNat = 0 from nat64 (by decide)] at f2
      have hH1 : Has (0 + 2 ^ t + 0) (pushed X (fun _ ↦ 0) 0 (t + 1)) c.1 s1.data := fun j hj ↦ by
        rw [pushed_succ (by omega)]
        exact (hH.same fun y hy ↦ hm.same _ hc _ (inRange_lt' (by omega))) j (by omega)
      refine push_low hp hE hI htb hS hc hc1 (B := 0) (t := t) (cap := 2 ^ lo) (by omega) (by omega) (by omega) w48 w56 w288 w296 (x13 := off n.1 (8 * (t + 1))) (x12 := off n.1 (8 * lo)) (x15 := x15) (fun s2 hM2 hpc2 bax bbx _ b13 b12 b15 hH2 hr2 ↦ ?_)
        (2 ^ t) 0 (by omega) (Nat.two_pow_pos t) ((hM.trans_keep (hm.less hM.sub)).norm (by decide)) hl.2.2 hr1 (rg .r14 (v := .lit 0) rfl) ((rg .rbx (v := .var 19) rfl).trans (congrArg (BitVec.ofNat 64) (show 2 ^ t = 0 + 2 ^ t + 0 by omega))) ((rg .rbp (v := .var 19) rfl).trans (congrArg (BitVec.ofNat 64) (show 2 ^ t = 0 + 2 ^ t by omega)))
        ((rg .rax (v := .reg .rax) rfl).trans rax) f1 f2 ((rg .r13 (v := .bin .add .W64 (.lit 8) (.var 18)) rfl).trans (add8 _ _)) ((rg .r12 (v := .reg .r12) rfl).trans r12) ((rg .r15 (v := .reg .r15) rfl).trans r15) hH1
      rw [Nat.zero_add] at bbx hH2
      rcases hpc2 with ⟨hpc2, he⟩ | ⟨hpc2, he⟩
      · obtain rfl : t + 1 = lo := by have := (off_inj (by omega) (by omega)).mp he; omega
        exact cont s2 hM2 hpc2 bax bbx b15 (fun j hj ↦ (hH2 j hj).trans (by rw [pushed, ite_eq_right (Nat.not_lt_zero j)]; rfl)) hr2
      · have hne : t + 1 ≠ lo := fun h ↦ he (h ▸ rfl)
        exact ih (t + 1) (by omega) (by omega) hM2 hpc2 hr2 b13 bbx b12 bax b15 hH2

set_option maxHeartbeats 1600000 in
/-- **The factors of the high tensor** behind the first `B` words of its buffer `c`, from the one of number `t` on: the values from `lo` on in the block `n`. -/
theorem high_loop (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {n c : BitVec 64 × Nat} (hc : c ∈ own) (hc1 : c ∉ own1) (hn : n ∈ own1) {lo h mu B cap : Nat} (hlo : lo + h = mu) (hmu : mu < 31) (hnn : n.2 = 8 * mu) (hcc : 8 * cap ≤ c.2) (hcap : cap < 2 ^ 60) (hB : B + 2 ^ h ≤ cap) {X : Nat → K} {O : Nat → Nat}
    (w48 : FrWord m0 48 27 m1) (w56 : FrWord m0 56 0 m1) (w136 : FrWord m0 136 cap m1) (w144 : FrWord m0 144 c.1.toNat m1) (hX : Has mu (fun j ↦ kn (X j)) n.1 m1) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (152, 160)] st'.data → st'.pc = Host.addrOf (k + 5194) → FrWord m0 152 (B + 2 ^ h) st'.data →
      Has (B + 2 ^ h) (pushed (fun j ↦ X (lo + j)) O B h) c.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u t : Nat), t + u = h → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own1 recFrame σ' lines' own [(16, 32), (96, 112), (152, 160)] st.data → st.pc = Host.addrOf (k + 5398) → Reaches s0 st →
      reg st.data .r12 = off n.1 (8 * (lo + t)) → reg st.data .rbp = BitVec.ofNat 64 (B + 2 ^ t) → reg st.data .r15 = BitVec.ofNat 64 B → reg st.data .r13 = off n.1 (8 * mu) → reg st.data .rax = c.1 →
      Has (B + 2 ^ t) (pushed (fun j ↦ X (lo + j)) O B t) c.1 st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  intro u
  induction u with
  | zero => intro t _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro t htu _ st hM hpc hr r12 rbp r15 r13 rax hH
    have hk := hM.kept
    have h2t : 2 ^ (t + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    have h2s : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
    have h2p := Nat.two_pow_pos t
    have hE1 := extra_one H hk (hM.sub _ hn) (o := 8 * (lo + t)) (n := 8) (by decide) (by omega)
    let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off n.1 (8 * (lo + t)), BitVec.ofNat 64 (B + 2 ^ t), BitVec.ofNat 64 B, BitVec.ofNat 64 (kn (X (lo + t)))]
    have hA : WideAt m0 recFrame [(off n.1 (8 * (lo + t)), 8)] qaF g := rfl
    have hXw : WordAt st.data.dmem (off n.1 (8 * (lo + t)) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (kn (X (lo + t)))).toNat := by
      have h := word_self (hE1.map _ List.mem_cons_self).1
      have e : wordOf st.data.dmem (off n.1 (8 * (lo + t))) 8 = kn (X (lo + t)) := (hX.same fun y hy ↦ hM.same _ hn _ (inRange_lt' (by omega))) (lo + t) (by omega)
      rw [e] at h
      rwa [BitVec.add_zero]
    refine seg_walk H hS hp hk qwF hA hE1 hpc (by seg_regs qaF) (by seg_words qaF [List.nil_append] [hXw]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact ⟨0, _, rfl, rfl, (ofInt0 _).symm⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
    · have hz : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 B) (BitVec.ofNat 64 (B + 2 ^ t))) = true := hl.2.1.1
      rw [(ult_dec (by omega) (by omega) rfl).mp (by omega)] at hz
      cases hz
    · obtain ⟨hm, fw, rg, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA hE1 (fun _ h ↦ h) hl (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 104, 120)]) (by decide +kernel) fun p hp' ↦ by
        obtain rfl := List.mem_singleton.mp hp'
        exact .inl ⟨rfl, by decide⟩
      have f1 := fw (o := 96) (v := .var 21) (by decide +kernel)
      have f2 := fw (o := 104) (v := .lit 0) (by decide +kernel)
      rw [show ((Sym.var 21).eval (qaF.envAt k g st.data)).toNat = kn (X (lo + t)) from nat64 (kn_lt _)] at f1
      rw [show ((Sym.lit 0).eval (qaF.envAt k g st.data)).toNat = 0 from nat64 (by decide)] at f2
      have hH1 : Has (B + 2 ^ t + 0) (pushed (fun j ↦ X (lo + j)) O B (t + 1)) c.1 s1.data := fun j hj ↦ by
        rw [pushed_succ (by omega)]
        exact (hH.same fun y hy ↦ hm.same _ hc _ (inRange_lt' (by omega))) j (by omega)
      refine push_high hp hE hI htb hS hc hc1 (B := B) (t := t) (cap := cap) hcc hcap (by omega) w48 w56 w136 w144 (x13 := off n.1 (8 * mu)) (x12 := off n.1 (8 * (lo + t))) (x15 := BitVec.ofNat 64 B) (fun s2 hM2 hpc2 bax bbx b152 b13 b12 b15 hH2 hr2 ↦ ?_)
        (2 ^ t) 0 (by omega) (Nat.two_pow_pos t) ((hM.trans_keep (hm.less hM.sub)).norm (by decide)) hl.2.2 hr1 (rg .r14 (v := .var 20) rfl) (rg .rbx (v := .var 19) rfl) (rg .rbp (v := .var 19) rfl)
        ((rg .rax (v := .reg .rax) rfl).trans rax) f1 f2 ((rg .r13 (v := .reg .r13) rfl).trans r13) (rg .r12 (v := .var 18) rfl) (rg .r15 (v := .var 20) rfl) hH1
      -- The next factor, or the end.
      let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off n.1 (8 * (lo + t)), BitVec.ofNat 64 (B + 2 ^ (t + 1)), off n.1 (8 * mu)]
      have hA2 : WideAt m0 recFrame [] qaH g2 := rfl
      have key : ∀ {lf : Leaf} {s3 : MachineState}, lf.Holds (qaH.envAt k g2 s2.data) k s3 → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [] = true →
          Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 s2.data.dmem own recFrame σ' lines' own [] s3.data := fun hl h1 h2 ↦
        (seg_leaf H hAr hS hM2.kept hA2 (extra_nil _) (fun _ h ↦ h) hl (f' := recFrame) (o := 8) h1 (by omega) h2 fun p hp' ↦ absurd hp' List.not_mem_nil).1
      refine seg_walk H hS hp hM2.kept qwH hA2 (extra_nil _) hpc2 (by seg_regs qaH) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
      · have hm3 := key hl3 rfl (by decide +kernel)
        have he := (is_eq hl3.2.1.1).mpr rfl
        have he : off n.1 (8 * (lo + t) + 8) = off n.1 (8 * mu) := (add8 _ _).symm.trans he
        obtain rfl : t + 1 = h := by have := (off_inj (by omega) (by omega)).mp he; omega
        exact cont s3 ((hM2.trans_keep (hm3.less hM2.sub)).norm (by decide)) hl3.2.2 (hm3.word b152 (by decide) (by decide)) (hH2.same fun y hy ↦ hm3.same _ hc _ (inRange_lt' (by omega))) hr3
      · have hm3 := key hl3 rfl (by decide +kernel)
        have he : off n.1 (8 * (lo + t) + 8) ≠ off n.1 (8 * mu) := fun h ↦ Bool.false_ne_true ((is_eq hl3.2.1.1).mp ((add8 _ _).trans h))
        have hne : t + 1 ≠ h := fun h ↦ he (congrArg _ (by omega))
        exact ih (t + 1) (by omega) (by omega) ((hM2.trans_keep (hm3.less hM2.sub)).norm (by decide)) hl3.2.2 hr3 ((hl3.1.regs .r12 (.bin .add .W64 (.lit 8) (.var 18)) rfl).trans (add8 _ _)) (hl3.1.regs .rbp (.var 19) rfl)
          ((hl3.1.regs .r15 (.reg .r15) rfl).trans b15) (hl3.1.regs .r13 (.var 20) rfl) ((hl3.1.regs .rax (.reg .rax) rfl).trans bax) (hH2.same fun y hy ↦ hm3.same _ hc _ (inRange_lt' (by omega)))

#guard_axioms low_loop
#guard_axioms high_loop

end

end ProverAsm.Whir.Rec.Weights
