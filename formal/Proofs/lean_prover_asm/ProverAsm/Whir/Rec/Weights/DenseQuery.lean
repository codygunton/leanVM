module

public import ProverAsm.Whir.Rec.Weights.DensePush
import all ProverAsm.Whir.Rec.Weights.DenseLoopWalks
import ProverAsm.Whir.Rec.Weights.SegTac
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Model.Whir.Induce.Subspace
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the values at a query (x86-64)

`query_vals`: from directive 5199 to directive 5287 the code writes the `mu` normalized subspace polynomials at the query number `i`.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.FieldE (mul64)
open ProverX64V3Clmul.Whir.EvalSk (sh ev_xor)
open ProverAsm.Commit.X64.Standard (mulT eval_mulT)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

/-- The subspace polynomials at `x`, each from the one before it. -/
@[expose] public def van (mu x : Nat) : Nat → K
  | 0 => K.ofBits x
  | j + 1 => ProverAsm.Model.Whir.Induce.nextS (van mu x j) (skOf mu j)

public section

theorem kn_ofBits {x : Nat} (h : x < 2 ^ 64) : kn (K.ofBits x) = x := Nat.mod_eq_of_lt h

theorem skOf_van {mu j : Nat} (h : j ≤ mu) : skOf mu j = ProverAsm.Model.Whir.Induce.vanAt j (ProverAsm.Model.Whir.Induce.basisK j) := by
  unfold skOf
  rw [ProverAsm.Model.Whir.Induce.array_getD_toList]
  exact ProverAsm.Model.Whir.Induce.evalSkAtVks_getD mu j h

theorem van_eq {mu x : Nat} : ∀ j, j ≤ mu → van mu x j = ProverAsm.Model.Whir.Induce.vanAt j (K.ofBits x)
  | 0, _ => rfl
  | j + 1, h => by rw [van, van_eq j (by omega), skOf_van (by omega)]; rfl

/-- **The normalized value is the basis function's factor.** -/
theorem van_hat {mu x j : Nat} (hmu : mu < 64) (h : j < mu) : van mu x j * (skOf mu j)⁻¹ = LeanVM.Prover.hatAt j x := by
  rw [van_eq j (by omega), skOf_van (by omega), ProverAsm.Model.Whir.Induce.hatAt_eq_vanAt j x (by omega)]

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st' : MachineState}

set_option maxHeartbeats 1600000 in
/-- **The values at query `i`**: `n` their block, `b` and `v` those of the normalization and of its inverses, `e` the queries'. -/
theorem query_vals (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hsub : ∀ x ∈ own1, x ∈ own) {n b v e : BitVec 64 × Nat} (hn : n ∈ own) (hn1 : n ∉ own1) (hb : b ∈ own1) (hv : v ∈ own1)
    (he : e ∈ own1) {mu i x : Nat} (hi : 8 * (i + 1) ≤ e.2) (hx : x < 2 ^ 64) (hmu0 : 0 < mu) (hmu : mu < 31) (hnn : n.2 = 8 * mu) (hbn : 8 * mu ≤ b.2) (hvn : 8 * mu ≤ v.2)
    (w72 : FrWord m0 72 n.1.toNat st.data) (w120 : FrWord m0 120 (mu + 1) st.data) (w128 : FrWord m0 128 b.1.toNat st.data) (w160 : FrWord m0 160 mu st.data) (w248 : FrWord m0 248 v.1.toNat st.data)
    (w520 : FrWord m0 520 (mu / 2 * 2) st.data) (w528 : FrWord m0 528 mu st.data) (w656 : FrWord m0 656 (mu - 1) st.data)
    (hG : Has mu (fun j ↦ kn (skOf mu j)) b.1 st.data) (hV : Has mu (fun j ↦ kn (skOf mu j)⁻¹) v.1 st.data) (hQ : wordOf st.data.dmem (off e.1 (8 * i)) 8 = x)
    (r12 : reg st.data .r12 = off e.1 (8 * i)) (r15 : reg st.data .r15 = BitVec.ofNat 64 i) (hpc : st.pc = Host.addrOf (k + 5199)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own1 recFrame σ' lines' own [(48, 64)] st'.data → st'.pc = Host.addrOf (k + 5287) → reg st'.data .r13 = n.1 → reg st'.data .r12 = off e.1 (8 * i) →
      reg st'.data .r15 = BitVec.ofNat 64 i → FrWord m0 48 27 st'.data → FrWord m0 56 0 st'.data → Has mu (fun j ↦ kn (LeanVM.Prover.hatAt j x)) n.1 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hne : e ≠ n := fun h ↦ hn1 (h ▸ he)
  have hE1 := extra_one H hk (hsub _ he) (o := 8 * i) (n := 8) (by decide) (by omega)
  have hE2 := extra_one H hk hn (o := 0) (n := 8) (by decide) (by omega)
  have hEx := hE1.cons hE2 fun r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    exact parts_apart H hk (hsub _ he) hn hne (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) (by omega) (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 i, off e.1 (8 * i), BitVec.ofNat 64 mu, v.1, off n.1 0, BitVec.ofNat 64 x, BitVec.ofNat 64 (mu + 1), BitVec.ofNat 64 (mu - 1)]
  have hA : WideAt m0 recFrame [(off e.1 (8 * i), 8), (off n.1 0, 8)] qaQ g := rfl
  have hQw : WordAt st.data.dmem (off e.1 (8 * i) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 x).toNat := by
    have h := word_self (hE1.map _ List.mem_cons_self).1
    rw [hQ] at h
    rwa [BitVec.add_zero]
  have w72' : FrWord m0 72 (off n.1 0).toNat st.data := (off0 n.1).symm ▸ w72
  have hm48 : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (qaQ.envAt k g st.data) k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S ([(0, 56, 72)] ++ [(1 + 1, 0, 8)]) = true →
      hasWord qaQ lf.S 2 0 (.var 23) = true → hasWord qaQ lf.S 0 (48 + 8) (.lit 27) = true → hasWord qaQ lf.S 0 (56 + 8) (.lit 0) = true →
      Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own1 recFrame σ' lines' own [(48, 64)] st'.data ∧ Has 1 (fun j ↦ kn (van mu x j)) n.1 st'.data ∧ FrWord m0 48 27 st'.data ∧ FrWord m0 56 0 st'.data :=
    fun hl h1 h2 h3 h4 h5 ↦ by
    obtain ⟨hm, -⟩ := put_leaf H hAr hS hk hA hEx hsub hl h1 hn hn1 (i := 1) rfl (by omega) (lim := [(0, 56, 72)]) rfl h2
    have hw := wide_word hA hl (i := 1) (o := 0) h3 rfl
    have f1 := wide_fr hA hl h4
    have f2 := wide_fr hA hl h5
    rw [show ((Sym.lit 27).eval (qaQ.envAt k g st.data)).toNat = 27 from nat64 (by decide)] at f1
    rw [show ((Sym.lit 0).eval (qaQ.envAt k g st.data)).toNat = 0 from nat64 (by decide)] at f2
    refine ⟨hm.norm (by decide), fun j hj ↦ ?_, f1, f2⟩
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero] at hw
    refine hw.2.trans ?_
    show (BitVec.ofNat 64 x).toNat = kn (K.ofBits x)
    rw [nat64 hx, kn_ofBits hx]
  -- The loops after the first value.
  have rest : ∀ {s1 : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own1 recFrame σ' lines' own [(48, 64)] s1.data → FrWord m0 48 27 s1.data → FrWord m0 56 0 s1.data →
      ∀ {s2 : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 s1.data.dmem own1 recFrame σ' lines' own [] s2.data → s2.pc = Host.addrOf (k + 5240) → reg s2.data .r13 = n.1 → reg s2.data .rcx = v.1 →
      reg s2.data .rbx = BitVec.ofNat 64 (mu + 1) → reg s2.data .r12 = off e.1 (8 * i) → reg s2.data .r15 = BitVec.ofNat 64 i → Has mu (fun j ↦ kn (van mu x j)) n.1 s2.data → Reaches s0 s2 → Eventually (step1 Host.exe) R s2 := by
    intro s1 hM1 h48 h56 s2 hM2 hpc2 a13 acx abx a12 a15 hH hr2
    have hV1 : Has mu (fun j ↦ kn (skOf mu j)⁻¹) v.1 s1.data := hV.same fun y hy ↦ hM1.same _ hv _ (inRange_lt' (by omega))
    refine scale_all hp hE hI htb hS hn hn1 hv hmu0 hmu hnn hvn h48 h56 (hM1.word w528 (by decide) (by decide)) (hM1.word w520 (by decide) (by decide)) hV1 (V := van mu x) (x12 := off e.1 (8 * i)) (x15 := BitVec.ofNat 64 i)
      (fun s3 hM3 hpc3 b13 b12 b15 hH3 hr3 ↦ ?_) hM2 hpc2 hr2 abx a13 acx a12 a15 hH
    refine cont s3 ((hM1.trans_keep hM3).norm (by decide)) hpc3 b13 b12 b15 (hM3.word h48 (by decide) (by decide)) (hM3.word h56 (by decide) (by decide)) (fun j hj ↦ ?_) hr3
    exact (hH3 j hj).trans (congrArg kn (van_hat (by omega) hj))
  refine seg_walk H hS hp hk qwQ hA hEx hpc (by seg_regs qaQ) (by seg_words qaQ [List.nil_append] [word_nat w160, w248, w72', word_nat w120, word_nat w656, hQw]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial, trivial⟩ hr
    ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [qaQ, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact ⟨0, _, rfl, rfl, (ofInt0 _).symm⟩
    · exact ⟨1, _, rfl, rfl, (ofInt0 _).symm⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact wide_aligned H hA (by decide) (by omega) (by decide) (by decide)
  · exact absurd ((eq_dec (by omega) (by decide) hl.2.1.1).mpr rfl) (by omega)
  · obtain ⟨h1, h2, h3, h4⟩ := hm48 hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain rfl := (eq_dec (by omega) (by decide) hl.2.1.1).mpr rfl
    exact rest h1 h3 h4 ((Mid.start h1.kept).less hsub) hl.2.2 ((hl.1.regs .r13 (.var 22) rfl).trans (off0 _)) (hl.1.regs .rcx (.var 21) rfl) (hl.1.regs .rbx (.var 24) rfl) (hl.1.regs .r12 (.var 19) rfl) (hl.1.regs .r15 (.var 18) rfl) h2 hr1
  · obtain ⟨h1, h2, h3, h4⟩ := hm48 hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h1' : mu ≠ 1 := fun h ↦ Bool.false_ne_true ((eq_dec (by omega) (by decide) hl.2.1.1).mp h)
    have hG1 : Has mu (fun j ↦ kn (skOf mu j)) b.1 s1.data := hG.same fun y hy ↦ h1.same _ hb _ (inRange_lt' (by omega))
    refine norm_loop hp hE hI htb hS hn hn1 hb hmu hnn hbn (V := van mu x) (fun _ ↦ rfl) (h1.word w128 (by decide) (by decide)) h3 h4 hG1 (ip := v.1) (x12 := off e.1 (8 * i)) (x15 := BitVec.ofNat 64 i) (fun s2 hM2 hpc2 b13 bcx bbx b12 b15 hH2 hr2 ↦ ?_)
      (mu - 1) 0 (by omega) (by omega) ((Mid.start h1.kept).less hsub) hl.2.2 hr1 (hl.1.regs .r14 (.lit 0) rfl) ((hl.1.regs .rax (.var 23) rfl).trans ?_) ((hl.1.regs .r13 (.var 22) rfl).trans (off0 _)) (hl.1.regs .rcx (.var 21) rfl) (hl.1.regs .rbx (.var 24) rfl)
      (hl.1.regs .rdx (.var 25) rfl) (hl.1.regs .r12 (.var 19) rfl) (hl.1.regs .r15 (.var 18) rfl) h2
    · exact rest h1 h3 h4 hM2 hpc2 b13 bcx bbx b12 b15 hH2 hr2
    · show BitVec.ofNat 64 x = BitVec.ofNat 64 (kn (K.ofBits x))
      rw [kn_ofBits hx]

#guard_axioms query_vals

end

end ProverAsm.Whir.Rec.Weights
