module

public import ProverAsm.Whir.Rec.Weights.DenseRoom
public import ProverAsm.Whir.Rec.Weights.DenseCopy
public import ProverAsm.Whir.Rec.Weights.DenseQuery
import all ProverAsm.Whir.Rec.Weights.DenseLoopWalks
import ProverAsm.Whir.Rec.Weights.SegTac
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.DenseRoomCalls
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the loop over the queries (x86-64)

`queries_loop`: from directive 5199 to directive 5434 the code writes the low tensor of each query into its column of `low`, and the high tensors one behind the other into `high`.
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

/-- The ranges of the frame that the loop over the queries writes. -/
def queryL : List (Nat × Nat) := [(16, 32), (48, 64), (96, 112), (152, 160), (200, 208), (216, 224), (304, 312)]

/-- The low tensors of the first `i` of the queries `Q`, in rows of `p` words; the other words are zero. -/
def lowF (Q : Nat → Nat) (lo p i x : Nat) : Nat := if x % p < i then kn (tens (fun j ↦ LeanVM.Prover.hatAt j (Q (x % p))) lo (x / p)) else 0

/-- The high tensors of the queries `Q`, each of `2 ^ hi` words. -/
def highF (Q : Nat → Nat) (lo hi x : Nat) : Nat := kn (tens (fun j ↦ LeanVM.Prover.hatAt (lo + j) (Q (x / 2 ^ hi))) hi (x % 2 ^ hi))

end

public section

theorem low_col {Q : Nat → Nat} {lo p i x : Nat} (hx : x < p * 2 ^ lo) : colF p i (lowF Q lo p i) (fun j ↦ kn (tens (fun j ↦ LeanVM.Prover.hatAt j (Q i)) lo j)) (2 ^ lo) x = lowF Q lo p (i + 1) x := by
  have hd : x / p < 2 ^ lo := Nat.div_lt_of_lt_mul hx
  unfold colF lowF
  by_cases h : x % p = i
  · rw [ite_eq_left ⟨h, hd⟩, ite_eq_left (by omega), h]
  · rw [ite_eq_right fun h' ↦ h h'.1]
    by_cases h2 : x % p < i
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem high_push {Q : Nat → Nat} {lo hi i x : Nat} (hx : x < i * 2 ^ hi + 2 ^ hi) : pushed (fun j ↦ LeanVM.Prover.hatAt (lo + j) (Q i)) (highF Q lo hi) (i * 2 ^ hi) hi x = highF Q lo hi x := by
  unfold pushed
  by_cases h : x < i * 2 ^ hi
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, highF]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have hr : r < 2 ^ hi := by omega
    rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos hi), Nat.div_eq_of_lt hr, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem nodup4 {α : Type} {t n h l : α} {ks : List α} (hd : (t :: n :: h :: l :: ks).Nodup) : t ∉ n :: h :: l :: ks ∧ n ∉ t :: h :: l :: ks ∧ h ∉ t :: n :: l :: ks ∧ l ∉ t :: n :: h :: ks := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd ⊢
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := hd
  exact ⟨⟨a1, a2, a3, a4⟩, ⟨Ne.symm a1, b1, b2, b3⟩, ⟨Ne.symm a2, Ne.symm b1, c1, c2⟩, Ne.symm a3, Ne.symm b2, Ne.symm c1, d1⟩

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st st' : MachineState}

/-- The loop's words stay over a stretch that writes none of them. -/
theorem LoopWords.frame [Kraken.Labels] {m0 m m' : MachineData} {mu q : Nat} {qp sp ip lp hp np tp : BitVec 64} (h : LoopWords m0 mu q qp sp ip lp hp np tp m) (hf : FrSame m0 recFrame frN queryL m.dmem m'.dmem) : LoopWords m0 mu q qp sp ip lp hp np tp m' :=
  ⟨hf.frWord h.w72 (by decide) (by decide), hf.frWord h.w120 (by decide) (by decide), hf.frWord h.w128 (by decide) (by decide), hf.frWord h.w136 (by decide) (by decide), hf.frWord h.w144 (by decide) (by decide), hf.frWord h.w160 (by decide) (by decide),
    hf.frWord h.w168 (by decide) (by decide), hf.frWord h.w248 (by decide) (by decide), hf.frWord h.w256 (by decide) (by decide), hf.frWord h.w264 (by decide) (by decide), hf.frWord h.w272 (by decide) (by decide), hf.frWord h.w288 (by decide) (by decide),
    hf.frWord h.w296 (by decide) (by decide), hf.frWord h.w336 (by decide) (by decide), hf.frWord h.w344 (by decide) (by decide), hf.frWord h.w352 (by decide) (by decide), hf.frWord h.w360 (by decide) (by decide), hf.frWord h.w440 (by decide) (by decide),
    hf.frWord h.w456 (by decide) (by decide), hf.frWord h.w520 (by decide) (by decide), hf.frWord h.w528 (by decide) (by decide), hf.frWord h.w552 (by decide) (by decide), hf.frWord h.w600 (by decide) (by decide), hf.frWord h.w656 (by decide) (by decide),
    hf.frWord h.w720 (by decide) (by decide), hf.frWord h.w840 (by decide) (by decide)⟩

set_option maxHeartbeats 3200000 in
/-- **The loop over the queries** `Q`, from query `i` on, with the memory `m1` at its start. -/
theorem queries_loop (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    {own0 : List (BitVec 64 × Nat)} {mu q nq : Nat} {qp sp ip lp hp' np tp : BitVec 64} (hmu0 : 0 < mu) (hmu : mu < 31) (hq0 : 0 < q) (hq : q ≤ 1000) (he : (qp, nq) ∈ own0) (hnq : 8 * q ≤ nq) {Q : Nat → Nat} (X : LoopWords m0 mu q qp sp ip lp hp' np tp m1)
    (hQ : Has q Q qp m1) (hG : Has (mu + 1) (fun j ↦ kn (skOf mu j)) sp m1) (hV : Has (mu + 1) (fun j ↦ kn (skOf mu j)⁻¹) ip m1) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0) recFrame σ' lines' (denseBlocks mu q sp ip lp hp' np tp ++ own0) queryL st'.data → st'.pc = Host.addrOf (k + 5434) →
      Has (lowN mu q) (lowF Q (mu / 2) (padOf q) q) lp st'.data → Has (highN mu q) (highF Q (mu / 2) (mu - mu / 2)) hp' st'.data → FrWord m0 152 (highN mu q) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat), i + u = q → 0 < u → ∀ {st : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0) recFrame σ' lines' (denseBlocks mu q sp ip lp hp' np tp ++ own0) queryL st.data → st.pc = Host.addrOf (k + 5199) → Reaches s0 st →
      reg st.data .r12 = off qp (8 * i) → reg st.data .r15 = BitVec.ofNat 64 i → FrWord m0 152 (i * 2 ^ (mu - mu / 2)) st.data →
      Has (lowN mu q) (lowF Q (mu / 2) (padOf q) i) lp st.data → Has (i * 2 ^ (mu - mu / 2)) (highF Q (mu / 2) (mu - mu / 2)) hp' st.data → Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hlo : mu / 2 ≤ mu := by omega
  obtain ⟨hl0, hlN⟩ := lowN_le hmu hq0 hq
  obtain ⟨hh0, hhN⟩ := highN_le hmu hq0 hq
  obtain ⟨hpq, hp1000⟩ := pad_le hq0 hq
  intro u
  induction u with
  | zero => intro i _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro i hiu _ st hM hpc hr r12 r15 w152 hL hH
    have X0 := X.frame hM.frame
    have hnd : (((tp, 8 * 2 ^ (mu / 2)) :: (np, 8 * mu) :: (hp', 8 * highN mu q) :: (lp, 8 * lowN mu q) :: ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) : List (BitVec 64 × Nat)).Nodup := own_nodup hM.kept.own hM.kept.la
    obtain ⟨nt, nn, nh, nl⟩ := nodup4 hnd
    have hiB : i * 2 ^ (mu - mu / 2) + 2 ^ (mu - mu / 2) ≤ highN mu q := by
      unfold highN
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hiA : i * 2 ^ (mu - mu / 2) ≤ highN mu q := Nat.le_trans (Nat.le_add_right _ _) hiB
    have sG : ∀ {m : MachineData}, OwnSame ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0) m1.dmem m.dmem → Has mu (fun j ↦ kn (skOf mu j)) sp m := fun h j hj ↦
      (hG.same fun y hy ↦ h (sp, 8 * (mu + 1)) (List.mem_cons_of_mem _ List.mem_cons_self) _ (inRange_lt' (by show _ < 8 * (mu + 1); omega))) j (by omega)
    have sV : ∀ {m : MachineData}, OwnSame ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0) m1.dmem m.dmem → Has mu (fun j ↦ kn (skOf mu j)⁻¹) ip m := fun h j hj ↦
      (hV.same fun y hy ↦ h (ip, 8 * (mu + 1)) List.mem_cons_self _ (inRange_lt' (by show _ < 8 * (mu + 1); omega))) j (by omega)
    have sQ : wordOf st.data.dmem (off qp (8 * i)) 8 = Q i := (hQ.same fun y hy ↦ hM.same (qp, nq) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) _ (inRange_lt' (by show _ < nq; omega))) i (by omega)
    have hQ64 : Q i < 2 ^ 64 := sQ ▸ wordOf_lt _ _
    -- The values at the query.
    refine query_vals hp hE hI htb hS hM.kept (own1 := (tp, 8 * 2 ^ (mu / 2)) :: (hp', 8 * highN mu q) :: (lp, 8 * lowN mu q) :: ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) (fun x hx ↦ ?_) (n := (np, 8 * mu)) (b := (sp, 8 * (mu + 1))) (v := (ip, 8 * (mu + 1))) (e := (qp, nq))
      (by simp [denseBlocks]) nn (by simp) (by simp) (by simp [he]) (mu := mu) (i := i) (x := Q i) (by show 8 * (i + 1) ≤ nq; omega) hQ64 hmu0 hmu rfl (by show 8 * mu ≤ 8 * (mu + 1); omega) (by show 8 * mu ≤ 8 * (mu + 1); omega)
      X0.w72 X0.w120 X0.w128 X0.w160 X0.w248 X0.w520 X0.w528 X0.w656 (sG hM.same) (sV hM.same) sQ r12 r15 hpc hr fun s1 hM1 hpc1 a13 a12 a15 w48 w56 hN1 hr1 ↦ ?_
    · simp only [denseBlocks, List.mem_cons, List.cons_append, List.nil_append] at hx ⊢
      rcases hx with h | h | h | h <;> simp [h]
    have X1 := X0.frame (hM1.frame.mono (L' := queryL) (by decide))
    have hL1 : Has (lowN mu q) (lowF Q (mu / 2) (padOf q) i) lp s1.data := hL.same fun y hy ↦ hM1.same (lp, 8 * lowN mu q) (by simp) _ (inRange_lt' hy)
    have hH1 : Has (i * 2 ^ (mu - mu / 2)) (highF Q (mu / 2) (mu - mu / 2)) hp' s1.data := hH.same fun y hy ↦ hM1.same (hp', 8 * highN mu q) (by simp) _ (inRange_lt' (Nat.lt_of_lt_of_le hy (Nat.mul_le_mul_left 8 hiA)))
    have b152 := hM1.word w152 (by decide) (by decide)
    have hM1 := hM1.less (own2 := ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    -- The low tensor.
    refine low_tens hp hE hI htb hS hM1.kept (own1 := (np, 8 * mu) :: (hp', 8 * highN mu q) :: (lp, 8 * lowN mu q) :: ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) (fun x hx ↦ ?_) (n := (np, 8 * mu)) (c := (tp, 8 * 2 ^ (mu / 2)))
      (by simp [denseBlocks]) nt List.mem_cons_self (lo := mu / 2) (mu := mu) (i := i) hlo hmu rfl rfl (X := fun j ↦ LeanVM.Prover.hatAt j (Q i)) w48 w56 X1.w160 X1.w288 X1.w296 X1.w552 hN1 a13 a12 a15 hpc1 hr1
      fun s2 hM2 hpc2 acx b15 bax bbx b8 b12 hT2 hr2 ↦ ?_
    · simp only [denseBlocks, List.mem_cons, List.cons_append, List.nil_append] at hx ⊢
      rcases hx with h | h | h | h <;> simp [h]
    have X2 := X1.frame (hM2.frame.mono (L' := queryL) (by decide))
    have hN2 : Has mu (fun j ↦ kn (LeanVM.Prover.hatAt j (Q i))) np s2.data := hN1.same fun y hy ↦ hM2.same (np, 8 * mu) (by simp) _ (inRange_lt' hy)
    have hL2 : Has (lowN mu q) (lowF Q (mu / 2) (padOf q) i) lp s2.data := hL1.same fun y hy ↦ hM2.same (lp, 8 * lowN mu q) (by simp) _ (inRange_lt' hy)
    have hH2 : Has (i * 2 ^ (mu - mu / 2)) (highF Q (mu / 2) (mu - mu / 2)) hp' s2.data := hH1.same fun y hy ↦ hM2.same (hp', 8 * highN mu q) (by simp) _ (inRange_lt' (Nat.lt_of_lt_of_le hy (Nat.mul_le_mul_left 8 hiA)))
    have c152 := hM2.word b152 (by decide) (by decide)
    have c48 := hM2.word w48 (by decide) (by decide)
    have c56 := hM2.word w56 (by decide) (by decide)
    have hM2 := hM2.less (own2 := ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    -- Its copy.
    have hsub3 : ∀ x ∈ ((tp, 8 * 2 ^ (mu / 2)) :: (np, 8 * mu) :: (hp', 8 * highN mu q) :: ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0) : List (BitVec 64 × Nat)), x ∈ (denseBlocks mu q sp ip lp hp' np tp ++ own0) := fun x hx ↦ by
      simp only [denseBlocks, List.mem_cons, List.cons_append, List.nil_append] at hx ⊢
      rcases hx with h | h | h | h <;> simp [h]
    refine copy_loop hp hE hI htb hS (own1 := (tp, 8 * 2 ^ (mu / 2)) :: (np, 8 * mu) :: (hp', 8 * highN mu q) :: ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) (c := (tp, 8 * 2 ^ (mu / 2))) (l := (lp, 8 * lowN mu q)) List.mem_cons_self (by simp [denseBlocks]) nl
      (q := 2 ^ (mu / 2)) (p := padOf q) (i := i) (Nat.le_refl _) rfl (by omega) (by show lowN mu q < _; omega) (by omega) (F := lowF Q (mu / 2) (padOf q) i) X2.w456 X2.w272 X2.w264 hT2 (x8 := BitVec.ofNat 64 (i + 1)) (x12 := off (off qp (8 * i)) 8)
      (fun s3 hM3 hpc3 c8 c12 hL3 hr3 ↦ ?_) (2 ^ (mu / 2)) 0 (Nat.zero_add _) (Nat.two_pow_pos _) ((Mid.start hM2.kept).less hsub3) hpc2 hr2 acx b15 bax bbx b8 b12 (fun x hx ↦ (hL2 x hx).trans ?_)
    swap
    · rw [colF, ite_eq_right fun h ↦ Nat.not_lt_zero _ h.2]
    have X3 := X2.frame (hM3.frame.mono (L' := queryL) (by decide))
    have hN3 : Has mu (fun j ↦ kn (LeanVM.Prover.hatAt j (Q i))) np s3.data := hN2.same fun y hy ↦ hM3.same (np, 8 * mu) (by simp) _ (inRange_lt' hy)
    have hH3 : Has (i * 2 ^ (mu - mu / 2)) (highF Q (mu / 2) (mu - mu / 2)) hp' s3.data := hH2.same fun y hy ↦ hM3.same (hp', 8 * highN mu q) (by simp) _ (inRange_lt' (Nat.lt_of_lt_of_le hy (Nat.mul_le_mul_left 8 hiA)))
    have hL3' : Has (lowN mu q) (lowF Q (mu / 2) (padOf q) (i + 1)) lp s3.data := fun x hx ↦ (hL3 x hx).trans (low_col hx)
    have hM3 := hM3.less (own2 := ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    -- The high tensor.
    refine high_tens hp hE hI htb hS hM3.kept (own1 := (tp, 8 * 2 ^ (mu / 2)) :: (np, 8 * mu) :: (lp, 8 * lowN mu q) :: ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) (fun x hx ↦ ?_) (n := (np, 8 * mu)) (c := (hp', 8 * highN mu q)) (by simp [denseBlocks]) nh (by simp)
      (lo := mu / 2) (mu := mu) (i := i) (B := i * 2 ^ (mu - mu / 2)) (cap := highN mu q) (by omega) hmu rfl (Nat.le_refl _) (by omega) hiB (X := fun j ↦ LeanVM.Prover.hatAt j (Q i)) (O := highF Q (mu / 2) (mu - mu / 2)) (by omega)
      (hM3.word c48 (by decide) (by decide)) (hM3.word c56 (by decide) (by decide)) X3.w72 X3.w136 X3.w144 (hM3.word c152 (by decide) (by decide)) X3.w160 X3.w552 hN3 hH3 c8 c12 hpc3 hr3 fun s4 hM4 hpc4 d152 d200 d216 hH4 hr4 ↦ ?_
    · simp only [denseBlocks, List.mem_cons, List.cons_append, List.nil_append] at hx ⊢
      rcases hx with h | h | h | h <;> simp [h]
    have X4 := X3.frame (hM4.frame.mono (L' := queryL) (by decide))
    have hL4 : Has (lowN mu q) (lowF Q (mu / 2) (padOf q) (i + 1)) lp s4.data := hL3'.same fun y hy ↦ hM4.same (lp, 8 * lowN mu q) (by simp) _ (inRange_lt' hy)
    have hM4 := hM4.less (own2 := ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own0)) fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have hMa := (((hM.trans_keep hM1).trans_keep hM2).trans_keep hM3).trans_keep hM4
    rw [← Nat.succ_mul] at d152 hH4
    have hH4' : Has ((i + 1) * 2 ^ (mu - mu / 2)) (highF Q (mu / 2) (mu - mu / 2)) hp' s4.data := fun x hx ↦ (hH4 x hx).trans (high_push (by rwa [Nat.succ_mul] at hx))
    rw [off_off, show 8 * i + 8 = 8 * (i + 1) by omega] at d200
    -- The next query, or the end.
    let g := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (i + 1), off qp (8 * (i + 1)), off qp (8 * q)]
    have hA : WideAt m0 recFrame [] qaE g := rfl
    have key : ∀ {lf : Leaf} {s5 : MachineState}, lf.Holds (qaE.envAt k g s4.data) k s5 → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [] = true →
        Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 s4.data.dmem (denseBlocks mu q sp ip lp hp' np tp ++ own0) recFrame σ' lines' (denseBlocks mu q sp ip lp hp' np tp ++ own0) [] s5.data := fun hl h1 h2 ↦
      (seg_leaf H hAr hS hM4.kept hA (extra_nil _) (fun _ h ↦ h) hl (f' := recFrame) (o := 8) h1 (by omega) h2 fun p hp' ↦ absurd hp' List.not_mem_nil).1
    refine seg_walk H hS hp hM4.kept qwE hA (extra_nil _) hpc4 (by seg_regs qaE) (by seg_words qaE [List.nil_append] [word_nat d216, d200, X4.w720]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr4 ⟨fun s5 hl hr5 ↦ ?_, fun s5 hl hr5 ↦ ?_, trivial⟩
    · have h5 := key hl rfl (by decide +kernel)
      have he := (is_eq hl.2.1.1).mpr rfl
      have he : off qp (8 * (i + 1)) = off qp (8 * q) := he
      obtain rfl : i + 1 = q := by have := (off_inj (by omega) (by omega)).mp he; omega
      exact cont s5 ((hMa.trans_keep (h5.less hM.sub)).norm (by decide)) hl.2.2 (hL4.same fun y hy ↦ h5.same (lp, 8 * lowN mu (i + 1)) (by simp [denseBlocks]) _ (inRange_lt' hy))
        (hH4'.same fun y hy ↦ h5.same (hp', 8 * highN mu (i + 1)) (by simp [denseBlocks]) _ (inRange_lt' hy)) (h5.word d152 (by decide) (by decide)) hr5
    · have h5 := key hl rfl (by decide +kernel)
      have hne : i + 1 ≠ q := fun h ↦ Bool.false_ne_true ((is_eq hl.2.1.1).mp (show off qp (8 * (i + 1)) = off qp (8 * q) by rw [h]))
      exact ih (i + 1) (by omega) (by omega) ((hMa.trans_keep (h5.less hM.sub)).norm (by decide)) hl.2.2 hr5 (hl.1.regs .r12 (.var 19) rfl) (hl.1.regs .r15 (.var 18) rfl) (h5.word d152 (by decide) (by decide))
        (hL4.same fun y hy ↦ h5.same (lp, 8 * lowN mu q) (by simp [denseBlocks]) _ (inRange_lt' hy))
        (hH4'.same fun y hy ↦ h5.same (hp', 8 * highN mu q) (by simp [denseBlocks]) _ (inRange_lt' (Nat.lt_of_lt_of_le hy (Nat.mul_le_mul_left 8 (by rw [Nat.succ_mul]; exact hiB)))))

#guard_axioms queries_loop

end

end ProverAsm.Whir.Rec.Weights
