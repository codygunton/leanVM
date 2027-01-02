module

public import ProverAsm.Whir.Rec.Weights.FoldState
import all ProverAsm.Whir.Rec.Weights.ArmWalks
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The choice of the arm (x86-64)

- `weight_keep`: what the cuts inside the weight share (`WeightBase`) stays over a stretch that writes none of its words and adds the held blocks `new`.
- `folded_keep`: `AtFolded` stays over a stretch that writes none of its words and keeps its registers.
- `arm_choice`: from directive 4641 each run comes to the dense arm (4697), where the folded polynomial has fewer than 12 variables or there are at most `8 · 2 ^ rate` queries, or to the sparse arm (4652).
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The words of `WeightBase`, each with its bytes, besides those that no code writes. -/
def weightOffs : List (Nat × Nat) :=
  [(8, 8), (184, 8), (464, 8), (496, 24), (688, 24), (1680, 176), (2104, 24), (2152, 24), (1856, 24), (2656, 24), (2688, 160), (2848, 8), (2856, 8), (448, 8), (664, 8), (560, 8), (1504, 8), (1536, 8), (80, 8),
    (176, 8), (192, 8), (224, 8)]

/-- The ranges `L` meet no word of `WeightBase`. -/
def weightClear (L : List (Nat × Nat)) : Bool := (fixedOffs.all fun o ↦ clear L o) && weightOffs.all fun x ↦ clear L x.1 x.2

end

public section

theorem clear_sub {L : List (Nat × Nat)} {o n o' n' : Nat} (h : clear L o n = true) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : clear L o' n' = true := List.all_eq_true.mpr fun r hr ↦ by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own new : List (BitVec 64 × Nat)} {i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {L : List (Nat × Nat)}

/-- **The shared clauses stay** over a stretch that adds the blocks `new`. -/
theorem weight_keep (h : WeightBase rt S σ T pool wp tb cell sc a m0 σ' own i next s z qs lam m []) (hN : 0 < s.mu - next.fold + next.logInvRate)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own recFrame σ'' lines' (new ++ own) L m') (hL : weightClear L = true) :
    WeightBase rt S σ T pool wp tb cell sc a m0 σ'' (new ++ own) i next s z qs lam m' (new.map (·.1)) := by
  simp only [weightClear, Bool.and_eq_true] at hL
  obtain ⟨hL1, hL2⟩ := hL
  have cl : ∀ x ∈ weightOffs, clear L x.1 x.2 = true := List.all_eq_true.mp hL2
  have c : ∀ x ∈ weightOffs, ∀ o n, x.1 ≤ o → o + n ≤ x.1 + x.2 → clear L o n = true := fun x hx o n h1 h2 ↦ clear_sub (cl x hx) h1 h2
  have hf := hM.frame
  have hs := hM.same
  have hsub := hM.sub
  have hst : ∀ ps, Stays own own ps := fun _ _ hb _ ↦ hb
  obtain ⟨lines1, hk1⟩ := h.base.kept
  have hk := hM.kept
  have hrsp : rspOf m' = rspOf m := hk.rsp.trans hk1.rsp.symm
  obtain ⟨sp, pb, h1, h2, h3, h4, h5⟩ := h.base.transcript
  have c8 : ∀ o : Nat, (weightOffs.any fun x ↦ Nat.ble x.1 o && Nat.ble (o + 8) (x.1 + x.2)) = true → clear L o = true := fun o ho ↦ by
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp ho
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb
    exact c x hx o 8 hb.1 hb.2
  have e0 : levelBufs m0 m' = levelBufs m0 m := levelBufs_same hf (List.all_eq_true.mpr fun o ho ↦ c8 o (List.all_eq_true.mp (show ([184, 464, 496, 504, 688, 696].all fun o ↦ weightOffs.any fun x ↦ Nat.ble x.1 o && Nat.ble (o + 8) (x.1 + x.2)) = true by decide) o ho)) (by decide)
  have e1 : laterBufs m0 1680 m' = laterBufs m0 1680 m := laterBufs_same hf (c (1680, 176) (by decide) _ _ (by decide) (by decide)) (by decide)
  have fb : ∀ c p : Nat, (weightOffs.any fun x ↦ Nat.ble x.1 c && Nat.ble (c + 8) (x.1 + x.2)) = true → (weightOffs.any fun x ↦ Nat.ble x.1 p && Nat.ble (p + 8) (x.1 + x.2)) = true → c + 8 ≤ frN → p + 8 ≤ frN → frBuf m0 c p m' = frBuf m0 c p m :=
    fun c p h1 h2 h3 h4 ↦ frBuf_same hf (c8 c h1) (c8 p h2) h3 h4
  have e2 : weightBufs m0 i m' = weightBufs m0 i m := by
    unfold weightBufs freshBufs queryBufs foldedBufs
    rw [e1, fb 2104 2112 (by decide) (by decide) (by decide) (by decide), laterBufs_same hf (o := 2688) (c (2688, 160) (by decide) _ _ (by decide) (by decide)) (by decide), fb 1856 1864 (by decide) (by decide) (by decide) (by decide),
      fb 2152 2160 (by decide) (by decide) (by decide) (by decide), fb 80 176 (by decide) (by decide) (by decide) (by decide), fb 192 224 (by decide) (by decide) (by decide) (by decide)]
  have w : ∀ {o v : Nat}, FrWord m0 o v m → (weightOffs.any fun x ↦ Nat.ble x.1 o && Nat.ble (o + 8) (x.1 + x.2)) = true → o + 8 ≤ frN → FrWord m0 o v m' := fun hw ho hn ↦ hf.frWord hw (c8 _ ho) hn
  have hnd := own_nodup hk.own hk.la
  have hdis : ∀ q n', (q, n') ∈ own → ∀ b ∈ new, q ≠ b.1 := fun q n' hq b hb he ↦ by
    have e := own_inj hk.own hk.la (List.mem_append_right new hq) (List.mem_append_left own hb) he
    exact (List.nodup_append.mp hnd).2.2 b hb _ hq e.symm
  have cT : (clear L 496 24 && clear L 688 24 && clear L 464) = true := by rw [cl (496, 24) (by decide), cl (688, 24) (by decide), cl (464, 8) (by decide)]; rfl
  have cQ : (clear L 1856 24 && clear L 2656 24 && clear L 2152 24 && clear L 2104 24 && clear L 2688 160) = true := by
    rw [cl (1856, 24) (by decide), cl (2656, 24) (by decide), cl (2152, 24) (by decide), cl (2104, 24) (by decide), cl (2688, 160) (by decide)]; rfl
  refine ⟨⟨⟨_, hk⟩, fixed_keep hf h.base.fixed hrsp hL1 (by decide), w h.base.inTask (by decide) (by decide), ⟨sp, pb, h1, ?_, fun b hb ↦ hsub b (h3 b hb), ?_, fun q hq ↦ ?_⟩,
      tables_keep hf hs hsub h.base.tables h.base.capW cT (by decide) (hst _), h.base.capW.imp fun c hc ↦ ⟨hc.1, w hc.2 (by decide) (by decide)⟩, fun h0 ↦ w (h.base.none h0) (by decide) (by decide)⟩,
    queried_keep hf hs hsub h.queried hN cQ (by decide) (hst _), ⟨w h.freshRows.1 (by decide) (by decide), w h.freshRows.2 (by decide) (by decide)⟩,
    ⟨w h.noMsg.1 (by decide) (by decide), w h.noMsg.2.1 (by decide) (by decide), w h.noMsg.2.2 (by decide) (by decide)⟩, ⟨w h.span.1 (by decide) (by decide), w h.span.2 (by decide) (by decide)⟩⟩
  · exact Eqs.proverState (Eqs.ofOwn hM.held (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs h3 h2
  · rw [e0, e2]
    rw [List.append_nil] at h4 h5
    have hp : (levelBufs m0 m ++ (weightBufs m0 i m ++ new.map (·.1)) ++ pb.blocks.map (·.1)).Perm (new.map (·.1) ++ (levelBufs m0 m ++ weightBufs m0 i m ++ pb.blocks.map (·.1))) := by
      generalize levelBufs m0 m = A
      generalize weightBufs m0 i m = B
      generalize new.map (·.1) = C
      generalize pb.blocks.map (·.1) = D
      rw [← List.append_assoc A B C, List.append_assoc (A ++ B) C D, ← List.append_assoc C (A ++ B) D, ← List.append_assoc (A ++ B) C D]
      exact List.perm_append_comm.append_right D
    refine hp.nodup_iff.mpr (List.nodup_append.mpr ⟨map_nodup hk.own hk.la (fun b hb ↦ List.mem_append_left _ hb) (List.nodup_append.mp hnd).1, h4, fun q hq q' hq' he ↦ ?_⟩)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    subst he
    rcases List.mem_append.mp hq' with hq' | hq'
    · obtain ⟨n', h⟩ := h5 _ hq'
      exact hdis _ n' h b hb rfl
    · obtain ⟨b', hb', he⟩ := List.mem_map.mp hq'
      exact hdis b'.1 b'.2 (h3 b' hb') b hb he
  · rw [e0, e2, ← List.append_assoc] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨n', h⟩ := h5 q (by rwa [List.append_nil])
      exact ⟨n', List.mem_append_right _ h⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact ⟨b.2, List.mem_append_left _ hb⟩

/-- **`AtFolded` stays** over a stretch that writes none of its words and keeps its registers. -/
theorem folded_keep (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam m) (hN : 0 < s.mu - next.fold + next.logInvRate) (hi0 : i ≠ 0 → 0 < before.mu - level.fold + level.logInvRate)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own recFrame σ'' lines' own [] m')
    (hr : ∀ r ∈ [Reg64.r10, .r14, .r12, .r13, .rdi], reg m' r = reg m r) : AtFolded rt S σ T pool wp tb cell sc a m0 σ'' own i level next before s z qs lam m' := by
  have hf := hM.frame
  have hst : ∀ ps, Stays own own ps := fun _ _ hb _ ↦ hb
  have hb := weight_keep (new := []) h.toWeightBase hN hM (by decide)
  exact ⟨hb, fun hi ↦ opened_keep hf hM.same hM.sub (h.opened hi) hi (hi0 hi) rfl (by decide) (hst _), sizes_keep hf h.sizes rfl (by decide), by rw [hr .r10 (by simp)]; exact h.domain,
    by rw [hr .r14 (by simp)]; exact h.powersLen, by rw [hr .r12 (by simp)]; exact h.min, by rw [hr .r13 (by simp)]; exact h.one, by rw [hr .rdi (by simp)]; exact h.rdi, hf.frWord h.count rfl (by decide),
    by rw [(hf.fr (o := 1864) (n := 8) rfl (by decide)).word]; exact hf.frWord h.queriesPtr rfl (by decide), by rw [(hf.fr (o := 2160) (n := 8) rfl (by decide)).word]; exact hf.frWord h.powersPtr rfl (by decide)⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {st s0 : MachineState}

theorem rate_bits : ∀ a b : Fin 64, b.val ≤ a.val → BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a.val)) (BitVec.ofNat 64 b.val)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (a.val - b.val) := by
  decide +kernel

/-- **The choice of the arm.** -/
theorem arm_choice (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (Z : LevelSizes s level next qs)
    (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data) (hpc : st.pc = Host.addrOf (k + 4641)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtFolded rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st'.data ∧ Reaches s0 st' ∧
      ((st'.pc = Host.addrOf (k + 4697) ∧ reg st'.data .rsi = BitVec.ofNat 64 s.mu ∧ (s.mu < 12 ∨ qs.length ≤ 8 * 2 ^ level.logInvRate)) ∨
        (st'.pc = Host.addrOf (k + 4652) ∧ 12 ≤ s.mu ∧ 8 * 2 ^ level.logInvRate < qs.length ∧ reg st'.data .rbx = BitVec.ofNat 64 (s.mu + level.logInvRate) ∧ reg st'.data .r15 = BitVec.ofNat 64 level.logInvRate))) st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines', hk⟩ := h.base.kept
  have hmu := Z.mu
  have hrt := Z.rate
  have hq := Z.queries
  have hnx := Z.next
  set n := s.mu + level.logInvRate with hn
  have hn63 : n < 64 := by omega
  have hpw : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn63
  have hp8 : 8 * 2 ^ level.logInvRate < 2 ^ 64 := by
    have : 2 ^ level.logInvRate ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hrt.2
    omega
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (2 ^ n), BitVec.ofNat 64 s.mu, BitVec.ofNat 64 qs.length]
  have hA : WideAt m0 recFrame [] atC0 g := rfl
  have hE0 : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  -- The numbers that the code makes.
  let lgE : Sym := .ite (.cmp .eq .W64 (.var 18) (.lit 0)) (.reg .rbx) (.un .bsr .W64 (.var 18))
  let rtE : Sym := .bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 lgE) (.var 19)) (.lit 63)
  have elg : lgE.eval (atC0.envAt k g st.data) = BitVec.ofNat 64 n := by
    show (if CmpOp.apply .eq .W64 (BitVec.ofNat 64 (2 ^ n)) (BitVec.ofNat 64 0) = true then _ else UnOp.apply .bsr .W64 (BitVec.ofNat 64 (2 ^ n))) = _
    have h0 := Nat.two_pow_pos n
    rw [ProverAsm.Commit.X64.Keep.eq_nat hpw (by decide), ProverAsm.Commit.X64.Keep.bsr_nat h0 hpw, Nat.log2_two_pow, ite_eq_right (by rw [decide_eq_true_iff]; omega)]
  have ert : rtE.eval (atC0.envAt k g st.data) = BitVec.ofNat 64 level.logInvRate := by
    show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (lgE.eval _)) (BitVec.ofNat 64 s.mu)) (BitVec.ofNat 64 63) = _
    rw [elg]
    refine (rate_bits ⟨n, hn63⟩ ⟨s.mu, by omega⟩ (Nat.le_add_right _ _)).trans ?_
    show BitVec.ofNat 64 (n - s.mu) = _
    rw [hn, Nat.add_sub_cancel_left]
  have esh : BinOp.apply .shl .W64 (BitVec.ofNat 64 8) (rtE.eval (atC0.envAt k g st.data)) = BitVec.ofNat 64 (8 * 2 ^ level.logInvRate) := by rw [ert]; exact shl_nat 8 (by omega)
  have hlt : ∀ b, CmpOp.apply .ult .W64 (BitVec.ofNat 64 s.mu) (BitVec.ofNat 64 12) = b → b = decide (s.mu < 12) := fun b h ↦ by
    rw [← h]
    exact ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide)
  have hle : ∀ b, (CmpOp.apply .ult .W64 (BitVec.ofNat 64 qs.length) (BinOp.apply .shl .W64 (BitVec.ofNat 64 8) (rtE.eval (atC0.envAt k g st.data))) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 qs.length) (BinOp.apply .shl .W64 (BitVec.ofNat 64 8) (rtE.eval (atC0.envAt k g st.data)))) = b → b = decide (qs.length ≤ 8 * 2 ^ level.logInvRate) := fun b h ↦ by
    rw [← h, esh, ProverAsm.Commit.X64.Keep.ult_nat (by omega) hp8, ProverAsm.Commit.X64.Keep.eq_nat (by omega) hp8, ← Bool.decide_or]
    exact decide_eq_decide.mpr (by omega)
  refine seg_walk H hS hp hk wC0 hA hE0 hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atC0, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (reg_nat h.domain))
  · simp only [atC0, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat h.sizes.log⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat h.count⟩⟩
  all_goals
    obtain ⟨hM, -, rg, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA hE0 (fun _ h ↦ h) hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    have hF := folded_keep h (by omega) (fun _ ↦ by omega) hM fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact (rg .r10 rfl).trans (reg_nat h.domain).symm
      · exact rg .r14 rfl
      · exact rg .r12 rfl
      · exact rg .r13 rfl
      · exact rg .rdi rfl
    refine .done _ ⟨hF, hr1, ?_⟩
  · exact .inl ⟨hl.2.2, rg .rsi (v := .var 19) rfl, .inl (of_decide_eq_true (hlt _ hl.2.1.1).symm)⟩
  · exact .inl ⟨hl.2.2, rg .rsi (v := .var 19) rfl, .inr (of_decide_eq_true (hle _ hl.2.1.1).symm)⟩
  · have h1 := of_decide_eq_false (hle _ hl.2.1.1).symm
    have h2 := of_decide_eq_false (hlt _ hl.2.1.2.1).symm
    exact .inr ⟨hl.2.2, by omega, by omega, (rg .rbx (v := lgE) rfl).trans elg, (rg .r15 (v := rtE) rfl).trans ert⟩

end

#guard_axioms weight_keep
#guard_axioms arm_choice

end

end ProverAsm.Whir.Rec.Weights
