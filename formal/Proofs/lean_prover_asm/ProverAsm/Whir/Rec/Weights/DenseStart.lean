module

public import ProverAsm.Whir.Rec.Weights.DenseInv
import all ProverAsm.Whir.Rec.Weights.DenseWalks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Model.Whir.Induce.Subspace
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: its start (x86-64)

`dense_start`: from directive 4697 the code calls `eval_sk_at_vks` for the `μ` variables, allocates a buffer and writes the inverse of each of the `μ + 1` values (directive 4743), or it ends at a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec)
open ProverX64V3Clmul.Whir.EvalSk (SkSpec)
open ProverAsm.Model.Whir.Induce (evalSkAtVks size_evalSkAtVks)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- Value `j` of the normalization: the subspace polynomial `j` at the basis element `j`. -/
def skOf (mu j : Nat) : K := (evalSkAtVks mu).toList.getD j 0

/-- **The start's words and buffers** (directive 4743), `mu` the number of variables and `q` of the queries: the values are at `sp`, their inverses at `ip`. -/
structure StartWords (m0 : MachineData) (mu q : Nat) (sp ip : BitVec 64) (m : MachineData) : Prop where
  cap : FrWord m0 336 (mu + 1) m
  ptr : FrWord m0 344 sp.toNat m
  len : FrWord m0 352 (mu + 1) m
  w120 : FrWord m0 120 (mu + 1) m
  w128 : FrWord m0 128 sp.toNat m
  w248 : FrWord m0 248 ip.toNat m
  w600 : FrWord m0 600 mu m
  w840 : FrWord m0 840 q m
  sks : Has (mu + 1) (fun j ↦ kn (skOf mu j)) sp m
  invs : Has (mu + 1) (fun j ↦ kn (skOf mu j)⁻¹) ip m

end

public section

theorem site_inverses : (4715, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem sk_mem : ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks.entryLabel ∈ recCallees := callee_of_site 4698 (by decide +kernel) (by decide +kernel)

variable [Host] {rt : Runtime} {S Sr Sk N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k ks : Nat} {st s0 : MachineState}

set_option maxHeartbeats 800000 in
/-- **The start of the dense expansion.** -/
theorem dense_start (hp : Placed recCode k) (hsk : SkSpec ks rt Sk) (halloc : RustAllocSpec rt Sr) (hinv : InvTablesSpec N) (hN : ProverX64V3Clmul.Field.Inv.invStack ≤ N) (hSk : Sk + (recFrame + 8) ≤ S)
    (hSr : Sr + (recFrame + 8) ≤ S) (hNS : N + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu q : Nat} (hmu : mu < 31) (w160 : FrWord m0 160 mu st.data) (w168 : FrWord m0 168 q st.data)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 q) (hdi : reg st.data .rdi = slot m0 recFrame 336) (hsi : reg st.data .rsi = BitVec.ofNat 64 mu) (hpc : st.pc = Host.addrOf (k + 4697)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' sp ip, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own) invL st'.data →
      st'.pc = Host.addrOf (k + 4743) → reg st'.data .r15 = BitVec.ofNat 64 mu → reg st'.data .r12 = reg st.data .r12 → StartWords m0 mu q sp ip st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hq64 : q < 2 ^ 64 := w168.2 ▸ wordOf_lt _ _
  have hE0 : ∀ m : MachineData, Extra S m0 m [] := fun m ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  -- The call of `eval_sk_at_vks`.
  let gS := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 mu]
  have hAS : WideAt m0 recFrame [] atS gS := rfl
  refine seg_walk H hS hp hk wS hAS (hE0 _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨336, rfl, hdi⟩)
    · exact .inr (.inr hsi)
  obtain ⟨hM1, -⟩ := seg_leaf (own1 := own) H hAr hS hk hAS (hE0 _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  have hM1 := hM1.norm (L' := []) (by decide)
  refine sk_mid hsk hE hI htb hM1 hSk (o := 336) (n := mu) (by decide) (by omega) ((hl1.1.regs .rdi _ rfl).trans (wide_ptr hAS 336)) (hl1.1.regs .rsi (.var 18) rfl) hl1.2.2.1 hr1
    (fun st' h1 h2 ↦ stop _ (rec_sub sk_mem hr1 hl1.2.2.1 h1 h2)) fun s2 σ2 sp hM2 hno2 hpc2 hsv2 hv2 hc2 hr2 ↦ ?_
  have hpc2 := hpc2.trans hl1.2.2.2
  have hlen : (evalSkAtVks mu).toList.length = mu + 1 := by rw [Array.length_toList, size_evalSkAtVks]
  obtain ⟨⟨cap, u0, u8, u16, uc⟩, hks⟩ := hv2
  rw [hlen] at u16
  have f336 : FrWord m0 336 (mu + 1) s2.data := ProverAsm.Bus.X64.wordAt_of_usizeAt hc2
  have f344 : FrWord m0 344 sp.toNat s2.data := ProverAsm.Bus.X64.wordAt_of_usizeAt (by rw [show slot m0 recFrame 336 = fr m0 336 from rfl, ← fr_off] at u8; exact u8)
  have f352 : FrWord m0 352 (mu + 1) s2.data := ProverAsm.Bus.X64.wordAt_of_usizeAt (by rw [show slot m0 recFrame 336 = fr m0 336 from rfl, ← fr_off] at u16; exact u16)
  have hG2 : Has (mu + 1) (fun j ↦ kn (skOf mu j)) sp s2.data := by
    have := ProverAsm.Whir.Rec.OpenFirst.ks_has hks
    rw [hlen] at this
    exact this
  have cs2 : ∀ {r : Reg64} {v : Sym}, calleeSaved r = true → wS.S0.reg r = some v → reg s2.data r = v.eval (atS.envAt k gS st.data) := fun h h' ↦ (hsv2 _ h).trans (hl1.1.regs _ _ h')
  -- To the allocation.
  let gT := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, sp, BitVec.ofNat 64 (mu + 1), BitVec.ofNat 64 mu, BitVec.ofNat 64 q]
  have hAT : WideAt m0 recFrame [] atT gT := rfl
  have e8 : BinOp.apply .mul .W64 (BitVec.ofNat 64 (mu + 1)) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * (mu + 1)) := by rw [mulN, Nat.mul_comm]
  refine seg_walk H hS hp hM2.kept wT hAT (hE0 _) hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr2 ⟨fun s3 hl3 _ ↦ ?_, fun s3 hl3 _ ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atT, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((cs2 (r := .r14) (v := .reg .r14) rfl rfl).trans r14))
  · simp only [atT, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, f344⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat f352⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM2.word w160 (by decide) (by decide))⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM2.word w168 (by decide) (by decide))⟩⟩
  · have h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 q)) = true := hl3.2.1.1
    rw [show CmpOp.apply .eq .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 q) = true from (is_eq rfl).mp rfl] at h
    cases h
  · have h := (is_eq hl3.2.1.1).mpr rfl
    have h := congrArg BitVec.toNat ((and_same (BitVec.ofNat 64 (mu + 1))).symm.trans h)
    rw [nat64 (by omega)] at h
    exact absurd h (Nat.succ_ne_zero mu)
  obtain ⟨hM3, -⟩ := seg_leaf H hAr hS hM2.kept hAT (hE0 _) hM2.sub hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 128, 144), (0, 608, 616), (0, 848, 856), (0, 3144, 3152)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  obtain ⟨hM3', -⟩ := seg_leaf (own1 := (sp, 8 * (mu + 1)) :: own) H hAr hS hM2.kept hAT (hE0 _) (fun _ h ↦ h) hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 128, 144), (0, 608, 616), (0, 848, 856), (0, 3144, 3152)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM3 := (hM2.trans_keep hM3).norm (L' := invL) (by decide)
  have g3 : ∀ {o : Nat} {v : Sym} {x : Nat}, x < 2 ^ 64 → hasWord atT wT.S2 0 (o + 8) v = true → v.eval (atT.envAt k gT s2.data) = BitVec.ofNat 64 x → FrWord m0 o x s3.data := fun hx h e ↦ by
    have := wide_fr hAT hl3 h
    rwa [e, nat64 hx] at this
  have hdi3 : reg s3.data .rdi = BitVec.ofNat 64 (8 * (mu + 1)) := (hl3.1.regs .rdi (.bin .mul .W64 (.var 20) (.lit 8)) rfl).trans e8
  refine alloc_mid halloc H hAr hSr site_inverses (Mid.start hM3'.kept) hl3.2.2.1 hl3.2.2.2 hr3 (n := 8 * (mu + 1)) (by omega) (by rw [hdi3, nat64 (by omega)]) (hl3.1.regs .rsi (.lit 8) rfl) (fun s4 σ4 hM4 hpc4 h0 hR hsv4 hr4 hstop ↦ ?_)
    fun s4 σ4 hM4 hpc4 h0 _ hno4 hsv4 hr4 ↦ ?_
  all_goals
    let gA := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s4.data .rax, sp]
    have hAA : WideAt m0 recFrame [] atA gA := rfl
    have w128 : FrWord m0 128 sp.toNat s4.data := hM4.frame.frWord (wide_fr hAT hl3 (o := 128) (v := .var 19) (by decide +kernel)) (by decide) (by decide)
    refine seg_walk H hS hp hM4.kept wA hAA (hE0 _) hpc4 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ (.refl s4) ⟨fun s5 hl5 hr5 ↦ ?_, fun s5 hl5 hr5 ↦ ?_, trivial⟩
    · simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
    · simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'
      exact ⟨rfl, .inl ⟨rfl, by decide, w128⟩⟩
  · -- The allocation was refused.
    obtain ⟨hM5, -⟩ := seg_leaf (own1 := (sp, 8 * (mu + 1)) :: own) H hAr hS hM4.kept hAA (hE0 _) (fun _ h ↦ h) hl5 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    exact refused_at H hS hp hM5.kept wAx ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) rfl hl5.2.2 hr5 (by assumption) fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
  · exact absurd ((is_eq hl5.2.1.1).mp ((and_same _).trans h0)) (by decide)
  · exact absurd ((and_same _).symm.trans ((is_eq hl5.2.1.1).mpr rfl)) h0
  -- The loop.
  set ip := reg s4.data .rax with hipd
  obtain ⟨hM5, -⟩ := seg_leaf (own1 := (ip, 8 * (mu + 1)) :: (sp, 8 * (mu + 1)) :: own) H hAr hS hM4.kept hAA (hE0 _) (fun _ h ↦ h) hl5 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
  have hM35 := hM4.trans hM5
  have hne : (sp, 8 * (mu + 1)) ≠ (ip, 8 * (mu + 1)) := fun e ↦ hno4 (e ▸ List.mem_cons_self)
  have hG5 : Has (mu + 1) (fun j ↦ kn (skOf mu j)) sp s5.data :=
    (hG2.same fun i hi ↦ hM3'.same _ List.mem_cons_self _ (inRange_lt' (by show i < 8 * (mu + 1); omega))).same fun i hi ↦ hM35.same _ List.mem_cons_self _ (inRange_lt' (by show i < 8 * (mu + 1); omega))
  have up : ∀ {o x : Nat}, o + 8 ≤ frN → FrWord m0 o x s3.data → FrWord m0 o x s5.data := fun ho hw ↦ hM35.frame.frWord hw (by rfl) ho
  have w600 : FrWord m0 600 mu s5.data := up (by decide) (g3 (by omega) (v := .var 21) (by decide +kernel) rfl)
  refine inv_loop (d1 := s5.data.dmem) (own1 := (sp, 8 * (mu + 1)) :: own) (mu := mu) (G := skOf mu) (x12 := reg st.data .r12) hp hinv hN hE hI htb hNS (c := (sp, 8 * (mu + 1))) (b := (ip, 8 * (mu + 1))) (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self hne hno4 rfl rfl (by omega) (fun s6 hM6 hpc6 h15 h12 h248 hG6 hB6 hr6 ↦ ?_) (mu + 1) 0 (by omega) (by omega)
    (((Mid.start hM5.kept).less fun _ h ↦ List.mem_cons_of_mem _ h).norm (by decide)) hl5.2.2 (hr4.trans hr5) w600 (hl5.1.regs .rbx (.lit 0) rfl) ?_ (hl5.1.regs .r14 (.var 19) rfl) (hl5.1.regs .r15 (.var 18) rfl) ?_ hG5
    fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  · have hM56 := hM35.trans_keep hM6
    have hMend := ((hM3.trans (hM3'.kept |> fun h ↦ Mid.start h)).trans_keep (hM56.less hM3.sub)).norm (L' := invL) (by decide)
    have up6 : ∀ {o x : Nat}, clear [(248, 256)] o = true → o + 8 ≤ frN → FrWord m0 o x s3.data → FrWord m0 o x s6.data := fun hc ho hw ↦ hM6.word (up ho hw) hc ho
    have v2 : ∀ {o x : Nat}, clear (frOf [(0, 0, 8), (0, 128, 144), (0, 608, 616), (0, 848, 856), (0, 3144, 3152)]) o = true → clear [(248, 256)] o = true → o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x s6.data :=
      fun h1 h2 ho hw ↦ up6 h2 ho (hM3'.word hw h1 ho)
    exact cont s6 _ sp ip hMend hpc6 h15 h12
      { cap := v2 (by decide) (by decide) (by decide) f336, ptr := v2 (by decide) (by decide) (by decide) f344, len := v2 (by decide) (by decide) (by decide) f352
        w120 := up6 (by decide) (by decide) (g3 (by omega) (v := .var 20) (by decide +kernel) rfl)
        w128 := up6 (by decide) (by decide) (wide_fr hAT hl3 (v := .var 19) (by decide +kernel)), w248 := h248
        w600 := up6 (by decide) (by decide) (g3 (by omega) (v := .var 21) (by decide +kernel) rfl), w840 := up6 (by decide) (by decide) (g3 hq64 (v := .var 22) (by decide +kernel) rfl), sks := hG6, invs := hB6 } hr6
  · exact (hl5.1.regs .r13 (.reg .r13) rfl).trans ((hsv4 .r13 rfl).trans (hl3.1.regs .r13 (.var 20) rfl))
  · exact (hl5.1.regs .r12 (.reg .r12) rfl).trans ((hsv4 .r12 rfl).trans ((hl3.1.regs .r12 (.reg .r12) rfl).trans (cs2 (r := .r12) (v := .reg .r12) rfl rfl)))

#guard_axioms dense_start

end

end ProverAsm.Whir.Rec.Weights
