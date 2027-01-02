module

public import ProverAsm.Whir.Rec.Commit.MessageWalk
import ProverAsm.Heavy

/-!
# The encode without a gathered pass: `with_message` returns (directives 2719 to 2751, x86-64)
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverX64V3Clmul.Runtime (MemoryAbort)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

public section

theorem message_callee : withMessageLabel ∈ recCallees := callee_mem 2750 (by decide +kernel) (by decide +kernel)

theorem site_message : (2750, some withMessageLabel) ∈ callsIn recCode 0 recCode.length := site_mem 2750 (by decide +kernel)

section
variable [Host] {StpS : MachineState → Prop} {rt : Runtime} {S Sr Ss : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {lanes L rate k c : Nat} {p : Array E} {q ev tb' np up : BitVec 64} {ups : List (BitVec 64)} {ws : List (Nat × Nat)} {st s0 : MachineState}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The blocks held at the plan's end**: the builder's, the tables' and the cut's, no two the same. -/
theorem Planned.blocks (hP : Planned rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 lanes L rate p q ws σ' lines' ev tb' np up ups st.data) :
    (∀ b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes), b ∉ tabBlocks ev tb' (L + rate) ∧ b ∉ own1) ∧ (tabBlocks ev tb' (L + rate)).Nodup ∧
      ∀ b ∈ tabBlocks ev tb' (L + rate), b ∉ own1 := by
  obtain ⟨-, h2, h3⟩ := List.nodup_append.mp (own_nodup hP.mid.kept.own hP.mid.kept.la)
  obtain ⟨h4, -, h5⟩ := List.nodup_append.mp h2
  exact ⟨fun b hb ↦ ⟨fun h ↦ h3 b hb b (List.mem_append_left _ h) rfl, fun h ↦ h3 b hb b (List.mem_append_right _ h) rfl⟩, h4, fun b hb h ↦ h5 b hb b h rfl⟩

/-- **From 2719 to 2751.** The memory is compared with that of 2719. -/
theorem message_return (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k)
    (hspec : WithMessageSpecTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off) (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hSr : Sr + (recFrame + 8) ≤ S)
    (hP : Planned rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 lanes L rate p q ws σ' lines' ev tb' np up ups st.data) (hq : (q, c) ∈ own1) (hc : 24 * p.size ≤ c) (hes : EsAt st.data.dmem q p.toList)
    (hplan : planDeepStart T (L + rate) 48 rate = rate) (rax : reg st.data .rax = BitVec.ofNat 64 (planParLog T (L + rate))) (r12 : reg st.data .r12 = BitVec.ofNat 64 L) (hpc : st.pc = Host.addrOf (k + 2719))
    (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' lines'' f n, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own1 recFrame σ'' lines''
        ((f, n) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1))) (frOf limB0 ++ [(1168, 1496)]) st'.data →
      st'.pc = Host.addrOf (k + 2751) → NttAt st'.data.dmem (fr m0 1504) ev tb' (L + rate) → SinkDone m0 lanes L rate p np up ups f n st'.data → FrWord m0 128 11 st'.data → FrWord m0 176 (3 * 2 ^ (L + 4)) st'.data →
      reg st'.data .rbx = BitVec.ofNat 64 (L + rate) → reg st'.data .r13 = 48 → reg st'.data .r15 = BitVec.ofNat 64 rate → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨n1, n2, n3⟩ := hP.blocks
  refine message_walk H hAr hS hp hP hplan rax r12 hpc hr fun st1 hM1 hpc1 hret rdi rsi rdx rcx r8 hself w128 w176 rbx r13 r15 hr1 ↦ ?_
  have hsub : ∀ b ∈ own1, b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  have hT : ∀ b ∈ tabBlocks ev tb' (L + rate), b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1) := fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have hntt := ntt_kept hM1 (by decide) hP.ntt hT
  have hbld := builder_kept hM1 (by decide) hP.builder fun b hb ↦ List.mem_append_left _ hb
  have hk1 := hM1.kept
  have hes1 : EsAt st1.data.dmem q p.toList := ⟨hes.1, fun i hi ↦ by
    have hl := ProverAsm.Contract.Commit.length_flatMap_toBytes (polyWords p)
    rw [polyWords_bytes, polyWords_len] at hl
    rw [hM1.same _ (hsub _ hq) _ (inRange_lt' (by show i < c; omega))]
    exact hes.2 i hi⟩
  have hplain := message_plain hE hI htb hk1 hSr hP.rows.1 hP.small hP.rateOk.1 hP.size hplan (hsub _ hq) hc hT (fun h ↦ n3 _ h hq) n2 hntt hes1 rdi rsi rdx rcx r8 hself
  have hpl := message_place (m0 := m0) (hsub _ hq) hc hT
  obtain ⟨j, J, Hp, s1, s2, s3, s4, -, s5⟩ := hsink st1.data σ' lines' _ L rate p (msgArgs m0 L rate q p).enc np up ups (messageInputs (msgArgs m0 L rate q p) (reg st1.data .rsi) ev tb') hk1 hP.rows.1 hP.rows.2 hP.rateOk.1 hP.rateOk.2
    hP.size hbld hP.apart hP.counters (fun b hb ↦ List.mem_append_left _ hb) (hM1.word hP.w136 (by decide) (by decide)) rfl rfl rfl rfl rfl rfl (by show rowsAsLanes (polyWords p) 48 (2 ^ (L + rate - rate)) = _; rw [Nat.add_sub_cancel]) rfl (fun r hr ↦ by
      rw [rsi] at hr
      unfold messageInputs at hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · simp only [WithMessageArgs.regions, msgArgs, nttRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, polyWords_len] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact .inl ⟨3136, rfl, show 3136 + 80 + 48 ≤ recFrame by decide, .inr (by decide), .inr (by decide)⟩
          · exact .inr (.inl ⟨_, hsub _ hq, fun h ↦ (n1 _ h).2 hq, rfl, by show 8 * (3 * p.size) ≤ c; omega⟩)
          · exact .inl ⟨1504, rfl, show 1504 + 48 + 48 ≤ recFrame by decide, .inr (by decide), .inr (by decide)⟩
          · exact .inr (.inl ⟨_, hT _ List.mem_cons_self, fun h ↦ (n1 _ h).1 List.mem_cons_self, rfl, Nat.le_refl _⟩)
          · exact .inr (.inl ⟨_, hT _ (List.mem_cons_of_mem _ List.mem_cons_self), fun h ↦ (n1 _ h).1 (List.mem_cons_of_mem _ List.mem_cons_self), rfl, Nat.le_refl _⟩)
        · exact .inr (.inr (List.mem_append_left _ (List.mem_append_right _ hr)))
      · exact .inr (.inr (List.mem_append_right _ hr)))
  refine call_step_or (l := withMessageLabel) (spec_or (hspec σ' T pool wp { sc with lines := lines' } (msgArgs m0 L rate q p) ev tb' j J Hp htb rfl s2 s3 s4)) hpc1 (withMessagePre_of hplain s1) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_) fun st2 h1 h2 ↦
    stop st2 (rec_memory message_callee 2750 site_message (by decide +kernel) hr1 hpc1 h1 h2)
  obtain ⟨σ'', lines'', hran⟩ := SinkRan.of_message hq2.1
  have hdone := s5 st2.data σ'' lines'' (fun _ ↦ False) (fun _ h ↦ h.elim) hran
  obtain ⟨f, n, hM2', hfull, hoth, hsv⟩ := sink_back (L1 := [(1168, 1496)]) H hAr hSr ((Mid.start hk1).less hsub) (lanes := lanes) (L := L) (rate := rate) (p := p) (fun b hb ↦ ⟨List.mem_append_left _ hb, (n1 b hb).2⟩) hran (fun _ h ↦ h.elim) List.mem_cons_self hsp2 hdone
  have hM2 := (hM1.less hsub).trans_keep hM2'
  rw [List.nil_append] at hM2 hM2'
  have hf2 : ∀ i < 48, st2.data.dmem.get? (fr m0 1504 + BitVec.ofNat 64 i) = st.data.dmem.get? (fr m0 1504 + BitVec.ofNat 64 i) := hM2.frame.fr (o := 1504) (n := 48) (by decide) (by decide)
  have hot : ∀ b ∈ tabBlocks ev tb' (L + rate), ∀ i < b.2, st2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    (hoth b (hT b hb) (fun _ _ h ↦ h) (fun h ↦ (n1 b h).1 hb) _ (inRange_lt' hi)).trans (hM1.same b (hT b hb) _ (inRange_lt' hi))
  exact cont st2 σ'' lines'' f n hM2 (hpc2.trans hret) (Eqs.ntt hf2 (hot _ List.mem_cons_self) (hot _ (List.mem_cons_of_mem _ List.mem_cons_self)) hP.ntt) hfull
    (hM2'.word w128 (by decide) (by decide)) (hM2'.word w176 (by decide) (by decide)) ((hsv _ rfl).trans rbx) ((hsv _ rfl).trans r13) ((hsv _ rfl).trans r15) hr2

end

end

#guard_axioms message_return

end ProverAsm.Whir.Rec.Commit
