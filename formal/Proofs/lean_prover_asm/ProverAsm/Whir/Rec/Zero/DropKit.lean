module

public import ProverAsm.Whir.Rec.Zero.DropWalks
public import ProverAsm.Whir.Rec.Zero.RingsMem
public import ProverAsm.Whir.Rec.Weights.FoldKit
public import ProverAsm.Whir.Rec.Weights.FoldCalls
public import ProverAsm.Whir.Rec.Weights.FoldPair
import all ProverAsm.Whir.Rec.Zero.DropWalks
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Weights.Tail
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The steps of the frees at the end of level 0's rounds (x86-64)

- `Mid.order`: the held blocks as another list, in any order, without some of them.
- `free_optZ`: one of `freesZ`: the block that the frame names is gone, if there is one.
- `piece`: a straight piece with one end.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

public section

theorem free_runZ {x : Nat × Nat × Nat × Nat} (hx : x ∈ freesZ) : ∃ S0 S1, run recCode jtZ cutsV (atV x.1 x.2.1 x.2.2.1 x.2.2.2).i (atV x.1 x.2.1 x.2.2.1 x.2.2.2).S =
      some [⟨[(.cmp .eq .W64 (.var 19) (.lit 0), true)], S0, .at x.2.2.2⟩, ⟨[(.cmp .eq .W64 (.var 19) (.lit 0), false)], S1, .call "free" x.2.2.2⟩] ∧
    writesWithin S0 [] = true ∧ writesWithin S1 [(0, 0, 8)] = true ∧ S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S1.reg .rdi = some (.var 20) ∧ ∀ r ∈ keptV, S0.reg r = some (.reg r) ∧ S1.reg r = some (.reg r) := by
  have h := List.all_eq_true.mp freesZ_ok x hx
  unfold freeOkV at h
  split at h
  · rename_i c0 S0 t0 c1 S1 t1 he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
    exact ⟨S0, S1, he, a1, a2, a3, a4, a5, a6⟩
  · cases h

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own' own1 D : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k f : Nat} {st s0 : MachineState} {m : MachineData} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **Other held blocks**: in another order, or fewer. -/
theorem kept_order (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (hs : ∀ b ∈ own', b ∈ own) (hn : own'.Nodup) : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own' m :=
  { h with
    old := fun b hb ↦ h.old b (hs b hb)
    offLines := fun b hb ↦ h.offLines b (hs b hb)
    own := ⟨fun b hb ↦ h.own.live b (hs b hb), hn.imp_of_mem fun {b b'} hb hb' hne ↦ by
      rcases pairwise_or h.own.apart (hs b hb) (hs b' hb') hne with h | h
      · exact h
      · unfold Apart at h ⊢
        omega, fun b hb ↦ h.own.stack b (hs b hb)⟩ }
where
  pairwise_or {α : Type} {r : α → α → Prop} : ∀ {l : List α}, l.Pairwise r → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → r x y ∨ r y x
    | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
    | z :: l, h, x, y, hx, hy, hne => by
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
      · exact absurd (ex.trans ey.symm) hne
      · exact .inl (ex ▸ h1 y hy')
      · exact .inr (ey ▸ h1 x hx')
      · exact pairwise_or h2 hx' hy' hne

theorem mid_order (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines own L m) (hs : ∀ b ∈ own', b ∈ own) (hn : own'.Nodup) (h1 : ∀ b ∈ own1, b ∈ own') : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines own' L m :=
  ⟨⟨kept_order h.kept hs hn, h.frame, h.same, h1⟩, h.state⟩

theorem free_coreZ (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {x : Nat × Nat × Nat × Nat} (hx : x ∈ freesZ) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (s : Nat) (hB : ∀ b ∈ blkAt st.data.dmem (fr m0 x.2.1) s, b ∈ own)
    (hD : ∀ b ∈ D, b ∈ own ∧ b ∉ blkAt st.data.dmem (fr m0 x.2.1) s) (hnD : D.Nodup) (hsub : ∀ b ∈ own1, b ∈ D)
    (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines D L st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → (∀ r ∈ keptV, reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hk := hM.kept
  obtain ⟨S0, S1, hw, a1, a2, a3, a4, a5, a6⟩ := free_runZ hx
  obtain ⟨hco, hcp⟩ : x.2.1 + 16 ≤ recFrame ∧ x.2.2.1 = x.2.1 + 8 := (show ∀ x ∈ freesZ, x.2.1 + 16 ≤ recFrame ∧ x.2.2.1 = x.2.1 + 8 by decide) x hx
  have hself : ∀ {o : Nat}, o + 8 ≤ recFrame → FrWord m0 o (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8)).toNat st.data := fun {o} ho ↦ word_self fun j hj ↦ by
    have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := o + j) (by omega)
    have := hk.stk_map H (hsl.2.2 (by omega))
    rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  obtain ⟨hE, hgw⟩ := got_region H hk (l := "free") (by decide)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "free", BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.1) 8), BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.2.1) 8)]
  have hA : WideAt m0 recFrame [(gotAddr "free", 8)] (atV x.1 x.2.1 x.2.2.1 x.2.2.2) g := rfl
  have hw64 : wordOf st.data.dmem (fr m0 x.2.1) 8 < 2 ^ 64 := wordOf_lt _ _
  have w1 : FrWord m0 x.2.1 (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.1) 8)).toNat st.data := hself (by omega)
  have w2 : FrWord m0 x.2.2.1 (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.2.1) 8)).toNat st.data := hself (by omega)
  refine seg_walk H hS hp hk hw hA hE hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atV, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, w1⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, w2⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · obtain ⟨hM1, -, rg, -⟩ := seg_leaf H hAr hS hk hA hE hM.sub hl (f' := recFrame) (o := 8) a3 (by omega) a1 fun p hp' ↦ absurd hp' List.not_mem_nil
    have hM2 : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L s1.data := by simpa [frOf] using hM.trans_keep hM1
    exact cont s1 σ' (mid_order hM2 (fun b hb ↦ (hD b hb).1) hnD hsub) hl.2.2 (fun r hr ↦ rg r (a6 r hr).1) hr1
  · have h0 : wordOf st.data.dmem (fr m0 x.2.1) 8 ≠ 0 := fun h ↦ absurd ((is_eq hl.2.1.1).mp (show BitVec.ofNat 64 _ = BitVec.ofNat 64 0 by rw [h])) (by decide)
    have hb : blkAt st.data.dmem (fr m0 x.2.1) s = [(BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.2.1) 8), s * wordOf st.data.dmem (fr m0 x.2.1) 8)] := by
      unfold blkAt
      rw [ite_eq_right h0, hcp, fr_off]
    obtain ⟨hM1, -, rg, -⟩ := seg_leaf H hAr hS hk hA hE hM.sub hl (f' := recFrame + 8) (o := 0) a4 (by omega) a2 fun p hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      exact .inl ⟨rfl, by decide⟩
    rw [hb] at hB hD
    have hM2 := mid_order (own' := (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.2.1) 8), s * wordOf st.data.dmem (fr m0 x.2.1) 8) :: D) (hM.trans_keep hM1)
      (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ hB _ (List.mem_singleton_self _)) fun hb ↦ (hD b hb).1) (List.nodup_cons.mpr ⟨fun hx ↦ (hD _ hx).2 (List.mem_singleton_self _), hnD⟩) fun b hb ↦ List.mem_cons_of_mem _ (hsub b hb)
    refine free_mid hfree H hAr hSr hM2 hsub (rg .rdi a5) hl.2.2.1 hr1 fun s2 σ2 hM3 hpc2 hsv hr2 ↦ ?_
    exact cont s2 σ2 hM3.drop0 (hpc2.trans hl.2.2.2) (fun r hr ↦ (hsv r ((show ∀ r ∈ keptV, calleeSaved r = true by simp [keptV, calleeSaved]) r hr)).trans (rg r (a6 r hr).2)) hr2

/-- **A buffer that the frame names is freed**, if it is one: `D` is what stays. The frame is the same. -/
theorem free_optZ (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {x : Nat × Nat × Nat × Nat} (hx : x ∈ freesZ) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (s : Nat) (hB : ∀ b ∈ blkAt st.data.dmem (fr m0 x.2.1) s, b ∈ own)
    (hD : ∀ b ∈ D, b ∈ own ∧ b ∉ blkAt st.data.dmem (fr m0 x.2.1) s) (hnD : D.Nodup) (hsub : ∀ b ∈ own1, b ∈ D)
    (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines D L st'.data → FrSame m0 recFrame frN [] st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + x.2.2.2) → (∀ r ∈ keptV, reg st'.data r = reg st.data r) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  free_coreZ hp hfree H hAr hSr hx ((Mid.start hM.kept).less fun b hb ↦ (hD b hb).1) s hB hD hnD (fun _ hb ↦ hb) hpc hr fun st' σ'' M h1 h2 h3 ↦
    cont st' σ'' (by simpa using hM.trans_keep (M.less hsub)) M.frame h1 h2 h3

/-- **A straight piece of the code** with one end, of words of the frame only. `vs`: the values of its variables from 18 on. -/
theorem piece (hp : Placed recCode k) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) {A : Cut2} {vs : List (BitVec 64)} {c : List (SBool × Bool)} {S1 : SState} {b : Nat}
    {lim : List (Nat × Nat × Nat)} (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (hw : run recCode jtZ cutsV A.i A.S = some [⟨c, S1, .at b⟩])
    (hA : WideAt m0 recFrame [] A (gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) vs)) (hA0 : A.regs = [(.rsp, .ptr 0 8)] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = [])
    (hwords : ∀ w ∈ A.words, w.n = 8 ∧ w.r = 0 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k (gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) vs) st.data)).toNat st.data)
    (hl : writesWithin S1 lim = true ∧ S1.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ ∀ p ∈ lim, p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own (L ++ frOf lim) st'.data →
      (∀ {o : Nat} {v : Sym}, hasWord A S1 0 (o + 8) v = true → FrWord m0 o (v.eval (A.envAt k (gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) vs) st.data)).toNat st'.data) →
      (∀ r {v : Sym}, S1.reg r = some v → reg st'.data r = v.eval (A.envAt k (gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) vs) st.data)) → (∀ r {o : Nat}, S1.reg r = some (.ptr 0 ((o + 8 : Nat) : Int)) → reg st'.data r = fr m0 o) →
      FrSame m0 recFrame frN (frOf lim) st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + b) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hA0
  refine seg_walk H hS hp hM.kept hw hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun p hp' ↦ .inl (List.mem_singleton.mp (e1 ▸ hp'))) (fun w hw' ↦ ⟨(hwords w hw').1, .inl (hwords w hw').2⟩) (fun p hp' ↦ absurd (e2 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (e3 ▸ hp') List.not_mem_nil)
    (fun p hp' ↦ absurd (e4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (e5 ▸ hp') List.not_mem_nil) ⟨trivial, trivial⟩ hr ⟨fun s1 hlf hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, w1, r1, p1⟩ := seg_leaf H hAr hS hM.kept hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hM.sub hlf (f' := recFrame) (o := 8) hl.2.1 (by omega) hl.1 fun p hp' ↦ .inl (hl.2.2 p hp')
  exact cont s1 (hM.trans_keep hM1) w1 r1 p1 hM1.frame hlf.2.2 hr1

end

#guard_axioms free_optZ
#guard_axioms piece

end

end ProverAsm.Whir.Rec.Zero
