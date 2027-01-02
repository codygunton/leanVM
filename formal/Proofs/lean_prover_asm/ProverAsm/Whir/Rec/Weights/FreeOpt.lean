module

public import ProverAsm.Whir.Rec.Weights.Arm
public import ProverAsm.Whir.Rec.Weights.TailWalks
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A buffer is freed where its capacity is not 0 (x86-64)

`free_opt_of`: the code `cmpq $0, c(%rsp); je; movq p(%rsp), %rdi; callq *free`, at any place of the recursive prover whose walk passes `freeOk`.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit

set_option linter.unusedSectionVars false

@[expose] public section

/-- What the walk of the free `x` is (the test, the capacity's word, the address's word, the next directive), for the jumps `jt` and the cuts `cuts`: the two leaves, past the call and to it, and the registers
at the call. -/
def freeOk (jt : List (Nat × Nat)) (cuts : List Nat) (x : Nat × Nat × Nat × Nat) : Bool := match run recCode jt cuts (atF x.1 x.2.1 x.2.2.1 x.2.2.2).i (atF x.1 x.2.1 x.2.2.1 x.2.2.2).S with
  | some [⟨c0, S0, t0⟩, ⟨c1, S1, t1⟩] => decide (c0 = [(.cmp .eq .W64 (.var 19) (.lit 0), true)] ∧ c1 = [(.cmp .eq .W64 (.var 19) (.lit 0), false)] ∧ t0 = .at x.2.2.2 ∧ t1 = .call "free" x.2.2.2) &&
      (writesWithin S0 [] && writesWithin S1 [(0, 0, 8)] && S0.reg .rsp == some (.ptr 0 (8 : Nat)) && S1.reg .rsp == some (.ptr 0 (0 : Nat)) && S1.reg .rdi == some (.var 20) &&
        [Reg64.rbx, .rbp, .r12].all fun r ↦ S0.reg r == some (.reg r) && S1.reg r == some (.reg r))
  | _ => false

end

public section

theorem free_run {jt : List (Nat × Nat)} {cuts : List Nat} {x : Nat × Nat × Nat × Nat} (h : freeOk jt cuts x = true) : ∃ S0 S1, run recCode jt cuts (atF x.1 x.2.1 x.2.2.1 x.2.2.2).i (atF x.1 x.2.1 x.2.2.1 x.2.2.2).S =
      some [⟨[(.cmp .eq .W64 (.var 19) (.lit 0), true)], S0, .at x.2.2.2⟩, ⟨[(.cmp .eq .W64 (.var 19) (.lit 0), false)], S1, .call "free" x.2.2.2⟩] ∧
    writesWithin S0 [] = true ∧ writesWithin S1 [(0, 0, 8)] = true ∧ S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S1.reg .rdi = some (.var 20) ∧
      ∀ r ∈ [Reg64.rbx, .rbp, .r12], S0.reg r = some (.reg r) ∧ S1.reg r = some (.reg r) := by
  unfold freeOk at h
  split at h
  · rename_i c0 S0 t0 c1 S1 t1 he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
    exact ⟨S0, S1, he, a1, a2, a3, a4, a5, a6⟩
  · cases h

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own1 B D : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- An empty range says nothing. -/
theorem _root_.ProverAsm.Whir.Rec.Commit.Mid.drop0 {f : Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines own (L ++ frOf [(0, 0, 8)]) m) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines own L m :=
  ⟨⟨h.kept, fun i hi hr ↦ h.frame i hi fun r hr' ↦ (List.mem_append.mp hr').elim (hr r) fun hx ↦ by rw [List.mem_singleton.mp hx]; exact .inr (Nat.zero_le _), h.same, h.sub⟩, h.state⟩

/-- **A buffer that the frame names is freed**, if it is one: `B` is its block, or nothing. RBX, RBP and R12 stay. -/
theorem free_opt_of (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {jt : List (Nat × Nat)} {cuts : List Nat} {x : Nat × Nat × Nat × Nat} (hx : freeOk jt cuts x = true) (hco : x.2.1 + 8 ≤ recFrame ∧ x.2.2.1 + 8 ≤ recFrame)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines (B ++ D) L st.data) (hsub : ∀ b ∈ own1, b ∈ D) (hB : B.map (·.1) = frBuf m0 x.2.1 x.2.2.1 st.data)
    (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines D L st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → (∀ r ∈ [Reg64.rbx, .rbp, .r12], reg st'.data r = reg st.data r) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hk := hM.kept
  obtain ⟨S0, S1, hw, a1, a2, a3, a4, a5, a6⟩ := free_run hx
  have hself : ∀ {o : Nat}, o + 8 ≤ recFrame → FrWord m0 o (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8)).toNat st.data := fun {o} ho ↦ word_self fun j hj ↦ by
    have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := o + j) (by omega)
    have := hk.stk_map H (hsl.2.2 (by omega))
    rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  obtain ⟨hE, hgw⟩ := got_region H hk (l := "free") (by decide)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "free", BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.1) 8), BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 x.2.2.1) 8)]
  have hA : WideAt m0 recFrame [(gotAddr "free", 8)] (atF x.1 x.2.1 x.2.2.1 x.2.2.2) g := rfl
  have hw64 : wordOf st.data.dmem (fr m0 x.2.1) 8 < 2 ^ 64 := wordOf_lt _ _
  refine seg_walk H hS hp hk hw hA hE hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [atF, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, hself hco.1⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, Nat.le_add_left _ _, hself hco.2⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · have h0 : wordOf st.data.dmem (fr m0 x.2.1) 8 = 0 := ofNat_inj64 hw64 (by decide) ((is_eq hl.2.1.1).mpr rfl)
    have hB0 : B = [] := by
      unfold frBuf bufAt at hB
      rw [ite_eq_left h0] at hB
      exact List.map_eq_nil_iff.mp hB
    subst hB0
    obtain ⟨hM1, -, rg, -⟩ := seg_leaf H hAr hS hk hA hE hM.sub hl (f' := recFrame) (o := 8) a3 (by omega) a1 fun p hp' ↦ absurd hp' List.not_mem_nil
    exact cont s1 σ' (by simpa [frOf] using hM.trans_keep hM1) hl.2.2 (fun r hr ↦ rg r (a6 r hr).1) hr1
  · have h0 : wordOf st.data.dmem (fr m0 x.2.1) 8 ≠ 0 := fun h ↦ absurd ((is_eq hl.2.1.1).mp (show BitVec.ofNat 64 _ = BitVec.ofNat 64 0 by rw [h])) (by decide)
    unfold frBuf bufAt at hB
    rw [ite_eq_right h0] at hB
    obtain ⟨b, rfl, hb⟩ := List.map_eq_singleton_iff.mp hB
    obtain ⟨hM1, -, rg, -⟩ := seg_leaf H hAr hS hk hA hE hM.sub hl (f' := recFrame + 8) (o := 0) a4 (by omega) a2 fun p hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      exact .inl ⟨rfl, by decide⟩
    refine free_mid (b := b) hfree H hAr hSr (hM.trans_keep hM1) hsub ((rg .rdi a5).trans hb.symm) hl.2.2.1 hr1 fun s2 σ2 hM2 hpc2 hsv hr2 ↦ ?_
    exact cont s2 σ2 hM2.drop0 (hpc2.trans hl.2.2.2) (fun r hr ↦ (hsv r ((show ∀ r ∈ [Reg64.rbx, .rbp, .r12], calleeSaved r = true by decide) r hr)).trans (rg r (a6 r hr).2)) hr2

end

#guard_axioms free_opt_of

end

end ProverAsm.Whir.Rec.Weights
