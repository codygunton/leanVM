module

public import ProverAsm.Whir.Rec.Weights.Arm
public import ProverAsm.Whir.Rec.Weights.TailWalks
public import ProverAsm.Whir.Rec.Commit.Root2
import all ProverAsm.Whir.Rec.Weights.TailWalks
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The end of a level: its steps (x86-64)

- `free_opt`: a buffer is freed where its capacity is not 0 (one of `frees`).
- `Moves.commitment`: a commitment whose 160 bytes of words are copied to another place.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- What the walk that frees a buffer is: the two leaves, past the call and to it, and the registers at the call. -/
def freeOk (jt : List (Nat × Nat)) (cuts : List Nat) (x : Nat × Nat × Nat × Nat) : Bool := match run recCode jt cuts (atF x.1 x.2.1 x.2.2.1 x.2.2.2).i (atF x.1 x.2.1 x.2.2.1 x.2.2.2).S with
  | some [⟨c0, S0, t0⟩, ⟨c1, S1, t1⟩] => decide (c0 = [(.cmp .eq .W64 (.var 19) (.lit 0), true)] ∧ c1 = [(.cmp .eq .W64 (.var 19) (.lit 0), false)] ∧ t0 = .at x.2.2.2 ∧ t1 = .call "free" x.2.2.2) &&
      (writesWithin S0 [] && writesWithin S1 [(0, 0, 8)] && S0.reg .rsp == some (.ptr 0 (8 : Nat)) && S1.reg .rsp == some (.ptr 0 (0 : Nat)) && S1.reg .rdi == some (.var 20) && S0.reg .rbx == some (.reg .rbx) && S1.reg .rbx == some (.reg .rbx) &&
        S0.reg .r12 == some (.reg .r12) && S1.reg .r12 == some (.reg .r12))
  | _ => false

end

public section

theorem frees_ok : frees.all (freeOk jtT (6566 :: cutsT)) = true := by decide +kernel

theorem free_run {jt : List (Nat × Nat)} {cuts : List Nat} {x : Nat × Nat × Nat × Nat} (h : freeOk jt cuts x = true) : ∃ S0 S1, run recCode jt cuts (atF x.1 x.2.1 x.2.2.1 x.2.2.2).i (atF x.1 x.2.1 x.2.2.1 x.2.2.2).S =
      some [⟨[(.cmp .eq .W64 (.var 19) (.lit 0), true)], S0, .at x.2.2.2⟩, ⟨[(.cmp .eq .W64 (.var 19) (.lit 0), false)], S1, .call "free" x.2.2.2⟩] ∧
    writesWithin S0 [] = true ∧ writesWithin S1 [(0, 0, 8)] = true ∧ S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S1.reg .rdi = some (.var 20) ∧ S0.reg .rbx = some (.reg .rbx) ∧ S1.reg .rbx = some (.reg .rbx) ∧
    S0.reg .r12 = some (.reg .r12) ∧ S1.reg .r12 = some (.reg .r12) := by
  unfold freeOk at h
  split at h
  · rename_i c0 S0 t0 c1 S1 t1 he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
    exact ⟨S0, S1, he, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  · cases h

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own1 B D : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- An empty range says nothing. -/
theorem _root_.ProverAsm.Whir.Rec.Commit.Mid.drop0 {f : Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines own (L ++ frOf [(0, 0, 8)]) m) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines own L m :=
  ⟨⟨h.kept, fun i hi hr ↦ h.frame i hi fun r hr' ↦ (List.mem_append.mp hr').elim (hr r) fun hx ↦ by rw [List.mem_singleton.mp hx]; exact .inr (Nat.zero_le _), h.same, h.sub⟩, h.state⟩

/-- **A buffer that the frame names is freed**, if it is one: `B` is its block, or nothing. -/
theorem free_at (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {jt : List (Nat × Nat)} {cuts : List Nat} {x : Nat × Nat × Nat × Nat} (hx : freeOk jt cuts x = true) (hco : x.2.1 + 8 ≤ recFrame ∧ x.2.2.1 + 8 ≤ recFrame) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines (B ++ D) L st.data) (hsub : ∀ b ∈ own1, b ∈ D) (hB : B.map (·.1) = frBuf m0 x.2.1 x.2.2.1 st.data)
    (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines D L st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → (∀ r ∈ [Reg64.rbx, .r12], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hk := hM.kept
  obtain ⟨S0, S1, hw, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := free_run hx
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
    exact cont s1 σ' (by simpa [frOf] using hM.trans_keep hM1) hl.2.2 (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [rg .rbx a6, rg .r12 a8]) hr1
  · have h0 : wordOf st.data.dmem (fr m0 x.2.1) 8 ≠ 0 := fun h ↦ absurd ((is_eq hl.2.1.1).mp (show BitVec.ofNat 64 _ = BitVec.ofNat 64 0 by rw [h])) (by decide)
    unfold frBuf bufAt at hB
    rw [ite_eq_right h0] at hB
    obtain ⟨b, rfl, hb⟩ := List.map_eq_singleton_iff.mp hB
    obtain ⟨hM1, -, rg, -⟩ := seg_leaf H hAr hS hk hA hE hM.sub hl (f' := recFrame + 8) (o := 0) a4 (by omega) a2 fun p hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      exact .inl ⟨rfl, by decide⟩
    refine free_mid (b := b) hfree H hAr hSr (hM.trans_keep hM1) hsub ((rg .rdi a5).trans hb.symm) hl.2.2.1 hr1 fun s2 σ2 hM2 hpc2 hsv hr2 ↦ ?_
    exact cont s2 σ2 hM2.drop0 (hpc2.trans hl.2.2.2) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [(hsv .rbx rfl).trans (rg .rbx a7), (hsv .r12 rfl).trans (rg .r12 a9)]) hr2

/-- The same for the eleven buffers of a level. -/
theorem free_opt (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {x : Nat × Nat × Nat × Nat} (hx : x ∈ frees) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines (B ++ D) L st.data) (hsub : ∀ b ∈ own1, b ∈ D) (hB : B.map (·.1) = frBuf m0 x.2.1 x.2.2.1 st.data)
    (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines D L st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → reg st'.data .rbx = reg st.data .rbx → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  exact free_at hp hfree H hAr hSr (List.all_eq_true.mp frees_ok x hx) ((show ∀ x ∈ frees, x.2.1 + 8 ≤ recFrame ∧ x.2.2.1 + 8 ≤ recFrame by decide) x hx) hM hsub hB hpc hr fun st' σ'' h1 h2 h3 h4 ↦ cont st' σ'' h1 h2 (h3 .rbx (by simp)) h4

end

section
variable [Kraken.Labels] {m m' : MachineData} {p p' : BitVec 64} {own : List (BitVec 64 × Nat)} {b : DataBufs} {poly : Array E} {cols : Nat} {level : Whir.Level}

/-- **A commitment at another place**: its words are copied, its buffers the same. -/
theorem _root_.ProverAsm.Whir.Rec.Commit.Moves.commitment (h : Moves m.dmem m'.dmem p p' 160) (hs : OwnSame own m.dmem m'.dmem) (hc : CommitmentHeld own p b poly cols level m) : CommitmentHeld own p' b poly cols level m' := by
  obtain ⟨⟨h1, h2, ⟨⟨a1, a2⟩, a3, a4⟩, h4⟩, h5, h6, h7, h8, h9, h10⟩ := hc
  have h72 := h.mono (k := 72) (by omega)
  have hb : CodewordBuf m'.dmem p' = CodewordBuf m.dmem p := h72.codewordBuf
  have hn := h.sub (o := 72) (k := 48) (by omega)
  have ht := h.sub (o := 120) (k := 40) (by omega)
  have hl := ProverAsm.Contract.Commit.length_nttTables (cols + level.logInvRate)
  refine ⟨⟨by rw [(h.mono (k := 8) (by omega)).word]; exact h1, h72.codeword h1 (fun x hx ↦ ?_) h2, ⟨⟨(hn.mono (by omega)).vec a1, (Eqs.ofOwn hs h7).ks a2⟩, (hn.sub (by omega)).vec a3,
      ((Eqs.ofOwn hs h8).mono (by rw [hl]; unfold tableBytes; omega)).ks a4⟩, ⟨(ht.mono (by omega)).vec h4.1, (Eqs.ofOwn hs h9).digests h4.2.1, ht.usizeOff (by omega) h4.2.2.1, ht.usizeOff (by omega) h4.2.2.2⟩⟩,
    fun x hx ↦ h5 x (hb ▸ hx), h6, h7, h8, h9, fun h1 deep h2 ↦ ?_⟩
  · obtain ⟨n, hn, hm⟩ := h5 x hx
    exact Eqs.ofOwn hs (.inr ⟨_, hm, rfl, hn⟩)
  · have hr : Moves m'.dmem m.dmem p' p 160 := fun i hi ↦ (h i hi).symm
    have := h10 ((hr.mono (by omega)).usize h1) deep (hr.usizeOff (by omega) h2)
    rwa [(h.sub (o := 64) (k := 8) (by omega)).word]

end

#guard_axioms free_opt

end

end ProverAsm.Whir.Rec.Weights
