module

public import ProverAsm.Whir.Rec.Weights.FreeOpt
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

public section

theorem frees_ok : frees.all (freeOk jtT (6566 :: cutsT)) = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own1 B D : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **A buffer that the frame names is freed**, if it is one, at a site of which `freeOk` holds: `B` is its block, or nothing. -/
theorem free_at (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {jt : List (Nat × Nat)} {cuts : List Nat} {x : Nat × Nat × Nat × Nat} (hx : freeOk jt cuts x = true) (hco : x.2.1 + 8 ≤ recFrame ∧ x.2.2.1 + 8 ≤ recFrame) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines (B ++ D) L st.data) (hsub : ∀ b ∈ own1, b ∈ D) (hB : B.map (·.1) = frBuf m0 x.2.1 x.2.2.1 st.data)
    (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines D L st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → (∀ r ∈ [Reg64.rbx, .r12], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  free_opt_of hp hfree H hAr hSr hx hco hM hsub hB hpc hr fun st' σ'' h1 h2 h3 h4 ↦ cont st' σ'' h1 h2 (fun r hr ↦ h3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) h4

/-- The same for the eleven buffers of a level. -/
theorem free_opt (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {x : Nat × Nat × Nat × Nat} (hx : x ∈ frees) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines (B ++ D) L st.data) (hsub : ∀ b ∈ own1, b ∈ D) (hB : B.map (·.1) = frBuf m0 x.2.1 x.2.2.1 st.data)
    (hpc : st.pc = Host.addrOf (k + x.1)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines D L st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → reg st'.data .rbx = reg st.data .rbx → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  free_opt_of hp hfree H hAr hSr (List.all_eq_true.mp frees_ok x hx) ((show ∀ x ∈ frees, x.2.1 + 8 ≤ recFrame ∧ x.2.2.1 + 8 ≤ recFrame by decide) x hx) hM hsub hB hpc hr
    fun st' σ'' h1 h2 h3 h4 ↦ cont st' σ'' h1 h2 (h3 _ List.mem_cons_self) h4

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
