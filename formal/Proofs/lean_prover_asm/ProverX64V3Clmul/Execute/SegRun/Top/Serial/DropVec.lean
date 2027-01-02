module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkErr

/-!
# `segments::run`'s serial part (x86-64): the drop of an own `Vec`

One `cmpq $0, cap; je; free(ptr)` of the function's code, for any two templates without windows: `PHeld.dropVec` where the objects are whole,
`ErrS.dropVec` after an error.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PHeld cap_zero cap_pos block_nil block_one)
open ProverX64V3Clmul.Execute.WalkMem (LanesPin)

@[expose] public section

/-- The walk of a `Vec`'s drop from `A` to `B`: the capacity in the ghost `j`. -/
abbrev DropLeaves (j : Nat) (S0 S1 : SState) (i : Nat) : List Leaf :=
  [⟨[(.cmp .eq .W64 (.var j) (.lit 0), true)], S0, .at i⟩, ⟨[(.cmp .eq .W64 (.var j) (.lit 0), false)], S1, .call "free" i⟩]

/-- The two leaves checked, the writes of the first in `lim0`, of the second in `lim`. -/
def dropOk (A B : Cut2) (jp : Nat) (S0 S1 : SState) (lim0 lim : List (Nat × Nat × Nat)) : Bool :=
  stFree none A.S && edgeOk2 [] (A.withRet B.i) B 13 S0 lim0 && ((A.withRet B.i).dirty ++ lim0).all (covered [] [] (A.withRet B.i) B) &&
    decide (S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.var jp)) && callOk2 [] [] [] (A.withRet B.i) B 13 S1 lim [] [] &&
    ((A.withRet B.i).dirty ++ lim).all (covered [] [] (A.withRet B.i) B) && decide (A.i ∉ near2006)

end

public section

variable [Host] {c : Ctx} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {bl eb L : List Region} {tb : Option GPowHdr}
  {σ : RtState} {A B : Cut2} {g : Nat → BitVec 64} {st : MachineState} {S0 S1 : SState} {cuts : List Nat} {j jp n : Nat} {v : VecHdr}
  {e : ExecError}

omit [Host] in
theorem dropOk_split {lim0 lim : List (Nat × Nat × Nat)} (h : dropOk A B jp S0 S1 lim0 lim = true) :
    stFree none A.S = true ∧ edgeOk2 [] (A.withRet B.i) B 13 S0 lim0 = true ∧
      ((A.withRet B.i).dirty ++ lim0).all (covered [] [] (A.withRet B.i) B) = true ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      S1.reg .rdi = some (.var jp) ∧ callOk2 [] [] [] (A.withRet B.i) B 13 S1 lim [] [] = true ∧
      ((A.withRet B.i).dirty ++ lim).all (covered [] [] (A.withRet B.i) B) = true ∧ A.i ∉ near2006 := by
  unfold dropOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **An own `Vec`'s drop**, the objects whole. -/
theorem PHeld.dropVec (G : Lib c) (h : PHeld c (itOf c) w es bl (v.block n ++ L) tb σ A g st)
    (hw : run code jt cuts A.i A.S = some (DropLeaves j S0 S1 B.i)) (hj : g j = v.cap) (hp : g jp = v.ptr) (hAr : A.rs = baseRs)
    (hBr : B.rs = baseRs) (hBa : B.aliases = []) (hBb : B.bounds = spillAligned ++ [])
    (hok : dropOk A B jp S0 S1 Pred.limA Pred.limA = true) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', PHeld c (itOf c) w es bl L tb σ' B g st') st := by
  obtain ⟨hS, h1, h2, h3, h4, h5, h6, hnear⟩ := dropOk_split hok
  have h' := h.ret B.i hS
  refine At2.walkRetB (hi := hnear) G.placed h.at2 hS hw B.i ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := cap_zero (E := (A.withRet B.i).envAt c.k g st.data) (v := v) hj hc.1
    rw [block_nil h0, List.nil_append] at h'
    exact .done _ ⟨σ, (h'.plain G.pre G.layout hAr hm hBr hBa hBb hpc Pred.limA_fr Pred.limA_64 h1 h2).1⟩
  · have h0 := cap_pos (E := (A.withRet B.i).envAt c.k g st.data) (v := v) hj hc.1
    exact (Pred.PHeld.freeVec (L1 := []) G.pre G.layout G.free h' h0 hAr hm h3 h4 hp Pred.limA_fr Pred.limA_64 hpc hBr hBa hBb h5 h6).mono
      fun _ ⟨σ', h, _⟩ ↦ ⟨σ', h⟩

/-- **A leaf that writes nothing** after an error, between two templates without windows. -/
theorem ErrS.next [LanesPin] (hL : Layout c) (h : ErrS c e eb bl L tb σ A g st) {st1 : MachineState} {S : SState} {iA rA iB rB : Nat}
    {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} (hAe : A = sc iA regsA wA (ret := rA)) (hBe : B = sc iB regsB wB (ret := rB))
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hok : edgeOk2 [] A B 13 S [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true) (hpc : st1.pc = Host.addrOf (c.k + iB)) : ErrS c e eb bl L tb σ B g st1 := by
  have hw0 : writesWithin S [] = true := edgeOk2_writes hok
  have hreg := sc_reg0 h.baseG hAe
  have hl := Prep.leaf_of h.at2 (by rw [hreg]; rfl) h.sofar hm hw0 (fun _ hq ↦ absurd hq List.not_mem_nil)
  have hdm : st1.data.dmem = st.data.dmem := hm.dmem_eq_ro h.at2.wf (writes_nil hw0)
  obtain ⟨hB, -⟩ := sc_next hL h.baseG hBe h.at2 hm (σs := []) (lim := [])
    (fun _ hq ↦ absurd hq List.not_mem_nil) hok hcv hpc (P' := fun _ _ ↦ True) trivial
  exact ⟨hB, h.baseG, hm.df.trans h.df, hl.sofar, h.disj, hdm ▸ h.pool, hdm ▸ h.err⟩

/-- **An own `Vec`'s drop** after an error. -/
theorem ErrS.dropVec [LanesPin] (G : Lib c) (h : ErrS c e eb bl (v.block n ++ L) tb σ A g st)
    (hw : run code jt cuts A.i A.S = some (DropLeaves j S0 S1 B.i)) (hj : g j = v.cap) (hp : g jp = v.ptr) {iA rA iB : Nat}
    {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} (hAe : A = sc iA regsA wA (ret := rA)) (hBe : B = sc iB regsB wB)
    (hok : dropOk A B jp S0 S1 [] limR = true) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', ErrS c e eb bl L tb σ' B g st') st := by
  obtain ⟨hS, h1, h2, h3, h4, h5, h6, hnear⟩ := dropOk_split hok
  have hi : B.i = iB := by rw [hBe]; rfl
  have hAe' : A.withRet B.i = sc iA regsA wA (ret := B.i) := by rw [hAe]; rfl
  have h' : ErrS c e eb bl (v.block n ++ L) tb σ (A.withRet B.i) g st := { h with at2 := At2.withRet h.at2 hS B.i }
  refine At2.walkRetB (hi := hnear) G.placed h.at2 hS hw B.i ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := cap_zero (E := (A.withRet B.i).envAt c.k g st.data) (v := v) hj hc.1
    rw [block_nil h0, List.nil_append] at h'
    exact .done _ ⟨σ, h'.next G.layout hAe' hBe hm h1 h2 (hi ▸ hpc)⟩
  · have h0 := cap_pos (E := (A.withRet B.i).envAt c.k g st.data) (v := v) hj hc.1
    rw [block_one h0] at h'
    exact h'.free G (sc_reg0 h.baseG hAe') hBe hm h3 (callOk2_writes h5) limR_fr.1 limR_fr.2 (hi ▸ hpc)
      ((hm.regs .rdi _ h4).trans hp) h5 (by rw [List.append_nil]; exact h6)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
