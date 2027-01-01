module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.LoopStates

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the pop's return and the end

- `popped_step`: the pop's return (`PoppedWalk`): no values, the hint loop (`242`); else the head
  at value `0` (`AtHead`).
- `endAt_lift`: `HintPost`, from the loop's end relative to the pop's `s1` and a step from the
  entry.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putRun runHint)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval sNone slot_add')
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord add_eval)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s1 : LS} {L : Nat} {m1 : MachineData}

/-! ## The pop's return -/

/-- **The pop's return**: at `iR` with the loop at `s1` (`On`) after `Stream::pop` wrote `Ok` of
the entry's values `vs` (at `ptr`) to slot `oo`, the hint loop with `vs` empty, or the loop's head
at value `0`; R15 the run's base `b`. -/
theorem popped_step (hpl : Placed ExecuteMem.code k) {iR iE iH oo : Nat}
    (W : PoppedWalk iR iE iH oo) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + iR)) (hon1 : On c s1 L st.data) {ptr : BitVec 64} {b : Nat}
    {vs : List E} (hb : b + vs.length ≤ maxCells)
    (hok : WordAt st.data.dmem (c.slot oo) 4 (2 ^ 32 - 1))
    (hlen : WordAt st.data.dmem (c.slot oo + 16#64) 8 vs.length)
    (hptr : WordAt st.data.dmem (c.slot oo + 8#64) 8 ptr.toNat)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 b) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHead c k iH s1 L st.data ptr b vs 0 st' ∨
      EndAt c k s1 L st.data (putRun s1.mem b vs) st') st := by
  obtain ⟨S0, S1, S2, cuts, hw, -, hS0m, hS0r, hS1m, hS1r, hbx, h14, h13, hbp, h15⟩ := W
  have hlenL : vs.length ≤ 2 ^ 28 := by unfold maxCells at hb; omega
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon1.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hok' : env.load 0 (oo + 8) 4 = BitVec.ofNat 64 (2 ^ 32 - 1) := E3.slot_load hok
  have hlen' : env.load 0 (oo + 24) 8 = BitVec.ofNat 64 vs.length := by
    have h := E3.slot_load (ex := []) (ro := []) (ret := 0) (o := oo + 16)
      (by rw [← slot_add' c oo 16]; exact hlen)
    rwa [show oo + 16 + 8 = oo + 24 by omega] at h
  have hptr' : env.load 0 (oo + 16) 8 = BitVec.ofNat 64 ptr.toNat := by
    have h := E3.slot_load (ex := []) (ro := []) (ret := 0) (o := oo + 8)
      (by rw [← slot_add' c oo 8]; exact hptr)
    rwa [show oo + 8 + 8 = oo + 16 by omega] at h
  have hcE := popErrC_eval hok'
  have hcZ := emptyC_eval hlen' (by omega)
  -- A leaf that wrote nothing: still the loop at `s1`, a step from `st` to itself.
  have quiet : ∀ {S : SState} (st' : MachineState), Match env S st'.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → On c s1 L st'.data ∧ Step c s1 s1 [] st.data st'.data ∧
        KeepsLocals c true st.data st'.data := fun st' hm' hmem hrsp ↦ by
    obtain ⟨hd, -, -, hon'⟩ := hon1.leaf_quiet hwf hm' hmem hrsp
    exact ⟨hon', Step.of_fixed hon1 (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim), fun p _ ↦ by rw [hd]⟩
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_, fun st' ⟨hm', ⟨hz, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', ⟨hz, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · have h' : (popErrC oo).eval env = true := hc
    rw [hcE] at h'
    exact absurd h' Bool.false_ne_true
  · have h' : (emptyC oo).eval env = true := hz
    rw [hcZ] at h'
    have h0 : vs.length = 0 := of_decide_eq_true h'
    obtain ⟨hon', hst', kl'⟩ := quiet st' hm' hS0m hS0r
    refine .done _ (.inr (.inl ⟨kl', .inl ⟨hpc', s1, hon', hst', ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩⟩))
    rw [List.eq_nil_of_length_eq_zero h0]; rfl
  · have h' : (emptyC oo).eval env = false := hz
    rw [hcZ] at h'
    have h0 : vs.length ≠ 0 := of_decide_eq_false h'
    obtain ⟨hon', hst', kl'⟩ := quiet st' hm' hS1m hS1r
    have hreg : ∀ x e, S2.reg x = some e → reg st'.data x = e.eval env :=
      fun x e hx ↦ hm'.regs x e hx
    refine .done _ (.inl ⟨hpc', by omega, s1, hon', hst', kl', rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
      ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hreg _ _ hbx]
      show env.load 0 (oo + 16) 8 = ptr
      rw [hptr', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [hreg _ _ h13]; rfl
    · rw [hreg _ _ h14]; exact len24_eval hlen' (by omega)
    · rw [hreg _ _ h15]; exact hr15
    · rw [hreg _ _ hbp]
      exact (eval_ptr (c.env_base_fixed st.data [] [] 0 (j := 2) rfl) 0).trans (BitVec.add_zero _)

/-! ## The end -/

/-- **`HintPost` from the loop's end**: the loop's end relative to `s1` at `m1`, which a step from
the entry `m` at `s` reached (the locals kept, the rest of `s`), and the model's `runHint` the
values' puts with `s1`'s run. -/
theorem endAt_lift {s : LS} {m : MachineData} {res : Except Fault (Mem GPow)} {st : MachineState}
    (hon : On c s L m) (hon1 : On c s1 L m1) (h1 : Step c s s1 [] m m1)
    (kl1 : KeepsLocals c true m m1) (hsame : Same s s1) (h : EndAt c k s1 L m1 res st)
    {hint : RHint} {sid : Nat} (hrun : runHint s.mem s.r hint sid = res.map (·, s1.r)) :
    HintPost c k s L hint sid m st := by
  rcases h with ⟨kl, ⟨hpc, s', hon', hstep, hres, hr, hks, hes, hrh, hhk⟩ | ⟨hpc, s', eb, f, hon',
    hstep, herr, hfresh, hres, hks, hes⟩⟩ | hstop
  · refine .inl ⟨kl1.trans kl, .inl ⟨hpc, s', hon', Step.trans hon hon1 h1 hstep, ?_,
      hks.trans hsame.1, hes.trans hsame.2.1, hrh.trans hsame.2.2.1, hhk.trans hsame.2.2.2⟩⟩
    rw [hrun, hres, hr]; rfl
  · refine .inl ⟨kl1.trans kl, .inr ⟨hpc, s', eb, f, hon', Step.trans hon hon1 h1 hstep, herr,
      hfresh, ?_, hks.trans hsame.1, hes.trans hsame.2.1⟩⟩
    rw [hrun, hres]; rfl
  · exact .inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, by rw [hrun, he]; rfl⟩))

#guard_axioms popped_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
