module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreErrCopyStep
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOk

/-!
# `Mem::spread` (x86-64): a store that fails

- `err_end_step`: from the error's end (`253`, `AtErrEnd`), `wErrEnd` pops the pushed registers:
  `ret` when the stack has no block, else the tail call of `free` of the stack's block (`fin_tail`):
  the contract's end of an error;
- `store_err`: `StoreErr`, from a cell of a pass `p` whose store fails: covered (`ensure_step`),
  looked up (`look_step`, the store excluded), `Mem::conflict` (`conf_step`), the error to the
  result and the moved `Vec` freed (`err_copy_step`), then `err_end_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (errBytes NewErrAt)
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {c : SCtx} {k : Nat}

/-- **The error's end**: from `253`, the contract's end of an error, or a stop. -/
theorem err_end_step {B : DataMem → BitVec 64 → Prop} (hP : c.Pre) (hp : Placed code k) (hfree : FreeSpec c.rt c.S) (e : Fault)
    {st : MachineState} (h : AtErrEnd c k st) : Eventually (step1 Host.exe) (Post B c (.error e)) st := by
  obtain ⟨hpc, s, th, todo, eb, I, hregs, hstk, hsaved, hebM, f, pc, hnew, hpcw, hf0⟩ := h
  have hgot : "free" ∈ runtimeSyms := by decide
  let env := senv c.F c.ma c.vp st.data [(gotAddr "free", 8)] [3] (fun _ ↦ 0)
  have hwf : env.WFRo := senv_wf (I.base hP) (fun e he ↦ by
      rw [List.mem_singleton.mp he]; exact I.off_got hP hgot) fun i hi hro ↦ by
    rcases i with _ | i
    · exact absurd (List.mem_singleton_self 3) hro
    · simp at hi
  have hm : Match env freeS st.data := match_body (sizes := [8]) ⟨rfl, trivial⟩ trivial hregs.1
    hregs.2.1 hregs.2.2 ⟨senv_base (r := 0) rfl, trivial⟩ trivial
  have hcapv : (Sym.load 0 32 8).eval env = th.cap := eval_load8 hstk.1.1.1
  -- The error's result, at a later memory agreeing on `out`.
  have hret : ∀ (hm' : MemHdrs) (m' : MachineData), (∀ q, InRange c.out errBytes q →
      m'.dmem.get? q = st.data.dmem.get? q) → (∀ b ∈ eb, b ∉ hm'.blocks s.x) →
      ∃ f pc, NewErrAt m'.dmem c.out f pc eb ∧ WordAt c.m0.dmem (c.ma + 764#64) 4 pc ∧
        (∀ i < 4, f i = some 0) ∧ ∀ b ∈ eb, b ∉ hm'.blocks s.x := fun hm' m' hag hM ↦
    ⟨f, pc, NewErrAt.of_copy hnew fun i hi ↦ hag _ (SegWalk.inRange_of_lt _ hi), hpcw, hf0, hM⟩
  obtain ⟨hp0, hrsp0, hrdi0, hmem0⟩ := wErrEnd_S0
  obtain ⟨hp1, hrsp1, hmem1⟩ := wErrEnd_S1
  refine walk_then hp wErrEnd_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, trivial⟩
  · -- The stack's block: the tail call of `free`.
    have hc : (SBool.not (.cmp .eq .W64 (.load 0 32 8) (.lit 0))).eval env = true := hc.1
    have hc' : (SBool.cmp .eq .W64 (.load 0 32 8) (.lit 0)).eval env = false := by
      simpa only [SBool.eval, Bool.not_eq_true'] using hc
    have hc : th.cap ≠ 0 := by
      rw [eval_eq_lit, hcapv] at hc'
      simpa using hc'
    have hblk : th.block 4 = [(th.ptr, 4 * th.cap.toNat)] := VecHdr.block_of_ne hc
    have hd : st2.data.dmem = st.data.dmem := hm2.dmem_eq_ro hwf hmem0
    have I2 : SInv c s (th.block 4 ++ eb) st2.data := I.of_same hP hd hm2.df
    have hsaved2 : Saved0 c st2.data.dmem := hd ▸ hsaved
    have hrdi : reg st2.data .rdi = th.ptr := (hm2.regs .rdi _ hrdi0).trans (eval_load8 hstk.2)
    have hrsp : rspOf st2.data = rspOf c.m0 := by
      show st2.data.regs.get64 .rsp = _
      rw [leaf_ptr hm2 hrsp0]
      show c.F + BitVec.ofInt 64 352 = _
      rw [show BitVec.ofInt 64 352 = BitVec.ofNat 64 (352 + 0) from rfl, c.F_add]
      exact BitVec.add_zero _
    have hpc' : st2.pc = Kraken.label! "free" :=
      hpc2.trans (got_pc (senv_base (r := 0) rfl) ((I.step.frame.2.2.2.2.2).1.1 _ hgot).1)
    have hb2 : (reg st2.data .rdi, 4 * th.cap.toNat) ∈ th.block 4 ++ eb := by
      rw [hblk, hrdi]; exact List.mem_cons_self
    refine (fin_tail hP hfree I2 hpc' hrsp (pops_saved hm2 rfl hsaved hp0) hsaved2 hb2
      (ret := fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem c.out f pc eb ∧ WordAt c.m0.dmem (c.ma + 764#64) 4 pc ∧
        (∀ i < 4, f i = some 0) ∧ ∀ b ∈ eb, b ∉ hm'.blocks s.x)
      fun m' hag ↦ hret s.hm m' (fun q hq ↦ by rw [hag q hq, hd]) hebM).mono fun st3 h3 ↦ .inl ?_
    rw [hblk, hrdi, List.cons_append, List.erase_cons_head] at h3
    exact ⟨h3.1, h3.2.1, s.x, eb, I.g, h3.2.2⟩
  · -- No block: `ret`.
    have hc : (SBool.not (.cmp .eq .W64 (.load 0 32 8) (.lit 0))).eval env = false := hc.1
    have hc' : (SBool.cmp .eq .W64 (.load 0 32 8) (.lit 0)).eval env = true := by
      simpa only [SBool.eval, Bool.not_eq_false'] using hc
    have hc : th.cap = 0 := by
      rw [eval_eq_lit, hcapv] at hc'
      simpa using hc'
    have hblk : th.block 4 = [] := VecHdr.block_of_eq hc
    have hd : st2.data.dmem = st.data.dmem := hm2.dmem_eq_ro hwf hmem1
    have I2 : SInv c s eb st2.data := by
      have := I.of_same hP hd hm2.df
      rwa [hblk, List.nil_append] at this
    refine .done _ (.inl ⟨hpc2.trans (load_ret_entry hP rfl hsaved), ?_, s.x, eb, I.g,
      I2.post (pops_saved hm2 rfl hsaved hp1) (hret s.hm st2.data (fun q _ ↦ by rw [hd]) hebM)⟩)
    show st2.data.regs.get64 .rsp = _
    rw [leaf_ptr hm2 hrsp1]
    show c.F + BitVec.ofInt 64 360 = _
    rw [show BitVec.ofInt 64 360 = BitVec.ofNat 64 (352 + 8) from rfl, c.F_add]

omit [Host] in
/-- **The store, when it fails**: the cell written with another word. -/
theorem store_err_eq {x : Mem GPow} {p : Nat} {v : LeanVM.Parameters.E} {e : Fault}
    (h : x.store p v = .error e) :
    ((x.ensure p).cells p).state = .written ∧ ((x.ensure p).cells p).word ≠ v := by
  unfold Mem.store at h
  simp only at h
  by_cases hn : ((x.ensure p).cells p).state = .written ∧ ((x.ensure p).cells p).word ≠ v
  · exact hn
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at h
    cases h

/-- **A store that fails.** -/
theorem store_err {B : DataMem → BitVec 64 → Prop} (hB : Framed B) (hP : c.Pre) (hp : Placed code k) (hg : MemGrowSpec c.rt c.S)
    (hconf : MemConflictSpecOf B c.rt c.S) (hfree : FreeSpec c.rt c.S) : StoreErr c k (Post B c) := by
  intro x todo p ps e st hs h
  have hc := store_err_eq hs
  have hstop : ∀ r st', AllocAbort st' → Eventually (step1 Host.exe) (Post B c r) st' :=
    fun _ st' h' ↦ .done _ (.inr h')
  refine (ensure_step hP hp hg x todo p ps st h).bind fun st1 h1 ↦ h1.elim (fun h1 ↦ ?_) (hstop _ st1)
  have hlt : p < (x.ensure p).used := by rw [Mem.used_ensure]; omega
  refine look_step hP hp _ todo p ps st1 h1 hlt (fun st2 h2 _ _ ↦ ?_)
    fun _ hnc _ ↦ absurd hc hnc
  refine (conf_step hB hP hconf h2 hlt).bind fun st3 h3 ↦ h3.elim (fun h3 ↦ ?_) fun h3 ↦ .done _ (.inr (h3.imp fun h ↦ ⟨⟨_, rfl⟩, h⟩))
  exact (err_copy_step hP hp hfree h3).bind fun st4 h4 ↦
    h4.elim (err_end_step hP hp hfree e) (hstop _ st4)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
