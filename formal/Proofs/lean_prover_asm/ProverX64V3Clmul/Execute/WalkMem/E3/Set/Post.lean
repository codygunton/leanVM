module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Calls

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): after the store

At `.LBB484_618` (3703), the cell `a` written with `k` (`SetSt`, `a < used`), CL `1` if it was
linked: `wPost` goes to `Mem::spread`'s call (6722, `set_spread`) when it was, else to the bump
(3709). The leaf to `Mem::grow` (6734, `used ≤ a`) is excluded: the store left `a` covered.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverAsm.Model.Execute (Op maxCells runOp)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {o : Nat} {kv : E}

/-- **After the store** (3703): `SetSt` with the cell `a` covered, CL's test against `1` the
store's `linked` flag `b`, R12 and R13 the cell's page and its index in it. `b`: `Mem::spread`
(`set_spread`), its error the error exit; else, or after the spread, the bump (3709), `BumpSt`
with the `Mem` `put` gives (`if b then spread else` the stored one); or a stop. -/
theorem set_post (hpl : Placed ExecuteMem.code k) (hsp : MemSpreadSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {m0 m : MachineData} {a : Nat} {s' : LS}
    (h : SetSt c s L m0 a kv s' m) (hlt : a < s'.mem.used) {b : Bool}
    (hlk : CmpOp.apply .eq .W8 (reg m .rcx) (BitVec.ofNat 64 1) = b)
    (h12 : reg m .r12 = BitVec.ofNat 64 (a / pageCells))
    (h13 : reg m .r13 = BitVec.ofNat 64 (a % pageCells)) {R : MachineState → Prop}
    (herr : ∀ st, OpErr c k s L (.set o kv) m0 st → R st) (hstop : ∀ st, FailStop ((∃ f, runOp c.plan s.ks s.mem s.r (.set o kv) = .error f) ∧ c.Wide) st → R st)
    (hrun : b = true → (∃ e, s'.mem.spread a kv = .error e) →
      ∃ e, runOp c.plan s.ks s.mem s.r (.set o kv) = .error e ∧ 0 = SegWalk.faultTag e)
    (hok : ∀ (st : MachineState) (s2 : LS), st.pc = Host.addrOf (k + 3709) →
      BumpSt c s L m0 a kv s2 st.data →
      (if b then s'.mem.spread a kv else .ok s'.mem) = .ok s2.mem →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3703)⟩ := by
  have hwf : (c.env m [] [] 0).WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env m [] [] 0) sNone m :=
    h.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb2 : (c.env m [] [] 0).regions[2]? = some (c.ma, memBytes) := rfl
  -- CL's test, as the walk reads it.
  have hcl : (SBool.cmp .eq .W8 (.reg .rcx) (.lit 1)).eval (c.env m [] [] 0) = b := hlk
  -- What the leaves keep.
  have leaf : ∀ S ∈ [wPost.S0, wPost.S1], ∀ st1 : MachineState,
      Match (c.env m [] [] 0) S st1.data →
      SetSt c s L m0 a kv s' st1.data ∧ reg st1.data .rsi = c.ma ∧
        reg st1.data .r12 = BitVec.ofNat 64 (a / pageCells) ∧
        reg st1.data .r13 = BitVec.ofNat 64 (a % pageCells) := by
    intro S hS st1 hm1
    obtain ⟨hmem, hrsp, hrsi, h15, hbx, hbp, h14, h12', h13', -⟩ := post_leaf S hS
    refine ⟨h.noWrite hwf hm1 hmem hrsp h15 hbx hbp h14, ?_, (hm1.regs .r12 _ h12').trans h12,
      (hm1.regs .r13 _ h13').trans h13⟩
    show st1.data.regs.get64 .rsi = _
    rw [hm1.regs .rsi _ hrsi]
    simpa using eval_ptr hb2 0
  refine walk_then hpl wPost hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      trivial⟩
  · -- Linked: `Mem::spread`.
    have hb : b = true := hcl.symm.trans hc.1
    obtain ⟨hS1, hrsi, h121, h131⟩ := leaf _ (by simp) st1 hm1
    obtain ⟨d1, pc1⟩ := st1
    dsimp only at hpc1 hS1 hrsi h121 h131
    subst hpc1
    exact (set_spread hpl hsp hbaby ⟨hS1, hrsi, h121, h131⟩ hlt herr hstop (hrun hb)
      fun st s2 hpc hB hx ↦ hok st s2 hpc hB (by rw [hb]; exact hx))
  · -- `used ≤ a`: excluded.
    exfalso
    have hu64 : s'.mem.used < 2 ^ 64 := by
      have := E1.wordAt_lt h.on.held.mem.mem.used; simpa using this
    have hg := grow_eval (env := c.env m [] [] 0) (t := .reg .r15)
      (mem_load (ex := []) (ro := []) (ret := 0) (o := 736) h.on.held.mem.mem.used) h.r15 hu64
      (by have := h.lt; unfold maxCells at this; omega)
    have h1 := hg.symm.trans hc.1
    simp only [decide_eq_true_eq] at h1
    omega
  · -- Not linked: the bump.
    have hb : b = false := hcl.symm.trans hc.2.1
    obtain ⟨hS1, -, h121, h131⟩ := leaf _ (by simp) st1 hm1
    exact hok st1 s' hpc1 ⟨hS1, hlt, h121, h131⟩ (by rw [hb]; rfl)

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
