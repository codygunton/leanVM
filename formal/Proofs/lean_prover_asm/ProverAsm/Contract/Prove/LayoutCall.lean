module

public import ProverAsm.Contract.Prove.PublishCut
import ProverAsm.Heavy

/-!
# The state at `layout_of`'s call in `cpu::prove`

`layout_of` is inlined in `prove_execution`; its stretch starts at directive 69.

- `AtLayoutCall`: the state there: `LayoutOfFragPre`, the counts that the stretch reads (the program's length, the memory's, the rows'), and the program, the run and the lanes
  that they are read from;
- `ExecEntry.layoutCall`: it holds at 69, from `prove_execution`'s entry;
- **`layout_call`**: a call of `cpu::prove` on `start`'s program reaches it, for the run that `execute_once` gives, or ends in `Stp`.

Nothing here is on the state after the stretch (118) or imports it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock fieldOf EntryTypes)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headPre_of headRepr_run scratch_ret frame_in)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-- **At directive 69** of `prove_execution`, in the call of `cpu::prove` from `m0`, with `S` bytes of stack for the callee, the runtime at `σ`, the shared memory `H`:

- `rsi`, `r8`: the program and the public input are where the caller of `cpu::prove` put them, and `same`: with the same bytes;
- `pre`: what `layout_of`'s stretch takes;
- `progLen`, `memLen`, `rows`: the counts that it reads are those of the program and of the run `e`;
- `prog`, `exec`, `lanes`: the program, the run and the lanes `ks` in their blocks `bl`, `ebl`, `kbl`, all live, the run's each listed once;
- `state`: the shared memory's state. -/
structure AtLayoutCall [CallShape] [Host] {Block : Type} (rt : Runtime) (V : ExecVocab) (S : Nat) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (m0 : MachineData) (σ : RtState) (H : BitVec 64 → Prop) (d : MachineData) : Prop where
  rsi : reg d .rsi = reg m0 .rsi
  r8 : reg d .r8 = reg m0 .r8
  same : ∀ q, InRange (reg m0 .rsi) 216 q ∨ InRange (reg m0 .r8) 48 q → d.dmem.get? q = m0.dmem.get? q
  pre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d
  progLen : proveLayoutOfLoc.progLen d = program.decoded.prog.length
  memLen : proveLayoutOfLoc.memLen d = e.mem.len
  rows : ∀ i : Fin 6, (proveLayoutOfLoc.rows d)[i] = (ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace).getD i.val 0
  prog : callRepr.programAt d.dmem (reg d .rsi) program bl
  exec : (runRepr Block).execAt d.dmem (ProverAsm.Contract.Layout.execAt d) e ebl
  lanes : (runRepr Block).vecAt d.dmem (reg d .rcx) ks kbl
  wrap : NoWrap (ProverAsm.Contract.Layout.execAt d) 296 ∧ NoWrap (reg d .rcx) 24
  live : ∀ b ∈ bl ++ (ebl ++ kbl), b ∈ σ.live
  nodup : (ebl ++ kbl).Nodup
  state : V.Sh.At σ d.dmem H

end

public section

variable [Host] {Block : Type} {rt : Runtime} {V : ExecVocab} {tb : BitVec 64} {off S So Sc Sl : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ0 σ : RtState} {H0 H : BitVec 64 → Prop} {m0 mx d : MachineData}

/-- **The state at 69 from `prove_execution`'s entry.** -/
theorem ExecEntry.layoutCall [CallShape] (E : ExecEntry rt V tb off (Sl + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (ha : ExecutionArgs m0 mx) (hA : At69 mx d) (hn : (ebl ++ kbl).Nodup) :
    AtLayoutCall rt V Sl program bl e ks ebl kbl m0 σ H d := by
  obtain ⟨⟨hrt, -, hprog, hex, hvec, hlive, -, -, -, -, -, hobj⟩, -⟩ := id E.pre
  rw [List.append_assoc] at hlive
  have hex69 : ProverAsm.Contract.Layout.execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have rsi : reg d .rsi = reg mx .rsi := hA.args .rsi (by simp)
  have r8 : reg d .r8 = reg mx .r8 := hA.args .r8 (by simp)
  have rcx : reg d .rcx = reg mx .rcx := hA.args .rcx (by simp)
  -- a byte of the caller's is as at the entry
  have off_ : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], ∀ q, InRange o.1 o.2 q →
      d.dmem.get? q = mx.dmem.get? q := fun o ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact E.same69 hA ((hobj o ho).2.2 i hi).2
  have offB : ∀ b ∈ bl ++ (ebl ++ kbl), ∀ q, InRange b.1 b.2 q → d.dmem.get? q = mx.dmem.get? q := fun b hb q hq ↦ E.same69 hA (E.stack b (hlive b hb) q hq)
  obtain ⟨hr, hl⟩ := run_move hex hvec (fun q hq ↦ hq.elim (off_ (reg mx .rdx, 296) (by simp) q) (off_ (reg mx .rcx, 24) (by simp) q))
    fun b hb q hq ↦ offB b (List.mem_append_right _ hb) q hq
  have hp : callRepr.programAt d.dmem (reg mx .rsi) program bl := ProverAsm.Model.End.ProgramRepr.programAt_copy hprog
    (fun i hi ↦ off_ (reg mx .rsi, 216) (by simp) _ (inRange_offset hi)) fun b hb i hi ↦ offB b (List.mem_append_left _ hb) _ (inRange_offset hi)
  have hpa := progAt_of_programAt hp fun b hb ↦ (hrt.2.2.1.2.2 b (hlive b (List.mem_append_left _ hb))).2.1
  exact {
    rsi := rsi.trans ha.rsi
    r8 := r8.trans ha.r8
    same := fun q hq ↦ by
      refine Eq.trans ?_ (ha.same q hq)
      rw [← ha.rsi, ← ha.r8] at hq
      exact hq.elim (off_ (reg mx .rsi, 216) (by simp) q) (off_ (reg mx .r8, 48) (by simp) q)
    pre := E.at69 hA
    progLen := by
      show ProverAsm.Runtime.wordOf d.dmem (ProverAsm.Statement.Commit.off (reg d .rsi) 16) 8 = _
      rw [rsi, (ProverAsm.Bus.X64.wordAt_of_usizeAt hpa.2).2]
    memLen := by
      show ProverAsm.Runtime.wordOf d.dmem (ProverAsm.Statement.Commit.off (ProverAsm.Contract.Layout.execAt d) 24) 8 = _
      rw [hex69]
      exact ProverX64V3Clmul.Shim.ProveExec.memLen_word hr
    rows := fun i ↦ by
      show (Vector.ofFn fun t : Fin 6 ↦ ProverAsm.Runtime.wordOf d.dmem (ProverAsm.Contract.Layout.rowCountAt d t.val) 8)[i.val] = _
      rw [Vector.getElem_ofFn]
      show ProverAsm.Runtime.wordOf d.dmem (ProverAsm.Statement.Commit.off (ProverAsm.Contract.Layout.execAt d) (80 + 32 * i.val)) 8 = _
      rw [hex69]
      exact ProverX64V3Clmul.Shim.ProveExec.rows_word hr i.val i.isLt
    prog := by rw [rsi]; exact hp
    exec := by rw [hex69]; exact hr
    lanes := by rw [rcx]; exact hl
    wrap := by rw [hex69, rcx]; exact ⟨(hobj (reg mx .rdx, 296) (by simp)).2.1, (hobj (reg mx .rcx, 24) (by simp)).2.1⟩
    live := hlive
    nodup := hn
    state := E.state69 hA }

/-- **`cpu::prove` reaches `layout_of`'s stretch** (69), for a run with no unwritten reads, or the run ends in `Stp`. The premises are `publish_run`'s; `Sl` bytes of the stack are for
the callee. `once` is `execute_once`'s contract in this call. -/
theorem layout_call [CallShape] {k kx ke : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx)
    (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) {Stp : MachineState → Prop}
    (once : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hu : e.unconstrainedReads = []) (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32)
    (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30) (hdk : NativeRustcX64.DfKept) (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc)
    (hSl : Sl + hF.P + 8 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ (st.pc = Host.addrOf (ke + 69) ∧ ∃ P ≥ e.mem.pages, ∃ ebl kbl σ H,
        AtLayoutCall rt (publishVocab tb off σ0 m0 m0.dmem).topoed Sl program bl (withPages e P) ks ebl kbl m0 σ H st.data))
      ⟨m0, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  (publish_run hp hpx hpe h once hpl hml hrl hdk hmc hSo (by omega) hS).bind fun st hst ↦ hst.elim (fun hst ↦ .done _ (.inl hst))
    fun ⟨P, ebl, kbl, _, _, hP, A, h69⟩ ↦ (h69 hu).mono fun _ ⟨hpc, _, σ1, H1, ha, hA, E⟩ ↦
      .inr ⟨hpc, P, hP, ebl, kbl, σ1, H1, (E.mono hSl).layoutCall ha hA A.nodup⟩

end

#guard_axioms ExecEntry.layoutCall
#guard_axioms layout_call

end ProverAsm.Contract.Prove.EntryImage
