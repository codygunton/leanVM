module

public import ProverAsm.Contract.Prove.BuildCaller
public import ProverAsm.Contract.Prove.PublishPool
public import ProverAsm.Contract.Prove.PublishShared
public import ProverAsm.Contract.Prove.RunArgs
public import ProverX64V3Clmul.Shim.ProveExec.RunRepr
import ProverAsm.Heavy

/-!
# `prove_execution` from its entry to `layout_of`'s stretch, with the shared memory

`ExecEntry`: what `cpu::prove`'s run has at `prove_execution`'s entry, at the runtime itself. From it, for the state at directive 69 (`At69`):

- `ExecEntry.at69`: `layout_of`'s stretch starts from it (`LayoutOfFragPre`);
- `ExecEntry.state69`: the shared memory's state holds there.

Nothing here is on the state after the stretch.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks GPowTablesAt)
open ProverAsm.Model.End (HeapBlock fieldOf EntryTypes)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headPre_of headRepr_run scratch_ret frame_in)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-- **The names of `execute_with`'s contract in `cpu::prove`'s run from `ms`**, the pool's `WORKER_ID` at its place: the ready state, a built `TABLES` as in `w`. -/
def publishVocab [Kraken.Labels] (tb : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w : DataMem) : ExecVocab :=
  ((readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σs ms).tabled w).whole

/-- **`prove_execution`'s entry** at `mx` in the run of `cpu::prove`, with `S` bytes of stack: the runtime at `σ`, the shared memory `H`, the run `e` and the lanes `ks` in the
blocks `ebl` and `kbl`, the program's blocks `bl`. -/
structure ExecEntry [CallShape] [Kraken.Labels] {Block : Type} (rt : Runtime) (V : ExecVocab) (tb : BitVec 64) (off S : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat)
    (σ : RtState) (H : BitVec 64 → Prop) (mx : MachineData) : Prop where
  pre : ProveExecutionFreedPre callRepr (runRepr Block) rt S σ x program bl e ks ebl kbl ρ mx
  shared : SharedAt V S σ H [(reg mx .rdi, 296), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)] mx
  apart : ∀ b ∈ bl ++ (ebl ++ kbl), ¬ Meets H b
  image : ImageHere proveImage S σ tb off mx
  objs : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], ∀ q, InRange o.1 o.2 q →
    ¬ InRegions (imageRegions proveImage tb) q
  stack : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx S q
  align : (rspOf mx).toNat % 16 = 8
  caller : BuildCaller bl (ebl ++ kbl) mx
  result : ∀ q, InRange (reg mx .rsi) 216 q → ¬ InRange (reg mx .rdi) 296 q
  input : ∀ q, InRange (reg mx .rsi) 216 q ∨ InRange (reg mx .r8) 48 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  inputGot : GotApart (reg mx .r8) 48
  inputOff : ∀ q, InRange (reg mx .r8) 48 q → ¬ InRange (reg mx .rsi) 216 q ∧ ¬ InRange (reg mx .rdi) 296 q ∧ ¬ InRange (reg mx .rdx) 296 q
  progLe : program.decoded.prog.length.log2 ≤ 31
  memLe : e.mem.len.log2 ≤ 32
  rowsLe : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30

end

public section

/-! ## The stack, in numbers -/

theorem callStack_sub {m : MachineData} {n S : Nat} {q : BitVec 64} (h0 : S ≤ (rspOf m).toNat) (h1 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (h : n ≤ S)
    (hq : InRange (rspOf m - BitVec.ofNat 64 n) n q) : scratchRet m S q := by
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num (Fragment.sub_toNat (by omega)) (by omega)] at hq
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h0 h1]
  omega

theorem callStack_below {m m1 : MachineData} {A F n S : Nat} {q : BitVec 64} (h0 : S ≤ (rspOf m).toNat) (h1 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hr : (rspOf m1).toNat = (rspOf m).toNat - F) (h : A + F ≤ S) (hn : n ≤ F + 8) (hq : InRange (rspOf m1 - BitVec.ofNat 64 A) (A + n) q) : scratchRet m S q := by
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num (Fragment.sub_toNat (by omega)) (by omega)] at hq
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h0 h1]
  omega

theorem callStack_frame {m : MachineData} {A n : Nat} {q : BitVec 64} (h0 : A ≤ (rspOf m).toNat) (h1 : (rspOf m).toNat + n ≤ 2 ^ 64) (hq : InRange (rspOf m) n q) :
    InRange (rspOf m - BitVec.ofNat 64 A) (A + n) q := by
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num rfl h1] at hq
  rw [ProverX64V3Clmul.KeccakGkr.inRange_num (Fragment.sub_toNat h0) (by omega)]
  omega

section
variable [Host] {Block : Type} {rt : Runtime} {V : ExecVocab} {tb : BitVec 64} {off S S' : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ σ1 : RtState} {H : BitVec 64 → Prop} {mx d m1 : MachineData}

/-- The entry with less stack. -/
theorem ExecEntry.mono [CallShape] (E : ExecEntry rt V tb off S x program bl e ks ebl kbl ρ σ H mx) (h : S' ≤ S) : ExecEntry rt V tb off S' x program bl e ks ebl kbl ρ σ H mx := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩ := id E.pre
  have hs : ∀ {q}, scratchRet mx S' q → scratchRet mx S q := fun hq ↦ ProverX64V3Clmul.Runtime.scratchRet_mono h1.1 h hq
  exact { E with
    pre := ⟨⟨ProverX64V3Clmul.KeccakGkr.RtPre.mono h1 h, h2, h3, h4, h5, h6, fun b hb i hi hq ↦ h7 b hb i hi (hs hq), h8, h9, h10, h11,
      fun o ho ↦ ⟨(h12 o ho).1, (h12 o ho).2.1, fun i hi ↦ ⟨((h12 o ho).2.2 i hi).1, fun hq ↦ ((h12 o ho).2.2 i hi).2 (hs hq)⟩⟩⟩, h13⟩
    shared := ⟨E.shared.1, fun p hp ↦ ⟨fun hq ↦ (E.shared.2 p hp).1 (hs hq), (E.shared.2 p hp).2⟩⟩
    image := { E.image with stk := fun q hq ↦ E.image.stk q (hs hq) }
    stack := fun b hb q hq hx ↦ E.stack b hb q hq (hs hx) }

/-- **`LayoutPre`** at the entry. -/
theorem ExecEntry.layoutPre [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) : LayoutPre (S + hF.P + 8) σ mx := by
  obtain ⟨⟨hrt, -, hprog, hex, -, hlive, -, -, -, -, -, hobj⟩, -⟩ := id E.pre
  obtain ⟨p1, p2, p3⟩ := hobj (reg mx .rsi, 216) (by simp)
  obtain ⟨-, r2, -⟩ := hobj (reg mx .rdi, 296) (by simp)
  obtain ⟨-, x2, -⟩ := hobj (reg mx .rdx, 296) (by simp)
  have hP : hF.P = 2936 := rfl
  have h0 := hrt.1.1
  have h1 := hrt.1.2.1
  have add : ∀ i, Statement.Commit.off (Statement.Commit.off (reg mx .rsi) 16) i = reg mx .rsi + BitVec.ofNat 64 (16 + i) := fun i ↦ ProverAsm.Runtime.add_ofNat_add _ _ _
  have sub : ∀ q, InRange (Statement.Commit.off (reg mx .rsi) 16) 8 q → InRange (reg mx .rsi) 216 q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    rw [show Statement.Commit.off (reg mx .rsi) 16 + BitVec.ofNat 64 i = _ from add i]
    exact inRange_offset (by omega)
  have nw : NoWrap (Statement.Commit.off (reg mx .rsi) 16) 8 := by
    unfold NoWrap at p2 ⊢
    dsimp only at p2
    rw [Statement.Commit.off, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  have hnw : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦
    (hrt.2.2.1.2.2 b (hlive b (by simp [hb]))).2.1
  have hsz := ProverX64V3Clmul.Shim.ProveExec.layoutPre_sizes hex E.memLe E.rowsLe
  have hsp := Fragment.sub_toNat (x := rspOf mx) (n := hF.P + 8) (by omega)
  exact {
    align := E.align
    live := fun b hb ↦ by
      obtain ⟨-, b1, -, -, b2, -⟩ := hrt.2.2.1.2.2 b hb
      refine Fragment.apart_of_disjoint b2 (by decide) b1 (by unfold NoWrap; omega) fun q hq hx ↦ E.stack b hb q hq (callStack_sub h0 h1 (by omega) hx)
    map := fun i hi ↦ by
      rw [show Statement.Commit.off (reg mx .rsi) 16 + BitVec.ofNat 64 i = _ from add i]
      exact p1 _ (by dsimp only; omega)
    noWrap := nw
    off_ := fun i hi ↦ by
      rw [add i]
      exact p3 _ (by dsimp only; omega)
    got := fun l hl i hi hx ↦ E.caller.got l hl i hi (sub _ hx)
    res := Fragment.apart_of_disjoint (by decide) (by decide) nw r2 fun q hq ↦ E.result q (sub q hq)
    exec := Fragment.apart_of_disjoint (by decide) (by decide) nw x2 fun q hq hx ↦ Fragment.not_apart p2 x2 (sub q hq) hx E.caller.exec
    progLe := by
      rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt (progAt_of_programAt hprog hnw).2).2]
      exact E.progLe
    memLe := hsz.1
    rowsLe := hsz.2 }

/-- A byte that is not on the call's stack is as at the entry, at 69. -/
theorem ExecEntry.same69 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d) {q : BitVec 64}
    (hs : ¬ scratchRet mx (S + hF.P + 8) q) : d.dmem.get? q = mx.dmem.get? q := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) E.pre
  exact hA.same q fun hx ↦ hs (scratch_ret (frame_in hh.run hx))

/-- **`layout_of`'s stretch starts from the state at 69.** -/
theorem ExecEntry.at69 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d) :
    LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) E.pre
  exact hA.layoutPre hh E.layoutPre

/-- **The shared memory's state at 69.** -/
theorem ExecEntry.state69 [CallShape] (E : ExecEntry rt V tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (hA : At69 mx d) : V.Sh.At σ d.dmem H :=
  V.Sh.step E.shared.1 ⟨rfl, rfl⟩ (E.at69 hA).2.2.2.1.2.2.1 (fun p hp ↦ E.same69 hA (E.shared.2 p (.inl hp)).1) (fun p hp ↦ (V.Sh.off E.shared.1 p hp).2.1)
    (fun _ hb _ ↦ hb) fun _ hb ↦ .inl hb

end

section
variable [Kraken.Labels] {Block : Type} {rt : Runtime} {σ : RtState} {ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ea v : BitVec 64}
  {d d' : DataMem}

omit [Kraken.Labels] in
/-- **The run and the lanes in another memory** with the same bytes of their objects and blocks. -/
theorem run_move (he : (runRepr Block).execAt d ea e ebl) (hv : (runRepr Block).vecAt d v ks kbl) (h1 : ∀ q, InRange ea 296 q ∨ InRange v 24 q → d'.get? q = d.get? q)
    (h2 : ∀ b ∈ ebl ++ kbl, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) : (runRepr Block).execAt d' ea e ebl ∧ (runRepr Block).vecAt d' v ks kbl := by
  refine ⟨(runRepr Block).execAt_move he (fun i hi ↦ h1 _ (.inl (inRange_offset hi))) fun b hb i hi ↦ h2 b (List.mem_append_left _ hb) _ (inRange_offset hi), ?_⟩
  obtain ⟨w1, w2, w3, w4⟩ := id hv
  have hf : ∀ k < 3, fieldOf d' v k = fieldOf d v k := fun k hk ↦ Moved.word fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact h1 _ (.inr (inRange_offset (by omega)))
  unfold ExecRepr.vecAt
  rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
  refine ⟨w1, w2, (runRepr Block).lanesAt_frame w3 fun i hi ↦ ?_, w4⟩
  refine h2 (BitVec.ofNat 64 (fieldOf d v 1), 200 * fieldOf d v 0) (List.mem_append_right _ ?_) _ (inRange_offset (show i < 200 * fieldOf d v 0 by omega))
  rw [w4]
  unfold ProverAsm.Model.End.vecBlock
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact List.mem_singleton_self _

end

end

#guard_axioms ExecEntry.at69
#guard_axioms ExecEntry.state69
#guard_axioms run_move

end ProverAsm.Contract.Prove.EntryImage
