module

public import ProverAsm.Bus.X64.Balance.Runs.CapSyms
public import ProverAsm.Bus.X64.Balance.Runs.Keep
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The captures of the leaves' job in `leaf::prove_balance` (directives 2431 to 2457)

The tasks are collected, and the code writes what the job reads: the table of the nine buffers' addresses at `1136`, the four captures at `272`, and the environment's word at `2080`. `AtCollected` is the state where the two ways
of the collection meet (no task, or some), `captures_step` goes from it to the dispatch's start (`AtTasks`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile

@[expose] public section

/-- **The tasks are collected** (directive 2431) in the `Vec` at `848`; R12 is their number. -/
structure AtCollected [Kraken.Labels] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  base : Base c F s sp σ' lines (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) m
  blocks : BlocksOk c s B m
  levels : LevelsOk c V (levels0 c.a s) m
  groups : GroupsOk c G (shapesM c.a s) (groupsM c.a s) m
  tasks : TasksOk c ts (tasksM c.a s) m
  r12 : (reg m .r12).toNat = (tasksM c.a s).length

end

public section

/-- **A `Vec` of tasks**, over a step that leaves its words and its block. -/
theorem TasksOk.keep {c : Call} {ts : BitVec 64 × Nat} {xs : List (Nat × Nat × Nat)} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {m m' : MachineData} (h : TasksOk c ts xs m) (hs : Stay c L bs m m')
    (hc : clear L 848 24 = true) (ho : ∀ b ∈ vb 24 ts, b ∈ bs) : TasksOk c ts xs m' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hle := h1.le
  have he : Eqs m.dmem m'.dmem ts.1 (24 * ts.2) := hs.held (held_vb ho (Nat.le_refl _))
  refine ⟨h1.keep (hs.eqs hc (by omega)), h2, fun i hi ↦ ?_⟩
  obtain ⟨a1, a2, a3⟩ := h3 i hi
  exact ⟨(he.sub (by omega)).usize a1, (he.sub (by omega)).usize a2, (he.sub (by omega)).usize a3⟩

section
variable [Host] {k : Nat} {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState}

/-- **From the collected tasks to the start of the dispatch** (directives 2431 to 2457). Nothing is called. -/
theorem captures_step (hp : Placed balanceCode k) (hS : 2464 ≤ c.S) (hE : AtEntry c) (h : AtCollected c F B V G ts s sp σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 2431)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2457) ∧ AtTasks c F B V G ts s sp σ' lines st'.data) st := by
  let g : Nat → BitVec 64 := fun i ↦ if i = 17 then rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) else if i = 27 then reg st.data .r12 else V ((i - 18) / 3) ((i - 18) % 3)
  have gV : ∀ κ < 3, ∀ l < 3, g (18 + (3 * κ + l)) = V κ l := fun κ hκ l hl ↦ by
    show (if _ then _ else if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show (18 + (3 * κ + l) - 18) / 3 = κ by omega, show (18 + (3 * κ + l) - 18) % 3 = l by omega]
  have oA : OneRegion capA 2456 64 := one_of (by decide +kernel)
  have oB : OneRegion capB 2456 64 := one_of (by decide +kernel)
  have hH : Here k c g capA st := by
    refine ⟨hpc, fun p hp' ↦ ?_, fun w hw ↦ ?_⟩
    · have hp' : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.r12, .var 27)] := hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine h.base.body.call.rsp.trans ((ptr_slot oA rfl 0).trans ?_).symm
        simp [slot]
      · simp only [Sym.eval]
        rfl
    · obtain ⟨κ, hκ, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
      have hκ := List.mem_range.mp hκ
      have hl := List.mem_range.mp hl
      obtain ⟨⟨-, -, hu, -⟩, -⟩ := (h.levels κ hκ l hl).1
      rw [bf_off] at hu
      have e : (Sym.var (18 + (3 * κ + l))).eval (capA.envAt k g st.data) = V κ l := by
        simp only [Sym.eval]
        exact gV κ hκ l hl
      show WordAt st.data.dmem (bf c.m0 (levOff κ + 24 * l + 8)) 8 ((Sym.var (18 + (3 * κ + l))).eval (capA.envAt k g st.data)).toNat
      rw [e]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  have hw := cap_walk
  split at hw
  swap
  · cases hw
  rename_i lv hw'
  have hlv := List.all_eq_true.mp hw
  refine hH.walk hE h.base.body hS hp hw' oA rfl (allOf_of_forall fun lf hlf ↦ ?_) (.refl st) (allOf_of_forall fun lf hlf st2 hl _ ↦ ?_)
  · have := hlv lf hlf
    simp only [capLf, edgeTo, Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1.1.1.1]
    trivial
  have := hlv lf hlf
  simp only [capLf, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨h1, h4⟩, h5⟩ := this
  have hB : Here k c g capB st2 := Here.edge oA oB rfl (by decide) (fun _ _ ↦ rfl) hl h1
  obtain ⟨b1, b2, b3⟩ := h.base.body.leaf hE hS oA rfl hl (o := 8) (δ := 0) h4 rfl h5 (by decide)
  have hs : Stay c (frOf capLim) _ st.data st2.data := ⟨b2, h.base.body.same_off hE b3⟩
  have hin := h.base.body.inputs_same hE b1
  have word : ∀ (o o' : Nat), Whir.Rec.Kit.fw o (.ptr 0 (o' + 8 : Nat)) ∈ capB.words → FW c st2.data o (bf c.m0 o').toNat := fun o o' hm ↦ by
    have := hB.words _ hm
    rw [show ((Whir.Rec.Kit.fw o (.ptr 0 (o' + 8 : Nat))).v.eval (capB.envAt k g st2.data)) = slot c.m0 2456 o' from ptr_slot oB rfl o'] at this
    exact this
  refine .done _ ⟨hB.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, fun κ hκ l hl ↦ ?_⟩
  · exact h.base.keep hE b1 ⟨hs.fr, hs.own.sub fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)⟩ (by decide)
  · exact h.blocks.keep hE hs hin (fun b hx ↦ by simp only [List.mem_cons, List.mem_append]; tauto) (by decide)
  · exact h.levels.keep hs (fun b hx ↦ by simp only [List.mem_cons, List.mem_append]; tauto) (by decide)
  · exact h.groups.keep hs (fun b hx ↦ by simp only [List.mem_cons, List.mem_append]; tauto) (by decide)
  · exact h.tasks.keep hs (by decide) fun b hx ↦ by simp only [List.mem_cons, List.mem_append]; tauto
  · have : reg st2.data .r12 = reg st.data .r12 := by
      refine (hB.regs (.r12, .var 27) (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
      simp only [Sym.eval]
      rfl
    rw [this]
    exact h.r12
  · exact word 2080 272 (by decide)
  · exact word 272 848 (by decide)
  · exact word 280 816 (by decide)
  · exact word 288 872 (by decide)
  · exact word 296 1136 (by decide)
  · have hm : Whir.Rec.Kit.fw (1136 + 24 * κ + 8 * l) (capV (18 + (3 * κ + l))) ∈ capB.words :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨κ, List.mem_range.mpr hκ, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩⟩)
    have h1 := hB.words _ hm
    have e : (capV (18 + (3 * κ + l))).eval (capB.envAt k g st2.data) = V κ l := capV_eval.trans (gV κ hκ l hl)
    have h2 : WordAt st2.data.dmem (bf c.m0 (1136 + 24 * κ + 8 * l)) 8 ((capV (18 + (3 * κ + l))).eval (capB.envAt k g st2.data)).toNat := h1
    rw [e] at h2
    exact h2

#guard_axioms captures_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
