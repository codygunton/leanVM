module

public import ProverAsm.Bus.X64.Balance.Runs.Captures
public import ProverAsm.Bus.X64.Balance.Runs.TaskStart
public import ProverAsm.Bus.X64.Balance.Runs.TaskFacts
public import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The tasks of the leaves' dispatch in `leaf::prove_balance` (directives 2280 to 2457)

`tasks_step`: from the groups (`AtGroups`) to the start of the dispatch (`AtTasks`), or a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile

public section

variable [Host] {k : Nat} {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {m m' : MachineData}

/-- The blocks that are held when the tasks' loop starts. -/
@[expose] def own5 (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (s : BusState) : List (BitVec 64 × Nat) :=
  c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s))

/-- **What the tasks' loop has all along**, from the groups. -/
theorem loopCtx_of {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtGroups c F B V G s sp σ' lines m) :
    LoopCtx k S0 c (shapesM c.a s) (groupsM c.a s) (tasksM c.a s) (own5 c F B V G s) (G.shapes.1, 16 * G.shapes.2) (G.buf.1, 24 * G.buf.2) s0 := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hpos := shapesM_pos (a := c.a) (s := s) hE.call.honest
  have hlen := groupsM_length (a := c.a) (s := s)
  have hcap := h.groups.shapes.1
  have hcap' := h.groups.groups.1.le
  have e1 : vb 16 G.shapes = [(G.shapes.1, 16 * G.shapes.2)] := by rw [vb, ite_eq_right (by omega)]
  have e2 : vb 24 G.buf = [(G.buf.1, 24 * G.buf.2)] := by rw [vb, ite_eq_right (by omega)]
  have m1 : (G.shapes.1, 16 * G.shapes.2) ∈ own5 c F B V G s := List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by rw [e1]; exact List.mem_singleton_self _))))
  have m2 : (G.buf.1, 24 * G.buf.2) ∈ own5 c F B V G s := List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by rw [e2]; exact List.mem_singleton_self _))))
  have hnd := ProverAsm.Whir.Open.own_nodup h.base.body.call
  have hnd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.1).1
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hB.contracts.1
  have placed : ∀ {d i : Nat} {l : String} {P : List Directive} {D : List (String × List Directive)}, ProverAsm.Statement.X64.proverDirs[d]? = some D → D[i]? = some (l, P) → ∃ k, Placed P k := fun h1 h2 ↦
    hB.list (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩)
  exact {
    entry := hE
    placed := hp
    jobs := leafJob_allocs hB.list
    next := placed (d := 0) (i := 69) rfl rfl
    core := placed (d := 10) (i := 47) rfl rfl
    grow := placed (d := 10) (i := 13) rfl rfl
    malloc := hmal
    realloc := hre
    alloc := rustAlloc_of hB
    stack := by omega
    kappa := fun sh hsh ↦ by have := shapesM_kappa hE.call.inputs.bounded sh hsh; omega
    fine := groups_fine
    pos := hpos
    few := tasksM_small hE.call.inputs.bounded
    memS := m1
    memG := m2
    ne := fun e ↦ (List.nodup_append.mp hnd).2.2 _ (by rw [e1]; exact List.mem_singleton_self _) _ (by rw [e2]; exact List.mem_singleton_self _) e
    sizeS := Nat.mul_le_mul_left _ hcap
    sizeG := Nat.mul_le_mul_left _ hcap' }

/-- **The tasks are collected**, from the state that the loop leaves. -/
theorem collected_of (hE : AtEntry c) (h : AtGroups c F B V G s sp σ' lines m) (hc : Collected c (tasksM c.a s) (own5 c F B V G s) lines m ts m') : ∃ σ'', AtCollected c F B V G ts s sp σ'' lines m' := by
  obtain ⟨⟨σ2, hb⟩, hs, ht, hr⟩ := hc
  have hperm : (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)).Perm (vb 24 ts ++ own5 c F B V G s) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm
  have hb2 := hb.perm hperm
  have hin := h.base.body.inputs_same hE hb2
  exact ⟨σ2, {
    base := h.base.keep hE hb2 ⟨hs.fr, hs.own.sub fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)⟩ (by decide)
    blocks := h.blocks.keep hE hs hin (fun b hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hx)))) (by decide)
    levels := h.levels.keep hs (fun b hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx)))) (by decide)
    groups := h.groups.keep hs (fun b hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx))) (by decide)
    tasks := ht
    r12 := hr }⟩

/-- **From the groups to the start of the dispatch** (directives 2280 to 2457), or a refused allocation. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem tasks_step {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtGroups c F B V G s sp σ' lines st.data)
    (hpc : st.pc = Host.addrOf (k + 2280)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2457) ∧ ∃ ts σ'', AtTasks c F B V G ts s sp σ'' lines st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  refine (collect_all (loopCtx_of hB hp hS hE h) (tasksM_pos hE.call.honest) h.base.body h.rdi h.rsi ⟨_, rfl, rfl, h.iter, rest_start _ _⟩ hpc hr).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨p1, ⟨ts, h1⟩, -⟩ | h1
  · obtain ⟨σ2, h2⟩ := collected_of hE h h1
    exact (captures_step hp (by omega) hE h2 p1).mono fun st2 ⟨q1, q2⟩ ↦ .inl ⟨q1, ts, σ2, q2⟩
  · exact .done _ (.inr h1)

#guard_axioms tasks_step

end

end ProverAsm.Bus.X64.Balance.CutState
