module

public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Entry
public import ProverAsm.Bus.X64.BalanceCallees.SendHole
import ProverAsm.Heavy

/-!
# The tasks' `next` returns, and leaves the hole alone

`TasksNextPost` does not say that the call keeps the hole. `next_safe` takes the contract at the runtime that keeps the hole's unmapped bytes (`Runtime.fence`), as `Send.send_ends` does, and for groups that the closure takes
(`¬ Bad`) no panic is left.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Model.Bus.Leaves hiding off

@[expose] public section

/-- **What `next` gives**: the result at `r` and the iterator at `a`. -/
def Gives (shapes : List (Nat × Nat)) (groups : List (List LeafBlock)) (it : TasksIt) (d : DataMem) (r a : BitVec 64) : Prop :=
  ∃ it', (it'.sp = it.sp ∧ it'.gp = it.gp) ∧ TasksItAt d a shapes groups it' ∧
    match it.rest shapes groups with
    | [] => UsizeAt d r 0 ∧ it'.rest shapes groups = []
    | (g, z, z') :: rest => UsizeAt d r 1 ∧ UsizeAt d (off r 8) g ∧ UsizeAt d (off r 16) z ∧ UsizeAt d (off r 24) z' ∧ it'.rest shapes groups = rest

end

public section

theorem next_safe [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {shapes : List (Nat × Nat)} {groups : List (List LeafBlock)} {it : TasksIt} {m : MachineData}
    (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k) (hS : 112 ≤ S) (hg : ¬ Bad shapes groups) (hpre : TasksNextPre rt S σ shapes groups it m)
    (hm : Mapped m.dmem it.sp (16 * shapes.length) ∧ Mapped m.dmem it.gp (24 * groups.length)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (∃ σ', σ'.live = σ.live ∧ (∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) ∧
      RtPost rt S σ σ' (fun p ↦ InRange (reg m .rdi) 32 p ∨ InRange (reg m .rsi) 152 p) m st.data) ∧ st.data.df = false ∧ HoleKept m st.data ∧ Gives shapes groups it st.data.dmem (reg m .rdi) (reg m .rsi))
      ⟨m, Kraken.label! tasksNextLabel⟩ := by
  let H : BitVec 64 → Prop := fun p ↦ InHole p ∧ (m.dmem.get? p).isNone
  have hn : ∀ p, H p → (m.dmem.get? p).isNone := fun _ h ↦ h.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpre
  have hmap : ∀ r ∈ [(reg m .rdi, 32), (reg m .rsi, 152), (it.sp, 16 * shapes.length), (it.gp, 24 * groups.length)], Mapped m.dmem r.1 r.2 := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h3
    · exact h4
    · exact hm.1
    · exact hm.2
  refine (tasksNext_ends (rt := rt.fence H) (σ := σ.guard H) hp hS ⟨h1.fence hn, h2, h3, h4, h5, h6, fun r hr ↦ ?_, h8⟩).mono fun st hs ↦ ?_
  · obtain ⟨a1, a2, a3⟩ := h7 r hr
    exact ⟨a1, fun i hi ↦ RtState.not_guard hn (hmap r hr i hi) (a2 i hi), a3⟩
  · rcases hs with ⟨e1, e2, e3, e4, e5⟩ | hs
    swap
    · exact absurd hs.2 hg
    obtain ⟨σ', e, e3, hn'⟩ := RtPostRel.of_fence hn e3
    refine ⟨e1, e2, ⟨σ', (congrArg RtState.live e).symm, fun q hq ↦ ?_, e3⟩, e4, fun p hq hu ↦ hn' p ⟨hq, hu⟩, e5⟩
    have h1 : (σ.guard H).own q := by rw [e]; exact .inl hq
    exact h1.imp_right (hn q)

#guard_axioms next_safe

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
