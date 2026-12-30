module

public import ProverAsm.Layout.X64.Build.Back.EndFacts
public import ProverAsm.Layout.X64.Build.Back.FreeCall
public import ProverAsm.Layout.X64.Build.D3.Site

/-!
# The build's end (S6) (x86-64): its facts across a `free`

- `EndF.next`: the facts `EndF` across code that keeps the witness's blocks.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3

set_option Elab.async false

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr fr2 : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {g : Nat → BitVec 64}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {st st1 : MachineState} {q : BitVec 64}

/-- **The facts `EndF`** at a later point of the end: `PastL` there with the blocks `fr2` given back, `ys` too; the
other blocks live and their bytes kept (`hk`, of each block apart from `ys`). -/
theorem EndF.next {xs ys : List (BitVec 64 × Nat)} {σ' : RtState} {g' : Nat → BitVec 64} {d d' : MachineData}
    (H : EndF Q rt S σ0 T pool wp cell sc a cd tb m0 (ys ++ xs) fr l σ g d) (he : ∀ j < 200, g' j = g j)
    (h214 : g' 214 = g 214) (hdf : d'.df = false)
    (P2 : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr2 (fun _ ↦ False) σ' d')
    (hk : ∀ x : BitVec 64 × Nat, 0 < x.2 → FreshK σ0 σ m0 x d → (∀ i < T, x ≠ lineBlock (l i)) →
    (∀ y ∈ ys, BlockApart y x) →
      x ∈ σ'.live ∧ ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q) :
    EndF Q rt S σ0 T pool wp cell sc a cd tb m0 xs fr2 l σ' g' d' := by
  obtain ⟨⟨-, b2, b3, b4, b5, b6⟩, c1, c2, c3, cQ, c4, c5, c6, c7, -, wins, b, ba, e1, e2, e3⟩ := H
  have hbl : blocksW g' ba (bcF a (winsB a wins) b) = blocksW g ba (bcF a (winsB a wins) b) := by
    unfold blocksW
    rw [he 98 (by omega), he 99 (by omega)]
  have key : ∀ x ∈ xs ++ blocksW g ba (bcF a (winsB a wins) b), 0 < x.2 → x ∈ σ'.live ∧ ∀ q, InRange x.1 x.2 q →
      d'.dmem.get? q = d.dmem.get? q :=
    fun x hx hp ↦ by
      have hx' : x ∈ ys ++ xs ++ blocksW g ba (bcF a (winsB a wins) b) := by
        rw [List.append_assoc]
        exact List.mem_append_right _ hx
      have hap := e3.apart
      rw [List.append_assoc] at hap
      exact hk x hp (e3.fresh x hx' hp) (e2 x hx') fun y hy ↦ (List.pairwise_append.1 hap).2.2 y hy x hx
  refine ⟨⟨hdf, by rw [he 18 (by omega)]; exact b2, by rw [he 19 (by omega)]; exact b3, by
      rw [he 56 (by omega)]; exact b4,
    fun j h1 h2 ↦ by rw [he j (by omega)]; exact b5 j h1 h2, by rw [he 26 (by omega), he 22 (by omega)]; exact b6⟩,
    by rw [he 87 (by omega)]; exact c1,
    by rw [he 165 (by omega)]; exact c2, by rw [he 100 (by omega), he 24 (by omega)]; exact c3,
    by rw [he 94 (by omega), he 95 (by omega)]; exact cQ, h214.trans c4,
    by rw [he 91 (by omega)]; exact c5, by rw [he 94 (by omega)]; exact c6, fun j hj ↦ by
      have : j < 200 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
      rw [he j (by omega)]; exact c7 j hj, P2, wins, b, ba,
    by rw [he 94 (by omega)]; exact e1, fun x hx ↦ e2 x ?_, e3.keep ⟨he 95 (by omega), he 98 (by omega), he 99 (by
         omega)⟩
      (fun x hx hp ↦ ⟨(key x hx hp).1, (P2.rt.1.2.1.2.2 x (key x hx hp).1).1⟩) fun x hx q hq ↦
          (key x (List.mem_append_right _ hx) ?_).2 q hq⟩
  · rw [hbl] at hx
    rw [List.append_assoc]
    exact List.mem_append_right _ hx
  · exact Nat.pos_of_ne_zero fun hz ↦ by rw [hz] at hq; exact absurd hq (Nat.not_lt_zero _)

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Back.free_call

end ProverAsm.Layout.X64.Build.Back
