module

public import ProverX64V3Clmul.Whir.Project.Body.Row

/-!
# The closure of `Terms::project`: the whole run

- `Finish`, to prove: from `c4114` the claims' sums and the ring's bits go to the row, the five blocks are freed, and the closure returns (`Done`).
- `close_run`: the closure's run from its entry, from the two passes of a sweep and the finish.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

/-- **The closure's return** with the row's block `p`: the `Vec` of the row of task `t` is at `o`. -/
structure Done [Kraken.Labels] (x : Fx) (y : Project.Lay) (t : Nat) (o p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = retOf x.m0
  rsp : rspOf st.data = rspOf x.m0 + 8#64
  saved : ∀ r, calleeSaved r = true → st.data.regs.get64 r = x.m0.regs.get64 r
  hp : Hp x [(p, 24 * y.nT)] st.data
  row : RowAt st.data.dmem o p (y.row t)

/-- **To prove: the finish**, five calls of `free`. The row's place `o` is the caller's. -/
def Finish [Host] (x : Fx) (k : Nat) (y : Project.Lay) (t : Nat) (o : BitVec 64) : Prop := In x.Wr o 24 → ∀ N b g st,
  HAt x k c4114 ((b.r, 24 * y.nT) :: five y t b) (AtRow y t o b (prS y t (nS y t)).flush) g st → (∀ st', Done x y t o b.r st' → x.c.Go N ((b.r, 24 * y.nT) :: x.old) st') →
    x.c.Go (N + 5) ((b.r, 24 * y.nT) :: five y t b ++ x.old) st

end

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64}

omit [Host] in
/-- **A task's row is the finish of its projection after all sweeps.** -/
theorem row_eq (n : Nums y t) (hl : y.T.lowVars = 10) : y.row t = (prS y t (nS y t)).finish y.T (Array.replicate y.T.nTerms 0) := by
  have h1 := n.lohi
  have h2 := n.hiB
  have h3 := n.lnB
  have hs : (words y t).size = 1024 * len y t := by
    show (Array.extract _ _ _).size = _
    rw [Array.size_extract, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hl]
    have e1 : bLo y.per y.nR t = lo y t := rfl
    have e2 : bHi y.T.nBlocks y.per y.nR t = hi y t := rfl
    have e3 : t / y.nR * 2 ^ y.T.laneVars = w0 y t := rfl
    rw [e1, e2, e3]; unfold len; omega
  show partRow y.T y.stack y.per y.nR t = _
  unfold partRow prS Projection.feed
  show Projection.finish y.T (List.foldl (Projection.sweepStep y.T (words y t) (rep y t) ((words y t).size / 2 ^ y.T.lowVars)) _ (List.range (((words y t).size / 2 ^ y.T.lowVars + 32 - 1) / 32))) _ = _
  rw [hs, hl, show 1024 * len y t / 2 ^ 10 = len y t by omega]
  rfl

/-- **The closure's run**, from its entry to its return: six calls of `malloc` and five of `free`. -/
theorem close_run (T : Tk x k kf ka kd y t o) (hP : Patterns x k y t o) (hR : Rings x k y t o) (hF : Finish x k y t o) (hW : In x.Wr o 24) {N : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : HAt x k c0 [] (fun g _ ↦ Gh y t o {} g) g st) (hnext : ∀ p st', Done x y t o p st' → x.c.Go N ((p, 24 * y.nT) :: x.old) st') : x.c.Go (N + 11) x.old st :=
  setup T (N + 6) g st h fun b g1 st1 h1 ↦ go_run ((sweeps T hP hR b g1 st1 h1).monoR fun _ ⟨_, h2⟩ ↦ .inr (row T (N := N + 5) h2 fun p g3 st3 h3 ↦
    hF hW N { b with r := p } g3 st3 h3 fun st4 h4 ↦ hnext p st4 h4))

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.close_run
