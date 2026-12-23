module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.Q.Walks.S

/-!
# `gkr::prove_products_with`: `Q`'s walk and its exit into `RL`

`q_walk`: `Q` from a cut of `cs` (each with its own facts `Xc`) to a stop or `Ex`, given each cut's step
to a stop, `Ex` or a cut of `cs` of smaller measure `μ` (the walks' lemmas of `Q/Leaves`, their
remaining leaves discharged, ordered by the loops' counters).

`q_exit`: from `Q`'s last cut (`fin 5157`, after the frees) with `PQ` and the cut's own facts `X`,
which give the trees' states live (`QTrees`), the walk (`wkS8`) reaches `RL`'s head `rl` with `PQ`, `X`
and `RL`'s `TreesLive` there: the exit edge (`okS8_0`) sets the trees' states' ghosts
`1700 + 10 t + i` to the cut's words (`ExitTrees`, `exitTrees_gsS8`), and `treesLive_exit` reads
`TreesLive` off `QTrees` at the leaf.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

public section

/-- The exit edge's side conditions (`edgeQ`). -/
theorem okS8_q : edgeQ (srcσ wkS8.S0 gsS8) (fin 5157) rl 26 [] = true := by decide +kernel

/-- The exit edge's ghosts are none of `qK`'s. -/
theorem okS8_k : (srcσ wkS8.S0 gsS8).all (fun q => !qK q.1) = true := by decide +kernel

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pl wp cell tlsIndex dtpoff : BitVec 64} {scr : Scratches} {a : ProductsArgs} {m0 : MachineData}
  {kr : Script (List E × List E)} {spg : Sponge} {bytes : List UInt8} {held : Sponge}
  {X : RtState → (Nat → BitVec 64) → MachineData → Prop}

/-- **`Q`'s walk**: from a cut of `cs`, a stop or `Ex`, each cut's step reaching a stop, `Ex` or a cut
of `cs` of smaller measure. -/
theorem q_walk {cs : List Cut2} (Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop)
    (μ : Cut2 → (Nat → BitVec 64) → MachineData → Nat) {Ex : MachineState → Prop}
    (step : ∀ A ∈ cs, ∀ g st, QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc A) A g st →
      Eventually (step1 Host.exe) (fun st' => (AtStop st' ∨ Ex st') ∨ ∃ B ∈ cs, ∃ g',
        QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc B) B g' st' ∧
          μ B g' st'.data < μ A g st.data) st)
    {A : Cut2} (hA : A ∈ cs) {g : Nat → BitVec 64} {st : MachineState}
    (h : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc A) A g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Ex st') st :=
  loop (fun n st => ∃ A ∈ cs, ∃ g, n = μ A g st.data ∧
      QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held (Xc A) A g st)
    (fun _ st ⟨A, hA, g, hn, h⟩ => (step A hA g st h).mono fun _ h' =>
      h'.imp id fun ⟨B, hB, g', h2, hlt⟩ => ⟨_, hn ▸ hlt, B, hB, g', rfl, h2⟩) ⟨A, hA, g, rfl, h⟩

omit [Host] in
/-- `QTrees` across a change of memory that keeps mapped memory mapped. -/
theorem QTrees.kept {σ : RtState} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : QTrees σ0 m0 a σ g d) (hk : Kept d.dmem d'.dmem) : QTrees σ0 m0 a σ g d' :=
  fun t => ⟨(h t).1.kept hk, (h t).2.kept hk⟩

/-- **`Q`'s exit into `RL`**: from `fin 5157` with `PQ` and `X` (writes to the stack keep it, it gives
`QTrees`), a stop or `rl` with `PQ`, `X` and `RL.TreesLive`. -/
theorem q_exit (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pl wp cell tlsIndex dtpoff scr a m0)
    (hS : 3200 ≤ S) (hX : StableQ m0 S qK X) (hT : ∀ σr g d, X σr g d → QTrees σ0 m0 a σr g d)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr spg bytes held X (fin 5157) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', QAt k rt S σ0 m0 T pl wp cell dtpoff scr a kr
      spg bytes held (fun σr g d => X σr g d ∧ RL.TreesLive σ0 m0 a σr g d) rl g' st') st := by
  refine hA.walk hp wkS8 (BL.retsOk_retOk (by decide +kernel)) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h := q_next (B := rl) (X' := fun σr g d => X σr g d ∧ RL.TreesLive σ0 m0 a σr g d) hpre hS
    (qPl_stack hpre _) hA hm hpc okS8_0 okS8_q fun σr _ hx =>
    ⟨stableQ_next hpre hS hX hA hm okS8_0 okS8_q okS8_k hx,
      treesLive_exit (exitTrees_gsS8 _) ((hT σr g st.data hx).kept (hm.kept_ro hA.wf))⟩
  exact .done _ (.inr ⟨_, { h with p := ⟨h.p.1, h.p.2.pl fun _ _ => QPl.mono (by decide) ⟩ }⟩)

end

end ProverAsm.Bus.X64.Products.Q
