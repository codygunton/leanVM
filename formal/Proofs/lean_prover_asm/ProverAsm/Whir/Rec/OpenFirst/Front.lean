module

public import ProverAsm.Whir.Rec.OpenFirst.Read
public import ProverAsm.Whir.Rec.OpenFirst.Written
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0: from the queries to the opened rows as scalars (x86-64)

`rows_front`: from directive 3244, where the queries are drawn (`AtQueried`), to directive 3524, where the opened rows are written as scalars (`RowsWritten`). It is `rows_read` and then `rows_written`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.Open (GroupPositionsSpec)
open Deployment.C4.Target (L0RowsBacking)

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {s0 st : MachineState}

/-- **The cut after `rows`, with what the code after it reads**, from the cut at the queries. -/
theorem read_at {mQ m : MachineData} {v2 gc rc : Nat} {qp gp rp : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own 0 level next before s z qs lam mQ)
    (hq0 : qs ≠ []) (hql : qs.length ≤ 1000) (hqs : ∀ q ∈ qs, q < 2 ^ dom a) (hv : VecUsizesAt mQ.dmem (fr m0 1856) qp qs)
    (hR : RowsRead rt S σ T pool wp tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp gc rc m) : ∃ qc, ReadAt rt S σ T pool wp tb cell sc a m0 mQ own qp qc qs v2 σ' lines gp rp gc rc m := by
  obtain ⟨q', hv', hh⟩ := h.queried.1
  have e : q' = qp := by
    obtain ⟨⟨_, -, h1, -⟩, -⟩ := hv
    obtain ⟨⟨_, -, h2, -⟩, -⟩ := hv'
    exact BitVec.eq_of_toNat_eq ((ProverAsm.Bus.X64.wordAt_of_usizeAt h2).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2)
  subst e
  have hlen : 0 < qs.length := List.length_pos_of_ne_nil hq0
  rcases hh with hh | ⟨⟨p, qc⟩, hb, rfl, hn⟩
  · omega
  have hheld := h.opened.held
  unfold OpenedHeld at hheld
  rw [ite_eq_left rfl] at hheld
  exact ⟨qc, ⟨hR, h.base.fixed, ⟨hb, hn, hv.2, hv.1.choose_spec.2.2.2.2.2.2⟩, hq0, hql, hqs, hheld.2.2⟩⟩

/-- **From the queries to the opened rows as scalars**, at level 0. Conditions not shown together: a state is given for the cut in the middle (`ReadAt`), and none for `AtQueried`. -/
theorem rows_front (hp : Placed recCode k) (hpos : GroupPositionsSpec rt Sr) (hrows : RowsZeroSpec rt Sr cell tb sc.off) (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hback : L0RowsBacking m0.dmem a.data T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes) (hq0 : qs ≠ []) (hql : qs.length ≤ 1000) (hqs : ∀ q ∈ qs, q < 2 ^ dom a)
    (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own 0 level next before s z qs lam st.data) (hpc : st.pc = Host.addrOf (k + 3244)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 3524) ∧ Reaches s0 st' ∧ ∃ σ' lines qp gp rp vp gc rc, VecUsizesAt st.data.dmem (fr m0 1856) qp qs ∧
      RowsWritten rt S σ T pool wp tb cell sc a m0 st.data own qp qs (eWord (oodSent s z) 2) σ' lines gp rp vp gc rc st'.data) ∨ StageStop (recStage k) s0 st') st := by
  refine (rows_read hp hpos hrows hSr0 hE hI htb hback hq0 hql hqs h hpc hr).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpc1, hr1, σ2, lines, qp, gp, rp, gc, rc, hv, hR⟩ | h1
  · obtain ⟨qc, hA⟩ := read_at h hq0 hql hqs hv hR
    refine (rows_written hp halloc hSr0 hE hI htb hA hpc1 hr1).mono fun st2 h2 ↦ h2.imp_left fun ⟨hpc2, hr2, σ3, vp, hW⟩ ↦ ⟨hpc2, hr2, σ3, lines, qp, gp, rp, vp, gc, rc, hv, hW⟩
  · exact .done _ (.inr h1)

end

#guard_axioms rows_front

end ProverAsm.Whir.Rec.OpenFirst
