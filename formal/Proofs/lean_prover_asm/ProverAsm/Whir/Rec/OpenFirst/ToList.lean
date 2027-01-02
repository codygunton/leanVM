module

public import ProverAsm.Whir.Rec.OpenFirst.Front
public import ProverAsm.Whir.Rec.OpenFirst.Groups
public import ProverAsm.Whir.Rec.OpenFirst.Local
public import ProverAsm.Whir.Rec.OpenFirst.RowList
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0: from the queries to the list of the opened rows (x86-64)

`opened_rows`: from directive 3244, where the queries are drawn (`AtQueried`), to directive 3977, where the opened leaves' rows are listed (`ListAt`), or a stop of the recursive prover's stage.
It joins `rows_front`, `groups_read`, `local_tree`, `once_sorted` and `rows_listed`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.Open (GroupPositionsSpec GroupsSpec)
open ProverAsm.Statement.Keccak (KeccakFSpec LeafHashSpec HashManySpec leafHashStack)
open Deployment.C4.Target (L0RowsBacking)

public section

variable [Host] {rt : Runtime} {S Sr Sk Sm So : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {s0 st : MachineState}

/-- What the opening reads of the state at directive 3244, from its cut. -/
theorem queried_cx {mQ : MachineData} {qp : BitVec 64} (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own 0 level next before s z qs lam mQ) (hq0 : qs ≠ []) (hql : qs.length ≤ 1000) (hqs : ∀ q ∈ qs, q < 2 ^ dom a)
    (hv : VecUsizesAt mQ.dmem (fr m0 1856) qp qs) : ∃ qc, OpenCx a m0 mQ own qp qc qs := by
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
  exact ⟨qc, ⟨h.base.fixed, ⟨hb, hn, hv.2, hv.1.choose_spec.2.2.2.2.2.2⟩, hq0, hql, hqs, hheld.2.2⟩⟩

/-- **From the queries to the list of the opened rows**, at level 0. Conditions not shown together: states are given for cuts in the middle, and none for `AtQueried`. -/
theorem opened_rows (hp : Placed recCode k) (hpos : GroupPositionsSpec rt Sr) (hrows : RowsZeroSpec rt Sr cell tb sc.off) (hgr : GroupsSpec rt Sr) (halloc : RustAllocSpec rt Sr) (hre : RustReallocSpec rt Sr)
    (hSr0 : Sr + (recFrame + 16) ≤ S) (hkf : KeccakFSpec) (hlh : LeafHashSpec rt Sk) (hhm : HashManySpec rt Sk) (hSk : leafHashStack Sk + (recFrame + 8) ≤ S) (hmc : MemcpySpec rt Sm) (hSm : Sm + (recFrame + 8) ≤ S)
    (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt So) (hSo : So + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hback : L0RowsBacking m0.dmem a.data T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes) (hq0 : qs ≠ []) (hql : qs.length ≤ 1000) (hqs : ∀ q ∈ qs, q < 2 ^ dom a)
    (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own 0 level next before s z qs lam st.data) (hpc : st.pc = Host.addrOf (k + 3244)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3977) ∧ ∃ qp qc, OpenCx a m0 st.data own qp qc qs ∧ ∃ σ' lines gp rp vp wp' lp sp tp bs gc rc wc,
      ListAt rt S σ T pool wp tb cell sc a m0 st.data own qs (eWord (oodSent s z) 2) σ' lines gp rp vp wp' lp sp tp bs gc rc wc st'.data) ∨ StageStop (recStage k) s0 st') st := by
  refine (rows_front hp hpos hrows halloc hSr0 hE hI htb hback hq0 hql hqs h hpc hr).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpc1, hr1, σ2, lines, qp, gp, rp, vp, gc, rc, hv, hW⟩ | h1
  swap
  · exact .done _ (.inr h1)
  obtain ⟨qc, hC⟩ := queried_cx h hq0 hql hqs hv
  have last : ∀ {st2 : MachineState} {σ3 : RtState} {wp' lp : BitVec 64} {wc : Nat}, Reaches s0 st2 → st2.pc = Host.addrOf (k + 3725) →
      TreeAt rt S σ T pool wp tb cell sc a m0 st.data own qp qs (eWord (oodSent s z) 2) σ3 lines gp rp vp wp' lp gc rc wc st2.data →
      Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3977) ∧ ∃ qp qc, OpenCx a m0 st.data own qp qc qs ∧ ∃ σ' lines gp rp vp wp' lp sp tp bs gc rc wc,
        ListAt rt S σ T pool wp tb cell sc a m0 st.data own qs (eWord (oodSent s z) 2) σ' lines gp rp vp wp' lp sp tp bs gc rc wc st'.data) ∨ StageStop (recStage k) s0 st') st2 := fun {st2 σ3 wp' lp wc} hr2 hpc2 hT ↦ by
    refine (once_sorted hp halloc hSr0 hmc hSm hsort hSo hE hI htb hC hT hpc2 hr2).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨hr3, hpc3, σ4, sp, hO⟩ | h3
    · refine (rows_listed hp halloc hSr0 hE hI htb hC hO hpc3 hr3).mono fun st4 h4 ↦ h4.imp_left fun ⟨hr4, hpc4, σ5, tp, bs, hL⟩ ↦ ⟨hr4, hpc4, qp, qc, hC, σ5, lines, gp, rp, vp, wp', lp, sp, tp, bs, gc, rc, wc, hL⟩
    · exact .done _ (.inr h3)
  refine (groups_read hp hgr hSr0 hE hI htb hC hW hpc1 hr1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨hr2, σ3, wp', wc, ⟨hpc2, hT⟩ | ⟨hpc2, hG⟩⟩ | h2
  · exact last hr2 hpc2 hT
  · refine (local_tree hp halloc hre hSr0 hkf hlh hhm hSk hE hI htb hC hG hpc2 hr2).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨hr3, hpc3, σ4, lp, hT⟩ | h3
    · exact last hr3 hpc3 hT
    · exact .done _ (.inr h3)
  · exact .done _ (.inr h2)

end

#guard_axioms opened_rows

end ProverAsm.Whir.Rec.OpenFirst
