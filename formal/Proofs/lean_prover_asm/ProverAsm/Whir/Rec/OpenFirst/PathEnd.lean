module

public import ProverAsm.Whir.Rec.OpenFirst.PathOpen
public import ProverAsm.Whir.Rec.OpenFirst.PathJoin
public import ProverAsm.Whir.Rec.OpenFirst.ToList
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Heavy

/-!
# The openings of level 0: from the queries to the opening's bytes (x86-64)

- `tokens_few`: the number and the lengths of the opening's tokens.
- `tokens_joined`: from directive 3977 to 4299, `opened_joined`: from 3244, where the queries are drawn. At 4299 the `Vec<u8>` at 960 has the bytes of the model's opening, `openBytes`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime hiding digestBytes
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.OpenFirst.Order (sortedOnce)
open ProverAsm.Model.Merkle (openTokens openBytes openLevel Known)
open ProverAsm.Statement.Keccak (KeccakFSpec LeafHashSpec HashManySpec leafHashStack)
open Deployment.C4.Target (L0RowsBacking)
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.Whir.JoinBytes (JoinSpec)
open LeanVM.Protocol.KeccakHash (digestBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The bytes of the opening** of the queries `qs`. -/
def openingOf (a : RecArgs) (qs : List Nat) : List UInt8 := openBytes (2 ^ dom a) qs (nodeOf a qs) (rowK a)

/-- **Directive 4299: the opening's bytes are made**, for the state `mS` at 3977. -/
def BytesMade [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp' tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mS : MachineData) (own : List (BitVec 64 × Nat)) (qs : List Nat) (lines : Nat → BitVec 64 × Nat)
    (gp rp vp wp lp sp : BitVec 64) (gc rc wc : Nat) (m : MachineData) : Prop :=
  ∃ σ' jp jc, JoinedAt rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 lines (restBs a qs lp wp vp rp gp wc rc gc own) (pathOf a qs sp lp wp (reg mS .rbx)) mS σ' jp jc (openingOf a qs) m

end

public section

/-- The tokens of the levels: few, and none empty or long. -/
theorem levels_few {pos : List Nat} {nd : Nat → Nat → Digest256} : ∀ (n l : Nat) (acc : List (List UInt8) × List Nat), Known pos l acc.2 → (∀ x ∈ acc.1, 0 < x.length ∧ x.length ≤ 512) →
    (∀ x ∈ ((List.range' l n).foldl (openLevel nd) acc).1, 0 < x.length ∧ x.length ≤ 512) ∧ acc.1.length ≤ ((List.range' l n).foldl (openLevel nd) acc).1.length ∧
      ((List.range' l n).foldl (openLevel nd) acc).1.length ≤ acc.1.length + n * pos.length
  | 0, _, _, _, h => ⟨h, Nat.le_refl _, by simp⟩
  | n + 1, l, acc, hk, h => by
    have h1 : ∀ x ∈ (openLevel nd acc l).1, 0 < x.length ∧ x.length ≤ 512 := fun x hx ↦ by
      have hx : x ∈ acc.1 ++ (acc.2.filter fun i ↦ i ^^^ 1 ∉ acc.2).map fun i ↦ digestBytes (nd l (i ^^^ 1)) := hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        rw [ProverAsm.Commit.X64.Finish.length_digestBytes]
        decide
    have h2 : (openLevel nd acc l).1.length = acc.1.length + (acc.2.filter fun i ↦ i ^^^ 1 ∉ acc.2).length := by
      show (acc.1 ++ List.map _ _).length = _
      rw [List.length_append, List.length_map]
    have h3 := List.length_filter_le (fun i ↦ decide (i ^^^ 1 ∉ acc.2)) acc.2
    have h4 := known_few hk
    obtain ⟨a1, a2, a3⟩ := levels_few n (l + 1) (openLevel nd acc l) (known_next hk) h1
    rw [List.range'_succ, List.foldl_cons, Nat.succ_mul]
    exact ⟨a1, by omega, by omega⟩

section
variable [Host] {rt : Runtime} {S Sr Sk Sm So : Nat} {σ σ1 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ : MachineData} {own : List (BitVec 64 × Nat)} {k kj : Nat} {qs : List Nat} {v2 gc rc wc qc : Nat} {qp gp rp vp wp lp sp tp : BitVec 64} {bs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}

theorem tokens_few (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (h0 : qs ≠ []) (hq : qs.length ≤ 1000) :
    (∀ x ∈ tokensOf a qs, 0 < x.length ∧ x.length ≤ 512) ∧ 0 < (tokensOf a qs).length ∧ (tokensOf a qs).length ≤ 2 ^ 20 := by
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := dom_facts hE
  have hk : Known qs 0 (sortedOnce qs) := ⟨once_pairwise qs, fun x ↦ by simp [once_mem]⟩
  obtain ⟨a1, a2, a3⟩ := levels_few (nd := nodeOf a qs) (dom a) 0 ((sortedOnce qs).map fun q ↦ (rowK a q).flatMap K.toBytes, sortedOnce qs) hk fun x hx ↦ by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    rw [rowBytes_len]
    omega
  have e : tokensOf a qs = ((List.range' 0 (dom a)).foldl (openLevel (nodeOf a qs)) ((sortedOnce qs).map fun q ↦ (rowK a q).flatMap K.toBytes, sortedOnce qs)).1 := by
    unfold tokensOf openTokens
    simp only [Nat.log2_two_pow, List.range_eq_range']
    rfl
  rw [e]
  have h1 := once_some h0
  have h2 := once_few qs
  simp only [List.length_map] at a2 a3
  have h3 : dom a * qs.length ≤ 28 * 1000 := Nat.mul_le_mul d2 hq
  exact ⟨a1, by omega, by omega⟩

/-- **From the rows' list to the opening's bytes.** -/
theorem tokens_joined (hp : Placed recCode k) (hmal : MallocSpec rt Sr) (hgr : GrowVecsSpec rt Sr) (hj : JoinSpec kj rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hC : OpenCx a m0 mQ own qp qc qs)
    (hdig : BytesAt mQ.dmem a.dataBufs.nodes ((cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).flatMap digestBytes))
    (h : ListAt rt S σ T pool wp' tb cell sc a m0 mQ own qs v2 σ1 lines gp rp vp wp lp sp tp bs gc rc wc st.data) (hpc : st.pc = Host.addrOf (k + 3977)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 4299) ∧ BytesMade rt S σ T pool wp' tb cell sc a m0 st.data own qs lines gp rp vp wp lp sp gc rc wc st'.data) ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨t1, t2, t3⟩ := tokens_few (a := a) hE hC.some hC.few
  refine tokens_listed hp hmal hgr hSr0 hE hI htb hC hdig h hpc hr (fun _ h ↦ .inr h) fun st1 σ2 tp' tc' ts' ks' hpc1 h1 hts hbp h15 hbx hsi hr1 ↦ ?_
  have hlen : ts'.length = (tokensOf a qs).length := by rw [← hts, List.length_map]
  refine path_join (home_of hE hI htb) (args_of hE hI) hp hSr0 hj h1 (by omega) (by omega) (fun t ht ↦ ?_) hpc1 hbp h15 hbx hsi hr1 (fun _ h ↦ .inr h) fun st2 σ3 jp jc hpc2 h2 hr2 ↦ .done _ (.inl ⟨hr2, hpc2, σ3, jp, jc, ?_⟩)
  · have := t1 t.2 (hts ▸ List.mem_map_of_mem ht)
    exact ⟨this.1, Nat.le_trans this.2 (by decide)⟩
  · rw [hts] at h2
    exact h2

/-- **From the queries to the opening's bytes**, at level 0. -/
theorem opened_joined {level next : Whir.Level} {before s : LevelState} {z : List E} {lam : E} (hp : Placed recCode k) (hpos : GroupPositionsSpec rt Sr) (hrows : RowsZeroSpec rt Sr cell tb sc.off) (hgs : GroupsSpec rt Sr) (halloc : RustAllocSpec rt Sr)
    (hre : RustReallocSpec rt Sr) (hmal : MallocSpec rt Sr) (hgr : GrowVecsSpec rt Sr) (hj : JoinSpec kj rt Sr)
    (hSr0 : Sr + (recFrame + 16) ≤ S) (hkf : KeccakFSpec) (hlh : LeafHashSpec rt Sk) (hhm : HashManySpec rt Sk) (hSk : leafHashStack Sk + (recFrame + 8) ≤ S) (hmc : MemcpySpec rt Sm) (hSm : Sm + (recFrame + 8) ≤ S)
    (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt So) (hSo : So + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hback : L0RowsBacking m0.dmem a.data T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes) (hq0 : qs ≠ []) (hql : qs.length ≤ 1000) (hqs : ∀ q ∈ qs, q < 2 ^ dom a)
    (h : AtQueried rt S σ T pool wp' tb cell sc a m0 σ1 own 0 level next before s z qs lam st.data) (hpc : st.pc = Host.addrOf (k + 3244)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 4299) ∧ ∃ qp qc, OpenCx a m0 st.data own qp qc qs ∧ ∃ mS σ' lines gp rp vp wp lp sp tp bs gc rc wc,
      ListAt rt S σ T pool wp' tb cell sc a m0 st.data own qs (eWord (oodSent s z) 2) σ' lines gp rp vp wp lp sp tp bs gc rc wc mS ∧
      BytesMade rt S σ T pool wp' tb cell sc a m0 mS own qs lines gp rp vp wp lp sp gc rc wc st'.data) ∨ StageStop (recStage k) s0 st') st := by
  have hheld := h.opened.held
  unfold OpenedHeld at hheld
  rw [ite_eq_left rfl] at hheld
  have hdig := hheld.1.2.2.1.2.1.2
  refine (opened_rows hp hpos hrows hgs halloc hre hSr0 hkf hlh hhm hSk hmc hSm hsort hSo hE hI htb hback hq0 hql hqs h hpc hr).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hr1, hpc1, qp, qc, hC, σ', lines, gp, rp, vp, wp, lp, sp, tp, bs, gc, rc, wc, hL⟩ | h1
  · exact (tokens_joined hp hmal hgr hj hSr0 hE hI htb hC hdig hL hpc1 hr1).mono fun st2 h2 ↦ h2.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, qp, qc, hC, st1.data, σ', lines, gp, rp, vp, wp, lp, sp, tp, bs, gc, rc, wc, hL, a3⟩
  · exact .done _ (.inr h1)

end

end

#guard_axioms tokens_joined
#guard_axioms opened_joined

end ProverAsm.Whir.Rec.OpenFirst
