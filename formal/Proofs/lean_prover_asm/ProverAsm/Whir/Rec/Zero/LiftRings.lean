module

public import ProverAsm.Whir.Rec.Zero.RingEntry
import ProverAsm.Heavy

/-!
# The rings' tables of the lift (x86-64)

`lift_rings`: from directive 1128 (`AtLift`) to 1333 (`AtRings`). The basis has one ring, so the loop over the rings runs once.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.StackOpen (Ring)
open ProverX64V3Clmul.Mle.EqTabSer (EqTableSerialSpec)
open ProverX64V3Clmul.BitFold (newStack)

set_option linter.unusedSectionVars false

public section

/-- The order in which the tables are allocated, and that of the entry. -/
theorem order8 {α : Type} (N1 t1 N0 t0 h l p x : α) : (p :: (([l, h] ++ [t0, N0] ++ [t1, N1]) ++ [x])).Perm ([N1, t1] ++ ([N0, t0] ++ ([h] ++ ([l] ++ [p, x])))) :=
  (show ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).Perm [6, 5, 4, 3, 2, 1, 0, 7] by decide).map fun i ↦ [p, l, h, t0, N0, t1, N1, x].getD i p

theorem swap_mem {α : Type} (t N : α) (X : List α) : ∀ b ∈ [t, N], b ∈ [N, t] ++ X := fun b hb ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hb ⊢
  exact .inl hb.symm

section
variable [Host] {rt : Runtime} {S Sr Se : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k kb threads : Nat} {st s0 : MachineState} {R : MachineState → Prop} {r : Ring} {x rp pt : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Ring'" => RingBase rt S σ T pool wp tb cell sc a m0

/-- **From directive 1277 to 1333**: the tables of the ring. -/
theorem ring_tables (hp : Placed recCode k) (hpb : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hspec : EqTableSerialSpec rt Se)
    (hSr : Sr + (recFrame + 8) ≤ S) (hSn : newStack Sr + (recFrame + 8) ≤ S) (hSe : Se + 64 + (recFrame + 8) ≤ S) (h152 : 152 ≤ Se) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (hrs : a.B.terms.rings = [r]) (h10 : 10 ≤ r.point.length) (hfi : r.first + 192 = a.nTerms) (h : Ring' σ' lines pb sp threads r x rp [(pt, 24 * a.win r), (x, 176)] st.data) (hc : Copied a m0 threads r pt [(pt, 24 * a.win r), (x, 176)] st.data) (r15 : reg st.data .r15 = pt)
    (hpc : st.pc = Host.addrOf (k + 1277)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2, AtRings rt S σ T pool wp tb cell sc a m0 σ2 lines pb sp threads st'.data → st'.pc = Host.addrOf (k + 1333) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hwin : a.win r ≤ r.point.length := by unfold RecArgs.win; omega
  have hw10 : 10 ≤ a.win r := by unfold RecArgs.win; rw [Z.terms.1]; omega
  have hw24 : a.win r ≤ 24 := by unfold RecArgs.win; rw [Z.terms.1]; omega
  obtain ⟨-, p2, -, -⟩ := parts_len hw10 hw24 hwin
  have hnl : lowHalf (a.win r) ≤ 24 := by omega
  have hnh : a.win r - lowHalf (a.win r) ≤ 24 := by omega
  refine table_lo hp hspec hSe h152 hE hI htb h10 hfi h hc r15 hpc hr stop fun s1 σ1 lo h1 c1 w1 t1 w88 rbx1 r151 pc1 r1 ↦ ?_
  refine table_hi hp hspec hSe h152 hE hI htb h10 hfi h1 c1 w1 t1 w88 rbx1 r151 pc1 r1 stop fun s2 σ2 hi h2 c2 w2 w2' t2 t2' w88 pc2 r2 ↦ ?_
  refine fold_a hp hpb hmal hset hcpy hSn hE hI htb hfi h2 c2 hnl hnh w2 w2' t2 t2' w88 pc2 r2 stop fun s3 σ3 t0 N0 h3 c3 t3 t3' b3 e3 w88 w464 w96 rbx3 r153 rbp3 r123 pc3 r3 ↦ ?_
  refine fold_b hp hpb hmal hset hcpy hSn hE hI htb hfi h3 c3 pc3 r3 stop fun s4 σ4 t1' N1 h4 M4 b4 e4 g4 pc4 r4 ↦ ?_
  have t4 := t3.keep (new := []) M4.same fun _ hb ↦ mem_left hb
  have t4' := t3'.keep (new := []) M4.same fun _ hb ↦ mem_left hb
  have fA : FoldH [(t0, 24 * 259 * 16), (N0, 64 * (24 * 16))] s3.data.dmem (fr m0 1504) (a.foldA threads r) := foldH_of b3 fun b hb ↦ by rwa [e3] at hb
  have fB : FoldH [(t1', 24 * 259 * 8), (N1, 64 * (24 * 8))] s4.data.dmem (fr m0 1680) (a.foldB threads r) := foldH_of b4 fun b hb ↦ by rwa [e4] at hb
  have eA : Eqs s3.data.dmem s4.data.dmem (fr m0 1504) 56 := M4.frame.fr (by decide) (by decide)
  have fA4 := fA.keep (M4.same.sub fun b hb ↦ mem_left (swap_mem _ _ _ b hb)) eA
  have mw : ∀ {o v : Nat}, FrWord m0 o v s3.data → clear [(0, 0), (1680, 1680 + 56)] o = true → o + 8 ≤ frN → FrWord m0 o v s4.data := fun hw hc ho ↦ M4.frame.frWord hw hc ho
  obtain ⟨Y0, hY⟩ : ∃ Y0, Y0 = [tabBlock lo (lowHalf (a.win r)), tabBlock hi (a.win r - lowHalf (a.win r))] ++ [(t0, 24 * 259 * 16), (N0, 64 * (24 * 16))] ++ [(t1', 24 * 259 * 8), (N1, 64 * (24 * 8))] := ⟨_, rfl⟩
  have hperm : ((pt, 24 * a.win r) :: (Y0 ++ [(x, 176)])).Perm (foldPair t1' N1 8 ++ (foldPair t0 N0 16 ++ ([tabBlock hi (a.win r - lowHalf (a.win r))] ++ ([tabBlock lo (lowHalf (a.win r))] ++ [(pt, 24 * a.win r), (x, 176)])))) := by
    rw [hY]
    exact order8 _ _ _ _ _ _ _ _
  have hm : Made a threads r Y0 lo hi (fr m0 1504) (fr m0 1680) (lowHalf (a.win r)) (a.win r - lowHalf (a.win r)) [(t0, 24 * 259 * 16), (N0, 64 * (24 * 16))] [(t1', 24 * 259 * 8), (N1, 64 * (24 * 8))] s4.data.dmem := by
    refine ⟨⟨?_, t4.len, t4.tab⟩, ⟨?_, t4'.len, t4'.tab⟩, ⟨fA4.mono ?_, (foldBlocks_moves (eqs_moves eA)).trans e3⟩, ⟨fB.mono ?_, e4⟩⟩ <;> rw [hY]
    · exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
    · exact fun b hb ↦ List.mem_append_right _ hb
  refine point_freed hp hfree hSr hE hI htb h10 h4 hperm (fun b hb ↦ List.mem_append_left _ hb) hm (mw w88 (by decide) (by decide)) (mw w464 (by decide) (by decide)) (mw w96 (by decide) (by decide)) ((g4 .rbx rfl).trans rbx3) ((g4 .r15 rfl).trans r153) ((g4 .rbp rfl).trans rbp3)
    ((g4 .r12 rfl).trans r123) pc4 r4 fun s5 σ5 h5 m5 w464 w96 w184 rbx5 rbp5 r125 pc5 r5 ↦ ?_
  exact entry_written hp (by omega) hE hI htb hsh hrs hY h5 m5 hnl hnh w464 w96 w184 rbx5 rbp5 r125 pc5 r5 fun s6 h6 pc6 r6 ↦ cont s6 σ5 h6 pc6 r6

/-- **From directive 1128 to 1333**: the rings' tables are made, or the run ends at a refused allocation. -/
theorem lift_rings (hp : Placed recCode k) (hpb : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (halloc : RustAllocSpec rt Sr) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hspec : EqTableSerialSpec rt Se)
    (hSr : Sr + (recFrame + 8) ≤ S) (hSn : newStack Sr + (recFrame + 8) ≤ S) (hSe : Se + 64 + (recFrame + 8) ≤ S) (h152 : 152 ≤ Se) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : RecShape a)
    (h : AtLift rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st.data) (hpc : st.pc = Host.addrOf (k + 1128)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2, AtRings rt S σ T pool wp tb cell sc a m0 σ2 lines pb sp threads st'.data → st'.pc = Host.addrOf (k + 1333) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨r, hrs, h10, hfi⟩ := ring_sizes hsh
  have H := home_of hE hI htb
  refine lanes_move hp halloc hSr hE hI htb hsh.1 h hpc hr (fun s1 σ1 k1 pc1 a1 r151 w1 r1 st1 ↦ ?_) fun s1 σ1 x M1 mv w1 a1 x0 x8 rbp1 r121 pc1 r1 ↦ ?_
  · exact refused_return H (args_of hE hI) (by omega) hp k1 a1 r151 w1 pc1 (.refl _) fun st' h1 h2 ↦ stop st' (st1 st' h1 h2)
  refine point_alloc hp hmal hSr hE hI htb hrs h10 hfi h M1 mv w1 a1 x0 x8 rbp1 r121 pc1 r1 stop fun s2 σ2 rp pt h2 pt0 pt8 erp a2 rbx2 rbp2 r152 pc2 r2 ↦ ?_
  refine point_copy hp hcpy hSr hE hI htb hrs h10 h2 pt0 erp a2 rbx2 rbp2 r152 pc2 r2 fun s3 h3 P3 r153 r123 rbx3 pc3 r3 ↦ ?_
  refine weights_copy hp hcpy hSr hE hI htb hfi h3 P3 r153 r123 rbx3 pc3 r3 fun s4 h4 P4 A4 B4 r154 pc4 r4 ↦ ?_
  exact ring_tables hp hpb hmal hfree hset hcpy hspec hSr hSn hSe h152 hE hI htb hsh.1 hrs h10 hfi h4 ⟨List.mem_cons_self, P4, A4, B4⟩ r154 pc4 r4 stop cont

end

#guard_axioms lift_rings

end

end ProverAsm.Whir.Rec.Zero
