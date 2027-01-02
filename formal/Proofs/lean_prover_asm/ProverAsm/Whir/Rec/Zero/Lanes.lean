module

public import ProverAsm.Whir.Rec.Zero.Projected
public import ProverAsm.Whir.Rec.Zero.SumAll
import ProverAsm.Whir.Rec.Zero.EntryArith
import ProverAsm.Whir.Rec.Zero.EntryKit
import ProverAsm.Whir.Rec.Zero.ProjectJob
import ProverAsm.Whir.Rec.Zero.TermsMem
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Whir.Rec.Weights.GlueMem
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Heavy

/-!
# The projections of the lanes (x86-64)

`to_lanes`: from the projected rows (411, `AtProjected`) to the rows' sum `P` (621, `AtLanes`), or to a refused allocation of `P`.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir
open ProverAsm.Whir.Open (BdStay own_live own_nodup)
open ProverAsm.Whir.Rec.Commit (nat64)
open ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

/-- **The model's projection**, with the code's shares of the blocks. -/
theorem project_eq (T : Tms) (threads : Nat) (stack : Array K) : T.project threads stack =
    (((List.range (stack.size / 2 ^ T.laneVars * partsOf (perOf threads (stack.size / 2 ^ T.laneVars) T.nBlocks) T.nBlocks)).map
        (partRow T stack (perOf threads (stack.size / 2 ^ T.laneVars) T.nBlocks) (partsOf (perOf threads (stack.size / 2 ^ T.laneVars) T.nBlocks) T.nBlocks))).zipIdx.foldl
      (fun acc pt ↦ (List.range T.nTerms).foldl (fun acc j ↦ acc.modify (pt.2 / partsOf (perOf threads (stack.size / 2 ^ T.laneVars) T.nBlocks) T.nBlocks * T.nTerms + j) (· + pt.1.getD j 0)) acc)
      (Array.replicate (stack.size / 2 ^ T.laneVars * T.nTerms) 0)) := rfl

/-- **The model's projection is the sum of the rows**, element by element. -/
theorem project_sum (T : Tms) (threads : Nat) (stack : Array K) {nL : Nat} (h : stack.size / 2 ^ T.laneVars = nL) : (T.project threads stack).size = nL * T.nTerms ∧ ∀ i < nL * T.nTerms, (T.project threads stack).getD i 0 =
    rowsSum (partRow T stack (perOf threads nL T.nBlocks) (partsOf (perOf threads nL T.nBlocks) T.nBlocks)) (partsOf (perOf threads nL T.nBlocks) T.nBlocks) T.nTerms (nL * partsOf (perOf threads nL T.nBlocks) T.nBlocks) i := by
  subst h
  rw [project_eq]
  exact rows_foldl _ _ (Nat.le_refl _)

/-- Elements given limb by limb, as an array's. -/
theorem els_array {d : DataMem} {p : BitVec 64} {A : Array E} (hw : NoWrap p (24 * A.size)) (h : Els d p A.size fun i ↦ A.getD i 0) : ProverAsm.Statement.Bus.EsAt d p A.toList := by
  refine ProverAsm.Whir.Rec.Weights.es_of (by rw [Array.length_toList]; exact hw) fun j hj i hi ↦ ?_
  rw [Array.length_toList] at hj
  have := h j hj (i / 8) (by omega) (i % 8) (Nat.mod_lt _ (by decide))
  rw [off_add, show 24 * j + 8 * (i / 8) + i % 8 = 24 * j + i by omega] at this
  rw [this, show A.toList.getD j 0 = A.getD j 0 by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD], ProverX64V3Clmul.Whir.ChunkWalk.byte_toBytes _ hi]

/-- The blocks in the order of the frees. -/
theorem own_assoc {α : Type} {f : Nat → α} {n : Nat} {A B C : List α} {o : α} (hA : A = (List.range' 0 n).map f) : ((List.range n).map f ++ o :: B) ++ C = A ++ o :: (B ++ C) := by
  rw [hA, List.range_eq_range']; simp

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData} {pb : PsBufs} {sp : Sponge}
  {lines' : Nat → BitVec 64 × Nat} {k kt kp kf kd ka : Nat} {s0 st : MachineState} {pn : Nat → BitVec 64} {out : BitVec 64} {R : MachineState → Prop}

/-- **The number of the terms is small**: the table `A` with 64 rows of them is a held block. -/
theorem terms_small {own : List (BitVec 64 × Nat)} {m : MachineData} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hN : Nums a) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m)
    (hb : ∀ b ∈ blkAt m0.dmem a.basis 24, b ∈ own) : 24 * (64 * a.nTerms) < 2 ^ 63 := by
  obtain ⟨_, ⟨cap, h1, h2, -⟩, -⟩ := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have h := hN.rows
  have ht := hN.terms
  rw [Array.length_toList, h] at h2
  have e1 := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h1).2
  have := (own_live hk (hb (ptrAt m0.dmem a.basis, 24 * cap) (by
    unfold blkAt ptrAt
    rw [e1, ite_eq_right (by omega)]
    exact List.mem_singleton_self _))).2.2.2.1
  simp only at this
  omega

/-- **From 411 to 621**: the rows are added up. -/
theorem to_lanes (V : ProjEnv rt S Sd σ T pool wp tb cell sc a W m0 k kt kp kf kd ka) (h : AtProjected rt S σ T pool wp tb cell sc a m0 σ' lines' pb sp T pn out st.data) (hpc : st.pc = Host.addrOf (k + 411)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2, AtLanes rt S σ T pool wp tb cell sc a m0 σ2 lines' pb sp T st'.data → st'.pc = Host.addrOf (k + 621) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of V.pre V.img V.tbs
  have hAr := args_of V.pre V.img
  have hN := nums V.pre V.shape
  have hfr : recFrame = 7816 := rfl
  have hro := V.room
  have hsk := V.stack
  have hdr : drainFrame = 128 := rfl
  have hfrm : frames = 13968 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have hSr : rt.budget + (recFrame + 8) ≤ S := by omega
  have hG : ∀ i < 8, GotApart (off (off (rspOf m0) 8) i) 1 := fun i hi l hl j hj hx ↦ V.pre.arg.2.1 l hl j hj (by rw [ProverAsm.Whir.Open.one_eq hx]; exact inRange_lt' hi)
  have hln := hN.lanes
  obtain ⟨n1, n2, n3⟩ := tasks_num' hN T
  have hnR22 : partsA T a < 2 ^ 22 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) n3
  have r13 : reg st.data .r13 = BitVec.ofNat 64 (a.nLanes * partsA T a) := h.tasks
  have r13n : (reg st.data .r13).toNat = a.nLanes * partsA T a := by rw [r13, nat64 (by omega)]
  have hz : ∀ t, (partRow a.B.terms a.stack.toArray (perA T a) (partsA T a) t).size = a.nTerms := fun t ↦ row_size _ _ _ _ _
  have hrow : ∀ t < a.nLanes * partsA T a, RowAt st.data.dmem (out + BitVec.ofNat 64 (24 * t)) (pn t) (partRow a.B.terms a.stack.toArray (perA T a) (partsA T a) t) := fun t ht ↦ h.rows t (by rw [r13n]; exact ht)
  have hbase := h.base
  have hkept : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' (rowBlocks pn a.nTerms 0 (a.nLanes * partsA T a) ++ (out, 24 * (a.nLanes * partsA T a)) :: (blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ pb.blocks))) st.data :=
    own_assoc (f := fun t ↦ (pn t, 24 * a.nTerms)) (n := a.nLanes * partsA T a) (B := blkAt m0.dmem a.basis 24) (C := stayBlocks a m0.dmem ++ pb.blocks) (o := (out, 24 * (a.nLanes * partsA T a))) rfl ▸ hbase.kept
  have hpos : 0 < a.nTerms := by
    have := (own_live hkept (List.mem_append_left _ (rowBlocks_mem (t := 0) n2))).2.2.2.2.1
    simp only at this; omega
  have hT63 := terms_small V.pre hN hkept fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
  have hNp : 0 < a.nLanes * a.nTerms := Nat.mul_pos (by omega) hpos
  have hNt : a.nLanes * a.nTerms ≤ 64 * a.nTerms := Nat.mul_le_mul_right _ (by omega)
  have w40 : FrWord m0 40 (a.nLanes * partsA T a) st.data := by have := h.buf.2.1; rwa [r13n] at this
  have w176 : FrWord m0 176 (24 * (a.nLanes * partsA T a)) st.data := by have := h.buf.2.2; rwa [r13n] at this
  have w536 : FrWord m0 536 384307168202282325 st.data := hbase.words (536, _) (List.mem_of_getElem? (i := 2) rfl)
  refine sum_start H hAr V.placed V.lib.malloc V.lib.mem.fill hSr hG hkept hNp (by omega) n2 (by omega) h.len r13 w536 w176 h.buf.1 hpc hr stop fun c σ2 p ⟨k1, b1, els, hp0, hal, w464, rbx, r12, r13', r10, r8, rbp⟩ pc hrc ↦ ?_
  have f1 : ∀ {o v : Nat}, FrWord m0 o v st.data → clear [(464, 472)] o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v c.data := fun hw hc ho ↦ b1.frame.frWord hw hc ho
  have mO : (out, 24 * (a.nLanes * partsA T a)) ∈ rowBlocks pn a.nTerms 0 (a.nLanes * partsA T a) ++ (out, 24 * (a.nLanes * partsA T a)) :: (blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ pb.blocks)) := List.mem_append_right _ List.mem_cons_self
  refine sums_all H hAr V.placed V.lib.free hSr hG k1 hpos (by omega) (by omega) n2 (by omega) (by omega) (fun t ht ↦ rowAt_keep (hrow t ht) (fun q hq ↦ b1.own _ mO q (range_part (o := 24 * t) (by omega) hq))
      fun q hq ↦ b1.own _ (List.mem_append_left _ (rowBlocks_mem ht)) q (hz t ▸ hq)) hz els (f1 h.parts (by decide) (by omega)) (f1 (h.sizes.words (376, a.nTerms) (by simp)) (by decide) (by omega)) (f1 w40 (by decide) (by omega)) (f1 h.buf.1 (by decide) (by omega))
    rbx r12 r13' r10 r8 rbp pc hrc fun e σ3 k3 b3 els3 ebx e12 pe hre ↦ ?_
  have b4 : BdStay m0 recFrame a.ps [(464, 472)] (blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ pb.blocks)) st.data.dmem e.data.dmem :=
    (b1.weaken (L' := [(464, 472)]) (fun _ hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) (by decide)).trans b3
  refine cont e σ3 ⟨?_, fun w hw ↦ ?_, h.sameA.trans (b4.own.sub fun _ hb ↦ List.mem_append_left _ hb), h.sizes.move b4.frame (by decide), by rw [ebx]; exact ⟨hp0, hal⟩, e12, b3.frame.frWord w464 rfl (by omega), ?_⟩ pe hre
  · rw [ebx]
    refine hbase.move (L := [(464, 472)]) ?_ ?_ (by decide)
    · rw [List.cons_append]; exact k3
    · exact ⟨b4.frame, b4.own.sub fun _ hb ↦ List.mem_append_right _ hb, b4.state⟩
  · refine b4.frame.frWord (h.more w hw) ?_ ?_
    all_goals
      simp only [zeroWords2, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp only <;> decide
  · obtain ⟨q1, q2⟩ := project_sum a.B.terms T a.stack.toArray (nL := a.nLanes) (by rw [hN.laneVars]; rfl)
    have hw : NoWrap p (24 * (a.nLanes * a.nTerms)) := (own_live k3 List.mem_cons_self).2.1
    rw [ebx]
    refine els_array (by rw [q1]; exact hw) ?_
    rw [q1]
    exact els3.congr fun i hi ↦ q2 i hi

end

end

#guard_axioms to_lanes

end ProverAsm.Whir.Rec.Zero
