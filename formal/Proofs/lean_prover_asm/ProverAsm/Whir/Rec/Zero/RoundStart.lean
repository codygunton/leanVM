module

public import ProverAsm.Whir.Rec.Zero.Lanes
public import ProverAsm.Whir.Rec.Zero.RoundWalks
import all ProverAsm.Whir.Rec.Zero.RoundWalks
import ProverAsm.Whir.Rec.Zero.EntryArith
import ProverAsm.Whir.Rec.Zero.EntryKit
import ProverAsm.Whir.Rec.Zero.EntryAlloc
import ProverAsm.Whir.Rec.Zero.ProjectLay
import ProverAsm.Whir.Rec.Zero.LoneLoop
import ProverAsm.Whir.Rec.Zero.TermsMem
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Weights.GlueMem
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Rec.Commit.Root2
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Bus.X64.LayoutTables.Extend.Entry
import ProverAsm.Heavy

/-!
# The rounds over the lanes start (x86-64)

`to_rounds`: from the projections `P` (621, `AtLanes`) to the head of round 0 (697, `AtRound 0`): the `LaneRounds` are moved to word 2176, the challenges' second copy gets its block, or its allocation is refused.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir
open ProverAsm.Whir.Open (BdStay ck_walk bd_of Seen ghosts frameReg frame_slot own_live own_nodup addW andW got_seen got_at malloc_step)
open ProverAsm.Whir.Rec.Commit (nat64 moves_word)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The values of `laneMoves`, from the entry's memory. -/
def laneMoved (a : RecArgs) (d : DataMem) : Nat → Nat
  | 17 => wordOf d a.stackVec 8
  | 18 => a.stackBuf.toNat
  | 19 => a.stack.length
  | 20 => 2 ^ a.laneVars
  | 21 => a.nTerms
  | 22 => wordOf d a.basis 8
  | 23 => wordOf d (off a.basis 8) 8
  | 24 => a.B.a.size
  | 25 => a.nLanes * a.nTerms
  | i => wordOf d (off a.basis (24 + 8 * i)) 8

end

public section

theorem site_rounds : (671, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length := by heavy_decide

/-- The values that are the terms' words. -/
theorem laneMoved_low {a : RecArgs} {d : DataMem} {i : Nat} (h : i < 17) : laneMoved a d i = wordOf d (off a.basis (24 + 8 * i)) 8 := by
  rw [laneMoved.eq_def]
  split <;> omega

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m : MachineData} {pb : PsBufs} {sp : Sponge}
  {lines' : Nat → BitVec 64 × Nat} {k kt kp kf kd ka : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- The block of a `Vec` in the frame. -/
theorem blk_of {q cap s : Nat} {p : BitVec 64} (h1 : FrWord m0 q cap m) (h2 : FrWord m0 (q + 8) p.toNat m) : blkAt m.dmem (fr m0 q) s = if cap = 0 then [] else [(p, s * cap)] := by
  unfold blkAt
  rw [show wordOf m.dmem (fr m0 q) 8 = cap from h1.2, show wordOf m.dmem (off (fr m0 q) 8) 8 = p.toNat from fr_off (m0 := m0) q 8 ▸ h2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A `Vec` of elements in the frame, from its words. -/
theorem vec_of {q cap : Nat} {p : BitVec 64} {xs : List E} (h1 : FrWord m0 q cap m) (h2 : FrWord m0 (q + 8) p.toNat m) (h3 : FrWord m0 (q + 16) xs.length m) (hc : xs.length ≤ cap) (h63 : cap < 2 ^ 63) (hp : p ≠ 0) (ha : p.toNat % 8 = 0)
    (he : EsAt m.dmem p xs) : VecEAt m.dmem (fr m0 q) p xs := by
  have u : ∀ {o v : Nat}, FrWord m0 o v m → UsizeAt m.dmem (fr m0 o) v := fun h ↦ ProverAsm.Bus.X64.LayoutTables.Extend.usizeAt_of_wordAt h (h.2 ▸ ProverAsm.Whir.Rec.Commit.wordOf_lt _ _)
  exact ⟨⟨cap, u h1, fr_off (m0 := m0) q 8 ▸ u h2, fr_off (m0 := m0) q 16 ▸ u h3, hc, h63, hp, ha⟩, he⟩

/-- The blocks in the order of `laneBlocks`. -/
theorem perm_lanes {α : Type} {p q : α} {B C : List α} : (q :: ((p :: B) ++ C)).Perm (([] ++ (B ++ [p] ++ [] ++ [q])) ++ C) := by
  rw [show ([] ++ (B ++ [p] ++ [] ++ [q])) ++ C = B ++ p :: (q :: C) by simp, List.cons_append]
  exact (List.Perm.swap p q _).trans ((List.perm_middle.symm.cons p).trans List.perm_middle.symm)

/-- Elements in a held block that is the same. -/
theorem es_own {d d' : DataMem} {p : BitVec 64} {xs : List E} {n : Nat} {bs : List (BitVec 64 × Nat)} (h : EsAt d p xs) (ho : OwnSame bs d d') (hb : (p, 24 * n) ∈ bs) (hn : xs.length = n) : EsAt d' p xs := by
  subst hn
  refine ⟨h.1, fun i hi ↦ (ho _ hb _ (inRange_lt' ?_)).trans (h.2 i hi)⟩
  rw [ProverX64V3Clmul.Whir.Chunks.es_length] at hi
  exact hi

/-- The words that move, at 621. -/
theorem moved_words (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hN : Nums a) (h : ProjectWords a m0 m) (hc : FrWord m0 464 (a.nLanes * a.nTerms) m) : ∀ i < 26, FrWord m0 (laneMoves.getD i (0, 0)).1 (laneMoved a m0.dmem i) m := by
  intro i hi
  by_cases h17 : i < 17
  · have e1 : (laneMoves.getD i (0, 0)).1 = 3136 + 8 * i := by interval_cases i <;> rfl
    have e2 : laneMoved a m0.dmem i = wordOf m0.dmem (off a.basis (24 + 8 * i)) 8 := laneMoved_low h17
    rw [e1, e2]
    have h2 := (arg_words hE hN).basis (3 + i) (by omega)
    rw [nat64 (ProverAsm.Whir.Rec.Commit.wordOf_lt _ _), show 8 * (3 + i) = 24 + 8 * i by omega] at h2
    have h3 := h.terms.sub (o := 8 * i) (k := 8) (by omega)
    rw [off_off, ← fr_off] at h3
    exact word_moved h3 h2
  · have U : ∀ (i q v : Nat), (laneMoves.getD i (0, 0)).1 = q → laneMoved a m0.dmem i = v → FrWord m0 q v m → FrWord m0 (laneMoves.getD i (0, 0)).1 (laneMoved a m0.dmem i) m := fun i q v e1 e2 h ↦ by rw [e1, e2]; exact h
    have w : ∀ (q v : Nat), (q, v) ∈ [(16, a.stack.length), (48, a.stackBuf.toNat), (88, a.nTerms), (96, a.B.a.size), (184, 2 ^ a.laneVars), (208, wordOf m0.dmem (off a.basis 8) 8), (280, wordOf m0.dmem a.basis 8), (376, a.nTerms), (560, wordOf m0.dmem a.stackVec 8)] →
      FrWord m0 q v m := fun q v hx ↦ h.words (q, v) hx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
    · exact U 17 560 (wordOf m0.dmem a.stackVec 8) (by decide) rfl (w 560 _ (List.mem_of_getElem? (i := 8) rfl))
    · exact U 18 48 a.stackBuf.toNat (by decide) rfl (w 48 _ (List.mem_of_getElem? (i := 1) rfl))
    · exact U 19 16 a.stack.length (by decide) rfl (w 16 _ (List.mem_of_getElem? (i := 0) rfl))
    · exact U 20 184 (2 ^ a.laneVars) (by decide) rfl (w 184 _ (List.mem_of_getElem? (i := 4) rfl))
    · exact U 21 88 a.nTerms (by decide) rfl (w 88 _ (List.mem_of_getElem? (i := 2) rfl))
    · exact U 22 280 (wordOf m0.dmem a.basis 8) (by decide) rfl (w 280 _ (List.mem_of_getElem? (i := 6) rfl))
    · exact U 23 208 (wordOf m0.dmem (off a.basis 8) 8) (by decide) rfl (w 208 _ (List.mem_of_getElem? (i := 5) rfl))
    · exact U 24 96 a.B.a.size (by decide) rfl (w 96 _ (List.mem_of_getElem? (i := 3) rfl))
    · exact U 25 464 (a.nLanes * a.nTerms) (by decide) rfl hc

/-- **The table `A` of the entry**, in any state that left its block. -/
theorem basis_es (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) {d : DataMem} (h : OwnSame (blkAt m0.dmem a.basis 24) m0.dmem d) : ∃ cap, wordOf m0.dmem a.basis 8 = cap ∧ a.B.a.size ≤ cap ∧ cap < 2 ^ 63 ∧
    ptrAt m0.dmem a.basis ≠ 0 ∧ (ptrAt m0.dmem a.basis).toNat % 8 = 0 ∧ (ptrAt m0.dmem a.basis).toNat = wordOf m0.dmem (off a.basis 8) 8 ∧ EsAt d (ptrAt m0.dmem a.basis) a.B.a.toList := by
  obtain ⟨p, hv⟩ := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  obtain ⟨e1, -, -, hw, hin⟩ := vec_in hv
  obtain ⟨⟨cap, h1, h2, h3⟩, h4, h5, h6, h7, h8, hel⟩ := hv
  rw [Array.length_toList] at h2
  refine ⟨cap, (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h1).2, h2, h3, e1 ▸ h6, e1 ▸ h7, e1 ▸ (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h4).2.symm, e1 ▸ ProverAsm.Whir.Rec.Weights.es_of hw fun j hj i hi ↦ ?_⟩
  obtain ⟨b, hb, hq⟩ := hin (p + BitVec.ofNat 64 (24 * j + i)) (inRange_lt' (by omega))
  rw [h b hb _ hq]
  have := hel j hj i (by rw [NativeProver.Transcript.length_toBytes]; exact hi)
  rw [off, off_add] at this
  rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, List.getElem?_eq_getElem (by rw [NativeProver.Transcript.length_toBytes]; exact hi), Option.getD_some]

/-- What moves, at 697: the words, one by one. -/
theorem moved_moves (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hN : Nums a) (h : ∀ i < 26, FrWord m0 (laneMoves.getD i (0, 0)).2 (laneMoved a m0.dmem i) m) :
    Commit.Moves m0.dmem m.dmem a.stackVec (fr m0 2176) 24 ∧ Commit.Moves m0.dmem m.dmem (off a.basis 24) (fr m0 2200) 136 := by
  have hw := arg_words hE hN
  have hl : ∀ {v : Nat} {p : BitVec 64}, ProverAsm.Runtime.WordAt m0.dmem p 8 (BitVec.ofNat 64 v).toNat → v < 2 ^ 64 → ProverAsm.Runtime.WordAt m0.dmem p 8 v := fun h hv ↦ nat64 hv ▸ h
  have T : ∀ (i q v : Nat), i < 26 → (laneMoves.getD i (0, 0)).2 = q → laneMoved a m0.dmem i = v → FrWord m0 q v m := fun i q v hi e1 e2 ↦ by rw [← e1, ← e2]; exact h i hi
  have t0 := T 17 2176 (wordOf m0.dmem a.stackVec 8) (by decide) (by decide) rfl
  have t1 := T 18 2184 a.stackBuf.toNat (by decide) (by decide) rfl
  have t2 := T 19 2192 a.stack.length (by decide) (by decide) rfl
  refine ⟨moves_words (n := 3) fun j hj ↦ ?_, moves_words (n := 17) fun j hj ↦ ⟨wordOf m0.dmem (off a.basis (24 + 8 * j)) 8, ?_, ?_⟩⟩
  · rw [← fr_off]
    interval_cases j
    · exact ⟨_, by rw [off_zero]; exact hl hw.cap (ProverAsm.Whir.Rec.Commit.wordOf_lt _ _), t0⟩
    · exact ⟨_, hw.buf, t1⟩
    · exact ⟨_, hl hw.len (t2.2 ▸ ProverAsm.Whir.Rec.Commit.wordOf_lt _ _), t2⟩
  · have h2 := hw.basis (3 + j) (by omega)
    rw [nat64 (ProverAsm.Whir.Rec.Commit.wordOf_lt _ _), show 8 * (3 + j) = 24 + 8 * j by omega] at h2
    rw [off_off]
    exact h2
  · have h3 := h j (by omega)
    rw [show (laneMoves.getD j (0, 0)).2 = 2200 + 8 * j by interval_cases j <;> rfl, show laneMoved a m0.dmem j = wordOf m0.dmem (off a.basis (24 + 8 * j)) 8 from laneMoved_low hj] at h3
    rw [← fr_off]
    exact h3

/-- **From 621 to 697**: round 0 starts. -/
theorem to_rounds (V : ProjEnv rt S Sd σ T pool wp tb cell sc a W m0 k kt kp kf kd ka) (h : AtLanes rt S σ T pool wp tb cell sc a m0 σ' lines' pb sp T st.data) (hpc : st.pc = Host.addrOf (k + 621)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2, AtRound rt S σ T pool wp tb cell sc a m0 σ2 lines' pb sp T 0 st'.data → st'.pc = Host.addrOf (k + 697) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of V.pre V.img V.tbs
  have hAr := args_of V.pre V.img
  have hN := nums V.pre V.shape
  have hfr : recFrame = 7816 := rfl
  have hro := V.room
  have hsk := V.stack
  have hdr : drainFrame = 128 := rfl
  have hfrm : ProverX64V3Clmul.Whir.Project.frames = 13968 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have hSr : rt.budget + (recFrame + 8) ≤ S := by omega
  have hG : ∀ i < 8, GotApart (off (off (rspOf m0) 8) i) 1 := fun i hi l hl j hj hx ↦ V.pre.arg.2.1 l hl j hj (by rw [ProverAsm.Whir.Open.one_eq hx]; exact inRange_lt' hi)
  have smal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have W0 := moved_words V.pre hN h.sizes h.cap
  have hv64 : ∀ i < 26, laneMoved a m0.dmem i < 2 ^ 64 := fun i hi ↦ (W0 i hi).2 ▸ ProverAsm.Whir.Rec.Commit.wordOf_lt _ _
  have hk := h.base.kept
  obtain ⟨rest, hrest⟩ : ∃ rest, rest = stayBlocks a m0.dmem ++ pb.blocks := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, reg st.data .rbx = p := ⟨_, rfl⟩
  obtain ⟨N, hNe⟩ : ∃ N, N = a.nLanes * a.nTerms := ⟨_, rfl⟩
  rw [hp, ← hNe, ← hrest] at hk
  have hlen : N < 2 ^ 64 := by have := hv64 25 (by decide); rw [show laneMoved a m0.dmem 25 = a.nLanes * a.nTerms from rfl] at this; omega
  let g : Nat → BitVec 64 := fun j ↦ if j < 22 then ghosts m0 recFrame [0, gotAddr "malloc", p, BitVec.ofNat 64 N] j else BitVec.ofNat 64 (laneMoved a m0.dmem (j - 22))
  have sp : ∀ {A : Cut2} {g : Nat → BitVec 64} {σ' : RtState} {own : List (BitVec 64 × Nat)} {m : MachineData}, CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m →
      (A.regions g)[0]? = some (frameReg m0 recFrame 8) → rspOf m = (Sym.ptr 0 8).eval (A.envAt k g m) := fun ck h ↦ (show rspOf _ = _ from ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr h 0).symm)
  have word : ∀ {A : Cut2} {g : Nat → BitVec 64} {m : MachineData} {o v : Nat} {s : Sym}, (A.regions g)[0]? = some (frameReg m0 recFrame 8) → FrWord m0 o v m → (s.eval (A.envAt k g m)).toNat = v →
      ProverAsm.Runtime.WordAt m.dmem ((A.envAt k g m).base 0 + BitVec.ofNat 64 (o + 8)) 8 (s.eval (A.envAt k g m)).toNat := fun {A g m o v s} h hw e ↦ by
    rw [e, show (A.envAt k g m).base 0 = (frameReg m0 recFrame 8).1 from congrArg (fun o ↦ (o.map (·.1)).getD 0) h]
    exact ProverAsm.Whir.Open.fr_word (n := 8) hw
  have WW : ∀ {A : Cut2} {g : Nat → BitVec 64} {m : MachineData} {lf : Leaf} {c : MachineState} {o : Nat} {v : Sym} {u : Nat}, lf.Holds (A.envAt k g m) k c → (A.regions g)[0]? = some (frameReg m0 recFrame 8) → hasWord A lf.S 0 (o + 8) v = true →
      (v.eval (A.envAt k g m)).toNat = u → FrWord m0 o u c.data := fun {A g m _ _ o v _} hl h h2 e ↦ by
    have : ProverAsm.Runtime.WordAt _ _ 8 (v.eval (A.envAt k g m)).toNat := leaf_word hl.1 h2 h
    rw [e] at this
    have e2 : rspOf m0 - BitVec.ofNat 64 (recFrame + 8) + BitVec.ofNat 64 (o + 8) = slot m0 recFrame o := frame_slot (n := 8) o
    exact Eq.mp (congrArg (fun x ↦ ProverAsm.Runtime.WordAt _ x 8 _) e2) this
  have hs1 := h.base.words
  refine ck_walk (rs := [(gotAddr "malloc", 8)]) (g := g) H hS hAr V.placed hk (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wRa (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
    (fun r hr ↦ List.mem_singleton.mp hr ▸ got_seen H hG hk smal) (List.pairwise_singleton _ _) hpc ?_ ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl hr1 K ↦ ?_, trivial⟩
  · intro q hq
    simp only [atRa, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    exacts [sp hk rfl, hp, h.len.trans (congrArg (BitVec.ofNat 64) hNe.symm)]
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hi, hx⟩ := List.mem_zipIdx' hx
      have hi : i < 26 := hi
      have h1 := W0 i hi
      rw [show laneMoves.getD i (0, 0) = x by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hx]; rfl] at h1
      refine word rfl h1 ?_
      show (g (22 + i)).toNat = _
      rw [show g (22 + i) = BitVec.ofNat 64 (laneMoved a m0.dmem i) by show (if 22 + i < 22 then _ else BitVec.ofNat 64 (laneMoved a m0.dmem (22 + i - 22))) = _; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left], nat64 (hv64 i hi)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact word rfl (hs1 (216, 6) (List.mem_of_getElem? (i := 0) rfl)) rfl
      · exact word rfl (hs1 (536, 384307168202282325) (List.mem_of_getElem? (i := 2) rfl)) rfl
      · show ProverAsm.Runtime.WordAt _ (gotAddr "malloc" + BitVec.ofNat 64 0) 8 _
        rw [show gotAddr "malloc" + BitVec.ofNat 64 0 = gotAddr "malloc" from BitVec.add_zero _]
        exact ((got_at hk).1 _ smal).1
  · intro q hq
    rw [List.mem_singleton.mp hq]
    rfl
  obtain ⟨a1, a2, -⟩ := K (o := 0) (f' := recFrame + 8) [(0, 0, 8), (0, 2184, 2432)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨rfl, by show 8 + 40 ≤ recFrame; decide⟩
    · exact ⟨rfl, by show 2432 + 40 ≤ recFrame; decide⟩)
  have out0 : ∀ {bs : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {d d' : DataMem}, BdStay m0 recFrame a.ps L (bs.filter (· ∉ ([] : List (BitVec 64 × Nat)))) d d' → BdStay m0 recFrame a.ps L bs d d' := fun h ↦
    ⟨h.frame, h.own.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, decide_eq_true List.not_mem_nil⟩, h.state⟩
  have a2 := out0 a2
  -- The words of the moved `LaneRounds`.
  have F1 : ∀ i < 26, FrWord m0 (laneMoves.getD i (0, 0)).2 (laneMoved a m0.dmem i) s1.data := fun i hi ↦
    WW (v := .var (22 + i)) hl rfl ((show ∀ i < 26, hasWord atRa wRa.S0 0 ((laneMoves.getD i (0, 0)).2 + 8) (.var (22 + i)) = true by decide +kernel) i hi) (by
      show (g (22 + i)).toNat = _
      rw [show g (22 + i) = BitVec.ofNat 64 (laneMoved a m0.dmem i) by show (if 22 + i < 22 then _ else BitVec.ofNat 64 (laneMoved a m0.dmem (22 + i - 22))) = _; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left], nat64 (hv64 i hi)])
  have p1 : FrWord m0 2368 p.toNat s1.data := WW (v := .var 20) hl rfl (by decide +kernel) rfl
  have n1 : FrWord m0 2376 N s1.data := WW (v := .var 21) hl rfl (by decide +kernel) (nat64 hlen)
  have c1 : FrWord m0 2384 0 s1.data := WW (v := .lit 0) hl rfl (by decide +kernel) rfl
  have e1 : FrWord m0 2392 (8 : BitVec 64).toNat s1.data := WW (v := .lit 8) hl rfl (by decide +kernel) rfl
  have l1 : FrWord m0 2400 0 s1.data := WW (v := .lit 0) hl rfl (by decide +kernel) rfl
  have hdi : reg s1.data .rdi = BitVec.ofNat 64 144 := hl.1.regs .rdi (.lit 144) rfl
  refine malloc_step (F := recFrame) (n := 8) (N := 144) H hAr V.lib.malloc hSr (by decide) (by decide) a1 hl.2.2.1 (by rw [hdi]; rfl) (by decide) hr1 fun s2 σ2 hpc2 hsp2 ⟨_, hf2, hs2, hps2⟩ hr12 hr2 hcase ↦ ?_
  have b2 := a2.trans ⟨hf2, hs2, hps2⟩
  have p2 : s2.pc = Host.addrOf (k + 672) := hpc2.trans hl.2.2.2
  obtain ⟨q, hq⟩ : ∃ q, reg s2.data .rax = q := ⟨_, rfl⟩
  obtain ⟨own2, ck2, hsub, hax, hrf⟩ : ∃ own2, CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines' own2 s2.data ∧ (∀ b ∈ ((p, 24 * N) :: blkAt m0.dmem a.basis 24) ++ rest, b ∈ own2) ∧
      ((q = 0 ∨ q ≠ 0 ∧ q.toNat % 8 = 0 ∧ own2 = (q, 144) :: (((p, 24 * N) :: blkAt m0.dmem a.basis 24) ++ rest))) ∧ (q = 0 → Host.refuses) := by
    rw [hq] at hcase
    rcases hcase with ⟨e, hrf, hk2⟩ | ⟨e, hal, -, hk2⟩
    · exact ⟨_, hk2, fun _ h ↦ h, .inl e, fun _ ↦ hrf⟩
    · exact ⟨_, hk2, fun _ h ↦ List.mem_cons_of_mem _ h, .inr ⟨e, hal 3 (by decide) (by omega), rfl⟩, fun h ↦ absurd h e⟩
  have f2 : ∀ {o v : Nat}, FrWord m0 o v st.data → clear [(0, 0), (2176, 2424)] o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v s2.data := fun hw hc ho ↦ b2.frame.frWord hw hc ho
  have w8 : FrWord m0 8 (tb + addrOf inTaskDtpoffLabel).toNat st.data := h.more (8, _) (List.mem_of_getElem? (i := 0) rfl)
  have w78 : FrWord m0 7824 a.ps.toNat st.data := hs1 (7824, _) (List.mem_of_getElem? (i := 9) rfl)
  let g2 := ghosts m0 recFrame [q, tb + addrOf inTaskDtpoffLabel, a.ps]
  refine ck_walk (s0 := s2) (rs := []) (g := g2) H hS hAr V.placed ck2 (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wRb (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
    (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil p2 ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨rfl, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 _ ↦ ?_, fun s3 hl3 hr3 K3 ↦ ?_, trivial⟩
  · intro q' hq'
    simp only [atRb, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    exacts [sp ck2 rfl, hq]
  · intro w hw
    simp only [atRb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact word rfl (f2 (hs1 (216, 6) (List.mem_of_getElem? (i := 0) rfl)) (show clear _ 216 = true by decide) (by show 216 + 8 ≤ _; omega)) rfl
    · exact word rfl (f2 w8 (by decide) (by omega)) rfl
    · exact word rfl (f2 w78 (by decide) (by omega)) rfl
  · have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 q q) (BitVec.ofNat 64 0) = true := hl3.2.1.1
    rw [andW] at e
    have h9 : reg s2.data .rax = 0 := hq.trans ((ProverAsm.Whir.Rec.Weights.is_eq e).mpr rfl)
    refine .done _ (stop _ (rec_lib (fails := (· = 0)) site_rounds rfl hr1 hl.2.2.1 hl.2.2.2 hr12 hpc2 hsp2 h9 hr3 (.inl ⟨hl3.2.2.1, ?_, hrf (hq.symm.trans h9)⟩)))
    rw [show reg s3.data .rdi = _ from hl3.1.regs .rdi (.lit 8) rfl]
    exact (show BitVec.ofNat 64 8 ≠ 0 by decide)
  have e0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 q q) (BitVec.ofNat 64 0) = false := hl3.2.1.1
  rw [andW] at e0
  have hq0 : q ≠ 0 := fun h ↦ absurd ((ProverAsm.Whir.Rec.Weights.is_eq e0).mp h) Bool.false_ne_true
  obtain ⟨-, hal, rfl⟩ := hax.resolve_left hq0
  obtain ⟨k3, b3, -⟩ := K3 (o := 8) (f' := recFrame) [(0, 680, 688), (0, 696, 720), (0, 736, 744), (0, 928, 936)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨rfl, by show 688 + 40 ≤ recFrame; decide⟩
    · exact ⟨rfl, by show 720 + 40 ≤ recFrame; decide⟩
    · exact ⟨rfl, by show 744 + 40 ≤ recFrame; decide⟩
    · exact ⟨rfl, by show 936 + 40 ≤ recFrame; decide⟩)
  have b3 : BdStay m0 recFrame a.ps [(672, 680), (688, 712), (728, 736), (920, 928)] (((p, 24 * N) :: blkAt m0.dmem a.basis 24) ++ rest) s2.data.dmem s3.data.dmem := (out0 b3).weaken (fun _ hb ↦ List.mem_cons_of_mem _ hb) (by decide)
  have b9 := b2.trans b3
  have f1 : ∀ {o v : Nat}, FrWord m0 o v s1.data → clear [(672, 680), (688, 712), (728, 736), (920, 928)] o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v s3.data := fun hw hc ho ↦ b3.frame.frWord (hf2.frWord hw rfl ho) hc ho
  have F3 : ∀ i < 26, FrWord m0 (laneMoves.getD i (0, 0)).2 (laneMoved a m0.dmem i) s3.data := fun i hi ↦ by
    have hb : ∀ i < 26, clear [(672, 680), (688, 712), (728, 736), (920, 928)] (laneMoves.getD i (0, 0)).2 = true ∧ (laneMoves.getD i (0, 0)).2 + 8 ≤ 2432 := by decide
    exact f1 (F1 i hi) (hb i hi).1 (by have := (hb i hi).2; omega)
  have T3 : ∀ (i q v : Nat), i < 26 → (laneMoves.getD i (0, 0)).2 = q → laneMoved a m0.dmem i = v → FrWord m0 q v s3.data := fun i q v hi e1 e2 ↦ by rw [← e1, ← e2]; exact F3 i hi
  have q1 : FrWord m0 688 6 s3.data := WW (v := .lit 6) hl3 rfl (by decide +kernel) rfl
  have q2 : FrWord m0 696 q.toNat s3.data := WW (v := .var 18) hl3 rfl (by decide +kernel) rfl
  have q3 : FrWord m0 704 0 s3.data := WW (v := .lit 0) hl3 rfl (by decide +kernel) rfl
  have ps8 : FrWord m0 920 (off a.ps 8).toNat s3.data := WW (v := .bin .add .W64 (.var 20) (.lit 8)) hl3 rfl (by decide +kernel) (congrArg BitVec.toNat (addW a.ps (BitVec.ofNat 64 8)))
  obtain ⟨m1, m2⟩ := moved_moves V.pre hN F3
  have sA : OwnSame (blkAt m0.dmem a.basis 24) m0.dmem s3.data.dmem := h.sameA.trans (b9.own.sub fun _ hb ↦ List.mem_append_left _ (List.mem_cons_of_mem _ hb))
  obtain ⟨cap, d1, d2, d3, d4, d5, d6, d7⟩ := basis_es V.pre sA
  have r1 := T3 22 2336 cap (by decide) rfl d1
  have r2 := T3 23 2344 (ptrAt m0.dmem a.basis).toNat (by decide) rfl d6.symm
  have r3 := T3 24 2352 a.B.a.size (by decide) rfl rfl
  have r4 := T3 25 2360 N (by decide) rfl hNe.symm
  have v1 := f1 p1 (by decide) (by omega)
  have v2 := f1 n1 (by decide) (by omega)
  have v3 := f1 c1 (by decide) (by omega)
  have v4 := f1 e1 (by decide) (by omega)
  have v5 := f1 l1 (by decide) (by omega)
  have hsz : a.stack.toArray.size / 2 ^ a.B.terms.laneVars = a.nLanes := by rw [hN.laneVars]; rfl
  have hP0 := (project_sum a.B.terms T a.stack.toArray hsz).1
  have hP : (a.B.terms.project T a.stack.toArray).size = N := hP0.trans hNe.symm
  have hp0 := h.rbx
  rw [hp] at hp0
  have h1 := h.rows
  rw [hp] at h1
  have esP : EsAt s3.data.dmem p (a.B.terms.project T a.stack.toArray).toList := es_own h1 b9.own (List.mem_append_left _ List.mem_cons_self) (by rw [Array.length_toList, hP])
  have esN : ∀ {q : BitVec 64}, EsAt s3.data.dmem q [] := fun {q} ↦ ⟨by show q.toNat + 24 * 0 ≤ _; have := q.isLt; omega, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  have hN63 : 24 * N < 2 ^ 63 := by
    have := (own_live hk (b := (p, 24 * N)) (by rw [List.cons_append]; exact List.mem_cons_self)).2.2.2.1
    simp only at this
    omega
  have hPl : (a.B.terms.project T a.stack.toArray).toList.length = N := by rw [Array.length_toList, hP]
  have hN0 : 0 < N := by
    have := (own_live hk (b := (p, 24 * N)) (by rw [List.cons_append]; exact List.mem_cons_self)).2.2.2.2.1
    simp only at this; omega
  -- The held blocks.
  have g1 : blkAt s3.data.dmem (fr m0 2336) 24 = blkAt m0.dmem a.basis 24 := by
    rw [blk_of r1 r2, ← d1]
    unfold blkAt ptrAt
    rfl
  have g2' : blkAt s3.data.dmem (fr m0 2360) 24 = [(p, 24 * N)] := by rw [blk_of r4 v1, ite_eq_right (by omega)]
  have g3 : blkAt s3.data.dmem (fr m0 2384) 24 = [] := by rw [blk_of v3 v4, ite_eq_left rfl]
  have g4 : blkAt s3.data.dmem (fr m0 688) 24 = [(q, 144)] := by rw [blk_of q1 q2, ite_eq_right (by decide)]
  have hlb : laneBlocks m0 2176 s3.data = blkAt m0.dmem a.basis 24 ++ [(p, 24 * N)] ++ [] ++ [(q, 144)] := by
    unfold laneBlocks
    rw [show 2176 + 160 = 2336 from rfl, show 2176 + 184 = 2360 from rfl, show 2176 + 208 = 2384 from rfl, g1, g2', g3, g4]
  have pm := perm_lanes (p := (p, 24 * N)) (q := (q, 144)) (B := blkAt m0.dmem a.basis 24) (C := rest)
  have k4 := ProverAsm.Whir.Rec.Rounds.kept_sub k3 (fun b hb ↦ pm.mem_iff.mpr hb) (pm.nodup_iff.mp (own_nodup k3))
  have b10 := b9.weaken (L' := [(672, 680), (688, 712), (728, 736), (920, 928), (2176, 2424)]) (fun _ h ↦ h) (by decide)
  have r13 : reg s3.data .r13 = tb + addrOf inTaskDtpoffLabel := hl3.1.regs .r13 (.var 19) rfl
  have rdi : reg s3.data .rdi = BitVec.ofNat 64 0 := hl3.1.regs .rdi (.lit 0) rfl
  refine cont s3 σ2 ⟨⟨?_, fun w hw ↦ ?_, ⟨m1, m2, ?_, ?_, ?_, ?_, ?_⟩, ⟨q, ?_, q1⟩, r13⟩, by decide, rdi, ps8⟩ hl3.2.2 (hr2.trans hr3)
  · rw [hlb]
    refine h.base.move (L := [(672, 680), (688, 712), (728, 736), (920, 928), (2176, 2424)]) ?_ ?_ (by decide)
    · rw [← hrest]; exact k4
    · rw [← hrest]; exact ⟨b10.frame, b10.own.sub fun _ hb ↦ List.mem_append_right _ hb, b10.state⟩
  · refine b10.frame.frWord (h.more w hw) ?_ ?_
    all_goals
      simp only [zeroWords2, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp only <;> decide
  · exact ⟨_, vec_of (q := 2336) r1 r2 (Array.length_toList ▸ r3) (Array.length_toList ▸ d2) d3 d4 d5 d7⟩
  · exact ⟨p, vec_of (q := 2360) r4 v1 (hPl.symm ▸ v2) (Nat.le_of_eq hPl) (by omega) hp0.1 hp0.2 esP⟩
  · exact ⟨8, vec_of (q := 2384) v3 v4 v5 (Nat.le_refl 0) (by decide) (by decide) (by decide) esN⟩
  · exact T3 20 2408 _ (by decide) rfl rfl
  · exact T3 21 2416 _ (by decide) rfl rfl
  · exact vec_of q1 q2 q3 (Nat.zero_le 6) (by decide) hq0 hal esN

end

end

#guard_axioms to_rounds

end ProverAsm.Whir.Rec.Zero
