module

public import ProverAsm.Bus.X64.Balance.Leaves.Job
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Bus.X64.Balance.Steps.Scan
import ProverAsm.Heavy

/-!
# The parts of a leaves' cut, across a step

`blocksOk_keep`, `groupsOk_keep`, `tasksOk_keep`, `sent_keep`: each part of a cut of `build_leaves` holds after a step that leaves its bytes (`Stay`). `stay_rt`, `stay_disp`: what a call into the runtime and a dispatch leave.
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.TranscriptTier (VecHdr)

@[expose] public section

/-- The ranges `L` are clear of the words of `BlocksOk`, `GroupsOk` and `TasksOk`. -/
def leavesClear (L : List (Nat × Nat)) : Bool :=
  clear L 872 24 && clear L 648 24 && clear L 1096 && clear L 640 && clear L 672 && clear L 816 24 && clear L 848 24 && (List.range 3).all fun l ↦ clear L (1112 + 8 * l) && clear L (1896 + 64 * l)

/-- The `ProverState` itself, a region that the body may write. -/
def psRegion (c : Call) : BitVec 64 × Nat := (balancePs c.m0, proverStateBytes)

end

public section

section
variable {own bs : List (BitVec 64 × Nat)} {d d' : DataMem} {p : BitVec 64} {buf : BitVec 64 × Nat} {terms : Nat → BitVec 64 × Nat} {lbs : List LeafBlock}

/-- A `Vec<LeafBlock>` across a step that leaves it. -/
theorem leafBlocksAt_keep (h : LeafBlocksAt d p buf terms lbs) (he : Eqs d d' p 24) (hs : OwnSame bs d d') (hb : ∀ b ∈ lbBlocks buf terms lbs.length, b ∈ bs) : LeafBlocksAt d' p buf terms lbs := by
  obtain ⟨hv, hw, hl⟩ := h
  have e0 := Eqs.ofOwn hs (held_vb (b := buf) (fun b hb' ↦ hb b (List.mem_append_left _ hb')) hv.le)
  refine ⟨hv.keep he, hw, fun j hj ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hl j hj
  refine ⟨ProverAsm.Bus.X64.Balance.Steps.lb_agree h1 (e0.sub (by omega)) (Eqs.ofOwn hs (held_vb (b := terms j) (fun b hb' ↦ hb b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb'⟩))) h3)),
    (e0.sub (by omega)).usize h2, h3⟩

end

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
  {own own' bs : List (BitVec 64 × Nat)} {δ δ' : Nat} {L : List (Nat × Nat)} {pv : VecHdr} {bytes : List UInt8} {W : BitVec 64 → Prop} {Sr : Nat}

/-- **The leaves' blocks and the columns**, across a step. -/
theorem blocksOk_keep (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hb' : Body c σ'' lines' own' δ' m') (h : BlocksOk c s B m) (hs : Stay c L bs m m') (hc : leavesClear L = true) (ho : ∀ b ∈ B.blocks c.a s, b ∈ bs) :
    BlocksOk c s B m' := by
  simp only [leavesClear, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, -⟩, -⟩, -⟩, -⟩, c4⟩ := hc
  have hcl := cols_length hE
  refine ⟨h.cols.keep (hs.eqs c1 (by omega)), ?_, leafBlocksAt_keep h.blocks (hs.eqs c2 (by omega)) hs.own fun b hb ↦ ho b (List.mem_append_right _ hb), fun l hl ↦ hs.fw (h.lens l hl) (c4 l hl).1 (by omega),
    fun l hl ↦ hs.fw (h.counts l hl) (c4 l hl).2 (by omega), hs.fw h.nPub c3 (by omega)⟩
  obtain ⟨n1, n2, n3⟩ := h.colsAt
  have e0 : Eqs m.dmem m'.dmem B.cols (16 * (c.a.cols.length + 16)) := hs.held (held_vb (b := (B.cols, c.a.cols.length + 16)) (fun b hb ↦ ho b (List.mem_append_left _ hb)) (Nat.le_refl _))
  refine ⟨n1, n2, fun i hi ↦ ?_⟩
  have hi : i < (colsOfCall c).length := hi
  obtain ⟨e1, e2, e3, e4, e5⟩ := n3 i hi
  have ec : (colsOfCall c).getD i [] = (colsOfCall c)[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have he : Eqs m.dmem m'.dmem ((colBufsOf c).getD i 0) (8 * (colsOfCall c)[i].length) := fun t ht ↦ by
    have := col_inputs hE hi (t := t) (by rw [ec]; exact ht)
    exact (hb'.inputs hE this).trans (hb.inputs hE this).symm
  exact ⟨(e0.sub (by omega)).usize e1, (e0.sub (by omega)).usize e2, e3, e4, he.ks e5⟩

omit [Host] in
/-- **The shapes and the groups**, across a step. -/
theorem groupsOk_keep {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} (h : GroupsOk c G shs gs m) (hs : Stay c L bs m m') (hc : leavesClear L = true) (ho : ∀ b ∈ G.blocks gs, b ∈ bs) : GroupsOk c G shs gs m' := by
  simp only [leavesClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨-, c1⟩, c2⟩, c3⟩, -⟩ := hc.1
  have e1 : Eqs m.dmem m'.dmem G.shapes.1 (16 * shs.length) := hs.held (held_vb (b := G.shapes) (fun b hb ↦ ho b (List.mem_append_left _ (List.mem_append_left _ hb))) h.shapes.1)
  have e2 : Eqs m.dmem m'.dmem G.buf.1 (24 * gs.length) := hs.held (held_vb (b := G.buf) (fun b hb ↦ ho b (List.mem_append_left _ (List.mem_append_right _ hb))) h.groups.1.le)
  refine ⟨hs.fw h.shapesCap c1 (by omega), hs.fw h.shapesPtr c2 (by omega), ⟨h.shapes.1, fun i hi ↦ ?_⟩, ⟨h.groups.1.keep (hs.eqs c3 (by omega)), h.groups.2⟩, fun g hg ↦ ?_⟩
  · obtain ⟨a1, a2⟩ := h.shapes.2 i hi
    exact ⟨(e1.sub (by omega)).usize a1, (e1.sub (by omega)).usize a2⟩
  · refine leafBlocksAt_keep (h.each g hg) (e2.sub (by omega)) hs.own fun b hb ↦ ho b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩))
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]

omit [Host] in
/-- **The tasks**, across a step. -/
theorem tasksOk_keep {xs : List (Nat × Nat × Nat)} (h : TasksOk c ts xs m) (hs : Stay c L bs m m') (hc : leavesClear L = true) (ho : ∀ b ∈ vb 24 ts, b ∈ bs) : TasksOk c ts xs m' := by
  simp only [leavesClear, Bool.and_eq_true] at hc
  have e1 : Eqs m.dmem m'.dmem ts.1 (24 * xs.length) := hs.held (held_vb (b := ts) ho h.1.le)
  refine ⟨h.1.keep (hs.eqs hc.1.2 (by omega)), h.2.1, fun i hi ↦ ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2.2 i hi
  exact ⟨(e1.sub (by omega)).usize a1, (e1.sub (by omega)).usize a2, (e1.sub (by omega)).usize a3⟩

/-- **The transcript**, across a step that leaves the `ProverState` and its blocks. -/
theorem sent_keep (h : Sent c pv sp bytes σ' m) (hb' : Body c σ'' lines' own' δ' m') (hs : OwnSame bs m.dmem m'.dmem) (h1 : psRegion c ∈ bs) (h2 : ∀ b ∈ psBlocks c pv, b ∈ bs ∧ b ∈ own') : Sent c pv sp bytes σ'' m' :=
  ⟨h.1, ProverAsm.Transcript.X64Tier.ProverStateAt.keepF_rt h.2 (fun b hb _ ↦ hb'.call.own.live b (h2 b hb).2) (R := fun q ↦ m'.dmem.get? q ≠ m.dmem.get? q) (fun q hq ↦ Classical.not_not.mp hq) fun q ⟨b, hb, hq⟩ hn ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hn (hs _ h1 q hq)
    · exact hn (hs b (h2 b hb).1 q hq)⟩

/-! ## What a call leaves -/

omit [Host] in
/-- The `ProverState` and the held blocks `bs`, as regions that a step may write but does not. -/
theorem mine_of (hb : ∀ b ∈ bs, b = psRegion c ∨ b ∈ own) {b : BitVec 64 × Nat} (hm : b ∈ bs) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Mine c.S (balancePs c.m0) own c.m0 q :=
  (hb b hm).elim (fun e ↦ .inr (.inl (by rw [e] at hq; exact hq))) fun h ↦ .inr (.inr ⟨b, h, hq⟩)

/-- Such a region is off the stack. -/
theorem mine_stk (hE : AtEntry c) (h : Body c σ' lines own δ m) (hb : ∀ b ∈ bs, b = psRegion c ∨ b ∈ own) {b : BitVec 64 × Nat} (hm : b ∈ bs) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ scratchRet c.m0 c.S q :=
  (hb b hm).elim (fun e hx ↦ hE.home.stk_blocks hx ⟨_, List.mem_cons_self, by rw [e] at hq; exact hq⟩) fun h' ↦ h.call.own_stk hE.home h' hq

/-- **A call into the runtime leaves** the frame, the stack arguments, the `ProverState` and the held blocks. -/
theorem stay_rt (hE : AtEntry c) (h : Body c σ' lines own 8 m) (hSr : Sr + 2464 ≤ c.S) (hp : RtPost c.rt Sr σ' σ'' (fun _ ↦ False) m m') (hb : ∀ b ∈ bs, b = psRegion c ∨ b ∈ own) : Stay c [] bs m m' := by
  have H := hE.home
  have h1 := H.rsp
  refine ⟨frSame_rt H hE.args (F := 2456) h.call (by omega) hp fun _ _ hx ↦ hx.elim, fun b hm q hq ↦ hp.2.2.2.1 q fun hx ↦ ?_⟩
  obtain ⟨-, m2, -⟩ := h.call.mine H (by omega) (mine_of hb hm hq)
  have m3 := mine_stk hE h hb hm hq
  rcases hx with hx | hx | hx | hx
  · exact m2 (.inl hx)
  · exact m3 (H.stkR.mpr (by have := (h.call.callee_stk H (by omega)).mp hx; omega))
  · exact hx
  · exact m2 (.inr (.inl hx))

/-- **A dispatch leaves** the frame outside what it writes there (`L`), the stack arguments, the `ProverState` and the blocks that it does not write. -/
theorem stay_disp (hE : AtEntry c) (h : Body c σ' lines own 0 m) (hS : 2464 ≤ c.S) (hSr : Sr + 2456 ≤ c.S) (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' c.pool c.wp c.T { c.sc with lines := lines } m q ∨ W q)
    (hW : ∀ o < 2528, W (bf c.m0 o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) (hb : ∀ b ∈ bs, b = psRegion c ∨ b ∈ own) (hWb : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ W q) : Stay c L bs m m' := by
  have H := hE.home
  have h1 := H.rsp
  have stk : ∀ {q}, scratch m Sr q → (rspOf c.m0).toNat - 2456 - Sr ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2456 := fun hx ↦ (h.call.callee_stk H (by omega)).mp hx
  refine ⟨fun o ho hr ↦ hs _ fun hx ↦ hx.elim (fun hx ↦ ?_) fun hx ↦ ?_, fun b hm q hq ↦ hs q fun hx ↦ hx.elim (fun hx ↦ ?_) (hWb b hm q hq)⟩
  · have e := H.slot_nat hE.args.wrap (F := 2456) (by omega) ho
    exact h.call.still_keep_disp (slot_cases H hE.args (by omega) ho).1 (fun hx ↦ by have := stk hx; omega) hx
  · obtain ⟨r, hm, h2, h3⟩ := hW o ho hx
    have := hr r hm
    omega
  · obtain ⟨m1, m2, -⟩ := h.call.mine H (by omega) (mine_of hb hm hq)
    rcases h.call.disp_back hx with hx | hx | hx
    · exact mine_stk hE h hb hm hq (H.stkR.mpr (by have := stk hx; omega))
    · exact m2 hx
    · exact m1 (h.call.disp_pool hx)

omit [Host] in
/-- Two steps in a row that leave all of the frame. -/
theorem stay_trans0 {m2 : MachineData} (h : Stay c [] bs m m') (h' : Stay c [] bs m' m2) : Stay c [] bs m m2 :=
  ⟨fun i hi _ ↦ (h'.fr i hi fun _ hr ↦ absurd hr List.not_mem_nil).trans (h.fr i hi fun _ hr ↦ absurd hr List.not_mem_nil), fun b hb q hq ↦ (h'.own b hb q hq).trans (h.own b hb q hq)⟩

/-- **What all cuts of `build_leaves` have**, across a step. -/
theorem base_keep {bl bl' : List (BitVec 64 × Nat)} (hE : AtEntry c) (h : Base c F s sp σ' lines bl m) (hb' : Body c σ'' lines' (c.a.ps.heap.blocks ++ F.blocks c.a ++ bl') 0 m') (hs : Stay c L bs m m')
    (hc : (words0Clear L && wordsPClear L && sidesClear L) = true) (h1 : psRegion c ∈ bs) (ho : ∀ b ∈ c.a.ps.heap.blocks ++ F.blocks c.a, b ∈ bs) : Base c F s sp σ'' lines' bl' m' := by
  simp only [Bool.and_eq_true] at hc
  have hF : ∀ b ∈ F.blocks c.a, b ∈ bs := fun b hb ↦ ho b (List.mem_append_right _ hb)
  refine ⟨hb', sent_keep h.sent hb' hs.own h1 fun b hb ↦ ⟨ho b (List.mem_append_left _ hb), List.mem_append_left _ (List.mem_append_left _ hb)⟩, h.drawn, h.words0.keep hE h.body hb' hs hc.1.1 fun b hb ↦ hF b (List.mem_cons_of_mem _ hb),
    h.wordsP.keep hs hc.1.2, h.sides.keep hs hc.2 (hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))) (hF _ List.mem_cons_self)⟩

omit [Host] in
/-- A level's slots across a step that leaves them. -/
theorem slotsAt_keep {d d' : DataMem} {p : BitVec 64} {xs : Array (Option E)} (h : SlotsAt d p xs) (he : Eqs d d' p (24 * xs.size)) : SlotsAt d' p xs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi ↦ by rw [he i hi]; exact h2 i hi, fun i hi v hv ↦ ?_⟩
  exact (he.sub (k := 24) (by omega)).bytes (Nat.le_of_eq (eBytes_length v)) (h3 i hi v hv)

/-- **The cut with the tasks**, across a step that leaves all of it. -/
theorem atTasks_keep (hE : AtEntry c) (h : AtTasks c F B V G ts s sp σ' lines m) (hb' : Body c σ'' lines' (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) 0 m')
    (hs : Stay c [] (psRegion c :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts))) m m') (hr : reg m' .r12 = reg m .r12) :
    AtTasks c F B V G ts s sp σ'' lines' m' := by
  have rd : ∀ {x}, x ∈ ReadBlocks c B G ts s → x ∈ psRegion c :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) := fun hx ↦
    List.mem_cons_of_mem _ (readBlocks_own hx)
  have cl : ∀ {o n}, clear [] o n = true := rfl
  refine ⟨base_keep hE h.base hb' hs rfl List.mem_cons_self fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb), blocksOk_keep hE h.base.body hb' h.blocks hs rfl fun b hb ↦ rd (List.mem_append_left _ hb), fun k hk l hl ↦ ?_,
    groupsOk_keep h.groups hs rfl fun b hb ↦ rd (List.mem_append_right _ (List.mem_append_left _ hb)), tasksOk_keep h.tasks hs rfl fun b hb ↦ rd (List.mem_append_right _ (List.mem_append_right _ hb)), by rw [hr]; exact h.r12, hs.fw h.env cl (by omega),
    ⟨hs.fw h.captures.1 cl (by omega), hs.fw h.captures.2.1 cl (by omega), hs.fw h.captures.2.2.1 cl (by omega), hs.fw h.captures.2.2.2 cl (by omega)⟩, fun k hk l hl ↦ hs.fw (h.table k hk l hl) cl (by omega)⟩
  obtain ⟨h1, h2⟩ := h.levels k hk l hl
  have ho : levOff k ≤ 976 := by unfold levOff; split <;> omega
  refine ⟨h1.keep (hs.eqs cl (by omega)), slotsAt_keep h2 (hs.held (held_vb (b := (V k l, levCap (levels0 c.a s) k l)) (fun b hb ↦ List.mem_cons_of_mem _ (levBlocks_own ?_)) h1.le))⟩
  exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hb⟩⟩

end

end

#guard_axioms atTasks_keep
#guard_axioms blocksOk_keep
#guard_axioms stay_disp

end ProverAsm.Bus.X64.Balance.Leaves
