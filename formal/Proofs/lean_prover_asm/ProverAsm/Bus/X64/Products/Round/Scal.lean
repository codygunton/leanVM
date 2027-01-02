module

public import ProverAsm.Bus.X64.Products.Round.Leave
public import ProverAsm.Bus.X64.Products.Kit.Entry
public import ProverAsm.Bus.X64.Products.Kit.Transcript
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Round.Last
import all ProverAsm.Bus.X64.Products.Round.Last
import ProverAsm.Bus.X64.Products.Round.ScalEnd
import ProverAsm.Bus.X64.Products.Round.ScalWalks
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Two.ScalFacts
import ProverAsm.Bus.X64.Products.Two.MsgEnv
import ProverAsm.Bus.X64.Products.Two.EndRun
import all ProverAsm.Bus.X64.Products.Two.EndRun
import ProverAsm.Model.Gkr.Products.Fused
import ProverAsm.Model.Gkr.Products.Rows
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Bus.X64.Products.Round.LastTree
import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Heavy

/-!
# A turn of the fold below 1024 rows (6371 to 6371 or 8474)

`scalar`: the loop folds a tree and computes its next message. After the third tree the three messages go to the places that the next round reads.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Roots (treesOf)
open ProverAsm.Bus.X64.Products.Round.Last (at0 tr oldV oldO)
open ProverAsm.Bus.X64.Products.Round.Scal
open ProverAsm.Bus.X64.Products.Two (allOf_intro msgW msgW_zero msgWord msg_in new_covers)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Model.Bus.Stages (leftAt)
open ProverAsm.Model.Gkr (SplitEq Msg sumTasks msg4 treeRound coarsen foldAndMessageScalar_toList foldAndMessageScalar_eq foldAndMessageScalar_fields flatMap_rows4 tbl tbl_gkrFold rows_of_groups)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover


set_option Elab.async false

/-- What a turn writes leaves the other trees, the weights, the addresses of the states and the messages that are done. -/
theorem turn_clear : ∀ t < 3, clear (wr t) 1728 80 = true ∧ within (wr t) (wr t) = true ∧ within wrF (wr t) = true ∧ clear loopL (tr t) 104 = true ∧ clear wrF (tr t) 104 = true ∧
    ∀ s < 3, clear (wr t) (648 + 8 * s) 8 = true ∧ (s ≠ t → clear (wr t) (1808 + 104 * s) 104 = true ∧ clear (wr t) (672 + 96 * s) 96 = true) := by decide +kernel

theorem move_clear : clear moveL 1728 80 = true := by decide +kernel

/-- **The fold of a tree by rows, with its next message**, as the model has it: the rows, and the sum over the tasks. -/
theorem scalar_rows (c : E) (eq : SplitEq) {s : Layer} (h : ProverAsm.Model.Gkr.Rep s.values s.ones s.logicalRows) (hs : ProverAsm.Model.Gkr.Sorted s.ones) (h2 : s.logicalRows % 2 = 0) {rows pairs : Nat} (hr : rows = (s.values.size / 4 + 1) / 2) (hp : pairs = (rows + 1) / 2) :
    (s.foldAndMessageScalar c eq).1.values.toList = rowsTo s.values c rows ∧
      (s.foldAndMessageScalar c eq).2 = sumTasks ((pairs + 15) / 16) fun i ↦ (ProverAsm.Model.Gkr.LayerState.foldAndMessageTask c eq s.values rows pairs (coarsen s.ones 1) (coarsen (coarsen s.ones 1) 1) i).2 := by
  constructor
  · rw [foldAndMessageScalar_toList c eq s h hs h2, ← hr, ← flatMap_rows4]
    rfl
  · subst hp hr
    unfold ProverAsm.Model.Gkr.LayerState.foldAndMessageScalar
    simp only [List.length_map, List.length_range, ProverAsm.Model.Gkr.LayerState.pairsPerTask]
    refine ProverAsm.Model.Gkr.sumTasks_congr fun i hi ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl

/-- **The next message** of a tree after the fold at `c`, with the round's point `pt`. -/
theorem next_message {f f' : GkrFold} {c : E} {pt : List E} {r : Nat} {t : Fin 3} (hf : f' = gkrFold 2 f c) (h : f.rest = pt.drop r) : nextMessage f' t = msg4 (treeRound (foldStride 2 c (tbl f t)) (pt.drop (r + 1))) := by
  have e : (gkrFold 2 f c).rest = f.rest.tail := rfl
  subst hf
  unfold nextMessage
  rw [tbl_gkrFold, e, h, ← List.drop_one, List.drop_drop]

/-- The blocks of a round, those of the tree `t` first as the fold takes them. -/
theorem before_perm {P R : Buf} {L : Fin 3 → TreeBufs} (t : Fin 3) (more : List (BitVec 64 × Nat)) :
    ((oldV (L t)).block 24 ++ ((oldO (L t)).block 16 ++ (groupsOf (L t) ++ (others P R L t ++ more)))).Perm (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun s ↦ (L s).blocks) ++ more) := by
  have h := others_perm (P := P) (R := R) (L := L) t (L t)
  rw [Function.update_eq_self t L, List.append_nil] at h
  refine (old_perm (L t) (others P R L t ++ more)).trans ?_
  rw [← List.append_assoc]
  exact (h.append_right more).symm

/-- The blocks of a round after the fold of the tree `t`. -/
theorem after_perm {P R : Buf} {L : Fin 3 → TreeBufs} (t : Fin 3) (q : BitVec 64) (V : Buf) {n : Nat} (hn : 0 < n) (more : List (BitVec 64 × Nat)) :
    (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun s ↦ (Function.update L t (foldBufs (L t) q (4 * n) V) s).blocks) ++ more).Perm (V.block 16 ++ ((q, 96 * n) :: (groupsOf (L t) ++ (others P R L t ++ more)))) := by
  have h := others_perm (P := P) (R := R) (L := L) t (foldBufs (L t) q (4 * n) V)
  rw [List.append_nil] at h
  refine (h.append_right more).trans ?_
  rw [fold_blocks (by omega), show 24 * (4 * n) = 96 * n by omega]
  simp only [List.cons_append, List.append_assoc]
  refine List.Perm.trans ?_ List.perm_middle.symm
  exact List.Perm.cons _ (List.perm_append_comm_assoc _ _ _)

variable [Host] {rt : Runtime} {k S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {j r : Nat}

set_option maxHeartbeats 2000000 in
/-- **A turn of the fold below 1024 rows** (`FoldParts.scalar`). -/
public theorem scalar (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k)
    (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hal : RustAllocSpec rt Sr) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hfs : FamsSpec rt Sr) (hSr : Sr + 3184 ≤ S) (u : Nat) (hu : u < 3) :
    Part k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r u)
      fun st ↦ if u = 2 then At k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r) st else At k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r (u + 1)) st := by
  rintro m ⟨x, y, c, sp, bytes, σ1, lines, B, P, R, L, W, ls, h⟩
  have h0 := h.round
  let t : Fin 3 := ⟨u, hu⟩
  have hk := (kept_body H).mp h0.walking.kept
  obtain ⟨cW, cs, cF, cl, cT, co⟩ := turn_clear u hu
  have htr : tr u + 104 ≤ 3072 := by unfold tr; omega
  -- The model's side: `i + 2` variables are left.
  have hm := h.more
  obtain ⟨i, hi⟩ : ∃ i, g.D - leftAt g.D j - r = i + 1 + 1 := ⟨g.D - leftAt g.D j - r - 2, by omega⟩
  have hsm := h.small
  rw [hi] at hsm
  have hpl := h0.point.1
  have hlen : (x.s.point.drop (r + 2)).length = i := by rw [List.length_drop, hpl]; omega
  have A : TreeStateAt m.dmem (gf m0 (tr u)) (L t) (ls t) (tbl x.fold t) (i + 1 + 1) := by
    have := h0.trees t
    rw [ite_eq_right (Nat.lt_irrefl u), ite_eq_right (Nat.lt_irrefl u), Nat.sub_zero, hi] at this
    exact this
  have hg := h.rows t
  have hrw := rows_of_groups (ls t) hg
  have hrep := A.ok.rep
  have htab := A.ok.table
  have h4s := A.stored
  rw [hrw] at hrep htab h4s
  have hlog : (ls t).logicalRows = 4 * 2 ^ (x.s.point.drop (r + 2)).length := by rw [A.ok.rows, hlen, Nat.pow_succ, Nat.pow_succ]; omega
  have hl3 := A.ok.rows
  have hl2 : (ls t).logicalRows % 2 = 0 := by omega
  have St := Two.stored_of A (by
    by_contra hx
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 10 ≤ i + 1 + 1 by omega)
    omega) hg
  obtain ⟨rows, hrows⟩ : ∃ n, n = ((ls t).values.size / 4 + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨pairs, hpairs⟩ : ∃ n, n = (rows + 1) / 2 := ⟨_, rfl⟩
  have hsz := hrep.2.1
  have hR0 : 0 < rows := by omega
  have hR1 : rows < 1024 := by omega
  obtain ⟨m1, m2⟩ := scalar_rows c (nextWeights x r) hrep A.ok.sorted hl2 hrows hpairs
  obtain ⟨e1, e2, e3⟩ := foldAndMessageScalar_fields c (nextWeights x r) (ls t)
  have hdrop : x.s.point.drop (r + 1) = x.s.point.getD (r + 1) 0 :: x.s.point.drop (r + 2) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.drop_eq_getElem_cons (by omega)]
    rfl
  obtain ⟨m3, m4⟩ := foldAndMessageScalar_eq c (ls t) (x.s.point.drop (r + 2)) (x.s.point.getD (r + 1) 0) hrep A.ok.sorted hlog
  have hnext : nextMessage y.fold t = ((ls t).foldAndMessageScalar c (nextWeights x r)).2 := by
    rw [next_message (by rw [h0.next]) h0.rest, hdrop, ← htab]
    exact m4.symm
  -- The head of the turn.
  have P0 : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps wrF (treesOf B g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ W.blocks)) m lines (depth m0) (treesOf B g)
      (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ W.blocks) σ1 B.proof sp bytes m := Path.start hk h0.walking.transcript fun _ h ↦ h
  have P0' := P0.perm (before_perm t W.blocks)
  have hWm : ∀ x ∈ W.blocks, x ∈ treesOf B g ++ (groupsOf (L t) ++ (others P R L t ++ W.blocks)) := fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx))
  have hsub : ∀ x ∈ treesOf B g ++ (groupsOf (L t) ++ (others P R L t ++ W.blocks)), x ∈ treesOf B g ++ ((oldV (L t)).block 24 ++ ((oldO (L t)).block 16 ++ (groupsOf (L t) ++ (others P R L t ++ W.blocks)))) := fun x hx ↦
    (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))
  refine begin_tree (st := ⟨m, Host.addrOf (k + 6371)⟩) (R := fun st ↦ _ ∨ ProductsRefused k _ st) H hp hop hal hmal hre hre' hSr hu (Path.start P0'.kept P0'.tr fun _ h ↦ h) A hg hsm (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx))
    (fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))) h.weights (fun x hx ↦ hsub x (hWm x hx)) h0.challenge h.r13 h.r14 h.r15 (h.states t) rfl (.refl _) (fun _ h ↦ .inr h) hrows hpairs
    fun st1 σ2 q V1 V2 p1 P1 nq I1 E1 rb1 r121 r141 r151 z1 hq s1 ↦ ?_
  obtain ⟨d, hd⟩ : ∃ d, (pairs + 15) / 16 = d + 1 := ⟨(pairs + 15) / 16 - 1, by omega⟩
  have sub1 : ∀ x ∈ ((treesOf B g ++ ((oldV (L t)).block 24 ++ ((oldO (L t)).block 16 ++ (groupsOf (L t) ++ (others P R L t ++ W.blocks))))) ++ V1.block 16) ++ V2.block 16,
      x ∈ treesOf B g ++ (V2.block 16 ++ (V1.block 16 ++ ((q, 96 * rows) :: ((oldV (L t)).block 24 ++ ((oldO (L t)).block 16 ++ (groupsOf (L t) ++ (others P R L t ++ W.blocks))))))) := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact P1.sub x hx
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))
    · exact List.mem_append_right _ (List.mem_append_left _ hx)
  have P1s : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps wrF _ st1.data lines (depth m0) (treesOf B g) _ σ2 B.proof sp bytes st1.data := Path.start P1.kept P1.tr sub1
  have hE0 : EsAt st1.data.dmem q (rowsTo (ls t).values c (32 * 0)) := ⟨by show q.toNat + 24 * 0 ≤ 2 ^ 64; have := q.isLt; omega, fun i hi ↦ by cases hi⟩
  -- The tasks.
  refine task_loop (st := st1) H hp hop Rt hT hfs hSr hu (N := (pairs + 15) / 16) hrep A.ok.sorted hl2 hrows hpairs rfl (by omega) ?_ (new_covers (by rw [hlen]; omega)) St.wrap (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))) nq hq.2
    (fun st2 p2 P2 I2 r142 r152 f2 G2 E2 s2 ↦ ?_) d 0 st1 (by omega) p1 P1s I1 rb1 r121 rfl rfl (fun _ _ _ ↦ rfl) (fun j hj ↦ by rw [show sumTasks 0 _ = (0 : Msg) from rfl, msgW_zero]; exact z1 j hj) hE0 s1
  · show (SplitEq.new (x.s.point.drop (r + 2))).loBits < 64
    have : (x.s.point.drop (r + 2)).length < 10 := by
      by_contra hx
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 10 ≤ i + 1 + 1 by omega)
      omega
    unfold SplitEq.new
    simp only
    omega
  have PP2 := P1.join (P2.less fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)) (fun _ h ↦ h) (by decide)
  have F2 := PP2.frame
  -- The words of the state.
  have w : ∀ {o v : Nat}, o + 8 ≤ 104 → UsizeAt m.dmem (off (gf m0 (tr u)) o) v → FW m0 st2.data (tr u + o) v := fun {o v} ho h ↦ by
    have h1 := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    have h2 := (F2.ag cT htr).part (o := o) (k := 8) (by omega)
    have h3 := Ag.word h1 h2
    rwa [off, ← gf_add] at h3
  obtain ⟨b0, b1, -, -, -, -, b6⟩ := A.bufs
  have w0 : FW m0 st2.data (tr u) (L t).vcap := w (o := 0) (by decide) (by rw [off, BitVec.add_zero]; exact b0)
  have y2 : ∀ {o v : Nat}, o ∈ [48, 336, 464, 1440] → FW m0 st1.data o v → FW m0 st2.data o v := fun h1 h2 ↦ f2.word ((by decide : ∀ o ∈ [48, 336, 464, 1440], clear loopL o 8 = true ∧ o + 8 ≤ 3072) _ h1).1 ((by decide : ∀ o ∈ [48, 336, 464, 1440], clear loopL o 8 = true ∧ o + 8 ≤ 3072) _ h1).2 h2
  refine end_tree (L := wrF) H hp hop hfree hSr hu (s' := ((ls t).foldAndMessageScalar c (nextWeights x r)).1) (b := L t) (V1 := V1) (V2 := V2) A hg ((F2.ag cT htr).part (o := 24) (k := 48) (by omega) |> fun a ↦ by rwa [off, ← gf_add] at a) (by omega) hR0 hR1 e1 e2 e3 m3 m1
    (P2.less (hold' := []) fun _ h ↦ by cases h) w0 (w (by decide) b1) (w (by decide) A.onesCap.1) (w (by decide) b6) (w (by decide) A.layer.2.2.2.2) ⟨y2 (by decide) E1.w48, y2 (by decide) E1.w336, y2 (by decide) E1.w464, y2 (by decide) E1.w1440⟩ I2.id.1 I2.id.2.1 I2.idp.1 hq E2 G2
    (r142.trans r141) (r152.trans r151) p2 s2 fun st3 σ3 p3 P3 A3 r143 r153 M3 s3 ↦ ?_
  have sub2 : ∀ x ∈ treesOf B g ++ (groupsOf (L t) ++ (others P R L t ++ W.blocks)), x ∈ treesOf B g ++ (V1.block 16 ++ ((q, 96 * rows) :: (groupsOf (L t) ++ (others P R L t ++ W.blocks)))) := fun x hx ↦
    (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have P4 := ((PP2.widen cF).less hsub).join P3 sub2 cs
  have hmem : ∀ s, s ≠ t → ∀ b ∈ (L s).blocks, b ∈ treesOf B g ++ (groupsOf (L t) ++ (others P R L t ++ W.blocks)) := fun s hs b hb ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by rw [ite_eq_right hs]; exact hb⟩))))
  have P4' := P4.perm (after_perm t q V1 hR0 W.blocks)
  have hsl : ∀ s : Fin 3, s ≠ t → ((s.val < u + 1) = (s.val < u)) := fun s hs ↦ propext ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) fun e ↦ hs (Fin.ext e), fun h ↦ Nat.lt_succ_of_lt h⟩
  have h3 := h0.moveTrees (L' := Function.update L t (foldBufs (L t) q (4 * rows) V1)) (st' := Function.update ls t ((ls t).foldAndMessageScalar c (nextWeights x r)).1) (n' := u + 1) ((kept_body H).mpr P4'.kept) P4.rbp P4.frame (wr_clear.1 u hu)
    (P4.own.sub fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hb)))) P4.tr fun s ↦ by
      by_cases hs : s = t
      · subst hs
        rw [Function.update_self, Function.update_self, ite_eq_left (Nat.lt_succ_self u), ite_eq_left (Nat.lt_succ_self u), hi, h0.next, tbl_gkrFold]
        exact A3
      · rw [Function.update_of_ne hs, Function.update_of_ne hs]
        simp only [hsl s hs]
        exact (h0.trees s).keep (P4.frame.ag ((co s.val s.isLt).2 fun e ↦ hs (Fin.ext e)).1 (by have := s.isLt; omega)) P4.own (hmem s hs)
  have hg3 : ∀ s : Fin 3, (Function.update ls t ((ls t).foldAndMessageScalar c (nextWeights x r)).1 s).groups = #[] := fun s ↦ by
    by_cases e : s = t
    · rw [e, Function.update_self, e2]; exact hg
    · rw [Function.update_of_ne e]; exact h.rows s
  have hW3 := h.weights.keep (P4.frame.ag cW (by decide)) P4.own hWm
  have hM3 : ∀ s : Fin 3, s.val < u + 1 → MsgAt st3.data.dmem (gf m0 (672 + 96 * s.val)) (nextMessage y.fold s) := fun s hs ↦ by
    by_cases e : s = t
    · rw [e, hnext, m2]; exact M3
    · refine Ag.es (h.messages s (by rwa [hsl s e] at hs)) ?_
      rw [List.length_ofFn]
      exact P4.frame.ag ((co s.val s.isLt).2 fun e' ↦ e (Fin.ext e')).2 (by have := s.isLt; omega)
  have hS3 : ∀ s : Fin 3, FW m0 st3.data (648 + 8 * s.val) (gf m0 (1808 + 104 * s.val)).toNat := fun s ↦ P4.frame.word (co s.val s.isLt).1 (by have := s.isLt; omega) (h.states s)
  by_cases h2' : u = 2
  swap
  · refine .done _ (.inl ?_)
    rw [ite_eq_right h2'] at p3 ⊢
    exact ⟨p3, x, y, c, sp, bytes, σ3, lines, B, P, R, _, W, _, h3, h.more, hW3, by omega, h.small, hg3, P4.r13.trans h.r13, r153, by rw [r143]; congr 1; omega, hS3, hM3⟩
  -- The messages go to their places.
  rw [ite_eq_left h2'] at p3
  have lt3 : ∀ s : Fin 3, s.val < u + 1 := fun s ↦ by have := s.isLt; omega
  let f : Fin 3 → Msg := nextMessage y.fold
  have min := fun i (hi : i < 36) ↦ msg_in (f := f) (fun s ↦ hM3 s (lt3 s)) hi
  have P4s : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps moveL _ st3.data lines (depth m0) (treesOf B g) _ σ3 B.proof sp bytes st3.data := Path.start P4'.kept P4'.tr fun _ h ↦ h
  let vs : List (BitVec 64) := 0 :: 0 :: (List.range 36).map (msgWord f)
  have gh : ∀ i < 36, ghosts m0 vs (20 + i) = msgWord f i := fun i hi ↦ by
    rw [ghosts, ite_eq_right (by omega), show 20 + i - 18 = i + 2 by omega, List.getD_eq_getElem?_getD]
    simp only [vs, List.getElem?_cons_succ, List.getElem?_map]
    rw [List.getElem?_range hi]
    rfl
  have hrs : atMove.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P4s.walk H (psIn g m0) hp move_ok (bs := []) ⟨rfl, (List.append_nil _).symm, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil p3 trivial (fs := (List.range 36).map fun i ↦ (672 + 8 * i, Sym.var (20 + i))) (ms := []) (allOf_intro fun x hx ↦ ?_) trivial trivial trivial (c := (0, 0)) (.inl rfl)
    (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') s3 ⟨fun st4 G4 s4 hlv ↦ .done _ (.inl ?_), trivial⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hi
    show FW m0 st3.data _ (ghosts m0 vs (20 + i)).toNat
    rw [gh i hi]
    exact ByteWord.word (min i hi)
  obtain ⟨P5, -⟩ := hlv rfl
  obtain ⟨-, f5, -, -, x5, -⟩ := G4.live rfl
  have h5 := h3.move ((kept_body H).mpr P5.kept) P5.rbp P5.frame wr_clear.2 (P5.own.sub fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) P5.tr
  rw [ite_eq_left h2']
  refine ⟨G4.stop _ rfl, x, y, c, sp, bytes, σ3, lines, B, P, R, _, W, _, by rw [h2'] at h5; exact h5, h.more, hW3.keep (P5.frame.ag move_clear (by decide)) P5.own fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ hx), fun s e l ↦ ?_⟩
  have hi : 12 * s.val + 3 * e.val + l.val < 36 := by omega
  have h6 := mem_of_allOf x5 (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩)
  have h7 : FW m0 st4.data (messageOff.getD (12 * s.val + 3 * e.val + l.val) 0) (ghosts m0 vs (20 + (12 * s.val + 3 * e.val + l.val))).toNat := h6
  rw [gh _ hi] at h7
  have e1 : (12 * s.val + 3 * e.val + l.val) / 12 % 3 = s.val := by omega
  have e2 : (12 * s.val + 3 * e.val + l.val) / 3 % 4 = e.val := by omega
  have e3 : (12 * s.val + 3 * e.val + l.val) % 3 = l.val := by omega
  simp only [msgWord, e1, e2, e3] at h7
  exact h7

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.scalar
