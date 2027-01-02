module

public import ProverAsm.Bus.X64.Products.Round.Leave
public import ProverAsm.Bus.X64.Products.Kit.Entry
public import ProverAsm.Bus.X64.Products.Kit.Transcript
import all ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Round.Leave
import ProverAsm.Bus.X64.Products.Round.LastFold
import ProverAsm.Bus.X64.Products.Round.LastWalks
import ProverAsm.Bus.X64.Products.Round.LastLeave
import ProverAsm.Bus.X64.Products.Round.LastTree
import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Heavy

/-!
# The last round of a step folds a tree (5485 to 5485 or 2689)

`last`: a turn of the loop leaves the groups of a tree and folds its two rows into one. After the third tree the children come.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Roots (treesOf)
open ProverAsm.Bus.X64.Products.Round.Last
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Model.Bus.Stages (leftAt)
open ProverAsm.Model.Gkr (tbl tbl_gkrFold rows_of_groups)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The blocks of a round besides the levels', but for those of one tree. -/
def others (P R : Buf) (L : Fin 3 → TreeBufs) (t : Fin 3) : List (BitVec 64 × Nat) := P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun s ↦ if s = t then [] else (L s).blocks

/-- The blocks of the groups of a tree, which the fold keeps. -/
def groupsOf (b : TreeBufs) : List (BitVec 64 × Nat) := ([(b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)] : List (BitVec 64 × Nat)).filter (0 < ·.2)

theorem others_perm {P R : Buf} {L : Fin 3 → TreeBufs} (t : Fin 3) (X : TreeBufs) :
    (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun s ↦ (Function.update L t X s).blocks) ++ []).Perm (X.blocks ++ others P R L t) := by
  have hf : List.finRange 3 = [0, 1, 2] := by decide
  rw [List.perm_iff_count]
  intro a
  unfold others
  simp only [hf, List.flatMap_cons, List.flatMap_nil, List.count_append, List.append_nil]
  fin_cases t <;> simp [Function.update] <;> omega

/-- The blocks of a tree before its fold, as the fold takes them. -/
theorem old_perm (b : TreeBufs) (Z : List (BitVec 64 × Nat)) : ((oldV b).block 24 ++ ((oldO b).block 16 ++ (groupsOf b ++ Z))).Perm (b.blocks ++ Z) := by
  rw [tree_blocks, List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

/-- The blocks of a tree after its fold, as the fold leaves them. -/
theorem new_perm (b : TreeBufs) (q : BitVec 64) (V : Buf) (Z : List (BitVec 64 × Nat)) : ((foldBufs b q 4 V).blocks ++ Z).Perm (V.block 16 ++ ((q, 96) :: (groupsOf b ++ Z))) := by
  rw [fold_blocks (by decide), List.cons_append, List.append_assoc]
  refine List.Perm.trans ?_ List.perm_middle.symm
  exact List.Perm.cons _ (List.perm_append_comm_assoc _ _ _)

variable [Host] {rt : Runtime} {k S Sr Sl : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {j r : Nat}

set_option maxHeartbeats 2000000 in
/-- **A turn of the last round's loop** (`FoldParts.last`). -/
public theorem last (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hl : ∀ b ∈ psRest g, b ∈ σ.live) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k)
    (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hspec : LeaveGroupsSpec rt Sl) (hSl : Sl + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions leaveGroupsRodata))
    (hTl : TablesAt m0 S leaveGroupsRodata) (hG : ∀ r ∈ tableRegions leaveGroupsRodata, GotApart r.1 r.2) (hal : RustAllocSpec rt Sr) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hfw : FoldWindowSpec rt Sr) (hSr : Sr + 3184 ≤ S) (u : Nat) (hu : u < 3) :
    Part k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r u)
      fun st ↦ if u = 2 then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r (u + 1)) st := by
  rintro m ⟨x, y, c, sp, bytes, σ1, lines, B, P, R, L, ls, h⟩
  have hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ Kit.written g m0 := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_append_left _ (by simp)
    · exact List.mem_append_right _ hb
  have h0 := h.round
  let t : Fin 3 := ⟨u, hu⟩
  have htr : tr u = 1808 + 104 * t.val := rfl
  have hk := (kept_body H).mp h0.walking.kept
  have P0 : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps [(1216, 1240)] (treesOf B g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ [])) m lines (depth m0) (treesOf B g)
      (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ []) σ1 B.proof sp bytes m := Path.start hk h0.walking.transcript fun _ h ↦ h
  -- The challenge is copied.
  let vs : List (BitVec 64) := [0, 0, lwk 0 c, lwk 1 c, lwk 2 c]
  have hrs : (atIn u).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P0.walk H (st := ⟨m, Host.addrOf (k + 5485)⟩) (psIn g m0) hp (in_ok u hu) (bs := [(2256, 16), (1216, 16)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs (fun _ h ↦ by cases h) .nil rfl ⟨h.rbx, trivial⟩ (fs := [(2256, .var 20), (2264, .var 21), (2272, .var 22)]) (ms := [])
    ⟨es_frame h0.challenge (e := 0) (m := 0) Nat.one_pos (by decide), es_frame h0.challenge (e := 0) (m := 1) Nat.one_pos (by decide), es_frame h0.challenge (e := 0) (m := 2) Nat.one_pos (by decide), trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl)
    (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') (.refl _) ⟨fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
  obtain ⟨P1, -⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, x1, -⟩ := G1.live rfl
  have h1 := h0.move ((kept_body H).mpr P1.kept) P1.rbp P1.frame (by decide +kernel) (P1.own.sub fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) P1.tr
  have hc1 : EsAt st1.data.dmem (gf m0 1216) [c] := by
    refine esAt_of_words (gf_wrap H (show 1216 + 24 ≤ 3072 by decide)) fun e he i hi ↦ ?_
    obtain rfl : e = 0 := by simpa using he
    rw [← gf_add]
    interval_cases i
    exacts [x1.1, x1.2.1, x1.2.2.1]
  -- The groups are left.
  obtain ⟨S1, hw1, l1, l2, l3, l4, l5, l6, l7⟩ := leave_run hu
  have b1 : reg st1.data .rdi = gf m0 (tr u) := r1.1.trans (frame_ptr H hrs _)
  refine leave_tree H hr hl hp hspec hSl Rc hTl hG (o := 1808 + 104 * u) (t := t) rfl h1 hw1 ⟨l1, l2, l3, l4, l5⟩ (kr := [.rbx, .r14]) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (G1.stop _ rfl) hs1 fun st2 σ2 L2 ls2 p2 h2 r2 k2 g2 e2 f2 _ s2 ↦ ?_
  · rw [List.mem_singleton.mp hp']
    exact b1.trans (frame_ptr (A := Leave.cut 5493 5495 [] [(.rdi, at0 (1808 + 104 * u))]) H (rs := []) rfl _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [⟨rfl, l6⟩, ⟨rfl, l7⟩]
  have hlast : g.D - leftAt g.D j - r = 1 := by have := h.last; omega
  have A : TreeStateAt st2.data.dmem (gf m0 (tr u)) (L2 t) (ls2 t) (tbl x.fold t) 1 := by
    have := h2.trees t
    rw [ite_eq_right (Nat.lt_irrefl u), ite_eq_right (Nat.lt_irrefl u), hlast] at this
    exact this
  -- The tree is folded.
  have hk2 := (kept_body H).mp h2.walking.kept
  have hup : Function.update L2 t (L2 t) = L2 := Function.update_eq_self t L2
  have pm := others_perm (P := P) (R := R) (L := L2) t (L2 t)
  rw [hup] at pm
  have P2 : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps wrF (treesOf B g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L2 t).blocks) ++ [])) st2.data lines (depth m0) (treesOf B g)
      (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L2 t).blocks) ++ []) σ2 B.proof sp bytes st2.data := Path.start hk2 h2.walking.transcript fun _ h ↦ h
  have P2' := P2.perm ((old_perm (L2 t) (others P R L2 t)).trans pm.symm)
  refine fold_tree H hp hop Rt hT hal hmal hre hre' hfree hfw hSr hu (R := fun st ↦ _ ∨ ProductsRefused k _ st) (Path.start P2'.kept P2'.tr fun _ h ↦ h) A g2 ((k2 .rbx (by simp)).trans r1.2.2.1) (((k2 .r14 (by simp)).trans r1.2.1).trans (frame_ptr H hrs _))
    ((r2.trans P1.r13).trans h.r13) (Ag.es hc1 (f2.ag (o := 1216) (show clear [(0, 0), (1808, 2120)] 1216 24 = true by decide) (show 1216 + 24 ≤ 3072 by decide))) (h.last ▸ h2.round) h2.rounds.2 p2 s2 (fun _ h ↦ .inr h) fun st3 σ3 q V p3 P3 A3 b3 s3 ↦ ?_
  have hmem : ∀ s, s ≠ t → ∀ b ∈ (L2 s).blocks, b ∈ treesOf B g ++ (groupsOf (L2 t) ++ others P R L2 t) := fun s hs b hb ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by rw [ite_eq_right hs]; exact hb⟩)))
  have P3' := P3.perm ((others_perm t (foldBufs (L2 t) q 4 V)).trans (new_perm (L2 t) q V (others P R L2 t)))
  have hsl : ∀ s : Fin 3, s ≠ t → ((s.val < u + 1) = (s.val < u)) := fun s hs ↦ propext ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) fun e ↦ hs (Fin.ext e), fun h ↦ Nat.lt_succ_of_lt h⟩
  have h3 := h2.moveTrees (L' := Function.update L2 t (foldBufs (L2 t) q 4 V)) (st' := Function.update ls2 t ((ls2 t).foldScalar 1 c)) (n' := u + 1) ((kept_body H).mpr P3'.kept) P3.rbp P3.frame (wr_clear u hu)
    (P3.own.sub fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hb))) P3.tr fun s ↦ by
      by_cases hs : s = t
      · subst hs
        rw [Function.update_self, Function.update_self, ite_eq_left (Nat.lt_succ_self u), ite_eq_left (Nat.lt_succ_self u), hlast, h2.next, tbl_gkrFold]
        exact A3
      · rw [Function.update_of_ne hs, Function.update_of_ne hs]
        simp only [hsl s hs]
        exact (h2.trees s).keep (P3.frame.ag (wr_other u hu s.val s.isLt fun e ↦ hs (Fin.ext e)) (by have := s.isLt; omega)) P3.own (hmem s hs)
  have hg3 : ∀ s : Fin 3, s.val < u + 1 → (Function.update ls2 t ((ls2 t).foldScalar 1 c) s).groups = #[] := fun s hs ↦ by
    by_cases e : s = t
    · rw [e, Function.update_self, (ProverAsm.Model.Gkr.foldScalar_fields 1 c (ls2 t)).2.1]
      exact g2
    · rw [Function.update_of_ne e, e2 s e]
      exact h.rows s (by rwa [hsl s e] at hs)
  have r13' : reg st3.data .r13 = BitVec.ofNat 64 (2 ^ 59) := P3.r13.trans ((r2.trans P1.r13).trans h.r13)
  refine .done _ (.inl ?_)
  by_cases h2' : u = 2
  · rw [ite_eq_left h2'] at p3 ⊢
    have lt3 : ∀ s : Fin 3, s.val < u + 1 := fun s ↦ by have := s.isLt; omega
    have hW := h3.walking
    rw [List.append_nil] at hW
    have es : y.s = x.s := by rw [h3.next]
    have er : y.rs = x.rs ++ [c] := by rw [h3.next]
    refine ⟨p3, y, sp, bytes, σ3, lines, B, P, R, _, _, ⟨h.last ▸ h3.state, h3.two, ⟨hW, r13'⟩, h3.left, by rw [es]; exact h3.values, by rw [es]; exact h3.point, ?_, fun s ↦ ?_⟩, fun s ↦ ⟨hg3 s (lt3 s), ?_⟩⟩
    · rw [er, List.length_append, List.length_singleton, h3.rs.1, ← h.last]
      exact ⟨rfl, h3.rs.2.1, h3.rs.2.2.1, h.last ▸ h3.rs.2.2.2⟩
    · have := h3.trees s
      rw [ite_eq_left (lt3 s), ite_eq_left (lt3 s), hlast] at this
      rw [Nat.sub_self]
      exact this
    · have := (h3.trees s).stored
      rwa [rows_of_groups _ (hg3 s (lt3 s))] at this
  · rw [ite_eq_right h2'] at p3 ⊢
    exact ⟨p3, x, y, c, sp, bytes, σ3, lines, B, P, R, _, _, h3, h.last, by omega, hg3, r13', b3 (by omega)⟩

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.last
