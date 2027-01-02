module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstCut
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldJob
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartData
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Claim
import ProverAsm.Heavy

/-!
# The first table's job before its dispatch (x86-64)

- `firstSE`, `firstST`, `firstSW`, `firstPM`: the job's pointers and its model, from the state at `5188` (`FirstCut`);
- `FirstCut.tableIn`: in each memory that has the job's bytes as that state, the closure's inputs (`TableIn`);
- `FirstCut.siteJob`, `FirstCut.head`: the job and the head, as `job_run` takes them.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView packLog)
open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass hiding RowsAt
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (srcLabels srcWords addFrame)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **The pass's pointers**: the captures in the frame, the two padding rows, the weights `eb` of the tasks. -/
def firstSE (a : LayerArgs) (m0 : MachineData) (eb : BitVec 64) : PassEnv where
  env := lf m0 1008
  view := lf m0 11456
  run := lf m0 3008
  initS := lf m0 1712
  scratch := lf m0 1856
  groupI := lf m0 1120
  fold := lf m0 1312
  tasksP := lf m0 680
  liveP := lf m0 1792
  groupF := lf m0 1120
  write := lf m0 1528
  pads := a.pads.1
  nPads := 9600
  round := lf m0 1136
  eqV := lf m0 1248
  eqs := eb
  nEq := 2 ^ (firstPt a).length
  groupsP := lf m0 1736
  dstP := lf m0 1504

/-- The pointers of the table's write: `RowMaps`, the layer's rounds, the witness. -/
def firstST (m0 : MachineData) (P : Ptrs3) : TableEnv := ⟨lf m0 1032, lf m0 49856, lf m0 1088, P.rounds, reg m0 .rdx, lf m0 1464⟩

/-- The write's inputs. -/
def firstSW (a : LayerArgs) (d : Nat) (x : LayerState) (V : WitLayer.WitV) : TableModel := ⟨firstMats x, V, roundsOf a d⟩

/-- The pass of the table; its write is the table's. -/
def firstSP (a : LayerArgs) (x : LayerState) (padsW : Array WRow) : PassModel := passM (basisAt x.s) x.s (roundData a x.s) a.X.T (firstL a) padsW (a.claim.point.drop 5) fun _ _ _ _ ↦ 0

/-- The pass that the dispatch runs. -/
abbrev firstPM (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) (V : WitLayer.WitV) : PassModel := (firstSW a d x V).pass (firstSP a x padsW)

/-- **Where a byte that the pass reads is.** -/
def FirstAt [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (cw eb : BitVec 64) (q : BitVec 64) : Prop :=
  (∃ o n, okFr ProveLayer.tabK o n = true ∧ InRange (lf m0 o) n q) ∨ BlB (firstBl a P cw eb) q ∨ InRange a.pads.1 (8 * a.pads.2) q ∨ RoB (a.call rt S m0) q

/-- The bytes that the claims write: the slots and the table. -/
def firstBf (a : LayerArgs) (sl : BitVec 64) (q : BitVec 64) : Prop := InRange sl (640 * a.X.T) q ∨ InRange (half a false).1 (38400 * ((firstL a).live * 2)) q

end

public section

theorem nibble_img : (nibbleMask, [15]) ∈ proveImageAll.tables := by decide +kernel

section
variable {a : LayerArgs}

/-- **The first table's sizes.** -/
theorem first_sizes (hP : 5 ≤ packLog a.steps) (hw : a.witness.written ≤ 2 ^ (packLog a.steps - 5)) :
    nRows a = 2 * (firstL a).m ∧ (firstL a).live ≤ (firstL a).m ∧ (∃ b, (firstL a).m = 2 ^ b) ∧ 2 ∣ min (firstL a).m 4 ∧ 2 ∣ (firstL a).live := by
  have e1 : (firstL a).m = 2 * 2 ^ (packLog a.steps - 5) := rfl
  have e2 : (firstL a).live = 2 * a.witness.written := rfl
  have e3 : nRows a = 4 * 2 ^ (packLog a.steps - 5) := by
    unfold nRows
    rw [show packLog a.steps - 3 = packLog a.steps - 5 + 2 by omega, Nat.pow_add, Nat.mul_comm]
  refine ⟨by omega, by omega, ⟨packLog a.steps - 5 + 1, by rw [e1, Nat.pow_succ, Nat.mul_comm]⟩, ?_, ⟨_, e2⟩⟩
  rw [e1]
  omega

/-- The weights are enough. -/
theorem first_groups (hP : 5 ≤ packLog a.steps) (hlen : a.claim.point.length = packLog a.steps + 1) : firstGroups a * 2 ≤ 2 ^ (firstPt a).length := by
  have e1 : (firstL a).m = 2 * 2 ^ (packLog a.steps - 5) := rfl
  unfold firstGroups firstPt
  rcases Nat.eq_or_lt_of_le hP with h | h
  · have e2 : (firstL a).m = 2 := by rw [e1, ← h]; rfl
    rw [e2, ite_eq_right (by decide), List.length_drop, hlen, ← h]
    decide
  · obtain ⟨k, hk⟩ : ∃ k, packLog a.steps = k + 6 := ⟨packLog a.steps - 6, by omega⟩
    have e2 : (firstL a).m = 4 * 2 ^ k := by rw [e1, hk, show k + 6 - 5 = k + 1 by omega, Nat.pow_succ]; omega
    have hk0 := Nat.two_pow_pos k
    rw [e2, Nat.min_eq_right (by omega), ite_eq_left rfl, List.length_drop, List.length_drop, hlen, hk, show k + 6 + 1 - 5 - 1 = k + 1 by omega, Nat.pow_succ]
    omega

end

section
variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {P : Ptrs3} {x : LayerState} {cw eb sl : BitVec 64} {V : WitLayer.WitV} {q : BitVec 64}

/-- **Where a byte that the pass reads is.** -/
theorem firstRd_at (he : LEntry (a.call rt S m0)) (F : ImgFree (a.call rt S m0)) (N : Nums (a.call rt S m0) (packLog a.steps) d) (W : WitM (a.call rt S m0) (packLog a.steps) V) (hz : a.pads.2 = 9600) (hr : (roundsOf a d).length = 2)
    (hq : PassRd (firstSE a m0 eb) (foldSR m0 P) (TableRd (firstSE a m0 eb) (firstST m0 P) (firstSW a d x V)) q) : FirstAt rt S a m0 P cw eb q := by
  have fr : ∀ {o n : Nat}, InRange (lf m0 o) n q → okFr ProveLayer.tabK o n = true → FirstAt rt S a m0 P cw eb q := fun h1 h2 ↦ .inl ⟨_, _, h2, h1⟩
  have bk : ∀ {b : Region}, b ∈ firstBl a P cw eb → InRange b.1 b.2 q → FirstAt rt S a m0 P cw eb q := fun h1 h2 ↦ .inr (.inl ⟨_, h1, h2⟩)
  rcases hq with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨r, hr', h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact fr (o := 1008) h1 (by decide)
  · exact fr (o := 11456) h1 (by decide)
  · exact fr (o := 3008) h1 (by decide)
  · exact fr (o := 1712) h1 (by decide)
  · exact fr (o := 1120) h1 (by decide)
  · exact fr (o := 1312) h1 (by decide)
  · exact fr (o := 680) h1 (by decide)
  · exact fr (o := 1792) h1 (by decide)
  · exact fr (o := 1120) h1 (by decide)
  · exact fr (o := 1248) h1 (by decide)
  · exact fr (o := 1736) h1 (by decide)
  · exact fr (o := 1504) h1 (by decide)
  · exact .inr (.inr (.inl (by rw [hz]; exact h1)))
  · exact bk (List.mem_cons_self ..) h1
  · rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr'
      exact .inr (.inr (.inr (src_rob he F (List.mem_range.mp hj) h1)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      · exact fr (o := 1136) (n := 80) h1 (by decide)
      · exact bk (b := (P.split, 115200)) (by simp) h1
      · exact bk (b := (P.consts, 38400)) (by simp) h1
      · exact fr (o := 1552) (n := 96) h1 (by decide)
      · exact bk (b := (P.basis, 147456)) (by simp [Ptrs2.blocks]) h1
  · exact .inr (.inr (.inr (idx_rob he F h1)))
  · exact fr (o := 1528) h1 (by decide)
  · exact fr (o := 1856) h1 (by decide)
  · exact fr (o := 1032) h1 (by decide)
  · exact fr (o := 1088) h1 (by decide)
  · exact fr (o := 1464) h1 (by decide)
  · exact fr (o := 49856) (n := 24576) h1 (by decide)
  · refine bk (b := (P.rounds, 16)) (by simp [Ptrs2.blocks, Ptrs1.blocks]) ?_
    have h1 : InRange P.rounds (8 * (roundsOf a d).length) q := h1
    rwa [hr] at h1
  · exact .inr (.inr (.inr (.of_rd he N.rd (W.rd q h1))))
  · exact .inr (.inr (.inr (.of_img he F ⟨_, ProverAsm.Contract.Prove.EntryImage.table_fixed nibble_img, h1⟩)))

/-- The bytes of the job that the site keeps. -/
theorem firstAt_site (hq : FirstAt rt S a m0 P cw eb q) : SiteG ProveLayer.tabK (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q := by
  rcases hq with ⟨o, n, h1, h2⟩ | ⟨b, hb, h1⟩ | h1 | h1
  · exact okFr_site (c := a.call rt S m0) h1 h2
  · exact .inr (.inl (.inr ⟨b, List.mem_cons_of_mem _ hb, h1⟩))
  · exact .inr (.inl (.inl (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩)))
  · exact .inr (.inr h1)

end

section
variable [Host] {rt : Runtime} {S S' Sj k1 : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {cw eb sl : BitVec 64} {V : WitLayer.WitV} {st : MachineState}

/-- **The job at `5188`**, in a memory `e` that has the same bytes of the job. -/
theorem FirstCut.tableIn (he : LEntry (a.call rt S m0)) (F : PassFile (a.call rt S m0)) (N : Nums (a.call rt S m0) (packLog a.steps) d) (W : WitM (a.call rt S m0) (packLog a.steps) V) (hal : a.table.1.toNat % 8 = 0)
    (h1 : tableFrame + addFrame + S' ≤ Sj) (h2 : rt.budget ≤ S') (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data) {e : DataMem}
    (hg : ∀ q, SiteG ProveLayer.tabK (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q → e.get? q = st.data.dmem.get? q) :
    TableIn rt Sj S' (firstSE a m0 eb) (firstST m0 P) sl (half a false).1 (firstSW a d x V) (firstSP a x padsW) (foldSR m0 P) e := by
  have hz := H.keep.sizes.1
  have hpz := H.keep.sizes.2
  obtain ⟨z1, z2, z3, z4, z5⟩ := first_sizes N.low N.written
  have hgr := first_groups N.low N.point
  obtain ⟨t1, t2, t3⟩ := tasks_le z2 z3
  have hfr := he.frameOk.1
  have htn : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64 := (he.rsOk (a.table.1, 8 * a.table.2) (scratch_rs (List.mem_cons_self ..))).1
  have hT64 : 1 ≤ (firstL a).m := by obtain ⟨b, hb⟩ := z3; rw [hb]; exact Nat.two_pow_pos b
  obtain ⟨l1, l2, l3, l4⟩ := H.layer
  -- Each byte of the job.
  have fr : ∀ {o n : Nat} {q : BitVec 64}, okFr ProveLayer.tabK o n = true → InRange (lf m0 o) n q → e.get? q = st.data.dmem.get? q := fun h1 h2 ↦ hg _ (okFr_site (c := a.call rt S m0) h1 h2)
  have fw : ∀ {o v : Nat}, okFr ProveLayer.tabK o 8 = true → FW m0 st.data o v → WordAt e (lf m0 o) 8 v := fun h1 h2 ↦ h2.of_agree fun j hj ↦ fr h1 (inRange_of_lt _ hj)
  have fw' : ∀ {o n v : Nat}, okFr ProveLayer.tabK (o + n) 8 = true → FW m0 st.data (o + n) v → WordAt e (lf m0 o + BitVec.ofNat 64 n) 8 v := fun h1 h2 ↦ by rw [lf_add]; exact fw h1 h2
  have bk : ∀ {b : Region}, b ∈ (sl, 640 * a.X.T) :: firstBl a P cw eb → Same (InRange b.1 b.2) st.data.dmem e := fun hb q hq ↦ hg _ (.inr (.inl (.inr ⟨_, hb, hq⟩)))
  have sc : Same (InRange a.pads.1 (8 * a.pads.2)) st.data.dmem e := fun q hq ↦ hg _ (.inr (.inl (.inl (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩))))
  have ro : ∀ {q}, RoB (a.call rt S m0) q → e.get? q = m0.dmem.get? q := fun h ↦ (hg _ (.inr (.inr h))).trans (H.pt.run.ro_get he h).1
  have nf : ∀ {o n : Nat}, o + 16 + n ≤ 74480 → 0 < n → NoWrap (lf m0 o) n := fun {o n} h h0 ↦ by
    have hb : ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)).toNat = (a.call rt S m0).l.toNat + (o + 16) := hfr.base_add (o := o + 16) (show o + 16 < 74480 by omega)
    have hcl : (a.call rt S m0).l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
    show (lf (a.call rt S m0).m0 o).toNat + n ≤ 2 ^ 64
    rw [lf_eq, hb]; omega
  have nb : ∀ b ∈ (sl, 640 * a.X.T) :: firstBl a P cw eb, NoWrap b.1 b.2 := fun b h ↦ (H.pt.run.block_reg he h).2.2.1
  have nrs : ∀ b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)], NoWrap b.1 b.2 := fun b hb ↦ (he.rsOk b (scratch_rs hb)).1
  have at_ : ∀ {q}, PassRd (firstSE a m0 eb) (foldSR m0 P) (TableRd (firstSE a m0 eb) (firstST m0 P) (firstSW a d x V)) q → FirstAt rt S a m0 P cw eb q := firstRd_at he F.free N W hpz l3
  have hmap : ∀ {q}, SiteG ProveLayer.tabK (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q → (e.get? q).isSome := fun h ↦ by rw [hg _ h]; exact (h.byte (tabFit F) he H.pt.run).map
  have sl0 : (sl, 640 * a.X.T) ∈ (sl, 640 * a.X.T) :: firstBl a P cw eb := List.mem_cons_self ..
  -- The table is in the scratch's first half.
  have dsz : dstBytes (firstPM a d x padsW V) ≤ 38400 * nRows a := by
    show 38400 * ((firstL a).live * 2) ≤ _
    omega
  have din : ∀ {q}, InRange (half a false).1 (dstBytes (firstPM a d x padsW V)) q → InRange a.table.1 (8 * a.table.2) q := fun h ↦ Nat.lt_of_lt_of_le h (by omega)
  have dapart : ∀ {q}, InRange a.table.1 (8 * a.table.2) q → ¬FirstAt rt S a m0 P cw eb q := fun {q} hqt hf ↦ by
    have hrs : InRegions (a.call rt S m0).rs q := ⟨_, scratch_rs (List.mem_cons_self ..), hqt⟩
    have hours : Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q := .inl (.inr ⟨_, List.mem_cons_self .., hqt⟩)
    have hoff := ours_off he H.pt.run hours
    rcases hf with ⟨o, n, h1, h2⟩ | ⟨b, hb, h1⟩ | h1 | h1
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h2
      simp only [okFr, Bool.and_eq_true, decide_eq_true_eq] at h1
      refine hoff.2.2.1 (he.stk_ret (show skipK.Stk (a.call rt S m0).dc _ from ?_))
      have := hfr.frame_stack (o := o + 16 + j) (show _ < 74480 by omega)
      rw [show lf m0 o = _ from lf_eq (a.call rt S m0) o, Prove.add_add_ofNat]; exact this
    · exact (H.pt.run.block_off he (List.mem_cons_of_mem _ hb) h1).2.2 hrs
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp he.rsApart).2).2).2 |>.1 _ (List.mem_cons_self ..)) (nrs _ (List.mem_cons_self ..)) (nrs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h1 hqt
    · exact h1.not_ours H.pt.run hours
  have hfield := H.keep.field.congr (m' := { st.data with dmem := e }) (okFr_same (c := a.call rt S m0) (R := fieldR) (by decide) hg) fun q ⟨b, hb, hq⟩ ↦ bk (b := b)
    (List.mem_cons_of_mem _ (by simp only [fieldBl, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> simp [Ptrs2.blocks])) q hq
  have hF : Layer.RoundAdd.FieldAt e (lf m0 1552) P.basis (fieldOf (basisAt x.s) x.s) (basisAt x.s) := hfield.field
  have hF : Layer.RoundAdd.FieldAt e (foldSR m0 P).fp (foldSR m0 P).tbp (firstPM a d x padsW V).F (firstPM a d x padsW V).tb := by
    simp only [foldSR, firstPM, firstSW, firstSP, passM, TableModel.pass]; exact hF
  refine { room := h1, budget := h2, rounds := ?rounds, even := ⟨z5, z4⟩, blocks := ?blocks, mem := ?mem }
  case rounds => exact Nat.le_of_eq l3.symm
  case blocks =>
    intro s hs g hg2
    have hs : s < 2 := hs
    have hg2 : 2 * g < 2 * a.witness.written := hg2
    refine (W.has _ ?_ g (by have : a.witness.written ≤ 2 ^ (packLog a.steps - 5) := N.written; omega)).1
    show (roundsOf a d).getD s 0 ≤ 24
    rw [show roundsOf a d = [12 - d, 24 - d] from view_rounds N]
    interval_cases s
    · show 12 - d ≤ 24; omega
    · show 24 - d ≤ 24; omega
  exact {
    env := ⟨fw (by decide) H.job.1, fw' (by decide) H.job.2⟩
    view := ⟨fw (by decide) H.view.1, fw' (by decide) H.view.2.1, fw' (by decide) H.view.2.2⟩
    run := ⟨fw (by decide) H.outer.1, fw' (by decide) H.outer.2.1⟩
    initS := ⟨fw (by decide) H.outer.2.2.1, fw' (by decide) H.outer.2.2.2⟩
    fold := fun j hj ↦ by
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := H.caps
      have c0 := fw' (o := 1312) (n := 0) (by decide) c0
      have c1 := fw' (o := 1312) (n := 8) (by decide) c1
      have c2 := fw' (o := 1312) (n := 16) (by decide) c2
      have c3 := fw' (o := 1312) (n := 24) (by decide) c3
      have c4 := fw' (o := 1312) (n := 32) (by decide) c4
      have c5 := fw' (o := 1312) (n := 40) (by decide) c5
      have c6 := fw' (o := 1312) (n := 48) (by decide) c6
      have c7 := fw' (o := 1312) (n := 56) (by decide) c7
      have c8 := fw' (o := 1312) (n := 64) (by decide) c8
      have c9 := fw' (o := 1312) (n := 72) (by decide) c9
      interval_cases j
      exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
    counts := ⟨fw (by decide) H.tasks.1, fw (by decide) H.keep.layout.2.1, fw (by decide) H.keep.group, fw (by decide) H.keep.group, fw (by decide) H.tasks.2, fw (by decide) H.dstP⟩
    eqV := ⟨fw' (by decide) H.keep.eq.2.1, fw' (by decide) H.keep.eq.2.2⟩
    pads := fun j hj ↦ by
      have hj : j < 9600 := hj
      have := (H.keep.padRows (j / 4800) (by omega)).2 (j % 4800) (Nat.mod_lt _ (by decide))
      rw [Prove.add_add_ofNat, show 38400 * (j / 4800) + 8 * (j % 4800) = 8 * j by omega] at this
      refine wordSame sc this fun u hu ↦ ?_
      rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by rw [hpz]; omega)
    eqs := fun j hj ↦ by
      have hj : j < 2 ^ (firstPt a).length := hj
      refine elemSame (bk (b := (eb, 24 * 2 ^ (firstPt a).length)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (H.keep.eqs j hj) fun u hu ↦ ?_
      rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
    round := by
      have bP : ∀ {b : Region}, b ∈ [(P.split, 115200), (P.consts, 38400)] → Same (InRange b.1 b.2) st.data.dmem e := fun hb ↦ bk (List.mem_cons_of_mem _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp))
      obtain ⟨-, -, ⟨-, w5⟩, -, w7⟩ := H.keep.words4
      refine ⟨usize_word (fw' (by decide) w5), usize_word (fw' (by decide) H.keep.roundOk.lens.2.1), usize_word (fw' (by decide) w7), usize_word (fw' (by decide) H.keep.roundOk.lens.2.2),
        usize_word (fw' (by decide) H.keep.roundOk.field), wordsSame (bP (b := (P.split, 115200)) (by simp)) H.keep.roundOk.split fun u hu ↦ inRange_of_lt _ hu, wordsSame (bP (b := (P.consts, 38400)) (by simp)) H.keep.roundOk.consts fun u hu ↦ inRange_of_lt _ hu,
        by exact hF, fun u hu ↦ ?_⟩
      obtain ⟨⟨s1, s2⟩, -⟩ := srcs_ok (u := 11456) he H.pt.run hu
      exact ⟨s1, wordsSame (X := InRange (addrOf (srcLabels.getD u "")) 32) (fun q hq ↦ hg _ (.inr (.inr (src_rob he F.free hu hq)))) s2 fun w hw ↦ inRange_of_lt _ hw⟩
    write := by
      obtain ⟨n1, n2, n3⟩ := H.pt.run.tableAt he nibble_img
      refine ⟨fw (by decide) H.write.1, fw' (by decide) H.write.2, fw (by decide) H.maps.1, fun u hu ↦ (fr (o := 1464) (n := 1) (by decide) (inRange_of_lt _ hu)).trans (H.maps.2 u hu), fw (by decide) H.rowMaps.1, fw' (by decide) H.keep.words0.rounds,
        ?_, fw' (by decide) l2, fun s hs ↦ ?_, fun t ht o ho i hi ↦ ?_, ?_, fun u hu ↦ ?_,
        nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), ?_, ?_,
        fun q hq ↦ hmap (firstAt_site (at_ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))))))))))⟩
      · show WordAt e _ 8 (roundsOf a d).length
        rw [l3]; exact fw' (by decide) l1
      · have hs : s < 2 := l3 ▸ hs
        have hw := l4 s hs
        dsimp only at hw
        have hr : (roundsOf a d).getD s 0 < 2 ^ 64 := by rw [show roundsOf a d = [12 - d, 24 - d] from view_rounds N]; interval_cases s <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
        have hw' : WordAt st.data.dmem (P.rounds + BitVec.ofNat 64 (8 * s)) 8 ((roundsOf a d).getD s 0) := by
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr] at hw
        refine wordSame (bk (b := (P.rounds, 16)) (by simp [Ptrs2.blocks, Ptrs1.blocks])) hw' fun u hu ↦ ?_
        rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
      · refine (H.rowMaps.2 t ht o ho i hi).of_agree fun u hu ↦ fr (o := 49856) (n := 24576) (by decide) ?_
        rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
      · exact WitLayer.witFrame (reg m0 .rdx) V m0.dmem e W.at_ fun q hq ↦ ro (.of_rd he N.rd (W.rd q hq))
      · exact (hg _ (.inr (.inr (.of_img he F.free ⟨_, ProverAsm.Contract.Prove.EntryImage.table_fixed nibble_img, inRange_of_lt _ hu⟩)))).trans (n1 u hu)
      · show NoWrap P.rounds (8 * (roundsOf a d).length)
        rw [l3]; exact nb (P.rounds, 16) (by simp [Ptrs2.blocks, Ptrs1.blocks])
      · exact he.link.noWrap _ (List.mem_append_left _ (ProverAsm.Contract.Prove.EntryImage.table_fixed nibble_img))
    tls := ⟨fun u hu ↦ hmap (.inr (.inr (idx_rob he F.free (inRange_of_lt _ hu)))), F.idx.of_agree fun u hu ↦ ro (idx_rob he F.free (by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)))⟩
    group := ⟨t2, Nat.min_le_right _ _⟩
    tasks := rfl
    lens := ⟨by show 4800 * 2 ≤ 9600; decide, hgr, t1⟩
    fit := ⟨Nat.lt_of_le_of_lt dsz (by omega), by
      show firstGroups a * 2 + firstTasks a < 2 ^ 64
      have h3 : firstGroups a ≤ (firstL a).m := Nat.div_le_self _ _
      have h6 : firstTasks a ≤ firstGroups a := t1
      omega⟩
    noWrap := ⟨nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide),
      nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), by have := nrs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); rw [hpz] at this; exact this,
      nb (eb, 24 * 2 ^ (firstPt a).length) (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
          exact (srcs_ok (u := 11456) he H.pt.run (List.mem_range.mp hj)).1.2.1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact nf (o := 1136) (n := 80) (by decide) (by decide)
          · exact H.keep.roundOk.split.1
          · exact H.keep.roundOk.consts.1
          · exact nf (o := 1552) (n := 96) (by decide) (by decide)
          · exact H.keep.field.field.2.2.2.2.1.1,
      he.link.noWrap _ (List.mem_append_left _ idx_fixed), nb _ sl0, by unfold NoWrap; show a.table.1.toNat + dstBytes (firstPM a d x padsW V) ≤ _; omega⟩
    mapped := fun q hq ↦ hmap (firstAt_site (at_ hq))
    slotsMapped := fun u hu ↦ hmap (.inr (.inl (.inr ⟨_, sl0, inRange_of_lt _ hu⟩)))
    dstMapped := fun u hu ↦ hmap (.inr (.inl (.inl (.inr ⟨_, List.mem_cons_self .., din (inRange_of_lt _ hu)⟩))))
    dstAl := hal
    slotsApart := fun q hq ↦ by
      have hq : InRange (sl, 640 * a.X.T).1 (sl, 640 * a.X.T).2 q := hq
      have hoff := H.pt.run.block_off he sl0 hq
      refine ⟨fun hr ↦ ?_, fun hd ↦ hoff.2.2 ⟨_, scratch_rs (List.mem_cons_self ..), din hd⟩⟩
      rcases at_ hr with ⟨o, n, h1, h2⟩ | ⟨b, hb, h1⟩ | h1 | h1
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h2
        simp only [okFr, Bool.and_eq_true, decide_eq_true_eq] at h1
        refine hoff.1 (he.stk_ret (show skipK.Stk (a.call rt S m0).dc _ from ?_))
        have := hfr.frame_stack (o := o + 16 + j) (show _ < 74480 by omega)
        rw [show lf m0 o = _ from lf_eq (a.call rt S m0) o, Prove.add_add_ofNat]; exact this
      · exact H.pt.run.head_off he hb h1 hq
      · exact hoff.2.2 ⟨_, scratch_rs (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h1⟩
      · exact h1.prov ((H.pt.run.blocks _ sl0).2.2 q hq)
    dstApart := fun q hq hr ↦ dapart (din hq) (at_ hr)
    gotApart := fun q hq ⟨l, hl, _, hin⟩ ↦ by
      have hours : Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q := hq.elim (fun hq ↦ .inr ⟨_, sl0, hq⟩) fun hq ↦ .inl (.inr ⟨_, List.mem_cons_self .., din hq⟩)
      obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange hin
      exact (ours_off he H.pt.run hours).2.2.2 l hl u hu (by unfold InRange; simp)
    empty := fun w hw ↦ by
      have hw : w < a.X.T := hw
      refine (wordSame (bk (b := (sl, 640 * a.X.T)) sl0) (H.empty w hw) fun u hu ↦ ?_).2
      rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega) }

theorem firstBf_ours (N : Nums (a.call rt S m0) (packLog a.steps) d) (hz : a.table.2 = 7200 * nRows a) {q : BitVec 64} (hq : firstBf a sl q) : Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q := by
  obtain ⟨z1, z2, -⟩ := first_sizes N.low N.written
  exact hq.elim (fun hq ↦ .inr ⟨_, List.mem_cons_self .., hq⟩) fun hq ↦ .inl (.inr ⟨_, List.mem_cons_self .., Nat.lt_of_lt_of_le hq (by show _ ≤ 8 * a.table.2; omega)⟩)

/-- **The first table's job** as `job_run` takes it. -/
theorem FirstCut.siteJob {kA : Nat} (hpF : NativeRustcX64.Placed ProverSumsClosure1.code k1) (hpA : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code kA) (he : LEntry (a.call rt S m0)) (F : PassFile (a.call rt S m0))
    (N : Nums (a.call rt S m0) (packLog a.steps) d) (W : WitM (a.call rt S m0) (packLog a.steps) V) (hal : a.table.1.toNat % 8 = 0) (h1 : tableFrame + addFrame + S' ≤ Sj) (h2 : rt.budget ≤ S')
    (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data) :
    let L := tableLay sl (half a false).1
    let M := firstPM a d x padsW V
    let R := PassRd (firstSE a m0 eb) (foldSR m0 P) (TableRd (firstSE a m0 eb) (firstST m0 P) (firstSW a d x V))
    SiteJob ProveLayer.tabK (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) st.data M.nTasks Sj (passSlot L M)
      (PassJ (firstSE a m0 eb) L M (foldSR m0 P) (TableRd (firstSE a m0 eb) (firstST m0 P) (firstSW a d x V))) R (firstBf a sl) (RowsOut L M) (rowsQ L M) (tableCalls k1) := by
  intro L M R
  have hI := fun {e : DataMem} hg ↦ H.tableIn he F N W hal h1 h2 (e := e) hg
  have ok0 := (hI (e := st.data.dmem) fun _ _ ↦ rfl).mem
  have hz := H.keep.sizes.1
  have hB : ∀ {q}, firstBf a sl q → Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q := fun hq ↦ firstBf_ours N hz hq
  have hrun : ∀ e : DataMem, (∀ q, SiteG ProveLayer.tabK (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q → e.get? q = st.data.dmem.get? q) → _ := fun e hg ↦
    table_runs (tbs := a.X.tbs) (cell := a.X.cell) (vt := addrOf ProveLayer.tabK.vt) (stop := ClaimNull (tableCalls k1)) hpF hpA (fun _ h ↦ h) (hI hg)
  have hjob : ∀ n, (⟨(firstSE a m0 eb).env, addrOf ProveLayer.tabK.vt, n, Host.addrOf (k1 + 0)⟩ : Job) = ProveLayer.tabK.job (a.call rt S m0).dc n := fun n ↦ by
    unfold DispSite.job
    rw [show Kraken.label! ProveLayer.tabK.tramp = Host.addrOf (k1 + 0) from hpF.label rfl, show (firstSE a m0 eb).env = ProveLayer.tabK.e (a.call rt S m0).dc from lf_eq (a.call rt S m0) 1008]
  refine ⟨?_, fun e hg ↦ (hI hg).mem.ok (.inr rfl), ⟨fun _ ↦ 2, fun e hg ↦ ?_⟩, fun e hg ↦ ?_, fun _ h ↦ .inl h, fun q hq ↦ ?_, fun w hw q hq ↦ .inl (ok0.line_slots hw hq), fun cl q hcl hq ↦ ?_, fun q hq ↦ ⟨.inr hq, hB hq⟩, ?_⟩
  · obtain ⟨z1, z2, z3, -⟩ := first_sizes N.low N.written
    have t1 : firstTasks a ≤ firstGroups a := (tasks_le z2 z3).1
    have h0 : 0 < (firstL a).m := by obtain ⟨b, hb⟩ := z3; rw [hb]; exact Nat.two_pow_pos b
    have h3 : firstGroups a ≤ (firstL a).m / 4 + 1 := by
      unfold firstGroups
      rcases Nat.le_total (firstL a).m 4 with h | h
      · rw [Nat.min_eq_left h, Nat.div_self h0]; omega
      · rw [Nat.min_eq_right h]; omega
    have htn : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64 := (he.rsOk (a.table.1, 8 * a.table.2) (scratch_rs (List.mem_cons_self ..))).1
    show 2 * firstTasks a < 2 ^ 48
    omega
  · have := hrun e hg
    unfold PassRun passJob at this
    rw [hjob] at this
    exact this
  · obtain ⟨stop, hC, hr⟩ := table_each table_runs (tbs := a.X.tbs) (cell := a.X.cell) (vt := addrOf ProveLayer.tabK.vt) hpF hpA (fun _ h ↦ h) (hI hg)
    exact ⟨stop, hC, fun short ↦ ⟨fun _ ↦ 2, by rw [← hjob]; exact hr short⟩⟩
  · rcases hq with hq | hq
    · exact firstAt_site (firstRd_at he F.free N W H.keep.sizes.2 H.layer.2.2.1 hq)
    · exact .inr (.inl (hB hq))
  · rcases hq with hq | ⟨t, _, ht, hq⟩
    · exact .inl (ok0.line_slots hcl.2.2 hq)
    · exact .inr (ok0.taskOut_dst (Nat.lt_of_lt_of_le ht hcl.2.1) hq)
  · exact tableCalls_exits

/-- **The head of the site.** -/
theorem FirstCut.head {k : Nat} (he : LEntry (a.call rt S m0)) (F : PassFile (a.call rt S m0)) (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data) (hpc : st.pc = Host.addrOf (k + 5188))
    (hn : (firstPM a d x padsW V).nTasks < 2 ^ 48) : AtHeadK ProveLayer.tabK k (a.call rt S m0).dc σ lines (firstPM a d x padsW V).nTasks st := by
  obtain ⟨-, -, -, -, r13, r15⟩ := H.regs
  refine ⟨hpc, H.pt.rsp, r15, ?_, by omega, H.pt.run.headInv (tabFit F) he F.free, H.pt.df, (fun _ h ↦ absurd h List.not_mem_nil), .inr (.inr (.inl ?_)), .inl rfl, fun _ h ↦ by cases h⟩
  · show BinOp.apply .mul .W64 (reg st.data .r13) ((ProveLayer.tabK.headEnv (a.call rt S m0).dc st.data).load 0 112 8) = _
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf']
    show BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 (wordOf st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 112) 8)) = _
    rw [show wordOf st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 112) 8 = firstTasks a by rw [← lf_eq (a.call rt S m0) 96]; exact H.keep.counts.1.2, r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]
    rfl
  · show WordAt _ ((a.call rt S m0).l + BitVec.ofNat 64 40) 8 a.X.it.toNat
    rw [← lf_eq (a.call rt S m0) 24]
    exact H.keep.words1.inTask

end

end

#guard_axioms FirstCut.tableIn
#guard_axioms FirstCut.siteJob
#guard_axioms FirstCut.head

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
