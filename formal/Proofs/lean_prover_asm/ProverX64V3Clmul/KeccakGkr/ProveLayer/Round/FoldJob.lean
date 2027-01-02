module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Kits
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotHead
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PassModel
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroAdd
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Claim
import ProverAsm.Heavy

/-!
# The fold's job before its dispatch (x86-64)

- `foldSE`, `foldST`, `foldSR`, `foldSW`, `foldSP`: the job's pointers and its model, from the state at `7094` (`SlotCut`);
- `SlotCut.foldIn`: in each memory that has the job's bytes as that state, the closure's inputs (`FoldIn`);
- `SlotCut.siteJob`, `SlotCut.head`: the job and the head, as `job_run` takes them.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt gotApart_one)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (srcLabels srcWords addFrame)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **The fold's pointers**: the captures in the frame, the two padding rows, the weights `eb` of the tasks. -/
def foldSE (a : LayerArgs) (i : Nat) (m0 : MachineData) (ch : E) (tw : TailStateW) (eb : BitVec 64) : PassEnv where
  env := lf m0 1120
  view := lf m0 11456
  run := lf m0 5312
  initS := lf m0 1856
  scratch := lf m0 23
  groupI := lf m0 1456
  fold := lf m0 1984
  tasksP := lf m0 1976
  liveP := lf m0 1720
  groupF := lf m0 1456
  write := lf m0 1248
  pads := a.pads.1
  nPads := 9600
  round := lf m0 1136
  eqV := lf m0 1008
  eqs := eb
  nEq := 2 ^ (taskPt a i tw ch).length
  groupsP := lf m0 1464
  dstP := lf m0 1032

/-- The pointers of the fold's write: the weights `pw` of the challenges, the old table. -/
def foldST (a : LayerArgs) (m0 : MachineData) (h : Bool) (pw : BitVec 64) : FoldEnv := ⟨lf m0 1504, lf m0 1528, pw, lf m0 1736, (half a h).1⟩

/-- The `Round`'s pointers. -/
def foldSR (m0 : MachineData) (P : Ptrs3) : RoundPtrs := ⟨lf m0 1136, P.split, P.consts, lf m0 1552, P.basis⟩

/-- The fold's inputs, the old table's words as the memory `d` has them. -/
def foldSW (a : LayerArgs) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (d : DataMem) : FoldModel :=
  foldM (basisAt x.s) (fun j ↦ wordOf d ((half a h).1 + BitVec.ofNat 64 (8 * j)) 8) (half a h).2 tw.layout (tw.bound ++ [ch])

/-- The pass of the fold; its write is the fold's. -/
def foldSP (a : LayerArgs) (i : Nat) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) : PassModel :=
  passM (basisAt x.s) x.s (roundData a x.s) a.X.T (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) fun _ _ _ _ ↦ 0

/-- **What the two dispatches of the rounds need of the linked file** besides the entry's facts. -/
structure PassFile [Host] (c : LCall) : Prop where
  free : ImgFree c
  idx : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  foldN : NoWrap (addrOf ProveLayer.foldK.vt) (vtableCall + 8)
  tabN : NoWrap (addrOf ProveLayer.tabK.vt) (vtableCall + 8)

/-- The range `n` bytes from the code's offset `o` is in the frame, off the site's slots. -/
def okFr (K : DispSite) (o n : Nat) : Bool := decide (o + 16 + n ≤ 74480) && K.slots.all fun s ↦ decide (o + 16 + n ≤ s.1) || decide (s.1 + s.2.1 ≤ o + 16)

/-- **Where a byte that the fold reads is.** -/
def FoldAt [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (h : Bool) (ch : E) (tw : TailStateW) (pw eb : BitVec 64) (q : BitVec 64) : Prop :=
  (∃ o n, okFr ProveLayer.foldK o n = true ∧ InRange (lf m0 o) n q) ∨ BlB (foldBl a i P ch tw pw eb) q ∨ InRange a.pads.1 (8 * a.pads.2) q ∨ InRange (half a h).1 (8 * (half a h).2) q ∨ RoB (a.call rt S m0) q

end

public section

theorem foldFit [Host] {c : LCall} (F : PassFile c) : SiteFit ProveLayer.foldK := ⟨rfl, by decide, by decide +kernel, F.foldN⟩
theorem tabFit [Host] {c : LCall} (F : PassFile c) : SiteFit ProveLayer.tabK := ⟨rfl, by decide, by decide +kernel, F.tabN⟩

section
variable [Host] {K : DispSite} {c : LCall} {bl : List Region} {q : BitVec 64}

/-- A byte of such a range is one of the site's. -/
theorem okFr_site {o n : Nat} (h : okFr K o n = true) (hq : InRange (lf c.m0 o) n q) : SiteG K c bl q := by
  simp only [okFr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  refine .inl ⟨o + 16 + j, by omega, by omega, fun s hs ↦ ?_, by rw [lf_eq, Prove.add_add_ofNat]⟩
  have := h.2 s hs
  omega

theorem okFr_same {R : List (Nat × Nat)} (h : (R.all fun ab ↦ okFr K ab.1 (ab.2 - ab.1)) = true) {d e : DataMem} (hg : ∀ x, SiteG K c bl x → e.get? x = d.get? x) : Same (FrB c.m0 R) d e := by
  rintro q ⟨ab, hab, j, h1, h2, rfl⟩
  refine hg _ (okFr_site (List.all_eq_true.mp h ab hab) ?_)
  have := inRange_at (b := lf c.m0 ab.1) (i := j - ab.1) (n := ab.2 - ab.1) (by omega)
  rwa [lf_add, show ab.1 + (j - ab.1) = j by omega] at this

theorem idx_fixed : (addrOf workerIdTlsIndexLabel, 16) ∈ proveImageAll.fixed :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨workerIdTlsIndexLabel, by decide +kernel, rfl⟩))

theorem idx_rob (he : LEntry c) (F : ImgFree c) (hq : InRange (addrOf workerIdTlsIndexLabel) 16 q) : RoB c q := .of_img he F ⟨_, idx_fixed, hq⟩

theorem src_rob (he : LEntry c) (F : ImgFree c) {i : Nat} (hi : i < 12) (hq : InRange (addrOf (srcLabels.getD i "")) 32 q) : RoB c q := by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp srcChk_ok i (List.mem_range.mpr hi))
  simp only [srcChk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine .of_img he F ⟨_, ProverAsm.Contract.Prove.EntryImage.table_fixed ht, ?_⟩
  show InRange (addrOf t.1) t.2.length q
  rw [h.1.1.1, h.1.1.2]; exact hq

end

/-- **The two halves of the table** in the scratch's first block, by offsets. -/
theorem half_at {a : LayerArgs} (hz : a.table.2 = 7200 * nRows a) (b : Bool) {q : BitVec 64} (hq : InRange (half a b).1 (8 * (half a b).2) q) :
    ∃ j, (if b then 38400 * nRows a else 0) ≤ j ∧ j < (if b then 57600 * nRows a else 38400 * nRows a) ∧ j < 8 * a.table.2 ∧ q = a.table.1 + BitVec.ofNat 64 j := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  cases b
  · exact ⟨j, Nat.zero_le _, by simp only [half] at hj; simp only [Bool.false_eq_true, ite_false]; omega, by simp only [half] at hj; omega, rfl⟩
  · refine ⟨38400 * nRows a + j, by simp only [ite_true]; omega, by simp only [half] at hj; simp only [ite_true]; omega, by simp only [half] at hj; omega, ?_⟩
    simp only [half]; exact Prove.add_add_ofNat ..

theorem half_in {a : LayerArgs} (hz : a.table.2 = 7200 * nRows a) (b : Bool) {q : BitVec 64} (hq : InRange (half a b).1 (8 * (half a b).2) q) : InRange a.table.1 (8 * a.table.2) q := by
  obtain ⟨j, -, -, h, rfl⟩ := half_at hz b hq
  exact inRange_of_lt _ h

theorem half_apart {a : LayerArgs} (hz : a.table.2 = 7200 * nRows a) (hn : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64) (b : Bool) {q : BitVec 64} (h1 : InRange (half a b).1 (8 * (half a b).2) q)
    (h2 : InRange (half a (!b)).1 (8 * (half a (!b)).2) q) : False := by
  obtain ⟨j, j1, j2, j3, rfl⟩ := half_at hz b h1
  obtain ⟨u, u1, u2, u3, e⟩ := half_at hz (!b) h2
  have e := congrArg BitVec.toNat e
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at j1 j2 u1 u2 <;> omega

/-- The groups that have a row are groups. -/
theorem tasks_le {m live : Nat} (hl : live ≤ m) (hp : ∃ b, m = 2 ^ b) : (live + min m 4 - 1) / min m 4 ≤ m / min m 4 ∧ 0 < min m 4 ∧ m / min m 4 * min m 4 = m := by
  obtain ⟨b, rfl⟩ := hp
  have hd : 2 ^ b / min (2 ^ b) 4 * min (2 ^ b) 4 = 2 ^ b := by
    refine Nat.div_mul_cancel ?_
    by_cases hb : 2 ≤ b
    · have h4 : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
      rw [show min (2 ^ b) 4 = 2 ^ 2 from Nat.min_eq_right h4]; exact Nat.pow_dvd_pow 2 hb
    · rw [show min (2 ^ b) 4 = 2 ^ b from Nat.min_eq_left (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show b ≤ 2 by omega)) (by decide))]
  have hg : 0 < min (2 ^ b) 4 := Nat.lt_min.mpr ⟨Nat.two_pow_pos b, by decide⟩
  refine ⟨?_, hg, hd⟩
  generalize min (2 ^ b) 4 = g at hg hd ⊢
  refine Nat.le_trans (Nat.div_le_div_right (show _ ≤ 2 ^ b + g - 1 by omega)) ?_
  rw [← hd, Nat.mul_div_cancel _ hg]
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hg).mpr ?_)
  rw [Nat.succ_mul]; omega

section
variable [Host] {rt : Runtime} {S S' Sj kF : Nat} {a : LayerArgs} {i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb sl : BitVec 64} {st : MachineState}

/-- **The new table's sizes.** -/
theorem new_room (he : LEntry (a.call rt S m0)) (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) {y : LayerState} {m : MachineData} {bd : List E} (H : RdHeld a m0 P h y bd tw padsW m) :
    2 * ((nextL tw.layout (tw.bound ++ [ch])).m * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ nRows a ∧ a.table.1.toNat + 57600 * nRows a ≤ 2 ^ 64 ∧ 0 < nRows a := by
  have h1 : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64 := (he.rsOk (a.table.1, 8 * a.table.2) (scratch_rs (List.mem_cons_self ..))).1
  have hz := H.sizes.1
  have h0 : 0 < nRows a := Nat.two_pow_pos _
  have h2 : (half a h).2 ≤ 4800 * nRows a := by cases h <;> simp only [half] <;> omega
  have h3 := H.table.room
  have h4 := (total_next (bd := tw.bound ++ [ch]) (k := a.claim.point.length - (i + 1)) (L := tw.layout) (hc.oldLay hi ch)).1
  have h5 : 2 ≤ 2 ^ (tw.bound ++ [ch]).length := by
    rw [List.length_append, List.length_singleton, Nat.pow_succ]
    have := Nat.two_pow_pos tw.bound.length
    omega
  have h6 := Nat.mul_le_mul_right ((nextL tw.layout (tw.bound ++ [ch])).m * (nextL tw.layout (tw.bound ++ [ch])).segments) h5
  exact ⟨by omega, by omega, h0⟩

omit [Host] in
/-- The weights are enough. -/
theorem groups_le (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) :
    (nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4 * (nextL tw.layout (tw.bound ++ [ch])).segments ≤ 2 ^ (taskPt a i tw ch).length := by
  have hL := hc.foldLay hi ch
  set D := nextL tw.layout (tw.bound ++ [ch]) with hD
  have ht := hL.total
  obtain ⟨b, hb⟩ := hL.pow
  unfold taskPt
  rw [← hD]
  by_cases h4 : 4 ≤ D.m
  · rw [Nat.min_eq_right h4, ite_eq_left rfl, List.length_drop, List.length_drop]
    have hk : 2 ≤ a.claim.point.length - (i + 1) := by
      by_contra hk
      have h1 : 2 ^ (a.claim.point.length - (i + 1)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ D.segments := by rcases hL.segs with h | h <;> omega
      have h3 := Nat.mul_le_mul h4 h2
      omega
    have h5 : 2 ^ (a.claim.point.length - (i + 1)) = 4 * 2 ^ (a.claim.point.length - (i + 2) - 1) := by
      rw [show a.claim.point.length - (i + 1) = a.claim.point.length - (i + 2) - 1 + 2 by omega, Nat.pow_add]; omega
    have h6 : 4 * (D.m / 4) = D.m := by
      refine Nat.mul_div_cancel' ?_
      rw [hb] at h4 ⊢
      exact Nat.pow_dvd_pow 2 (show 2 ≤ b by by_contra hb'; have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ 1 by omega); omega)
    rw [← h6, Nat.mul_assoc, h5] at ht
    omega
  · have hm : 0 < D.m := by rw [hb]; exact Nat.two_pow_pos b
    rw [Nat.min_eq_left (by omega), ite_eq_right (by omega), Nat.div_self hm, Nat.one_mul, List.length_drop]
    rcases Nat.eq_zero_or_pos (a.claim.point.length - (i + 1)) with h0 | h0
    · rw [h0] at ht
      have := Nat.le_mul_of_pos_left D.segments hm
      have := Nat.two_pow_pos (a.claim.point.length - (i + 2))
      omega
    · obtain ⟨k, hk⟩ : ∃ k, a.claim.point.length - (i + 1) = k + 1 := ⟨_, (Nat.sub_add_cancel h0).symm⟩
      rw [hk] at hL ht
      have := Nat.mul_le_mul_right D.segments hL.two_le
      rw [show a.claim.point.length - (i + 2) = k by omega]
      omega

/-- **Where a byte that the fold reads is.** -/
theorem foldRd_at (he : LEntry (a.call rt S m0)) (F : ImgFree (a.call rt S m0)) (hz : a.pads.2 = 9600) {d : DataMem} {q : BitVec 64} (hq : PassRd (foldSE a i m0 ch tw eb) (foldSR m0 P) (FoldRd (foldSE a i m0 ch tw eb) (foldST a m0 h pw) (foldSW a h x ch tw d)) q) :
    FoldAt rt S a i m0 P h ch tw pw eb q := by
  have fr : ∀ {o n : Nat}, InRange (lf m0 o) n q → okFr ProveLayer.foldK o n = true → FoldAt rt S a i m0 P h ch tw pw eb q := fun h1 h2 ↦ .inl ⟨_, _, h2, h1⟩
  have bk : ∀ {b : Region}, b ∈ foldBl a i P ch tw pw eb → InRange b.1 b.2 q → FoldAt rt S a i m0 P h ch tw pw eb q := fun h1 h2 ↦ .inr (.inl ⟨_, h1, h2⟩)
  rcases hq with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨r, hr, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact fr (o := 1120) h1 (by decide)
  · exact fr (o := 11456) h1 (by decide)
  · exact fr (o := 5312) h1 (by decide)
  · exact fr (o := 1856) h1 (by decide)
  · exact fr (o := 1456) h1 (by decide)
  · exact fr (o := 1984) h1 (by decide)
  · exact fr (o := 1976) h1 (by decide)
  · exact fr (o := 1720) h1 (by decide)
  · exact fr (o := 1456) h1 (by decide)
  · exact fr (o := 1008) h1 (by decide)
  · exact fr (o := 1464) h1 (by decide)
  · exact fr (o := 1032) h1 (by decide)
  · exact .inr (.inr (.inl (by rw [hz]; exact h1)))
  · exact bk (List.mem_cons_self ..) h1
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact .inr (.inr (.inr (.inr (src_rob he F (List.mem_range.mp hj) h1))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact fr (o := 1136) (n := 80) h1 (by decide)
      · exact bk (b := (P.split, 115200)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [Ptrs3.blocks, Ptrs2.blocks]))) h1
      · exact bk (b := (P.consts, 38400)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [Ptrs3.blocks, Ptrs2.blocks]))) h1
      · exact fr (o := 1552) (n := 96) h1 (by decide)
      · exact bk (b := (P.basis, 147456)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [Ptrs3.blocks, Ptrs2.blocks]))) h1
  · exact .inr (.inr (.inr (.inr (idx_rob he F h1))))
  · exact fr (o := 1248) h1 (by decide)
  · exact fr (o := 1504) h1 (by decide)
  · exact fr (o := 1528) h1 (by decide)
  · exact fr (o := 1736) h1 (by decide)
  · refine bk (b := (pw, 24 * 2 ^ (tw.bound.length + 1))) (by simp) ?_
    have h1 : InRange pw (24 * 2 ^ (tw.bound ++ [ch]).length) q := h1
    rwa [List.length_append, List.length_singleton] at h1
  · exact .inr (.inr (.inr (.inl h1)))

/-- The bytes of the job that the site keeps. -/
theorem foldAt_site (hz : a.table.2 = 7200 * nRows a) {q : BitVec 64} (hq : FoldAt rt S a i m0 P h ch tw pw eb q) : SiteG ProveLayer.foldK (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q := by
  rcases hq with ⟨o, n, h1, h2⟩ | ⟨b, hb, h1⟩ | h1 | h1 | h1
  · exact okFr_site (c := a.call rt S m0) h1 h2
  · exact .inr (.inl (.inr ⟨b, List.mem_cons_of_mem _ hb, h1⟩))
  · exact .inr (.inl (.inl (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩)))
  · exact .inr (.inl (.inl (.inr ⟨_, List.mem_cons_self .., half_in hz h h1⟩)))
  · exact .inr (.inr h1)

/-- **The job at `7094`**, in a memory `e` that has the same bytes of the job. -/
theorem SlotCut.foldIn (he : LEntry (a.call rt S m0)) (F : PassFile (a.call rt S m0)) (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) (hal : a.table.1.toNat % 8 = 0)
    (h1 : foldFrame + addFrame + S' ≤ Sj) (h2 : rt.budget ≤ S') (H : SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl st.data) {e : DataMem}
    (hg : ∀ q, SiteG ProveLayer.foldK (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q → e.get? q = st.data.dmem.get? q) :
    FoldIn rt Sj S' (foldSE a i m0 ch tw eb) (foldST a m0 h pw) sl (half a (!h)).1 (foldSW a h x ch tw st.data.dmem) (foldSP a i x ch tw padsW) (foldSR m0 P) e := by
  have hR := H.fold.keep.held
  have hz := hR.sizes.1
  have hpz : a.pads.2 = 9600 := hR.sizes.2
  obtain ⟨g1, g2, g3⟩ := new_room (ch := ch) he hc hi hR
  have hL := hc.foldLay hi ch
  have hOL := hc.oldLay hi ch
  have hgr := groups_le (ch := ch) hc hi
  obtain ⟨hlive, hroom⟩ := hc.foldRoom hi ch hR
  obtain ⟨t1, t2, t3⟩ := tasks_le hlive hL.pow
  have hfr := he.frameOk.1
  have hm1 : 0 < (nextL tw.layout (tw.bound ++ [ch])).m := by obtain ⟨b, hb⟩ := hL.pow; rw [hb]; exact Nat.two_pow_pos b
  have hs1 : 1 ≤ (nextL tw.layout (tw.bound ++ [ch])).segments := by rcases hL.segs with h | h <;> omega
  have hs2 : (nextL tw.layout (tw.bound ++ [ch])).segments ≤ 2 := by rcases hL.segs with h | h <;> omega
  have hblen : (tw.bound ++ [ch]).length = tw.bound.length + 1 := by rw [List.length_append, List.length_singleton]
  -- Each byte of the job.
  have fr : ∀ {o n : Nat} {q : BitVec 64}, okFr ProveLayer.foldK o n = true → InRange (lf m0 o) n q → e.get? q = st.data.dmem.get? q := fun h1 h2 ↦ hg _ (okFr_site (c := a.call rt S m0) h1 h2)
  have fw : ∀ {o v : Nat}, okFr ProveLayer.foldK o 8 = true → FW m0 st.data o v → WordAt e (lf m0 o) 8 v := fun h1 h2 ↦ h2.of_agree fun j hj ↦ fr h1 (inRange_of_lt _ hj)
  have fw' : ∀ {o n v : Nat}, okFr ProveLayer.foldK (o + n) 8 = true → FW m0 st.data (o + n) v → WordAt e (lf m0 o + BitVec.ofNat 64 n) 8 v := fun h1 h2 ↦ by rw [lf_add]; exact fw h1 h2
  have bk : ∀ {b : Region}, b ∈ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb → Same (InRange b.1 b.2) st.data.dmem e := fun hb q hq ↦ hg _ (.inr (.inl (.inr ⟨_, hb, hq⟩)))
  have sc : Same (InRange a.pads.1 (8 * a.pads.2)) st.data.dmem e := fun q hq ↦ hg _ (.inr (.inl (.inl (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩))))
  have tb : Same (InRange a.table.1 (8 * a.table.2)) st.data.dmem e := fun q hq ↦ hg _ (.inr (.inl (.inl (.inr ⟨_, List.mem_cons_self .., hq⟩))))
  have ro : ∀ {q}, RoB (a.call rt S m0) q → e.get? q = m0.dmem.get? q := fun h ↦ (hg _ (.inr (.inr h))).trans (H.pt.run.ro_get he h).1
  have nf : ∀ {o n : Nat}, o + 16 + n ≤ 74480 → 0 < n → NoWrap (lf m0 o) n := fun {o n} h h0 ↦ by
    have hb : ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)).toNat = (a.call rt S m0).l.toNat + (o + 16) := hfr.base_add (o := o + 16) (show o + 16 < 74480 by omega)
    have hcl : (a.call rt S m0).l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
    show (lf (a.call rt S m0).m0 o).toNat + n ≤ 2 ^ 64
    rw [lf_eq, hb]; omega
  have nb : ∀ b ∈ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb, NoWrap b.1 b.2 := fun b h ↦ (H.pt.run.block_reg he h).2.2.1
  have nrs : ∀ b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)], NoWrap b.1 b.2 := fun b hb ↦ (he.rsOk b (scratch_rs hb)).1
  have at_ : ∀ {q}, PassRd (foldSE a i m0 ch tw eb) (foldSR m0 P) (FoldRd (foldSE a i m0 ch tw eb) (foldST a m0 h pw) (foldSW a h x ch tw st.data.dmem)) q → FoldAt rt S a i m0 P h ch tw pw eb q := foldRd_at he F.free hpz
  have hmap : ∀ {q}, SiteG ProveLayer.foldK (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q → (e.get? q).isSome := fun h ↦ by rw [hg _ h]; exact (h.byte (foldFit F) he H.pt.run).map
  have sl0 : (sl, 640 * a.X.T) ∈ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb := List.mem_cons_self ..
  -- The new table is in the other half.
  have dsz : dstBytes ((foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW)) ≤ 8 * (half a (!h)).2 ∧ dstBytes ((foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW)) ≤ 19200 * nRows a := by
    show 38400 * ((nextL tw.layout (tw.bound ++ [ch])).live * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ _ ∧ 38400 * ((nextL tw.layout (tw.bound ++ [ch])).live * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ _
    have := Nat.mul_le_mul_right (nextL tw.layout (tw.bound ++ [ch])).segments hlive
    omega
  have din : ∀ {q}, InRange (half a (!h)).1 (dstBytes ((foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW))) q → InRange (half a (!h)).1 (8 * (half a (!h)).2) q := fun h ↦ Nat.lt_of_lt_of_le h dsz.1
  have dapart : ∀ {q}, InRange (half a (!h)).1 (8 * (half a (!h)).2) q → ¬FoldAt rt S a i m0 P h ch tw pw eb q := fun {q} hq hf ↦ by
    have hqt := half_in hz (!h) hq
    have hrs : InRegions (a.call rt S m0).rs q := ⟨_, scratch_rs (List.mem_cons_self ..), hqt⟩
    have hours : Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q := .inl (.inr ⟨_, List.mem_cons_self .., hqt⟩)
    have hoff := ours_off he H.pt.run hours
    rcases hf with ⟨o, n, h1, h2⟩ | ⟨b, hb, h1⟩ | h1 | h1 | h1
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h2
      simp only [okFr, Bool.and_eq_true, decide_eq_true_eq] at h1
      refine hoff.2.2.1 (he.stk_ret (show skipK.Stk (a.call rt S m0).dc _ from ?_))
      have := hfr.frame_stack (o := o + 16 + j) (show _ < 74480 by omega)
      rw [show lf m0 o = _ from lf_eq (a.call rt S m0) o, Prove.add_add_ofNat]; exact this
    · exact (H.pt.run.block_off he (List.mem_cons_of_mem _ hb) h1).2.2 hrs
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp he.rsApart).2).2).2 |>.1 _ (List.mem_cons_self ..)) (nrs _ (List.mem_cons_self ..)) (nrs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h1 hqt
    · exact half_apart hz (by omega) h h1 hq
    · exact h1.not_ours H.pt.run hours
  have hb2 : (tw.bound ++ [ch]).length ≤ 2 := hR.lenB
  have hnE : 2 ^ (tw.bound ++ [ch]).length = 2 ^ (tw.bound.length + 1) := by rw [hblen]
  have halfN : ∀ b, (half a b).1.toNat + 8 * (half a b).2 ≤ 2 ^ 64 ∧ (half a b).1.toNat % 8 = 0 := fun b ↦ by
    cases b
    · exact ⟨by show a.table.1.toNat + 8 * (4800 * nRows a) ≤ _; omega, hal⟩
    · have e1 : (half a true).1.toNat = a.table.1.toNat + 38400 * nRows a := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      rw [e1]
      exact ⟨by show _ + 8 * (2400 * nRows a) ≤ _; omega, by omega⟩
  have hfield := hR.field.congr (m' := { st.data with dmem := e }) (okFr_same (c := a.call rt S m0) (R := fieldR) (by decide) hg) fun q ⟨b, hb, hq⟩ ↦ bk (b := b)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp only [fieldBl, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> simp [Ptrs3.blocks, Ptrs2.blocks])))) q hq
  have hF : Layer.RoundAdd.FieldAt e (lf m0 1552) P.basis (fieldOf (basisAt x.s) x.s) (basisAt x.s) := hfield.field
  have hF : Layer.RoundAdd.FieldAt e (foldSR m0 P).fp (foldSR m0 P).tbp ((foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW)).F ((foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW)).tb := by
    simp only [foldSR, foldSW, foldSP, passM, FoldModel.pass]; exact hF
  refine { room := h1, budget := h2, rows := ?rows, mem := ?mem }
  case rows =>
    intro t ht j hj b hb
    have ht : t < (nextL tw.layout (tw.bound ++ [ch])).segments * (foldSP a i x ch tw padsW).tasks := ht
    have hj : j < min ((nextL tw.layout (tw.bound ++ [ch])).live - (foldSP a i x ch tw padsW).r0 t) _ := hj
    refine fold_bounds (bd := tw.bound ++ [ch]) hOL (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)) (by omega) hb ?_ ?_ (by have := (hR.room_lt he).1; omega)
    · have := hR.table.room
      have hl := Nat.mul_le_mul_left tw.layout.segments hR.table.live
      show tw.layout.segments * tw.layout.live * 4800 ≤ (half a h).2
      rw [Nat.mul_comm tw.layout.segments tw.layout.m] at hl
      omega
    · show 4800 * tw.layout.segments ≤ 9600
      rcases hOL.segs with h | h <;> omega
  exact {
    env := ⟨fw (by decide) H.job.1, fw' (by decide) H.job.2⟩
    view := ⟨fw (by decide) H.view.1, fw' (by decide) H.view.2.1, fw' (by decide) H.view.2.2⟩
    run := ⟨fw (by decide) H.fold.outer.2.2.1, fw' (by decide) H.fold.outer.2.2.2.2⟩
    initS := ⟨fw (by decide) H.fold.outer.1, fw' (by decide) H.fold.outer.2.1⟩
    fold := fun j hj ↦ by
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := H.fold.caps
      have c0 := fw' (o := 1984) (n := 0) (by decide) c0
      have c1 := fw' (o := 1984) (n := 8) (by decide) c1
      have c2 := fw' (o := 1984) (n := 16) (by decide) c2
      have c3 := fw' (o := 1984) (n := 24) (by decide) c3
      have c4 := fw' (o := 1984) (n := 32) (by decide) c4
      have c5 := fw' (o := 1984) (n := 40) (by decide) c5
      have c6 := fw' (o := 1984) (n := 48) (by decide) c6
      have c7 := fw' (o := 1984) (n := 56) (by decide) c7
      have c8 := fw' (o := 1984) (n := 64) (by decide) c8
      have c9 := fw' (o := 1984) (n := 72) (by decide) c9
      interval_cases j
      exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
    counts := ⟨fw (by decide) H.fold.tasks.1, fw (by decide) H.fold.dst.2.1, fw (by decide) H.fold.task, fw (by decide) H.fold.task, fw (by decide) H.fold.groups.1, fw (by decide) H.fold.dstP⟩
    eqV := ⟨fw' (by decide) H.fold.eq.2.1, fw' (by decide) H.fold.eq.2.2⟩
    pads := fun j hj ↦ by
      have hj : j < 9600 := hj
      have := (hR.table.padRows (j / 4800) (by omega)).2 (j % 4800) (Nat.mod_lt _ (by decide))
      rw [Prove.add_add_ofNat, show 38400 * (j / 4800) + 8 * (j % 4800) = 8 * j by omega] at this
      refine wordSame sc this fun u hu ↦ ?_
      rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by rw [hpz]; omega)
    eqs := fun j hj ↦ by
      have hj : j < 2 ^ (taskPt a i tw ch).length := hj
      refine elemSame (bk (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (H.fold.eqs j hj) fun u hu ↦ ?_
      rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
    round := by
      have bP : ∀ {b : Region}, b ∈ [(P.split, 115200), (P.consts, 38400)] → Same (InRange b.1 b.2) st.data.dmem e := fun hb ↦ bk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp [Ptrs3.blocks]))))
      refine ⟨usize_word (fw' (by decide) hR.words4.split.2), usize_word (fw' (by decide) hR.roundOk.lens.2.1), usize_word (fw' (by decide) hR.words4.consts.2), usize_word (fw' (by decide) hR.roundOk.lens.2.2),
        usize_word (fw' (by decide) hR.roundOk.field), wordsSame (bP (b := (P.split, 115200)) (by simp)) hR.roundOk.split fun u hu ↦ inRange_of_lt _ hu, wordsSame (bP (b := (P.consts, 38400)) (by simp)) hR.roundOk.consts fun u hu ↦ inRange_of_lt _ hu,
        by exact hF, fun u hu ↦ ?_⟩
      obtain ⟨⟨s1, s2⟩, -⟩ := srcs_ok (u := 11456) he H.pt.run hu
      exact ⟨s1, wordsSame (X := InRange (addrOf (srcLabels.getD u "")) 32) (fun q hq ↦ hg _ (.inr (.inr (src_rob he F.free hu hq)))) s2 fun w hw ↦ inRange_of_lt _ hw⟩
    write := by
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := H.fold.env
      refine ⟨fun j hj ↦ ?_, fw (by decide) H.fold.keep.next.1, fw (by decide) H.fold.keep.old.1, fw' (by decide) H.fold.keep.old.2.1, fw' (by decide) H.fold.vec.2.1, ?_, ?_, ?_, fun b hb k hk ↦ ?_, fun j hj ↦ ?_,
        nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), ?_, (halfN h).1, fun q hq ↦ hmap (foldAt_site hz (at_ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))))))))))⟩
      · have c0 := fw' (o := 1248) (n := 0) (by decide) c0
        have c1 := fw' (o := 1248) (n := 8) (by decide) c1
        have c2 := fw' (o := 1248) (n := 16) (by decide) c2
        have c3 := fw' (o := 1248) (n := 24) (by decide) c3
        have c4 := fw' (o := 1248) (n := 32) (by decide) c4
        have c5 := fw' (o := 1248) (n := 40) (by decide) c5
        have c6 := fw' (o := 1248) (n := 48) (by decide) c6
        have c7 := fw' (o := 1248) (n := 56) (by decide) c7
        interval_cases j
        exacts [c0, c1, c2, c3, c4, c5, c6, c7]
      · show WordAt e _ 8 (2 ^ (tw.bound ++ [ch]).length)
        rw [hnE]; exact fw' (by decide) H.fold.vec.2.2
      · show 2 ^ (tw.bound ++ [ch]).length = 2 ∨ 2 ^ (tw.bound ++ [ch]).length = 4
        rw [hblen] at hb2 ⊢
        have : tw.bound.length = 0 ∨ tw.bound.length = 1 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      · show 0 < tw.layout.m
        obtain ⟨b, hb⟩ := hOL.pow; rw [hb]; exact Nat.two_pow_pos b
      · have hb : b < 2 ^ (tw.bound.length + 1) := hnE ▸ hb
        refine wordSame (bk (b := (pw, 24 * 2 ^ (tw.bound.length + 1))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (H.fold.eqw b hb k hk) fun u hu ↦ ?_
        rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
      · have hj : j < (half a h).2 := hj
        have hin : ∀ u < 8, InRange (half a h).1 (8 * (half a h).2) ((half a h).1 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 u) := fun u hu ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
        have hW : WordAt st.data.dmem ((half a h).1 + BitVec.ofNat 64 (8 * j)) 8 (wordOf st.data.dmem ((half a h).1 + BitVec.ofNat 64 (8 * j)) 8) :=
          ⟨fun u hu ↦ ((SiteG.byte (foldFit F) he H.pt.run (foldAt_site hz (.inr (.inr (.inr (.inl (hin u hu))))))).map), rfl⟩
        exact wordSame tb hW fun u hu ↦ half_in hz h (hin u hu)
      · show NoWrap pw (24 * 2 ^ (tw.bound ++ [ch]).length)
        rw [hnE]; exact nb (pw, 24 * 2 ^ (tw.bound.length + 1)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    tls := ⟨fun u hu ↦ hmap (.inr (.inr (idx_rob he F.free (inRange_of_lt _ hu)))), F.idx.of_agree fun u hu ↦ ro (idx_rob he F.free (by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)))⟩
    group := ⟨t2, Nat.min_le_right _ _⟩
    tasks := rfl
    lens := ⟨by show 4800 * (nextL tw.layout (tw.bound ++ [ch])).segments ≤ 9600; omega, hgr, t1⟩
    fit := ⟨by omega, by
      show (nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4 * (nextL tw.layout (tw.bound ++ [ch])).segments + taskN tw ch < 2 ^ 64
      have h3 : (nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4 ≤ (nextL tw.layout (tw.bound ++ [ch])).m := Nat.div_le_self _ _
      have h4 := Nat.mul_le_mul_right (nextL tw.layout (tw.bound ++ [ch])).segments h3
      have h5 := Nat.le_mul_of_pos_right (nextL tw.layout (tw.bound ++ [ch])).m hs1
      have h6 : taskN tw ch ≤ _ := t1
      omega⟩
    noWrap := ⟨nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide),
      nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), nf (by decide) (by decide), by have := nrs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); rw [hpz] at this; exact this,
      nb (eb, 24 * 2 ^ (taskPt a i tw ch).length) (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
          exact (srcs_ok (u := 11456) he H.pt.run (List.mem_range.mp hj)).1.2.1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact nf (o := 1136) (n := 80) (by decide) (by decide)
          · exact hR.roundOk.split.1
          · exact hR.roundOk.consts.1
          · exact nf (o := 1552) (n := 96) (by decide) (by decide)
          · exact hR.field.field.2.2.2.2.1.1,
      he.link.noWrap _ (List.mem_append_left _ idx_fixed), nb _ sl0, by have := (halfN (!h)).1; unfold NoWrap; show (half a (!h)).1.toNat + _ ≤ _; omega⟩
    mapped := fun q hq ↦ hmap (foldAt_site hz (at_ hq))
    slotsMapped := fun u hu ↦ hmap (.inr (.inl (.inr ⟨_, sl0, inRange_of_lt _ hu⟩)))
    dstMapped := fun u hu ↦ hmap (.inr (.inl (.inl (.inr ⟨_, List.mem_cons_self .., half_in hz (!h) (din (inRange_of_lt _ hu))⟩))))
    dstAl := (halfN (!h)).2
    slotsApart := fun q hq ↦ by
      have hq : InRange (sl, 640 * a.X.T).1 (sl, 640 * a.X.T).2 q := hq
      have hoff := H.pt.run.block_off he sl0 hq
      refine ⟨fun hr ↦ ?_, fun hd ↦ hoff.2.2 ⟨_, scratch_rs (List.mem_cons_self ..), half_in hz (!h) (din hd)⟩⟩
      rcases at_ hr with ⟨o, n, h1, h2⟩ | ⟨b, hb, h1⟩ | h1 | h1 | h1
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h2
        simp only [okFr, Bool.and_eq_true, decide_eq_true_eq] at h1
        refine hoff.1 (he.stk_ret (show skipK.Stk (a.call rt S m0).dc _ from ?_))
        have := hfr.frame_stack (o := o + 16 + j) (show _ < 74480 by omega)
        rw [show lf m0 o = _ from lf_eq (a.call rt S m0) o, Prove.add_add_ofNat]; exact this
      · exact H.pt.run.head_off he hb h1 hq
      · exact hoff.2.2 ⟨_, scratch_rs (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h1⟩
      · exact hoff.2.2 ⟨_, scratch_rs (List.mem_cons_self ..), half_in hz h h1⟩
      · exact h1.prov ((H.pt.run.blocks _ sl0).2.2 q hq)
    dstApart := fun q hq hr ↦ dapart (din hq) (at_ hr)
    gotApart := fun q hq ⟨l, hl, _, hin⟩ ↦ by
      have hours : Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q := hq.elim (fun hq ↦ .inr ⟨_, sl0, hq⟩) fun hq ↦ .inl (.inr ⟨_, List.mem_cons_self .., half_in hz (!h) (din hq)⟩)
      obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange hin
      exact (ours_off he H.pt.run hours).2.2.2 l hl u hu (by unfold InRange; simp)
    empty := fun w hw ↦ by
      have hw : w < a.X.T := hw
      refine (wordSame (bk (b := (sl, 640 * a.X.T)) sl0) (H.empty w hw) fun u hu ↦ ?_).2
      rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega) }

/-- The bytes that the claims write: the slots and the new table. -/
@[expose] def foldBf (a : LayerArgs) (i : Nat) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sl : BitVec 64) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange sl (640 * a.X.T) q ∨ InRange (half a (!h)).1 (dstBytes ((foldSW a h x ch tw d).pass (foldSP a i x ch tw padsW))) q

theorem foldBf_ours (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) {m : MachineData} {y : LayerState} {bd : List E} (hR : RdHeld a m0 P h y bd tw padsW m) {d : DataMem} {q : BitVec 64}
    (hq : foldBf a i h x ch tw padsW sl d q) : Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q := by
  obtain ⟨hlive, hroom⟩ := hc.foldRoom hi ch hR
  refine hq.elim (fun hq ↦ .inr ⟨_, List.mem_cons_self .., hq⟩) fun hq ↦ .inl (.inr ⟨_, List.mem_cons_self .., half_in hR.sizes.1 (!h) (Nat.lt_of_lt_of_le hq ?_)⟩)
  show 38400 * ((nextL tw.layout (tw.bound ++ [ch])).live * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ _
  have := Nat.mul_le_mul_right (nextL tw.layout (tw.bound ++ [ch])).segments hlive
  omega

/-- **The fold's job** as `job_run` takes it. -/
theorem SlotCut.siteJob {kA : Nat} (hpF : NativeRustcX64.Placed ProverSumsClosure12.code kF) (hpA : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code kA) (he : LEntry (a.call rt S m0)) (F : PassFile (a.call rt S m0))
    (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) (hal : a.table.1.toNat % 8 = 0) (h1 : foldFrame + addFrame + S' ≤ Sj) (h2 : rt.budget ≤ S')
    (H : SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl st.data) :
    let L := foldLay sl (half a (!h)).1
    let M := (foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW)
    let R := PassRd (foldSE a i m0 ch tw eb) (foldSR m0 P) (FoldRd (foldSE a i m0 ch tw eb) (foldST a m0 h pw) (foldSW a h x ch tw st.data.dmem))
    SiteJob ProveLayer.foldK (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) st.data M.nTasks Sj (passSlot L M)
      (PassJ (foldSE a i m0 ch tw eb) L M (foldSR m0 P) (FoldRd (foldSE a i m0 ch tw eb) (foldST a m0 h pw) (foldSW a h x ch tw st.data.dmem))) R (foldBf a i h x ch tw padsW sl st.data.dmem) (RowsOut L M) (rowsQ L M) (foldCalls kF) := by
  intro L M R
  have hI := fun {e : DataMem} hg ↦ H.foldIn he F hc hi hal h1 h2 (e := e) hg
  have ok0 := (hI (e := st.data.dmem) fun _ _ ↦ rfl).mem
  have hR := H.fold.keep.held
  have hz := hR.sizes.1
  have hB : ∀ {q}, foldBf a i h x ch tw padsW sl st.data.dmem q → Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q := fun hq ↦ foldBf_ours hc hi hR hq
  have hrun : ∀ e : DataMem, (∀ q, SiteG ProveLayer.foldK (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q → e.get? q = st.data.dmem.get? q) → _ := fun e hg ↦
    fold_runs (tbs := a.X.tbs) (cell := a.X.cell) (vt := addrOf ProveLayer.foldK.vt) (stop := ClaimNull (foldCalls kF)) hpF hpA (fun _ h ↦ h) (hI hg)
  have hjob : ∀ n, (⟨(foldSE a i m0 ch tw eb).env, addrOf ProveLayer.foldK.vt, n, Host.addrOf (kF + 0)⟩ : Job) = ProveLayer.foldK.job (a.call rt S m0).dc n := fun n ↦ by
    unfold DispSite.job
    rw [show Kraken.label! ProveLayer.foldK.tramp = Host.addrOf (kF + 0) from hpF.label rfl, show (foldSE a i m0 ch tw eb).env = ProveLayer.foldK.e (a.call rt S m0).dc from lf_eq (a.call rt S m0) 1120]
  refine ⟨?_, fun e hg ↦ (hI hg).mem.ok (.inl rfl), ⟨fun _ ↦ 2, fun e hg ↦ ?_⟩, fun e hg ↦ ?_, fun _ h ↦ .inl h, fun q hq ↦ ?_, fun w hw q hq ↦ .inl (ok0.line_slots hw hq), fun cl q hcl hq ↦ ?_, fun q hq ↦ ⟨.inr hq, hB hq⟩, ?_⟩
  · obtain ⟨g1, g2, g3⟩ := new_room (ch := ch) he hc hi hR
    obtain ⟨hlive, -⟩ := hc.foldRoom hi ch hR
    have t1 := (tasks_le hlive (hc.foldLay hi ch).pow).1
    have h3 := Nat.mul_le_mul_left (nextL tw.layout (tw.bound ++ [ch])).segments (Nat.le_trans t1 (Nat.div_le_self _ _))
    show (nextL tw.layout (tw.bound ++ [ch])).segments * taskN tw ch < 2 ^ 48
    have h3 : (nextL tw.layout (tw.bound ++ [ch])).segments * taskN tw ch ≤ _ := h3
    rw [Nat.mul_comm _ (nextL tw.layout (tw.bound ++ [ch])).m] at h3
    omega
  · have := hrun e hg
    unfold PassRun passJob at this
    rw [hjob] at this
    exact this
  · obtain ⟨stop, hC, hr⟩ := fold_each fold_runs (tbs := a.X.tbs) (cell := a.X.cell) (vt := addrOf ProveLayer.foldK.vt) hpF hpA (fun _ h ↦ h) (hI hg)
    exact ⟨stop, hC, fun short ↦ ⟨fun _ ↦ 2, by rw [← hjob]; exact hr short⟩⟩
  · rcases hq with hq | hq
    · exact foldAt_site hz (foldRd_at he F.free hR.sizes.2 hq)
    · exact .inr (.inl (hB hq))
  · rcases hq with hq | ⟨t, _, ht, hq⟩
    · exact .inl (ok0.line_slots hcl.2.2 hq)
    · exact .inr (ok0.taskOut_dst (Nat.lt_of_lt_of_le ht hcl.2.1) hq)
  · exact foldCalls_exits

/-- **The head of the site.** -/
theorem SlotCut.head {k : Nat} (he : LEntry (a.call rt S m0)) (F : PassFile (a.call rt S m0)) (H : SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl st.data) (hpc : st.pc = Host.addrOf (k + 7094))
    (hn : ((foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW)).nTasks < 2 ^ 48) :
    AtHeadK ProveLayer.foldK k (a.call rt S m0).dc σ lines ((foldSW a h x ch tw st.data.dmem).pass (foldSP a i x ch tw padsW)).nTasks st := by
  refine ⟨hpc, H.pt.rsp, H.r15, ?_, by omega, H.pt.run.headInv (foldFit F) he F.free, H.pt.df, (fun _ h ↦ absurd h List.not_mem_nil), .inr (.inr (.inl ?_)), .inl rfl, fun _ h ↦ by cases h⟩
  · show BinOp.apply .mul .W64 (reg st.data .rbx) ((ProveLayer.foldK.headEnv (a.call rt S m0).dc st.data).load 0 208 8) = _
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf']
    show BinOp.apply .mul .W64 (reg st.data .rbx) (BitVec.ofNat 64 (wordOf st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 208) 8)) = _
    rw [show wordOf st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 208) 8 = taskN tw ch by rw [← lf_eq (a.call rt S m0) 192]; exact H.fold.tasks.2.2, H.rbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul]
    rfl
  · show WordAt _ ((a.call rt S m0).l + BitVec.ofNat 64 40) 8 a.X.it.toNat
    rw [← lf_eq (a.call rt S m0) 24]
    exact H.fold.keep.held.words1.inTask

end

end

#guard_axioms SlotCut.foldIn
#guard_axioms SlotCut.siteJob
#guard_axioms SlotCut.head

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
