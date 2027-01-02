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
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions scratchBlocks)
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
open Row (lf LayerArgs)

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
structure PassFile [Kraken.Labels] (c : LCall) : Prop where
  free : ImgFree c
  idx : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  foldN : NoWrap (addrOf ProveLayer.foldK.vt) (vtableCall + 8)
  tabN : NoWrap (addrOf ProveLayer.tabK.vt) (vtableCall + 8)

/-- The range `n` bytes from the code's offset `o` is in the frame, off the site's slots. -/
def okFr (K : DispSite) (o n : Nat) : Bool := decide (o + 16 + n ≤ 74480) && K.slots.all fun s ↦ decide (o + 16 + n ≤ s.1) || decide (s.1 + s.2.1 ≤ o + 16)

/-- **Where a byte that the fold reads is.** -/
def FoldAt [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (h : Bool) (ch : E) (tw : TailStateW) (pw eb : BitVec 64) (q : BitVec 64) : Prop :=
  (∃ o n, okFr ProveLayer.foldK o n = true ∧ InRange (lf m0 o) n q) ∨ BlB (foldBl a i P ch tw pw eb) q ∨ InRange a.pads.1 (8 * a.pads.2) q ∨ InRange (half a h).1 (8 * (half a h).2) q ∨ RoB (a.call rt S m0) q

end

public section

theorem foldFit [Kraken.Labels] {c : LCall} (F : PassFile c) : SiteFit ProveLayer.foldK := ⟨rfl, by decide, by decide +kernel, F.foldN⟩
theorem tabFit [Kraken.Labels] {c : LCall} (F : PassFile c) : SiteFit ProveLayer.tabK := ⟨rfl, by decide, by decide +kernel, F.tabN⟩

section
variable [Kraken.Labels] {K : DispSite} {c : LCall} {bl : List Region} {q : BitVec 64}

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

theorem idx_rob (he : LEntry c) (F : ImgFree c) (hq : InRange (addrOf workerIdTlsIndexLabel) 16 q) : RoB c q := .of_img he F ⟨_, idx_img, hq⟩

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
  · exact ⟨j, Nat.zero_le _, by simp only [half] at hj; simp only [Bool.false_eq_true, if_false]; omega, by simp only [half] at hj; omega, rfl⟩
  · refine ⟨38400 * nRows a + j, by simp only [if_true]; omega, by simp only [half] at hj; simp only [if_true]; omega, by simp only [half] at hj; omega, ?_⟩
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
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at j1 j2 u1 u2 <;> omega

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
theorem new_room (he : LEntry (a.call rt S m0)) (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) {m : MachineData} {bd : List E} (H : RdHeld a m0 P h x bd tw padsW m) :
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
  · rw [Nat.min_eq_right h4, if_pos rfl, List.length_drop, List.length_drop]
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
    rw [Nat.min_eq_left (by omega), if_neg (by omega), Nat.div_self hm, Nat.one_mul, List.length_drop]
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
      · exact fr (o := 1136) h1 (by decide)
      · exact bk (b := (P.split, 115200)) (by simp [foldBl, Ptrs3.blocks]) h1
      · exact bk (b := (P.consts, 38400)) (by simp [foldBl, Ptrs3.blocks]) h1
      · exact fr (o := 1552) h1 (by decide)
      · exact bk (b := (P.basis, 147456)) (by simp [foldBl, Ptrs3.blocks]) h1
  · exact .inr (.inr (.inr (.inr (idx_rob he F h1))))
  · exact fr (o := 1248) h1 (by decide)
  · exact fr (o := 1504) h1 (by decide)
  · exact fr (o := 1528) h1 (by decide)
  · exact fr (o := 1736) h1 (by decide)
  · refine bk (b := (pw, 24 * 2 ^ (tw.bound.length + 1))) (by simp) ?_
    have h1 : InRange pw (24 * 2 ^ (tw.bound ++ [ch]).length) q := h1
    rwa [List.length_append, List.length_singleton] at h1
  · exact .inr (.inr (.inr (.inl h1)))

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
