module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts

/-!
# The merge past its checks in `segments::run` (x86-64): windows from `MergeEnv`

`HeadB`'s windows hold while the checks run; past `Mid` the cuts hold `MergeEnv` and `MergeOuts`:

- `MergeEnv.winBlk`: a window of a block of the objects or of the function, not the outputs' block;
- `MergeEnv.winRo`: a window of read-only bytes (`RoByte`);
- `MergeEnv.overGroup`: a group of output `j`'s overlay's control bytes;
- `MergeEnv.atPc`, `EvAt.atPc`: the facts at another directive, memory the same;
- `EvAt.toCounts`: every event replayed, the edge into the counts (`cCounts0`, `3480`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut Event)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

public section

variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j L : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st st' : MachineState} {ob : BitVec 64}

/-- **A window of a block** of the objects or of the function, the block not the outputs'. -/
theorem MergeEnv.winBlk (hL : Layout c) (hE : MergeEnv c i s t yp p n bl own ab σ tb st)
    (hob : (ob, outBytes * L) ∈ own) (hj : j < L) {b : BitVec 64} {N : Nat}
    (hK : (b, N) ∈ bl ∨ (b, N) ∈ own ∧ (b, N) ≠ (ob, outBytes * L)) {x sz : Nat} (hsz : 0 < sz)
    (hx : x + sz ≤ N) : WinW c st.data.dmem (slot ob j) (b + BitVec.ofNat 64 x) sz := by
  have hso := hE.base.sofar
  have hlv : (b, N) ∈ bl ++ own ++ ab := List.mem_append_left _
    (hK.elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ h.1)
  have hlive := hso.live_of_lv hlv
  obtain ⟨hnwL, hpw⟩ := hE.objs.1
  have p3 := List.pairwise_append.mp (List.pairwise_append.mp hpw).1
  have p4 := List.pairwise_append.mp p3.1
  have hwrs : ∀ w ∈ wrs c, Apart w.1 w.2 b N := fun w hw ↦ by
    rcases hK with h | h
    · exact p4.2.2 w (wrs_eq c ▸ hw) _ h
    · exact p3.2.2 w (List.mem_append_left _ (wrs_eq c ▸ hw)) _ h.1
  have hw := win_of_live hL hso hlv hlive hwrs hsz hx
  have nwB : NoWrap b N := (hso.apart.2.2 _ hlive).2.1
  have nwO : NoWrap ob (outBytes * L) :=
    hnwL _ (List.mem_append_left _ (List.mem_append_right _ hob))
  have hap : Apart b N ob (outBytes * L) := by
    rcases hK with h | ⟨h, hne⟩
    · exact p3.2.2 _ (List.mem_append_right _ h) _ hob
    · exact pairwise_apart p3.2.1 h hob hne
  have hOw : 584 * j + 584 ≤ outBytes * L := by
    show 584 * j + 584 ≤ 584 * L
    omega
  have hO : Apart (slot ob j) 584 b N := apart_win nwO (by decide) hOw (apart_swap hap)
  exact ⟨⟨hw.1, hw.2.1, fun r hr ↦ apart_win nwB hsz hx (apart_swap (hwrs r hr)), hw.2.2.2,
    apart_win nwB hsz hx (apart_swap hO)⟩, hw.2.2.1⟩

/-- **A window of read-only bytes.** -/
theorem MergeEnv.winRo (hE : MergeEnv c i s t yp p n bl own ab σ tb st)
    (hob : (ob, outBytes * L) ∈ own) (hj : j < L) {b : BitVec 64} {sz : Nat} (hsz : 0 < sz)
    (hnw : NoWrap b sz) (hro : ∀ q, InRange b sz q → RoByte c q) :
    WinOk c st.data.dmem (slot ob j) b sz := by
  have hso := hE.base.sofar
  have off : ∀ q, InRange b sz q → ∀ r ∈ wrs c, ¬ InRange r.1 r.2 q := fun q hq r hr hin ↦ by
    obtain ⟨-, -, h3, h4⟩ := hso.ro_quiet (hro q hq)
    have hr' : r = (c.R - 8#64, 2456) ∨ r ∈ objRegions c := by
      simp only [wrs, objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr
    rcases hr' with rfl | hr'
    · exact h3 (hso.frame_stack hin)
    · exact h4 (.inr ⟨r, List.mem_append_left _ hr', hin⟩)
  have hpos : ∀ r ∈ wrs c, 0 < r.2 := fun r hr ↦ by
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  refine ⟨fun k hk ↦ (hso.ro_quiet (hro _ (inRange_off0 hk))).2.1, hnw, fun r hr ↦
    apart_of_inRange hsz (hpos r hr) fun q h1 h2 ↦ off q h1 r hr h2,
    fun k hk ⟨r, hr, hin⟩ ↦ off _ (inRange_off0 hk) r hr hin,
    apart_of_inRange hsz (show 0 < 584 by decide) fun q h1 h2 ↦ ?_⟩
  obtain ⟨-, -, -, h4⟩ := hso.ro_quiet (hro q h1)
  exact h4 (.inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hob)),
    slot_sub hj h2⟩)

/-- **A group of output `j`'s overlay's control bytes** (the output's byte `408`, its mask at `416`): the
first, or a whole one; 16-aligned. -/
theorem MergeEnv.overGroup [ObPin] (hL : Layout c) (hK : KitImage c)
    (hE : MergeEnv c i s t yp p n bl own ab σ tb st) {s' w : WalkState GPow} {gs : List SegOut}
    {g gj : SegOut} {obl : Nat → List Region}
    (hO : MergeOuts c yp p n j own s' gs w g ob obl gj st.data.dmem) {ctrl : BitVec 64} {mask : Nat}
    (h408 : WordAt st.data.dmem (slot ob j + BitVec.ofNat 64 408) 8 ctrl.toNat)
    (h416 : WordAt st.data.dmem (slot ob j + BitVec.ofNat 64 416) 8 mask) {G : Nat}
    (hG : G = 0 ∨ mask ≠ 0 ∧ 16 * G + 16 ≤ mask + 1) :
    WinOk c st.data.dmem (slot ob j) (ctrl + BitVec.ofNat 64 (16 * G)) 16 ∧ ctrl.toNat % 16 = 0 := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain ⟨⟨y, hOut, -, hal, -⟩, hH, -⟩ := hO.out
  have wp : ∀ {x : SegTables} {g' : ProverAsm.Model.Segments.Segment},
      SegRun.SegAt st.data.dmem (slot ob j + 288#64) x g' → ctrl = x.overCtrl ∧ mask = x.over.mask :=
    fun hS ↦ by
      have w1 := hS.overlay.hdr.ptr
      have w2 := hS.overlay.hdr.mask
      rw [BitVec.add_assoc, show (288#64 : BitVec 64) + 120#64 = BitVec.ofNat 64 408 from rfl] at w1
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (288#64 : BitVec 64) + (120#64 + 8#64) = BitVec.ofNat 64 416 from rfl] at w2
      exact ⟨BitVec.eq_of_toNat_eq (h408.2.symm.trans w1.2), h416.2.symm.trans w2.2⟩
  have ha : ctrl.toNat % 16 = 0 := by rw [(wp hOut.seg).1]; exact hal
  refine ⟨?_, ha⟩
  by_cases h0 : mask = 0
  · -- one bucket: the static empty group
    obtain rfl : G = 0 := hG.resolve_right fun h ↦ h.1 h0
    rw [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl]
    have hH' : SegWalk.Kit.HeapAt SegRun.walkConsts st.data.dmem (slot ob j) (slot ob j + 288#64)
      (slot ob j + 560#64) gj.1 gj.2.1 gj.2.2 (obl j) := hH
    obtain ⟨hs, _, hc, _, x, sh, rs, lb, -, hseg, hP, -, hem⟩ := hH'
    obtain ⟨e1, e2⟩ := wp hseg
    refine hE.winRo hO.blocks.1 hj (by decide) (by unfold NoWrap; omega) fun q hq ↦
      hK q (.inl (hem ctrl ?_ q hq))
    unfold SegWalk.emptyCtrls
    rw [hP.hx, ← e2, ite_eq_left h0, ← e1]
    simp
  · have hb := (heap_tabBlk hH).2 ctrl mask h408 h416 h0
    have h := (hE.winBlk hL hO.blocks.1 hj (b := ctrl - BitVec.ofNat 64 (48 * (mask + 1)))
      (N := 48 * (mask + 1) + mask + 1 + 16)
      (.inr ⟨hO.blocks.2.sub j hj hb, hO.blocks.2.fresh j hj _ hb⟩)
      (x := 48 * (mask + 1) + 16 * G) (sz := 16) (by decide) (by omega)).ok
    rwa [sub_add_off] at h

/-- **`MergeEnv` at another directive**, memory the same. -/
theorem MergeEnv.atPc (hE : MergeEnv c i s t yp p n bl own ab σ tb st)
    (hd : st'.data.dmem = st.data.dmem) (hb : Base c i' σ (bl ++ own ++ ab) tb st') :
    MergeEnv c i' s t yp p n bl own ab σ tb st' where
  base := hb
  pass := hE.pass
  site := by rw [hd]; exact hE.site
  slots := by rw [hd]; exact hE.slots
  env := by rw [hd]; exact hE.env
  fit := hE.fit
  pred := by rw [hd]; exact hE.pred
  setup := by rw [hd]; exact hE.setup
  bounds := by rw [hd]; exact hE.bounds
  ownLive := hE.ownLive
  disj := hE.disj
  objs := by rw [hd]; exact hE.objs

/-- **`EvAt` at another directive**, memory the same. -/
theorem EvAt.atPc [ObPin] {l : List Event} {m : Mem GPow}
    (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st) (hd : st'.data.dmem = st.data.dmem)
    (hb : Base c i' σ (bl ++ own ++ ab) tb st') :
    EvAt c i' s t yp p n j es' bl own ab σ tb l m st' where
  env := h.env.atPc hd hb
  passE := h.passE
  kitOff := h.kitOff
  aEnd := by rw [hd]; exact h.aEnd
  held := by rw [hd]; exact h.held
  next := by rw [hd]; exact h.next
  room := h.room
  model := by rw [hd]; exact h.model

/-- **Every event replayed: into the counts** (`3480`), from a leaf without writes of a cut `A` whose words
are the merge's (`mw`; `3022` with `wEvents0_edges.1`, `3064` with `wJ3064_edges.1`). -/
theorem EvAt.toCounts [ObPin] (hL : Layout c) (hK : KitImage c) {m : Mem GPow}
    (h : EvAt c i s t yp p n j es' bl own ab σ tb [] m st) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (h54 : (⟨13, 408, 8, .var 54⟩ : Write) ∈ A.words)
    (h55 : (⟨13, 416, 8, .var 55⟩ : Write) ∈ A.words) (h176 : WordAt st.data.dmem (c.R + 176#64) 8
      (g 45).toNat) {S : SState} (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (c.k + 3480))
    (hok : edgeOk2 [(46, .var 54)] A cCounts0 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [(46, .var 54)] [] A cCounts0) = true) :
    ∃ g', BaseG c it g' ∧ EvAt c 3480 s t yp p n j es' bl own ab σ tb [] m st' ∧
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g' st' c.rel := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  obtain ⟨s', gs, w, gj, ob, obl, hO, -⟩ := id h.model
  have h45 : g 45 = slot ob j :=
    BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have w54 := out_word hg hA hrs (o := 408) (v := 54) h54
  have w55 := out_word hg hA hrs (o := 416) (v := 55) h55
  rw [h45] at w54 w55
  obtain ⟨hW, hal⟩ := h.env.overGroup hL hK hO w54 w55 (G := 0) (.inl rfl)
  rw [show g 54 + BitVec.ofNat 64 (16 * 0) = g 54 from BitVec.add_zero _] at hW
  set E := A.envAt c.k g st.data
  have e46 : gOf [(46, .var 54)] E 46 = g 54 := rfl
  have hb14 : (cCounts0.envAt c.k (gOf [(46, .var 54)] E) st'.data).base 14 = g 54 :=
    (Env.base_eq (n := 16) (show (cCounts0.regions (gOf [(46, .var 54)] E))[14]? = _ from rfl)).trans
      e46
  have hA' : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True)
      (gOf [(46, .var 54)] E) st' c.rel := by
    refine win_next (B := cCounts0) hL hg hA hm (rest := [(46, 16)]) (ro := [14])
      (al := [(ovC, 14, 0)]) (bd := [alignFact 14 16]) rfl rfl rfl rfl (by decide) (by decide) hpc
      (by decide) hok hcov (by rw [hdm]; exact h176) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      trivial
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st'.data.dmem (g 45) (gOf [(46, .var 54)] E 46) 16
      rw [e46, hdm, h45]
      exact hW
    · obtain rfl := List.mem_singleton.mp hq
      show g 54 = _ + BitVec.ofInt 64 0
      rw [hb14]
      exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.mp hq
      exact align16 (by rw [hb14]; exact hal)
  exact ⟨_, hg.of_gOf (σ := [(46, .var 54)]) (env := E) (by decide) fun _ ↦ rfl,
    h.atPc hdm (base_of_at2 hA' rfl hL (hm.df.trans h.env.base.df)
      (by rw [hdm]; exact h.env.base.sofar)), hA'⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
