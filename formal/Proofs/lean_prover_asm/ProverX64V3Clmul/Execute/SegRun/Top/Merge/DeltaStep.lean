module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaInv
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaSame
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldStep

/-!
# `merge`'s deltas in `segments::run` (x86-64): the edges, the groups

- `delta_next`: a leaf without writes into one of the scan's templates, its windows fresh;
- `to_win`, `to_group`: such leaves to a template with the bucket's window and to the next group;
- `delta0_step` (`2698`): no entry, the scan is over (`cEnsure`); else its head (`cDeltaTest`);
- `test_step` (`2726`): the group's mask gives a bucket (`cDeltaBucket`) or none (`cDeltaScan`);
- `dgroup_step` (`2729`), `dgroups_walk`: the next groups, to a bucket.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Over memCell inRange)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Trace (ofNat_toNat')

open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits notGrp_low16 mergeGrp_low16 cond_ne16
  cond_merge16 CtrlAt)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

open ProverX64V3Clmul.Execute.SegWalk (wAgreeOff)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)

@[expose] public section

section

variable (T : ProverAsm.Model.Segments.RawTable Over) (mm : Mem GPow) (held : Nat × Nat)
  (ctrl : BitVec 64)

/-- At `cDeltaTest`. -/
def DTestQ (G j0 v : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  DScan T mm held ctrl g G j0 v

/-- At `cDeltaScan`: no full bucket in group `G` from bit `j0`; the window at the next group. -/
def DGroupQ (G j0 v : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  DScan T mm held ctrl g G j0 v ∧ fullBits (oview T) G >>> j0 <<< j0 = 0 ∧ g 46 = g 83

/-- At `cDeltaBucket`: bucket `i`. -/
def DBucketQ (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  DScan T mm held ctrl g G j0 v ∧ DBkt ctrl g G i

/-- At `cEnsure`: every full bucket meets the fifth check. -/
def DEndQ : (Nat → BitVec 64) → MachineData → Prop := fun _ _ ↦
  ∀ x ≤ T.mask, (T.ctrl x).toNat < 0x80 → inRange held (T.key x) = false →
    (T.val x).init ≤ (memCell mm (T.key x)).count

end

end

public section

/-- **`test x, x`; `je`** at 64 bits: `x` is zero. -/
theorem cond_test0 [Host] {E : Env} {x : Sym} {u : Nat} {b : Bool}
    (hx : x.eval E = BitVec.ofNat 64 u) (hu : u < 2 ^ 64)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = b) : u = 0 ↔ b = true := by
  subst h
  have e : (Sym.bin .and .W64 x x).eval E = BitVec.ofNat 64 u := by
    show BinOp.apply .and .W64 (x.eval E) (x.eval E) = _
    rw [hx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  show _ ↔ CmpOp.apply .eq .W64 ((Sym.bin .and .W64 x x).eval E) (BitVec.ofNat 64 0) = true
  rw [e]
  simp only [CmpOp.apply, low_W64, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hu, Nat.zero_mod]

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-- **A template with output `j`'s region only** has no window to be fresh. -/
theorem fresh_none {m : MachineData} {B : Cut2} (hrs : B.rs = Serial.baseRs ++ [outR]) :
    Fresh2 c.m0 m (Out c) B g 14 := fresh2_none (by rw [hrs]; decide)

section

variable {m1 : MachineData} {ctrl : BitVec 64} {T : ProverAsm.Model.Segments.RawTable Over}
  {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat} {K : List Nat}

/-- A word of the frame of the scan's start is one now. -/
theorem DeltaAt.frame [ObPin] {Q : (Nat → BitVec 64) → MachineData → Prop} {m : MachineData}
    (h : DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q g m) {o k v : Nat}
    (hw : WordAt m1.dmem (c.R + BitVec.ofNat 64 o) k v) (ho : o + k ≤ 2448) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) k v := by
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := id h.start
  rw [← frame_add c o] at hw ⊢
  exact wAgreeOff hw (hH.delta_objs h.facts h.wr (y := (c.R - 8#64, 2456)) (by simp)) (by omega)

/-- **A leaf without writes into one of the scan's templates** `B`, its windows fresh, its ghosts
`50` and `45` kept: the facts at every cut stay, its own (`Q'`) given. -/
theorem delta_next [ObPin] (hL : Layout c) (hg : BaseG c it g) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q) g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = []) {rest : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    (hrs : B.rs = Serial.baseRs ++ outR :: rest) (hal : B.aliases = outAl :: al)
    (hbd : B.bounds = Serial.spillAligned ++ bd) (hpc : st'.pc = Host.addrOf (c.k + B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    (hok : edgeOk2 σ A B 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A B) = true)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45)
    (e50 : gOf σ (A.envAt c.k g st.data) 50 = g 50)
    (hfr : Fresh2 c.m0 st'.data (Out c) B (gOf σ (A.envAt c.k g st.data)) 14)
    (hals : ∀ q ∈ al, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd,
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q')
      (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have hD := hA.p
  refine win_next_of hL hg hA hm hrs hal hbd hpc hσ hok
    (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
      (fun _ h ↦ h) a (.inl h)).elim .inl fun h ↦ False.elim h) ?_ hfr hals hbds
    ⟨hD.start.move e50 e45 rfl rfl, ?_, ?_, hm.df.trans hD.df, ?_, hQ⟩
  · rw [hdm, e45]
    exact hD.frame (o := 176) hD.start.2.2.2.1 (by decide)
  · rw [e45]
    exact hD.word
  · rw [e45]
    exact hD.facts
  · rw [hdm]
    exact hD.wr

/-- **A group's window** at the current memory (`HeadB.winGroup`). -/
theorem DeltaAt.winGroup [ObPin] (hL : Layout c) (hKR : KitRoOff c)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {m : MachineData}
    (h : DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q g m) {G : Nat}
    (hG : G = 0 ∨ T.mask ≠ 0 ∧ 16 * G + 16 ≤ T.mask + 1) :
    WinOk c m.dmem (g 45) (ctrl + BitVec.ofNat 64 (16 * G)) 16 := by
  obtain ⟨-, -, -, h176, _, _, hH, -⟩ := id h.start
  exact (hH.winGroup hL hKR h176 (a := 408) h.facts.tab hH.strOff.2.2 hG).kept h.wr.kept

/-- **A bucket's window** at the current memory, writable (`HeadB.winBucketW`). -/
theorem DeltaAt.winBucket [ObPin] (hL : Layout c) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {m : MachineData}
    (h : DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q g m)
    (h0 : T.mask ≠ 0) {i : Nat} (hi : i ≤ T.mask) :
    WinW c m.dmem (g 45) (ctrl - BitVec.ofNat 64 (48 * (i + 1))) 48 := by
  obtain ⟨-, -, -, h176, _, _, hH, -⟩ := id h.start
  exact (hH.winBucketW hL (a := 408) h176 h.facts.tab hH.strOff.2.2 h0 (by decide) hi).kept
    h.wr.kept

/-- **A leaf without writes to a template with the bucket's window** (region 14), its facts `Q'`: the
iterator's facts at its ghosts. -/
theorem to_win [ObPin] (hL : Layout c) (hg : BaseG c it g) {A C : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q) g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hrs : C.rs = Serial.baseRs ++ [outR, (46, 48)]) (hal : C.aliases = [outAl, (ovBucket, 14, 48)])
    (hbd : C.bounds = Serial.spillAligned ++ []) (hbo : 14 ∈ C.born)
    (hpc : st'.pc = Host.addrOf (c.k + C.i)) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 45 ≤ q.1) (hok : edgeOk2 σ A C 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A C) = true)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45)
    (e50 : gOf σ (A.envAt c.k g st.data) 50 = g 50) {G j0 v i : Nat}
    (hSc : DScan T mm held ctrl (gOf σ (A.envAt c.k g st.data)) G j0 v)
    (B : DBkt ctrl (gOf σ (A.envAt c.k g st.data)) G i)
    (hQ : Q' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH C
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q')
      (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have hD := hA.p
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hb14 : (C.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 14 =
      gOf σ (A.envAt c.k g st.data) 46 :=
    Env.base_eq (n := 48) (show (C.regions _)[14]? = _ by rw [regions_of hg' hrs]; rfl)
  refine delta_next (B := C) hL hg hA hm hmem (rest := [(46, 48)])
    (al := [(ovBucket, 14, 48)]) (bd := []) hrs hal hbd hpc hσ hok hcov e45 e50
    (fresh_rw hg' hrs (fun a ha ↦ ?_) (fun q hq ↦ ?_) fun a b q q' hne ha hb ↦ ?_) (fun q hq ↦ ?_)
    (fun q hq ↦ absurd hq List.not_mem_nil) hQ
  · obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
    exact hbo
  · obtain rfl := List.mem_singleton.mp hq
    show WinW c st'.data.dmem _ (gOf σ (A.envAt c.k g st.data) 46) 48
    rw [B.win, e45, hdm]
    exact hD.winBucket hL (hD.facts.tab.mask_ne hSc.lt) (B.facts hSc).2.1
  · have h1 := (List.getElem?_eq_some_iff.mp ha).1
    have h2 := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_singleton] at h1 h2
    omega
  · obtain rfl := List.mem_singleton.mp hq
    exact B.alias hSc rfl hb14

/-- **A leaf without writes to the next group** (`cDeltaScan`): group `G` has no full bucket from bit
`j0`. -/
theorem to_group [ObPin] (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K Q) g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (c.k + cDeltaScan.i)) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 45 ≤ q.1) (hok : edgeOk2 σ A cDeltaScan 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A cDeltaScan) = true)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45)
    (e50 : gOf σ (A.envAt c.k g st.data) 50 = g 50) {G j0 v : Nat}
    (hSc : DScan T mm held ctrl (gOf σ (A.envAt c.k g st.data)) G j0 v)
    (hz : fullBits (oview T) G >>> j0 <<< j0 = 0)
    (e46 : gOf σ (A.envAt c.k g st.data) 46 = gOf σ (A.envAt c.k g st.data) 83) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaScan
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
        (DGroupQ T mm held ctrl G j0 v)) (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have hD := hA.p
  have F := hD.facts
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hnx := (hSc.it.next F.tab.shape hz).1
  have hb14 : (cDeltaScan.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 14 =
      gOf σ (A.envAt c.k g st.data) 46 :=
    Env.base_eq (n := 16) (show (cDeltaScan.regions _)[14]? = _ from rfl)
  have hal : (gOf σ (A.envAt c.k g st.data) 83).toNat % 16 = 0 := by
    have hmw : T.mask < 2 ^ 64 := wordAt8_lt F.tab.maskW
    have hnx' : 16 * (G + 1) + 16 ≤ T.mask + 1 := hnx
    have h := toNat_add_mod16 F.tab.align (o := 16 * (G + 1)) (by omega)
    rw [Nat.zero_add, Nat.mul_mod_right] at h
    rw [hSc.next]
    exact h
  refine delta_next (B := cDeltaScan) hL hg hA hm hmem (rest := [(46, 16)])
    (al := [(.var 83, 14, 0)]) (bd := [alignFact 14 16]) rfl rfl rfl hpc hσ hok hcov e45 e50
    (fresh_ro hg' (ro := [14]) rfl rfl (by decide) (by decide) fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) ⟨hSc, hz, e46⟩
  · obtain rfl := List.mem_singleton.mp hq
    show WinOk c st'.data.dmem _ (gOf σ (A.envAt c.k g st.data) 46) 16
    rw [e46, e45, hSc.next, hdm]
    exact hD.winGroup hL hKR (.inr ⟨F.tab.mask_ne hSc.lt, hnx⟩)
  · obtain rfl := List.mem_singleton.mp hq
    show gOf σ (A.envAt c.k g st.data) 83 = _ + BitVec.ofInt 64 0
    rw [hb14, e46]
    exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.mp hq
    exact align16 (by rw [hb14, e46]; exact hal)

/-- **The head** (`2726`): the mask gives a bucket (`kB`) or none (`kG`). -/
theorem test_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g)
    {G j0 v : Nat}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaTest
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
        (DTestQ T mm held ctrl G j0 v)) g st c.rel) {R : MachineState → Prop}
    (kB : ∀ (i : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaBucket
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DBucketQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaScan
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DGroupQ T mm held ctrl G j0 v)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hSc : DScan T mm held ctrl g G j0 v := hA.p.cut
  refine At2.walkB hp hA wDeltaTest ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- a bucket
    have hnz : (g 81).toNat % 2 ^ 16 ≠ 0 := (cond_ne16 hc.1).mpr rfl
    have hSc' : DScan T mm held ctrl (gOf wDeltaTest_σ0 (cDeltaTest.envAt c.k g st.data)) G j0 v :=
      hSc.congr rfl rfl rfl rfl
    have h84 : gOf wDeltaTest_σ0 (cDeltaTest.envAt c.k g st.data) 84 =
        -BitVec.ofNat 64 (48 * tz (g 81)) := off48_apply (g 81)
    have B := DBkt.mk' hSc' hnz h84 (by
      refine (sub_apply64 _ _).trans (congrArg (· - BitVec.ofNat 64 48) ?_)
      exact ProverX64V3Clmul.Trace.add_apply _ _)
    exact kB _ _ st' (hg.of_gOf (σ := wDeltaTest_σ0) (env := cDeltaTest.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (to_win (C := cDeltaBucket)
      (Q' := DBucketQ T mm held ctrl G j0 v _) hL hg hA hm wDeltaTest_mem.1 rfl rfl rfl (by decide)
      hpc (by decide)
      wDeltaTest_edges.1 wDeltaTest_cov.1 rfl rfl hSc' B ⟨hSc', B⟩)
  · -- none in this group
    have hz : fullBits (oview T) G >>> j0 <<< j0 = 0 := by
      rw [← hSc.mask]
      by_contra h
      exact absurd ((cond_ne16 hc.1).mp h) (by decide)
    exact kG _ st' (hg.of_gOf (σ := [(46, .var 83)]) (env := cDeltaTest.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (to_group hL hKR hg hA hm wDeltaTest_mem.2 hpc (by decide)
      wDeltaTest_edges.2 wDeltaTest_cov.2 rfl rfl (hSc.congr rfl rfl rfl rfl) hz rfl)

/-- **The next group** (`2729`), to itself or a bucket. -/
theorem dgroup_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g)
    {G j0 v : Nat}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaScan
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
        (DGroupQ T mm held ctrl G j0 v)) g st c.rel) {R : MachineState → Prop}
    (kB : ∀ (i : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaBucket
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DBucketQ T mm held ctrl (G + 1) 0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaScan
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DGroupQ T mm held ctrl (G + 1) 0 v)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hD := hA.p
  have F := hD.facts
  obtain ⟨hSc, hz, h46⟩ := id hD.cut
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := id hD.start
  have hnx : 16 * (G + 1) + 16 ≤ T.mask + 1 := (hSc.it.next F.tab.shape hz).1
  have hb14 : (cDeltaScan.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 16) (show (cDeltaScan.regions g)[14]? = _ from rfl)
  have hgrp : CtrlAt (cDeltaScan.envAt c.k g st.data) 14 (oview T) (16 * (G + 1)) := fun i hi ↦ by
    show st.data.dmem.get? ((cDeltaScan.envAt c.k g st.data).base 14 + BitVec.ofNat 64 i) = _
    rw [hb14, h46, hSc.next, BitVec.add_assoc, ← BitVec.ofNat_add,
      (hH.delta_tab F hD.wr).1 _ (by omega)]
    have hlt : 16 * (G + 1) + i < T.mask + 16 := by omega
    exact F.tab.bytes _ hlt
  have hG : 16 * (G + 1) ≤ (oview T).mask := by
    show 16 * (G + 1) ≤ T.mask
    omega
  have hlow := mergeGrp_low16 F.tab.shape hG hgrp
  -- the scan at group `G + 1`, for ghosts `81` to `83` as the walk leaves them
  have hSc1 : ∀ {g' : Nat → BitVec 64}, g' 80 = g 80 →
      g' 81 = (Worker.mergeGrpS 14).eval (cDeltaScan.envAt c.k g st.data) →
      g' 82 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550848) (g 82) →
      g' 83 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 83) →
      DScan T mm held ctrl g' (G + 1) 0 v := fun e80 e81 e82 e83 ↦
    hSc.nextGroup F.tab.shape hz e80 (by rw [e81]; exact hlow) e82 e83
  refine At2.walkB hp hA wDeltaGroup ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no full bucket
    have hz1 : fullBits (oview T) (G + 1) >>> 0 <<< 0 = 0 := by
      rw [Nat.shiftRight_zero, Nat.shiftLeft_zero, ← hlow]
      exact (cond_merge16 (X := Worker.grpMaskS 14) hc.1).mpr rfl
    exact kG _ st' (hg.of_gOf (σ := wDeltaGroup_σ0) (env := cDeltaScan.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (to_group hL hKR hg hA hm wDeltaGroup_mem.1 hpc (by decide)
      wDeltaGroup_edges.1 wDeltaGroup_cov.1 rfl rfl (hSc1 rfl rfl rfl rfl) hz1 rfl)
  · -- a bucket of group `G + 1`
    have hnz : (gOf wDeltaGroup_σ1 (cDeltaScan.envAt c.k g st.data) 81).toNat % 2 ^ 16 ≠ 0 :=
      fun h ↦ absurd ((cond_merge16 (X := Worker.grpMaskS 14) hc.1).mp h) (by decide)
    have hSc' : DScan T mm held ctrl (gOf wDeltaGroup_σ1 (cDeltaScan.envAt c.k g st.data))
        (G + 1) 0 v := hSc1 rfl rfl rfl rfl
    have h84 : gOf wDeltaGroup_σ1 (cDeltaScan.envAt c.k g st.data) 84 =
        -BitVec.ofNat 64 (48 * tz (gOf wDeltaGroup_σ1 (cDeltaScan.envAt c.k g st.data) 81)) :=
      off48_apply _
    have B := DBkt.mk' hSc' hnz h84 (by
      refine (sub_apply64 _ _).trans (congrArg (· - BitVec.ofNat 64 48) ?_)
      exact ProverX64V3Clmul.Trace.add_apply _ _)
    exact kB _ _ st' (hg.of_gOf (σ := wDeltaGroup_σ1) (env := cDeltaScan.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (to_win (C := cDeltaBucket)
      (Q' := DBucketQ T mm held ctrl (G + 1) 0 v _) hL hg hA hm wDeltaGroup_mem.2 rfl rfl rfl
      (by decide) hpc (by decide)
      wDeltaGroup_edges.2 wDeltaGroup_cov.2 rfl rfl hSc' B ⟨hSc', B⟩)

/-- **Past the groups without a full bucket**, to the next bucket: by induction on the groups
left. -/
theorem dgroups_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c) {v : Nat}
    {R : MachineState → Prop}
    (kB : ∀ (G i j0 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaBucket
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DBucketQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (N G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), T.mask < 16 * G + N →
      BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaScan
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          (DGroupQ T mm held ctrl G j0 v)) g st c.rel → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro G j0 g st hN hg hA
    have h : 16 * (G + 1) + 16 ≤ T.mask + 1 :=
      (hA.p.cut.1.it.next hA.p.facts.tab.shape hA.p.cut.2.1).1
    omega
  | succ N ih =>
    intro G j0 g st hN hg hA
    exact dgroup_step hp hL hKR hg hA (fun i g' st' hg' h ↦ kB (G + 1) i 0 g' st' hg' h)
      fun g' st' hg' h ↦ ih (G + 1) 0 g' st' (by omega) hg' h

end

/-- **The scan's start** (`2698`): no entry (`kE`), or the head at the first group (`kT`). -/
theorem delta0_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDelta0
      (DeltaP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (kE : ∀ (m1 : MachineData) (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over)
      (mm : Mem GPow) (hd : MemHdrs) (held : Nat × Nat) (g' : Nat → BitVec 64) (st' : MachineState),
      BaseG c it g' → At2 c.k c.m0 Serial.frameSize (Out c) NoH cEnsure
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held
          (passed T (oview T).fullList.length) (DEndQ T mm held)) g' st' c.rel →
      Eventually (step1 Host.exe) R st')
    (kT : ∀ (m1 : MachineData) (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over)
      (mm : Mem GPow) (hd : MemHdrs) (held : Nat × Nat) (g' : Nat → BitVec 64) (st' : MachineState),
      BaseG c it g' → At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaTest
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T 0)
          (DTestQ T mm held ctrl 0 0 0)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, -, -, h936, hW, h46⟩ := id hA.p
  obtain ⟨-, hdf, -, h176, σ, ab, hH, -⟩ := id hS
  obtain ⟨ctrl, T, mm, hd, held, F⟩ := hH.deltaF h176 hW
  obtain ⟨mp, hO⟩ := F.over
  have e46 : g 46 = ctrl := BitVec.eq_of_toNat_eq (h46.2.symm.trans F.tab.ctrlW.2)
  have w54 := out_word hg hA (rest := [(46, 16)]) rfl (o := 408) (v := 54) (by decide)
  have e54 : g 54 = ctrl := BitVec.eq_of_toNat_eq (w54.2.symm.trans F.tab.ctrlW.2)
  have hA' : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDelta0
      (DeltaAt c s t yp p n j es' bl own tb lines st.data ctrl T mm hd held (passed T 0)
        fun _ _ ↦ True) g st c.rel :=
    { hA with p := ⟨hS, h936, F, hdf, DeltaWr.start hO, trivial⟩ }
  have hb13 : (cDelta0.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cDelta0.regions g)[13]? = _ from rfl)
  have hb14 : (cDelta0.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 16) (show (cDelta0.regions g)[14]? = _ from rfl)
  have hit : WordAt st.data.dmem (g 45 + BitVec.ofNat 64 432) 8 (oview T).fullList.length := by
    have h := F.tab.itemsW
    rw [BitVec.add_assoc] at h
    exact h
  have hitE : (Sym.load 13 432 8).eval (cDelta0.envAt c.k g st.data) =
      BitVec.ofNat 64 (oview T).fullList.length := load_of hb13 hit
  have hlen : (oview T).fullList.length < 2 ^ 64 := wordAt8_lt hit
  refine At2.walkB hp hA' wDelta0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no entry
    have h0 : (oview T).fullList.length = 0 := (cond_test0 hitE hlen hc.1).mpr rfl
    have h := delta_next (B := cEnsure) (Q' := DEndQ T mm held) hL hg hA' hm wDelta0_mem.1
      (rest := []) (al := []) (bd := []) rfl rfl rfl hpc (σ := [])
      (fun q hq ↦ absurd hq List.not_mem_nil) wDelta0_edges.1 wDelta0_cov.1 rfl rfl (fresh_none rfl)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      fun x hx hf ↦ by
        have hf' : (oview T).Full x := hf
        have h1 := Worker.mem_fullList hx hf'
        rw [List.eq_nil_of_length_eq_zero h0] at h1
        exact absurd h1 List.not_mem_nil
    exact kE _ _ _ _ _ _ _ st' (hg.of_gOf (σ := []) (env := cDelta0.envAt c.k g st.data)
      (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl) (by rw [h0]; exact h)
  · -- the first group
    have h0 : ¬ (oview T).fullList.length = 0 := fun h ↦
      absurd ((cond_test0 hitE hlen hc.1).mp h) (by decide)
    have hgrp : CtrlAt (cDelta0.envAt c.k g st.data) 14 (oview T) (16 * 0) := fun i hi ↦ by
      show st.data.dmem.get? ((cDelta0.envAt c.k g st.data).base 14 + BitVec.ofNat 64 i) =
        some (T.ctrl (0 + i))
      rw [hb14, e46, Nat.zero_add]
      have hlt : i < T.mask + 16 := by omega
      exact F.tab.bytes i hlt
    have hSc : DScan T mm held ctrl (gOf wDelta0_σ1 (cDelta0.envAt c.k g st.data)) 0 0 0 := by
      refine DScan.start (Nat.pos_of_ne_zero h0) hitE ?_ e54 ?_
      · have h := notGrp_low16 F.tab.shape (G := 0) (Nat.zero_le _) hgrp
        exact h
      · show BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 16) = _
        rw [e54, ProverX64V3Clmul.Trace.add_apply]
    exact kT _ _ _ _ _ _ _ st' (hg.of_gOf (σ := wDelta0_σ1) (env := cDelta0.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (delta_next (B := cDeltaTest) hL hg hA' hm wDelta0_mem.2 (rest := [])
      (al := []) (bd := []) rfl rfl rfl hpc (by decide) wDelta0_edges.2 wDelta0_cov.2 rfl rfl
      (fresh_none rfl) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) hSc)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
