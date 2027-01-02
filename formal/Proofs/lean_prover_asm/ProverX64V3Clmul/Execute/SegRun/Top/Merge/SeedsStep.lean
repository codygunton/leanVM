module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.BcmpStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsInv
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWalks

/-!
# `merge`'s seeds check in `segments::run` (x86-64): from `cSeedsIn` to `cHeld0` or a failure

The scan of segment `j`'s seeds (`segments.rs:374-381`), each compared with memory's cell. The steps,
one for each walk of `Merge.SeedsWalks`:

- `seeds_in`: `cSeedsIn` is `cSeeds0` with the window on the table's first group (no machine step);
- `seeds0_step`: the group's mask and the scan's registers, to the head (`cScan`);
- `scan_step`: no item left, `cHeld0` with `SeedsOk`; else a bucket (`cBucket`) or the next group
  (`cGroup`);
- `group_step`: the next group's mask, to a bucket or another group;
- `bucket_step`: the bucket's cell past `used` compared with an unwritten one, or its page
  (`cPage`); the page's bounds check never fails (`5094` unreachable: `MemAt.usedLe`);
- `page_step`: the cell's address (`cCell`); `cell_step`: the comparison.

A comparison that fails is `cFailA` with `¬ SeedsOk` (`SFailP`, `seeds_failA`); one that holds is the
head after one more bucket. `seeds_walk` composes them by induction on the full buckets left.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg memCell)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Trace (ofNat_toNat')

open ProverX64V3Clmul.Execute.SegRun (cellAddr cellBytes pageCells)

open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits notGrp_low16 mergeGrp_low16 cond_ne16
  cond_merge16 CtrlAt mem_fullList)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It align16)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of shr16 off32)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs pageBytes)

/-! ## The cuts' facts -/

@[expose] public section

/-- At `cSeeds0`: `SeedsP`, the window (ghost `46`) at the seeds' control bytes. -/
def Seeds0P [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  SeedsP c s t yp p n j es' bl own tb lines g m ∧
    WordAt m.dmem (g 45 + BitVec.ofNat 64 376) 8 (g 46).toNat

/-- At `cHeld0` (`2528`): the seeds are memory's cells; the next output's address at the frame's word
`936`. -/
def HeldP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  SeedsP c s t yp p n j es' bl own tb lines g m ∧ SeedsOk c p n j yp ∧
    WordAt m.dmem (c.R + 936#64) 8 (g 45 + 584#64).toNat

/-- At `cFailA` (`4339`): a seed is not memory's cell. -/
def SFailP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  SeedsP c s t yp p n j es' bl own tb lines g m ∧ ¬ SeedsOk c p n j yp

section

variable (ctrl : BitVec 64) (T : RawTable Nat Cell) (mm : Mem GPow)

/-- At `cScan`. -/
def ScanQ (G j0 v : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  Scan T mm ctrl g G j0 v v

/-- At `cGroup`: an item left, none in group `G` from bit `j0`; the window (ghost `46`) at the next
group. -/
def GroupQ (G j0 v : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  Scan T mm ctrl g G j0 v (v + 1) ∧ v < T.fullList.length ∧
    fullBits T G >>> j0 <<< j0 = 0 ∧ g 46 = g 83

/-- At `cBucket`: bucket `i`. -/
def BucketQ (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  Scan T mm ctrl g G j0 v (v + 1) ∧ Bkt T ctrl g G v i

/-- At `cPage`: the bucket's cell, in RBX, is below `used`; its page (ghost `84`) and the page's slot
(ghost `47`). -/
def PageQ (hm : MemHdrs) (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  Scan T mm ctrl g G j0 v (v + 1) ∧ Bkt T ctrl g G v i ∧ T.key i < mm.used ∧
    m.regs.get64 .rbx = BitVec.ofNat 64 (T.key i) ∧
    g 84 = BitVec.ofNat 64 (T.key i / pageCells) ∧
    g 47 = hm.pt.ptr + BitVec.ofNat 64 (8 * (T.key i / pageCells))

/-- At `cCell`: the cell's address (ghost `47`). -/
def CellQ (hm : MemHdrs) (G j0 v i : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  Scan T mm ctrl g G j0 v (v + 1) ∧ Bkt T ctrl g G v i ∧ T.key i < mm.used ∧
    g 47 = cellAddr hm.pg (T.key i)

end

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-! ## The edges -/

/-- **A leaf without writes into a template without windows** that binds no ghost (`cFailA`,
`cHeld0`). -/
theorem plain_next [ObPin] (hL : Layout c) (hg : BaseG c it g) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hrs : B.rs = Serial.baseRs ++ [outR]) (hro : B.ro = Serial.baseRo ++ [])
    (hal : B.aliases = [outAl]) (hbd : B.bounds = Serial.spillAligned ++ [])
    (hpc : st'.pc = Host.addrOf (c.k + B.i))
    (hok : edgeOk2 [] A B 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [] [] A B) = true)
    (hS : SeedsP c s t yp p n j es' bl own tb lines g st.data)
    (hP : st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → P' g st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' g st' c.rel := by
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  have h := win_next (B := B) (P' := P') hL hg hA hm (rest := []) (ro := []) (al := []) (bd := [])
    hrs hro hal hbd (fun i hi ↦ absurd hi (Nat.not_lt_zero i))
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hpc (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil)
    hok hcov (by rw [hd]; exact hS.2.2.2.1) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (by rw [gOf_nil]; exact hP hd hm.df)
  rw [gOf_nil] at h
  exact h

section

variable {ctrl : BitVec 64} {T : RawTable Nat Cell} {mm : Mem GPow} {hd : MemHdrs}

/-- **A leaf without writes into one of the scan's templates** `B`, its windows `rest` read-only at
the leaf's memory, its ghosts `50` and `45` kept: the facts at every cut (`SeedAt`) stay, its own
(`Q'`) given. -/
theorem scan_next [ObPin] (hL : Layout c) (hg : BaseG c it g) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A
      (SeedAt c s t yp p n j es' bl own tb lines ctrl T mm hd Q) g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    {rest : List (Nat × Nat)} {ro : List Nat} {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    (hrs : B.rs = Serial.baseRs ++ outR :: rest) (hro : B.ro = Serial.baseRo ++ ro)
    (hal : B.aliases = outAl :: al) (hbd : B.bounds = Serial.spillAligned ++ bd)
    (hin : ∀ i < rest.length, 14 + i ∈ ro) (hborn : ∀ i < rest.length, 14 + i ∈ B.born)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    (hok : edgeOk2 σ A B 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A B) = true)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45)
    (e50 : gOf σ (A.envAt c.k g st.data) 50 = g 50)
    (hW : ∀ q ∈ rest, WinOk c st.data.dmem (g 45) (gOf σ (A.envAt c.k g st.data) q.1) q.2)
    (hals : ∀ q ∈ al, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd,
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B
      (SeedAt c s t yp p n j es' bl own tb lines ctrl T mm hd Q')
      (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  obtain ⟨hS, hF, h936, -⟩ := hA.p
  refine win_next hL hg hA hm hrs hro hal hbd hin hborn hpc hσ hok hcov ?_ ?_ hals hbds
    ⟨hS.move e50 e45 hdm hm.df, ?_, ?_, hQ⟩
  · rw [hdm, e45]
    exact hS.2.2.2.1
  · rw [hdm, e45]
    exact hW
  · rw [hdm, e45]
    exact hF
  · rw [hdm, e45]
    exact h936

end

/-! ## Into the scan -/

/-- **`cSeedsIn` is `cSeeds0`** with the window on the seeds' first group. -/
theorem seeds_in [ObPin] (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeedsIn
      (SeedsP c s t yp p n j es' bl own tb lines) g st c.rel) :
    ∃ g', BaseG c it g' ∧ At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeeds0
      (Seeds0P c s t yp p n j es' bl own tb lines) g' st c.rel := by
  have hS := hA.p
  obtain ⟨-, -, -, h176, σ, ab, hH, -⟩ := id hS
  obtain ⟨ctrl, T, _, _, F⟩ := hH.seedF h176
  have hb13 : (cSeedsIn.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cSeedsIn.regions g)[13]? = _ from rfl)
  have hc : WordAt st.data.dmem (g 45 + BitVec.ofNat 64 376) 8 ctrl.toNat := F.tab.ctrlW
  have e46 : gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data) 46 = ctrl := by
    show (Sym.load 13 376 8).eval (cSeedsIn.envAt c.k g st.data) = ctrl
    rw [load_of hb13 hc, ofNat_toNat']
  have e0 : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 = y := fun y ↦ BitVec.add_zero y
  have hb14 : (cSeeds0.envAt c.k (gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data)) st.data).base 14 =
      ctrl := (Env.base_eq (n := 16) (show (cSeeds0.regions
        (gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data)))[14]? = _ from rfl)).trans e46
  have hb13' : (cSeeds0.envAt c.k (gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data)) st.data).base 13 =
      g 45 := Env.base_eq (n := 584) (show (cSeeds0.regions
        (gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data)))[13]? = _ from rfl)
  refine ⟨gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data),
    hg.of_gOf (σ := seedsIn_σ) (env := cSeedsIn.envAt c.k g st.data) (by decide) fun _ ↦ rfl,
    win_next (B := cSeeds0) hL hg hA hA.m
    (rest := [(46, 16)]) (ro := [14]) (al := [(seedCtrl, 14, 0)]) (bd := [alignFact 14 16]) rfl rfl
    rfl rfl (by decide) (by decide) hA.pc (by decide) seedsIn_edge.1 seedsIn_edge.2 h176
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) ⟨hS.move rfl rfl rfl rfl, ?_⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    show WinOk c st.data.dmem (g 45) (gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data) 46) 16
    rw [e46]
    have h := hH.winGroup hL hKR h176 (a := 376) F.tab hH.strOff.2.1 (G := 0) (.inl rfl)
    rwa [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl] at h
  · obtain rfl := List.mem_singleton.mp hq
    show (Sym.load 13 376 8).eval _ = _ + BitVec.ofInt 64 0
    rw [load_of hb13' hc, hb14, e0, ofNat_toNat']
  · obtain rfl := List.mem_singleton.mp hq
    exact align16 (by rw [hb14]; exact F.tab.align)
  · show WordAt st.data.dmem (g 45 + BitVec.ofNat 64 376) 8
      (gOf seedsIn_σ (cSeedsIn.envAt c.k g st.data) 46).toNat
    rw [e46]
    exact hc

/-- **The scan's start** (`2462` to `2476`): the first group's mask, the items, the pointers; the
next output's address stored at the frame's word `936`. -/
theorem seeds0_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeeds0
      (Seeds0P c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (k : ∀ (ctrl : BitVec 64) (T : RawTable Nat Cell) (mm : Mem GPow) (hd : MemHdrs)
      (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cScan (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (ScanQ ctrl T mm 0 0 0)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hR := regions_of hg (C := cSeeds0) (rest := [outR, (46, 16)]) rfl
  have hreg0 : (cSeeds0.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR]; rfl
  have hreg13 : (cSeeds0.regions g)[13]? = some (g 45, 584) := by rw [hR]; rfl
  have hreg14 : (cSeeds0.regions g)[14]? = some (g 46, 16) := by rw [hR]; rfl
  have hb0 : (cSeeds0.envAt c.k g st.data).base 0 = c.R - 8#64 := Env.base_eq (n := 2456) hreg0
  have hb13 : (cSeeds0.envAt c.k g st.data).base 13 = g 45 := Env.base_eq (n := 584) hreg13
  have hb14 : (cSeeds0.envAt c.k g st.data).base 14 = g 46 := Env.base_eq (n := 16) hreg14
  refine At2.walkB hp hA wSeeds0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hS := hA.p.1.leaf hL hA hreg0 hm wSeeds0_within (by decide) (by decide) (by decide)
  have h176 := hA.p.1.2.2.2.1
  obtain ⟨-, -, -, h176', σ, ab, hH, -⟩ := id hS
  obtain ⟨ctrl, T, mm, hd, F⟩ := hH.seedF h176'
  -- output `j`'s and the first group's bytes are the walk's start's
  have hsoL := hm.sameOutside_within hA.wf wSeeds0_within
  have k13 : ∀ i < 584, st'.data.dmem.get? (g 45 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (g 45 + BitVec.ofNat 64 i) := fun i hi ↦
    hsoL _ (not_inLim hA.wf hreg13 (lim := [(0, 944, 952)])
      (lo := 0) (hi := 584) (by decide) (by decide) (Nat.zero_le i) hi)
  have k14 : ∀ i < 16, st'.data.dmem.get? (g 46 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (g 46 + BitVec.ofNat 64 i) := fun i hi ↦
    hsoL _ (not_inLim hA.wf hreg14 (lim := [(0, 944, 952)])
      (lo := 0) (hi := 16) (by decide) (by decide) (Nat.zero_le i) hi)
  have back : ∀ {o m v : Nat}, WordAt st'.data.dmem (g 45 + BitVec.ofNat 64 o) m v → o + m ≤ 584 →
      WordAt st.data.dmem (g 45 + BitVec.ofNat 64 o) m v := fun {o m v} h ho ↦
    WordAt.of_agree h fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (k13 _ (by omega)).symm
  have hc : WordAt st.data.dmem (g 45 + BitVec.ofNat 64 376) 8 ctrl.toNat :=
    back F.tab.ctrlW (by decide)
  have h46 : g 46 = ctrl := BitVec.eq_of_toNat_eq (hA.p.2.2.symm.trans hc.2)
  have hit : WordAt st.data.dmem (g 45 + BitVec.ofNat 64 400) 8 T.fullList.length := by
    refine back ?_ (by decide)
    have h := F.tab.itemsW
    rw [BitVec.add_assoc] at h
    exact h
  have eL : (Sym.load 13 376 8).eval (cSeeds0.envAt c.k g st.data) = ctrl := by
    rw [load_of hb13 hc, ofNat_toNat']
  have hgrp : CtrlAt (cSeeds0.envAt c.k g st.data) 14 T (16 * 0) := fun i hi ↦ by
    show st.data.dmem.get? ((cSeeds0.envAt c.k g st.data).base 14 + BitVec.ofNat 64 i) =
      some (T.ctrl (0 + i))
    rw [hb14, ← k14 i hi, h46, Nat.zero_add]
    exact F.tab.bytes i (by omega)
  have h936 : WordAt st'.data.dmem (c.R + BitVec.ofNat 64 936) 8 (g 45 + 584#64).toNat := by
    have h := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write
      (show (cSeeds0.envAt c.k g st.data).regions[0]? = _ from hreg0) (o := 944) (n := 8)
      (by decide) wSeeds0_store)
    rw [show c.R - 8#64 + BitVec.ofNat 64 944 = c.R + BitVec.ofNat 64 936 from frame_add c 936] at h
    have e : (Sym.bin .add .W64 (.load 0 184 8) (.lit 584)).eval (cSeeds0.envAt c.k g st.data) =
        g 45 + 584#64 := by
      show BinOp.apply .add .W64 ((cSeeds0.envAt c.k g st.data).load 0 (176 + 8) 8)
        (BitVec.ofNat 64 584) = _
      rw [frame_load hb0 h176, ofNat_toNat', ProverX64V3Clmul.Trace.add_apply]
    rwa [e] at h
  have hSc : Scan T mm ctrl (gOf wSeeds0_σ0 (cSeeds0.envAt c.k g st.data)) 0 0 0 0 := by
    refine ⟨Nat.zero_le _, Nat.zero_le _, fun h ↦ It.start h, ?_, ?_, ?_, ?_, fun i hi ↦ ?_⟩
    · exact load_of (env := cSeeds0.envAt c.k g st.data) hb13 hit
    · rw [Nat.shiftRight_zero, Nat.shiftLeft_zero]
      have h := notGrp_low16 F.tab.shape (G := 0) (Nat.zero_le _) hgrp
      exact h
    · exact eL.trans (BitVec.sub_zero ctrl).symm
    · show BinOp.apply .add .W64 ((Sym.load 13 376 8).eval (cSeeds0.envAt c.k g st.data))
        (BitVec.ofNat 64 16) = ctrl + BitVec.ofNat 64 16
      rw [eL, ProverX64V3Clmul.Trace.add_apply]
    · rw [List.take_zero] at hi
      exact absurd hi List.not_mem_nil
  exact k ctrl T mm hd _ st' (hg.of_gOf (σ := wSeeds0_σ0)
        (env := cSeeds0.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl)
    (win_next (B := cScan) hL hg hA hm (rest := []) (ro := []) (al := []) (bd := []) rfl rfl rfl rfl
      (by decide) (by decide) hpc (by decide) wSeeds0_edges wSeeds0_cov h176'
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hS.move rfl rfl rfl rfl, F, h936, hSc⟩)

/-! ## The scan's steps -/

section

variable {ctrl : BitVec 64} {T : RawTable Nat Cell} {mm : Mem GPow} {hd : MemHdrs} {G j0 v i : Nat}

omit [Host] in
/-- The full buckets' count is a word. -/
theorem TabF.len_lt {ro : List Region} {d : DataMem} {a : BitVec 64} {size : Nat}
    (hT : TabF ro own d a ctrl size T) : T.fullList.length < 2 ^ 64 := wordAt8_lt hT.itemsW

/-- **The head** (`2476` to `2528`, `2488` or `2481`): no item left, every full bucket passed is
memory's cell (`kE`); else the mask gives a bucket (`kB`) or none (`kG`). -/
theorem scan_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cScan (SeedAt c s t yp p n j es' bl own tb lines
      ctrl T mm hd (ScanQ ctrl T mm G j0 v)) g st c.rel) (hKR : KitRoOff c) {R : MachineState → Prop}
    (kE : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cHeld0 (HeldP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kB : ∀ (i : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cBucket (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (BucketQ ctrl T mm G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cGroup (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (GroupQ ctrl T mm G j0 v)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, F, h936, hSc'⟩ := id hA.p
  have hSc : Scan T mm ctrl g G j0 v v := hSc'
  clear hSc'
  obtain ⟨-, -, -, h176, σ, ab, hH, -⟩ := id hS
  have hle : v ≤ T.fullList.length := hSc.le
  have e80 : (Sym.var 80).eval (cScan.envAt c.k g st.data) =
    BitVec.ofNat 64 (T.fullList.length - v) := hSc.items
  have hno : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.var 80) (.lit 1)).eval
      (cScan.envAt c.k g st.data) = b → (T.fullList.length - v = 0 ↔ b = true) := fun h ↦
    cond_none e80 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) F.tab.len_lt) h
  have h80 : ∀ {y : Nat → BitVec 64}, y 80 = BinOp.apply .sub .W64 (g 80) (BitVec.ofNat 64 1) →
      y 80 = g 80 - BitVec.ofNat 64 1 := fun h ↦ h.trans (sub_apply64 _ _)
  refine At2.walkB hp hA wScan ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2528`: no item left
    have hv : T.fullList.length ≤ v := by
      have h := (hno hc.1).mpr rfl
      omega
    have hok : SeedsOk c p n j yp := F.good fun i hi hf ↦ hSc.done i (by
      rw [List.take_of_length_le hv]
      exact mem_fullList hi hf)
    exact kE g st' hg (plain_next (B := cHeld0) hL hg hA hm wScan_mem.1 rfl rfl rfl rfl hpc
      wScan_edges.1 wScan_cov.1 hS fun hdm hdf ↦ ⟨hS.move rfl rfl hdm hdf, hok, by rw [hdm]; exact h936⟩)
  · -- `2488`: a bucket
    have hv : v < T.fullList.length := by
      have h : ¬ T.fullList.length - v = 0 := fun h ↦
        absurd ((hno hc.2.1).mp h) (by decide)
      omega
    have hnz : (g 81).toNat % 2 ^ 16 ≠ 0 := (cond_ne16 hc.1).mpr rfl
    have hSc' : Scan T mm ctrl (gOf wScan_σ1 (cScan.envAt c.k g st.data)) G j0 v (v + 1) :=
      hSc.take hv (h80 rfl) rfl rfl rfl
    have B := Bkt.mk' hSc' hv hnz
      (E := cBucket.envAt c.k (gOf wScan_σ1 (cScan.envAt c.k g st.data)) st'.data) rfl
      (sub_apply64 _ _)
    have hb14 : (cBucket.envAt c.k (gOf wScan_σ1 (cScan.envAt c.k g st.data)) st'.data).base 14 =
        gOf wScan_σ1 (cScan.envAt c.k g st.data) 46 :=
      Env.base_eq (n := 40) (show (cBucket.regions _)[14]? = _ from rfl)
    refine kB _ _ st' (hg.of_gOf (σ := wScan_σ1) (env := cScan.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cBucket) hL hg hA hm wScan_mem.2
      (rest := [(46, 40)]) (ro := [14]) (al := [(bucketEnd, 14, 40)]) (bd := []) rfl rfl rfl rfl
      (by decide) (by decide) hpc (by decide) wScan_edges.2.1 wScan_cov.2.1 rfl rfl (fun q hq ↦ ?_)
      (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hSc', B⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st.data.dmem (g 45) (gOf wScan_σ1 (cScan.envAt c.k g st.data) 46) 40
      rw [B.win]
      exact hH.winBucket hL h176 (a := 376) F.tab hH.strOff.2.1 (F.tab.mask_ne hv) (by decide)
        (B.facts hSc').2.1
    · obtain rfl := List.mem_singleton.mp hq
      exact B.alias hSc' rfl hb14
  · -- `2481`: none in this group
    have hv : v < T.fullList.length := by
      have h : ¬ T.fullList.length - v = 0 := fun h ↦
        absurd ((hno hc.2.1).mp h) (by decide)
      omega
    have hz : fullBits T G >>> j0 <<< j0 = 0 := by
      rw [← hSc.mask]
      by_contra h
      exact absurd ((cond_ne16 hc.1).mp h) (by decide)
    have hnx := ((hSc.it hv).next F.tab.shape hz).1
    have hb14 : (cGroup.envAt c.k (gOf wScan_σ2 (cScan.envAt c.k g st.data)) st'.data).base 14 =
        g 83 := Env.base_eq (n := 16) (show (cGroup.regions _)[14]? = _ from rfl)
    have hal : (g 83).toNat % 16 = 0 := by
      have h := toNat_add_mod16 F.tab.align (o := 16 * (G + 1))
        (Nat.lt_of_le_of_lt (by omega) (wordAt8_lt F.tab.maskW))
      rw [Nat.zero_add, Nat.mul_mod_right] at h
      rw [hSc.next]
      exact h
    refine kG _ st' (hg.of_gOf (σ := wScan_σ2) (env := cScan.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cGroup) hL hg hA hm wScan_mem.2
      (rest := [(46, 16)]) (ro := [14]) (al := [(.var 83, 14, 0)]) (bd := [alignFact 14 16])
      rfl rfl rfl rfl (by decide) (by decide) hpc (by decide) wScan_edges.2.2 wScan_cov.2.2 rfl rfl
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      ⟨hSc.take hv (h80 rfl) rfl rfl rfl, hv, hz, rfl⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st.data.dmem (g 45) (g 83) 16
      rw [hSc.next]
      exact hH.winGroup hL hKR h176 (a := 376) F.tab hH.strOff.2.1 (.inr ⟨F.tab.mask_ne hv, hnx⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show g 83 = _ + BitVec.ofInt 64 0
      rw [hb14]
      exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.mp hq
      exact align16 (by rw [hb14]; exact hal)

/-- **The next group** (`2481` to itself or `2488`). -/
theorem group_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cGroup (SeedAt c s t yp p n j es' bl own tb lines
      ctrl T mm hd (GroupQ ctrl T mm G j0 v)) g st c.rel) (hKR : KitRoOff c) {R : MachineState → Prop}
    (kB : ∀ (i : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cBucket (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (BucketQ ctrl T mm (G + 1) 0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cGroup (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (GroupQ ctrl T mm (G + 1) 0 v)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, F, -, hSc, hv, hz, h46⟩ := id hA.p
  obtain ⟨-, -, -, h176, σ, ab, hH, -⟩ := id hS
  obtain ⟨hnx, -⟩ := (hSc.it hv).next F.tab.shape hz
  have hb14 : (cGroup.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 16) (show (cGroup.regions g)[14]? = _ from rfl)
  have hgrp : CtrlAt (cGroup.envAt c.k g st.data) 14 T (16 * (G + 1)) := fun i hi ↦ by
    show st.data.dmem.get? ((cGroup.envAt c.k g st.data).base 14 + BitVec.ofNat 64 i) = _
    rw [hb14, h46, hSc.next, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact F.tab.bytes _ (by omega)
  have hlow := mergeGrp_low16 F.tab.shape (G := G + 1) (by omega) hgrp
  -- the scan at group `G + 1`, for ghosts `81` to `83` as the walk leaves them
  have hSc1 : ∀ {g' : Nat → BitVec 64}, g' 80 = g 80 →
      g' 81 = (Worker.mergeGrpS 14).eval (cGroup.envAt c.k g st.data) →
      g' 82 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550976) (g 82) →
      g' 83 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 83) →
      Scan T mm ctrl g' (G + 1) 0 v (v + 1) := fun e80 e81 e82 e83 ↦
    hSc.nextGroup F.tab.shape hv hz e80 (by rw [e81]; exact hlow) e82 e83
  refine At2.walkB hp hA wGroup ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no full bucket: group `G + 2`
    have hz1 : fullBits T (G + 1) >>> 0 <<< 0 = 0 := by
      rw [Nat.shiftRight_zero, Nat.shiftLeft_zero, ← hlow]
      exact (cond_merge16 (X := Worker.grpMaskS 14) hc.1).mpr rfl
    have hSc' : Scan T mm ctrl (gOf wGroup_σ0 (cGroup.envAt c.k g st.data)) (G + 1) 0 v (v + 1) :=
      hSc1 rfl rfl rfl rfl
    have hnx1 := ((hSc'.it hv).next F.tab.shape hz1).1
    have hb14' : (cGroup.envAt c.k (gOf wGroup_σ0 (cGroup.envAt c.k g st.data)) st'.data).base 14 =
        gOf wGroup_σ0 (cGroup.envAt c.k g st.data) 83 :=
      Env.base_eq (n := 16) (show (cGroup.regions _)[14]? = _ from rfl)
    have hal : (gOf wGroup_σ0 (cGroup.envAt c.k g st.data) 83).toNat % 16 = 0 := by
      have h := toNat_add_mod16 F.tab.align (o := 16 * (G + 1 + 1))
        (Nat.lt_of_le_of_lt (by omega) (wordAt8_lt F.tab.maskW))
      rw [Nat.zero_add, Nat.mul_mod_right] at h
      rw [hSc'.next]
      exact h
    refine kG _ st' (hg.of_gOf (σ := wGroup_σ0) (env := cGroup.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cGroup) hL hg hA
      hm wGroup_mem (rest := [(46, 16)]) (ro := [14]) (al := [(.var 83, 14, 0)])
      (bd := [alignFact 14 16])
      rfl rfl rfl rfl (by decide) (by decide) hpc (by decide) wGroup_edges.1 wGroup_cov.1 rfl rfl
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) ⟨hSc', hv, hz1, rfl⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st.data.dmem (g 45) (gOf wGroup_σ0 (cGroup.envAt c.k g st.data) 83) 16
      rw [hSc'.next]
      exact hH.winGroup hL hKR h176 (a := 376) F.tab hH.strOff.2.1 (.inr ⟨F.tab.mask_ne hv, hnx1⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show gOf wGroup_σ0 (cGroup.envAt c.k g st.data) 83 = _ + BitVec.ofInt 64 0
      rw [hb14']
      exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.mp hq
      exact align16 (by rw [hb14']; exact hal)
  · -- a bucket of group `G + 1`
    have hnz : (gOf wGroup_σ1 (cGroup.envAt c.k g st.data) 81).toNat % 2 ^ 16 ≠ 0 := fun h ↦
      absurd ((cond_merge16 (X := Worker.grpMaskS 14) hc.1).mp h) (by decide)
    have hSc' : Scan T mm ctrl (gOf wGroup_σ1 (cGroup.envAt c.k g st.data)) (G + 1) 0 v (v + 1) :=
      hSc1 rfl rfl rfl rfl
    have B := Bkt.mk' hSc' hv hnz
      (E := cBucket.envAt c.k (gOf wGroup_σ1 (cGroup.envAt c.k g st.data)) st'.data) rfl
      (sub_apply64 _ _)
    have hb14' : (cBucket.envAt c.k (gOf wGroup_σ1 (cGroup.envAt c.k g st.data)) st'.data).base 14 =
        gOf wGroup_σ1 (cGroup.envAt c.k g st.data) 46 :=
      Env.base_eq (n := 40) (show (cBucket.regions _)[14]? = _ from rfl)
    refine kB _ _ st' (hg.of_gOf (σ := wGroup_σ1) (env := cGroup.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cBucket) hL hg hA hm wGroup_mem
      (rest := [(46, 40)]) (ro := [14]) (al := [(bucketEnd, 14, 40)]) (bd := []) rfl rfl rfl rfl
      (by decide) (by decide) hpc (by decide) wGroup_edges.2 wGroup_cov.2 rfl rfl (fun q hq ↦ ?_)
      (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hSc', B⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st.data.dmem (g 45) (gOf wGroup_σ1 (cGroup.envAt c.k g st.data) 46) 40
      rw [B.win]
      exact hH.winBucket hL h176 (a := 376) F.tab hH.strOff.2.1 (F.tab.mask_ne hv) (by decide)
        (B.facts hSc').2.1
    · obtain rfl := List.mem_singleton.mp hq
      exact B.alias hSc' rfl hb14'

/-- **The bucket's fields** at a template with the bucket's window as region 14: its cell's index
and its value's loads. -/
theorem bucket_loads {C : Cut2} {o : BitVec 64}
    (F : SeedF c p n j yp bl own st.data.dmem o ctrl T mm hd) (B : Bkt T ctrl g G v i)
    (hi : i ≤ T.mask) (hf : T.Full i) (hb : (C.envAt c.k g st.data).base 14 = g 46) :
    (Sym.load 14 0 4).eval (C.envAt c.k g st.data) = BitVec.ofNat 64 (T.key i) ∧
      T.key i < 2 ^ 32 ∧
      CellVals (T.val i) ((Sym.load 14 8 8).eval (C.envAt c.k g st.data))
        ((Sym.load 14 16 8).eval (C.envAt c.k g st.data))
        ((Sym.load 14 24 8).eval (C.envAt c.k g st.data))
        ((Sym.load 14 32 4).eval (C.envAt c.k g st.data))
        ((Sym.load 14 36 1).eval (C.envAt c.k g st.data)) := by
  obtain ⟨h1, h2⟩ := F.entry i hi hf
  rw [← B.win] at h1 h2
  have h1' : WordAt st.data.dmem (g 46 + BitVec.ofNat 64 0) 4 (T.key i) := by
    rw [show g 46 + BitVec.ofNat 64 0 = g 46 from BitVec.add_zero _]
    exact h1
  exact ⟨load_of hb h1', wordAt4_lt h1, CellVals.of_load (o := 8) hb h2⟩

/-- **A bucket** (`2488`): its cell past `used` is compared with an unwritten one (`kS`, the head
after one more bucket; `kF`, a failure); else its page (`kP`), the page's bounds check never
failing. -/
theorem bucket_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cBucket (SeedAt c s t yp p n j es' bl own tb lines
      ctrl T mm hd (BucketQ ctrl T mm G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA (SFailP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kS : ∀ (j1 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cScan (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (ScanQ ctrl T mm G j1 (v + 1))) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kP : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cPage (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (PageQ ctrl T mm hd G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, F, -, hSc, B⟩ := id hA.p
  obtain ⟨-, -, -, h176, σ, ab, hH, -⟩ := id hS
  obtain ⟨-, hi, hf, -⟩ := B.facts hSc
  have hb14 : (cBucket.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 40) (show (cBucket.regions g)[14]? = _ from rfl)
  obtain ⟨hk, hk32, hy⟩ := bucket_loads (C := cBucket) F B hi hf hb14
  have hk64 : T.key i < 2 ^ 64 := Nat.lt_trans hk32 (by norm_num)
  -- the `Mem`'s words
  have hrs : cBucket.rs = Serial.baseRs ++ [outR, (46, 40)] := rfl
  have w64 := mem_word hg hA hrs (o := 736) (v := 64) (by decide)
  have w65 := mem_word hg hA hrs (o := 8) (v := 65) (by decide)
  have w66 := mem_word hg hA hrs (o := 16) (v := 66) (by decide)
  have e64 : (Sym.var 64).eval (cBucket.envAt c.k g st.data) = BitVec.ofNat 64 mm.used := by
    show g 64 = _
    rw [← ofNat_toNat' (g 64), ← w64.2, F.used.2]
  have e65 : g 65 = hd.pt.ptr := BitVec.eq_of_toNat_eq (w65.2.symm.trans F.pages.hdr.2.2)
  have e66 : (Sym.var 66).eval (cBucket.envAt c.k g st.data) = BitVec.ofNat 64 mm.pages := by
    show g 66 = _
    rw [← ofNat_toNat' (g 66), ← w66.2, F.pages.len.2]
  have hu := wordAt8_lt F.used
  -- a cell past `used`, against zeros
  have hz := CellVals.zero
  have past : (SBool.or (.cmp .ult .W64 (.var 64) (.load 14 0 4))
      (.cmp .eq .W64 (.var 64) (.load 14 0 4))).eval (cBucket.envAt c.k g st.data) = true →
      memCell mm (T.key i) = Cell.unwritten := fun h ↦
    memCell_ge ((cond_used e64 hk hu hk64 h).mpr rfl)
  have fail : ∀ {S : SState} {st' : MachineState},
      Match (cBucket.envAt c.k g st.data) S st'.data → S.mem = [] →
      st'.pc = Host.addrOf (c.k + 4339) → edgeOk2 [] cBucket cFailA 14 S Serial.writable = true →
      memCell mm (T.key i) = Cell.unwritten → Cell.unwritten ≠ T.val i →
      Eventually (step1 Host.exe) R st' := fun hm hmem hpc hok hpa hne ↦
    kF g _ (plain_next (B := cFailA) hL hg hA hm hmem rfl rfl rfl rfl hpc hok wBucket_cov.1 hS
      fun hdm hdf ↦ ⟨hS.move rfl rfl hdm hdf, F.bad i hi hf (by rw [hpa]; exact hne)⟩)
  refine At2.walkB hp hA wBucket
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the counts differ
    exact fail hm wBucket_mem.1 hpc wBucket_edges.1 (past hc.2.1) fun e ↦ absurd ((cond_ne32 hc.1).mp
      (congrArg (fun x : BitVec 64 ↦ x.toNat % 2 ^ 32) (hz.congr hy e).2.2.2)) (by decide)
  · -- the first lanes differ
    exact fail hm wBucket_mem.2.1 hpc wBucket_edges.2.1 (past hc.2.2.1) fun e ↦
      absurd ((cond_ne64 hc.1).mp (hz.congr hy e).1) (by decide)
  · -- the second lanes differ
    exact fail hm wBucket_mem.2.2.1 hpc wBucket_edges.2.2.1 (past hc.2.2.2.1) fun e ↦
      absurd ((cond_eqv (cond_c1 hc.1)).mp (hz.congr hy e).2.1) (by decide)
  · -- the third lanes differ
    exact fail hm wBucket_mem.2.2.2.1 hpc wBucket_edges.2.2.2.1 (past hc.2.2.2.2.1) fun e ↦
      absurd ((cond_eqv (cond_c2 hc.1)).mp (hz.congr hy e).2.2.1) (by decide)
  · -- equal: the head
    have hpa := past hc.2.2.2.2.2.1
    have heq : Cell.unwritten = T.val i := hz.ext hy ((cond_ne64 hc.2.2.2.1).mpr rfl)
      ((cond_eqv (cond_c1 hc.2.2.1)).mpr rfl) ((cond_eqv (cond_c2 hc.2.1)).mpr rfl)
      ((cond_ne32 hc.2.2.2.2.1).mpr rfl) ((cond_state (a := .lit 0) hz.s hy.s hc.1).mpr rfl)
    exact kS _ _ st' (hg.of_gOf (σ := wBucket_σ4) (env := cBucket.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cScan) hL hg hA hm wBucket_mem.2.2.2.2.1
      (rest := []) (ro := []) (al := []) (bd := []) rfl rfl rfl rfl (by decide) (by decide) hpc
      (by decide) wBucket_edges.2.2.2.2.1 wBucket_cov.2.2.2.2.1 rfl rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (hSc.pass B (hpa.trans heq) rfl rfl rfl rfl))
  · -- the states differ
    exact fail hm wBucket_mem.2.2.2.2.1 hpc wBucket_edges.2.2.2.2.2.1 (past hc.2.2.2.2.2.1) fun e ↦
      absurd ((cond_state (a := .lit 0) hz.s hy.s hc.1).mp (congrArg Cell.state e)) (by decide)
  · -- `5094`: the page's bounds check, which holds
    have hlt : T.key i < mm.used := Nat.lt_of_not_le fun h ↦
      absurd ((cond_used e64 hk hu hk64 hc.2.1).mp h) (by decide)
    have hpg : T.key i / pageCells < mm.pages :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt F.usedLe)
    exact absurd ((cond_page e66 hk (wordAt8_lt F.pages.len) hk32 hc.1).mp hpg) (by decide)
  · -- `2499`: the page
    have hlt : T.key i < mm.used := Nat.lt_of_not_le fun h ↦
      absurd ((cond_used e64 hk hu hk64 hc.2.1).mp h) (by decide)
    have hpg : T.key i / pageCells < mm.pages :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt F.usedLe)
    have e84 : gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 84 =
        BitVec.ofNat 64 (T.key i / pageCells) := by
      show BinOp.apply .shr .W32 ((Sym.load 14 0 4).eval (cBucket.envAt c.k g st.data))
        (BitVec.ofNat 64 16) = _
      rw [hk, shr16 hk32]
    have e47 : gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 47 =
        hd.pt.ptr + BitVec.ofNat 64 (8 * (T.key i / pageCells)) := by
      show BinOp.apply .add .W64 (g 65) (BinOp.apply .mul .W64
        (gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 84) (BitVec.ofNat 64 8)) = _
      rw [e84, mul8_eval, ProverX64V3Clmul.Trace.add_apply, e65, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hk64)]
    have e46 : gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 46 = g 46 := by
      refine (sub_apply64 (bucketEnd.eval (cBucket.envAt c.k g st.data)) _).trans ?_
      rw [B.alias (E := cBucket.envAt c.k g st.data) hSc rfl hb14, hb14]
      exact BitVec.add_sub_cancel _ _
    have hSc' : Scan T mm ctrl (gOf wBucket_σ5 (cBucket.envAt c.k g st.data)) G j0 v (v + 1) :=
      hSc.congr rfl rfl rfl rfl
    have B' : Bkt T ctrl (gOf wBucket_σ5 (cBucket.envAt c.k g st.data)) G v i := B.congr rfl e46
    have hb14' : (cPage.envAt c.k (gOf wBucket_σ5 (cBucket.envAt c.k g st.data)) st'.data).base 14 =
        gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 46 :=
      Env.base_eq (n := 40) (show (cPage.regions _)[14]? = _ from rfl)
    have hb15' : (cPage.envAt c.k (gOf wBucket_σ5 (cBucket.envAt c.k g st.data)) st'.data).base 15 =
        gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 47 :=
      Env.base_eq (n := 8) (show (cPage.regions _)[15]? = _ from rfl)
    have hbx : st'.data.regs.get64 .rbx = BitVec.ofNat 64 (T.key i) :=
      (hm.regs .rbx (.load 14 0 4) wBucket_rbx).trans hk
    refine kP _ st' (hg.of_gOf (σ := wBucket_σ5) (env := cBucket.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cPage) hL hg hA hm wBucket_mem.2.2.2.2.2
      (rest := [(46, 40), (47, 8)]) (ro := [14, 15])
      (al := [(bucketEnd, 14, 40), (.bin .add .W64 (.var 65) (x8 (.var 84)), 15, 0)]) (bd := [])
      rfl rfl rfl rfl (by decide) (by decide) hpc (by decide) wBucket_edges.2.2.2.2.2.2
      wBucket_cov.2.2.2.2.2.2 rfl rfl (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hSc', B', hlt, hbx, e84, e47⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show WinOk c st.data.dmem (g 45) (gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 46) 40
        rw [B'.win]
        exact hH.winBucket hL h176 (a := 376) F.tab hH.strOff.2.1 (F.tab.mask_ne B.lt) (by decide) hi
      · show WinOk c st.data.dmem (g 45) (gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 47) 8
        rw [e47]
        have hcap : T.key i / pageCells < hd.pt.cap.toNat := Nat.lt_of_lt_of_le hpg F.pages.le
        have hc0 : hd.pt.cap ≠ 0 := fun h ↦ by
          rw [h] at hcap
          exact Nat.not_lt_zero _ hcap
        refine hH.winBlk hL h176 (N := 8 * hd.pt.cap.toNat) (.inl (F.ptIn ?_)) (by decide)
          (by clear hu hk64; omega)
        rw [VecHdr.block, ite_eq_right hc0]
        exact List.mem_singleton_self _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact B'.alias hSc' rfl hb14'
      · show gOf wBucket_σ5 (cBucket.envAt c.k g st.data) 47 = _ + BitVec.ofInt 64 0
        rw [hb15']
        exact (BitVec.add_zero _).symm

/-- **The page** (`2499` to `2502`): the cell's address. -/
theorem page_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cPage (SeedAt c s t yp p n j es' bl own tb lines
      ctrl T mm hd (PageQ ctrl T mm hd G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCell (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (CellQ ctrl T mm hd G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, F, -, hSc, B, hlt, hbx, -, h47⟩ := id hA.p
  obtain ⟨-, -, -, h176, σ, ab, hH, -⟩ := id hS
  obtain ⟨-, hi, -, -⟩ := B.facts hSc
  have hpg : T.key i / pageCells < mm.pages :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt F.usedLe)
  have hb14 : (cPage.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 40) (show (cPage.regions g)[14]? = _ from rfl)
  have hb15 : (cPage.envAt c.k g st.data).base 15 = g 47 :=
    Env.base_eq (n := 8) (show (cPage.regions g)[15]? = _ from rfl)
  have hw : WordAt st.data.dmem (g 47 + BitVec.ofNat 64 0) 8 (hd.pg (T.key i / pageCells)).toNat := by
    rw [show g 47 + BitVec.ofNat 64 0 = g 47 from BitVec.add_zero _, h47]
    exact F.pages.ptr _ hpg
  refine At2.walkB hp hA wPage ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have e47 : gOf wPage_σ0 (cPage.envAt c.k g st.data) 47 = cellAddr hd.pg (T.key i) := by
    show BinOp.apply .add .W64 ((Sym.load 15 0 8).eval (cPage.envAt c.k g st.data))
      (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .rbx))
        (BitVec.ofNat 64 5)) = _
    rw [load_of hb15 hw, hbx, off32, ofNat_toNat', ProverX64V3Clmul.Trace.add_apply]
    rfl
  have e46 : gOf wPage_σ0 (cPage.envAt c.k g st.data) 46 = g 46 := by
    refine (sub_apply64 (bucketEnd.eval (cPage.envAt c.k g st.data)) _).trans ?_
    rw [B.alias (E := cPage.envAt c.k g st.data) hSc rfl hb14, hb14]
    exact BitVec.add_sub_cancel _ _
  have hSc' : Scan T mm ctrl (gOf wPage_σ0 (cPage.envAt c.k g st.data)) G j0 v (v + 1) :=
    hSc.congr rfl rfl rfl rfl
  have B' : Bkt T ctrl (gOf wPage_σ0 (cPage.envAt c.k g st.data)) G v i := B.congr rfl e46
  have hb14' : (cCell.envAt c.k (gOf wPage_σ0 (cPage.envAt c.k g st.data)) st'.data).base 14 =
      gOf wPage_σ0 (cPage.envAt c.k g st.data) 46 :=
    Env.base_eq (n := 40) (show (cCell.regions _)[14]? = _ from rfl)
  have hb15' : (cCell.envAt c.k (gOf wPage_σ0 (cPage.envAt c.k g st.data)) st'.data).base 15 =
      gOf wPage_σ0 (cPage.envAt c.k g st.data) 47 :=
    Env.base_eq (n := 32) (show (cCell.regions _)[15]? = _ from rfl)
  refine kC _ st' (hg.of_gOf (σ := wPage_σ0) (env := cPage.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cCell) hL hg hA hm wPage_mem
    (rest := [(46, 40), (47, 32)]) (ro := [14, 15])
    (al := [(bucketEnd, 14, 40), (.bin .add .W64 (.var 85) (.var 86), 15, 0)]) (bd := [])
    rfl rfl rfl rfl (by decide) (by decide) hpc (by decide) wPage_edges wPage_cov rfl rfl
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hSc', B', hlt, e47⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show WinOk c st.data.dmem (g 45) (gOf wPage_σ0 (cPage.envAt c.k g st.data) 46) 40
      rw [B'.win]
      exact hH.winBucket hL h176 (a := 376) F.tab hH.strOff.2.1 (F.tab.mask_ne B.lt) (by decide) hi
    · show WinOk c st.data.dmem (g 45) (gOf wPage_σ0 (cPage.envAt c.k g st.data) 47) 32
      rw [e47]
      refine hH.winBlk hL h176 (N := pageBytes) (.inl (F.pgIn _ hpg)) (by decide) ?_
      show cellBytes * (T.key i % pageCells) + 32 ≤ cellBytes * pageCells
      unfold cellBytes pageCells
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact B'.alias hSc' rfl hb14'
    · show gOf wPage_σ0 (cPage.envAt c.k g st.data) 47 = _ + BitVec.ofInt 64 0
      rw [hb15']
      exact (BitVec.add_zero _).symm

/-- **The comparison with memory's cell** (`2502`): the head after one more bucket (`kS`), or a
failure (`kF`). -/
theorem cell_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCell (SeedAt c s t yp p n j es' bl own tb lines
      ctrl T mm hd (CellQ ctrl T mm hd G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA (SFailP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kS : ∀ (j1 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cScan (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (ScanQ ctrl T mm G j1 (v + 1))) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, F, -, hSc, B, hlt, h47⟩ := id hA.p
  obtain ⟨-, hi, hf, -⟩ := B.facts hSc
  have hb14 : (cCell.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 40) (show (cCell.regions g)[14]? = _ from rfl)
  have hb15 : (cCell.envAt c.k g st.data).base 15 = g 47 :=
    Env.base_eq (n := 32) (show (cCell.regions g)[15]? = _ from rfl)
  obtain ⟨-, -, hy⟩ := bucket_loads (C := cCell) F B hi hf hb14
  have hmc : memCell mm (T.key i) = mm.cells (T.key i) := memCell_lt hlt
  have hcell : SegRun.CellAt st.data.dmem (g 47 + BitVec.ofNat 64 0) (mm.cells (T.key i)) := by
    rw [show g 47 + BitVec.ofNat 64 0 = g 47 from BitVec.add_zero _, h47]
    exact F.pages.cell _ (Nat.lt_of_lt_of_le hlt F.usedLe)
  have hx := CellVals.of_load (E := cCell.envAt c.k g st.data) (o := 0) hb15 hcell
  have hxs := zext8_state hx.s
  have fail : ∀ {S : SState} {st' : MachineState},
      Match (cCell.envAt c.k g st.data) S st'.data → S.mem = [] →
      st'.pc = Host.addrOf (c.k + 4339) → edgeOk2 [] cCell cFailA 14 S Serial.writable = true →
      mm.cells (T.key i) ≠ T.val i → Eventually (step1 Host.exe) R st' :=
    fun hm hmem hpc hok hne ↦
    kF g _ (plain_next (B := cFailA) hL hg hA hm hmem rfl rfl rfl rfl hpc hok wCell_cov.1 hS
      fun hdm hdf ↦ ⟨hS.move rfl rfl hdm hdf, F.bad i hi hf (by rw [hmc]; exact hne)⟩)
  refine At2.walkB hp hA wCell ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the counts differ
    exact fail hm wCell_mem.1 hpc wCell_edges.1 fun e ↦ absurd ((cond_ne32 hc.1).mp
      (congrArg (fun x : BitVec 64 ↦ x.toNat % 2 ^ 32) (hx.congr hy e).2.2.2)) (by decide)
  · -- the first lanes differ
    exact fail hm wCell_mem.2.1 hpc wCell_edges.2.1 fun e ↦
      absurd ((cond_ne64 hc.1).mp (hx.congr hy e).1) (by decide)
  · -- the second lanes differ
    exact fail hm wCell_mem.2.2.1 hpc wCell_edges.2.2.1 fun e ↦
      absurd ((cond_eqv (cond_c1 hc.1)).mp (hx.congr hy e).2.1) (by decide)
  · -- the third lanes differ
    exact fail hm wCell_mem.2.2.2.1 hpc wCell_edges.2.2.2.1 fun e ↦
      absurd ((cond_eqv (cond_c2 hc.1)).mp (hx.congr hy e).2.2.1) (by decide)
  · -- equal: the head
    have heq : mm.cells (T.key i) = T.val i := hx.ext hy ((cond_ne64 hc.2.2.2.1).mpr rfl)
      ((cond_eqv (cond_c1 hc.2.2.1)).mpr rfl) ((cond_eqv (cond_c2 hc.2.1)).mpr rfl)
      ((cond_ne32 hc.2.2.2.2.1).mpr rfl) ((cond_state hxs hy.s hc.1).mpr rfl)
    exact kS _ _ st' (hg.of_gOf (σ := wCell_σ4) (env := cCell.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (scan_next (B := cScan) hL hg hA hm wCell_mem.2.2.2.2
      (rest := []) (ro := []) (al := []) (bd := []) rfl rfl rfl rfl (by decide) (by decide) hpc
      (by decide) wCell_edges.2.2.2.2.1 wCell_cov.2.2.2.2.1 rfl rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (hSc.pass B (hmc.trans heq) rfl rfl rfl rfl))
  · -- the states differ
    exact fail hm wCell_mem.2.2.2.2 hpc wCell_edges.2.2.2.2.2 fun e ↦
      absurd ((cond_state hxs hy.s hc.1).mp (congrArg Cell.state e)) (by decide)

/-! ## The loops -/

/-- **Past the groups without a full bucket**, to the next bucket: by induction on the groups
left. -/
theorem groups_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c)
    {R : MachineState → Prop}
    (kB : ∀ (G i j0 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cBucket (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (BucketQ ctrl T mm G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (N G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), T.mask < 16 * G + N →
      BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cGroup (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (GroupQ ctrl T mm G j0 v)) g st c.rel → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro G j0 g st hN hg hA
    obtain ⟨-, F, -, hSc, hv, hz, -⟩ := id hA.p
    have h := ((hSc.it hv).next F.tab.shape hz).1
    omega
  | succ N ih =>
    intro G j0 g st hN hg hA
    exact group_step hp hL hg hA hKR (fun i g' st' hg' h ↦ kB (G + 1) i 0 g' st' hg' h)
      fun g' st' hg' h ↦ ih (G + 1) 0 g' st' (by omega) hg' h

/-- **The whole scan** from its head: by induction on the full buckets left. -/
theorem scan_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c)
    {R : MachineState → Prop}
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA (SFailP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kE : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cHeld0 (HeldP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (N v G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), T.fullList.length ≤ v + N →
      BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cScan (SeedAt c s t yp p n j es' bl own tb lines
        ctrl T mm hd (ScanQ ctrl T mm G j0 v)) g st c.rel → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro v G j0 g st hN hg hA
    refine scan_step hp hL hg hA hKR kE (fun _ _ _ _ h ↦ ?_) fun _ _ _ h ↦ ?_
    · obtain ⟨-, -, -, -, B⟩ := h.p
      exact absurd B.lt (by omega)
    · obtain ⟨-, -, -, -, hv, -⟩ := h.p
      omega
  | succ N ih =>
    intro v G j0 g st hN hg hA
    have kS : ∀ (G j1 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
        At2 c.k c.m0 Serial.frameSize (Out c) NoH cScan (SeedAt c s t yp p n j es' bl own tb lines
          ctrl T mm hd (ScanQ ctrl T mm G j1 (v + 1))) g' st' c.rel →
        Eventually (step1 Host.exe) R st' := fun G j1 g' st' hg' h ↦
      ih (v + 1) G j1 g' st' (by omega) hg' h
    have kB : ∀ (G i j0 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
        At2 c.k c.m0 Serial.frameSize (Out c) NoH cBucket (SeedAt c s t yp p n j es' bl own tb lines
          ctrl T mm hd (BucketQ ctrl T mm G j0 v i)) g' st' c.rel →
        Eventually (step1 Host.exe) R st' := fun G i j0 g' st' hg' h ↦
      bucket_step hp hL hg' h kF (kS G) fun g2 st2 hg2 h2 ↦
        page_step hp hL hg2 h2 fun g3 st3 hg3 h3 ↦ cell_step hp hL hg3 h3 kF (kS G)
    exact scan_step hp hL hg hA hKR kE (fun i g' st' hg' h ↦ kB G i j0 g' st' hg' h)
      fun g' st' hg' h ↦ groups_walk hp hL hKR kB (T.mask + 1) G j0 g' st' (by omega) hg' h

end

/-! ## The stage -/

/-- **`cFailA` with a seed that is not memory's cell is `FailA`**: the merge's third check fails. -/
theorem seeds_failA [ObPin] (hL : Layout c)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
      (SFailP c s t yp p n j es' bl own tb lines) g st c.rel) :
    ∃ (σ : RtState) (ab : List Region), FailA c s t yp p n j es' bl own ab σ tb st := by
  obtain ⟨⟨-, hdf, -, -, σ, ab, hB, hAE, -, -, hoff⟩, hno⟩ := hA.p
  refine ⟨σ, ab, failA_of hL hA hdf hB hAE hoff fun _ _ _ _ hrs hgj hmg _ hc ↦
    hno (seedsOk_of_model hrs hgj hmg fun x hx ↦ ?_)⟩
  by_contra hne
  exact hc.1 (.inr (.inr (List.any_eq_true.mpr ⟨x, hx, bne_iff_ne.mpr hne⟩)))

/-- **The merge's seeds check**, from `cSeedsIn` (`SeedsP`): the run reaches `4339` with `FailA` when
a seed is not memory's cell (`kA`), or `cHeld0` with every seed memory's (`kE`, `HeldP`).
`hKR`: the kit's read-only data off what the call writes, from the entry (`kitRoOff_of_pre`). -/
theorem seeds_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeedsIn
      (SeedsP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (kA : ∀ (σ : RtState) (ab : List Region) (st' : MachineState),
      FailA c s t yp p n j es' bl own ab σ tb st' → Eventually (step1 Host.exe) R st')
    (kE : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cHeld0 (HeldP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨g', hg', hA'⟩ := seeds_in hL hKR hg hA
  refine seeds0_step hp hL hg' hA' fun ctrl T mm hd g2 st2 hg2 h2 ↦
    scan_walk hp hL hKR (fun g3 st3 h3 ↦ ?_) kE T.fullList.length 0 0 0 g2 st2 (by omega) hg2 h2
  obtain ⟨σ, ab, h⟩ := seeds_failA hL h3
  exact kA σ ab st3 h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
