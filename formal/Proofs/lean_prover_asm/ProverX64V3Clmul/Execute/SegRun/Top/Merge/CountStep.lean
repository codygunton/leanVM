module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountAt

/-!
# `merge`'s counts in `segments::run` (x86-64): the scan's steps

From the first group (`counts0_step`, `3480`) through the groups (`ctest_step`, `3496`; `cgroup_step`, `3500`) to a
bucket (`cbucket_step`, `3511`): its cell's count is put, done with; or it is to be put (`CountPut`), `Mem::grow` called
first if the cell is past `used`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Over inRange putCount putCountN putCount_of_none putCount_of_some)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16 sub_sub_ofNat)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits CtrlAt notGrp_low16 mergeGrp_low16 cond_ne16 cond_merge16)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- **A bucket whose cell's count is to be put**: its cell in `RBX`, its delta in `R13`, its count at the frame's word
`88`; the memory `m` covers the cell (`m0` before). -/
structure CountPut [Host] (c : Ctx) (x : CountCtx) (G j0 v y : Nat) (m0 m : Mem GPow) (md : MachineData) :
    Prop where
  bkt : CountBkt x md G j0 v y
  mem : m = m0.ensure (x.T.key y)
  new : putCountN (inRange x.held) x.ov (x.T.key y) = some ((x.T.val y).cell.count + (x.T.val y).delta)
  rbx : reg md .rbx = BitVec.ofNat 64 (x.T.key y)
  r13 : reg md .r13 = BitVec.ofNat 64 (x.T.val y).delta
  w88 : WordAt md.dmem (c.R + 88#64) 4 (x.T.val y).cell.count

end

public section

section
variable [Host] {E : Env}

/-- **`cmp x, y`; `je`** at 32 bits. -/
theorem cond_eq32 {a b : Sym} {u v : Nat} {bb : Bool} (ha : a.eval E = BitVec.ofNat 64 u)
    (hb : b.eval E = BitVec.ofNat 64 v) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32)
    (h : (SBool.cmp .eq .W32 a b).eval E = bb) : u = v ↔ bb = true := by
  subst h
  simp only [SBool.eval, ha, hb, CmpOp.apply]
  rw [low32_ofNat, low32_ofNat, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

end

variable [Host] {c : Ctx} {x : CountCtx} {q : CountObj} {g : Nat → BitVec 64} {st : MachineState} {G j0 v y : Nat}

/-- The table's shape and its items' number below `2 ^ 64`. -/
theorem CountSt.items_lt [ObPin] {A : Cut2} (h : CountSt c x A q g st) : x.items.length < 2 ^ 64 :=
  wordAt8_lt h.tab.tab.itemsW

/-- A full bucket's cell is a `u32`. -/
theorem CountSt.key_lt [ObPin] {A : Cut2} (h : CountSt c x A q g st) (hy : y ≤ x.T.mask) (hf : (x.T.ctrl y).toNat < 0x80) :
    x.T.key y < 2 ^ 32 := wordAt4_lt (h.tab.entry y hy hf).1

/-- **The items left** (`sub $1; je`): zero exactly when the bucket is the last. -/
theorem CountBkt.item (hB : CountBkt x st.data G j0 v y) (hlen : x.items.length < 2 ^ 64) {A : Cut2} {bb : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0)).eval (A.envAt c.k g st.data) = bb) :
    v + 1 = x.items.length ↔ bb = true := by
  subst h
  have hlt : v < x.items.length := hB.scan.lt
  have h14 : reg st.data .r14 = BitVec.ofNat 64 (x.items.length - v) := hB.scan.items
  have h1 : BinOp.apply .sub .W64 (reg st.data .r14) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (x.items.length - (v + 1)) := by
    rw [sub_apply64, h14, show x.items.length - v = x.items.length - (v + 1) + 1 by omega, BitVec.ofNat_add,
      BitVec.add_sub_cancel]
  show _ ↔ CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .r14) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = true
  rw [h1, eq64 (by omega) (by norm_num), decide_eq_true_iff]
  omega

/-- **To the next group** (`3500`): group `G` has no full bucket from bit `j0`. -/
theorem CountSt.group [ObPin] (hL : Layout c) (hK : KitImage c) {A : Cut2} (h : CountSt c x A q g st)
    {rest : List (Nat × Nat)} (hrs : A.rs = Serial.baseRs ++ outR :: rest) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (c.k + cCountGroup.i)) {a : Sym}
    (hok : edgeOk2 [(46, a)] A cCountGroup 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [(46, a)] [] A cCountGroup) = true)
    (ha : a.eval (A.envAt c.k g st.data) = reg st'.data .r12)
    (hS : CountScan x st'.data G j0 v) (hz : fullBits (oview x.T) G >>> j0 <<< j0 = 0) :
    CountSt c x cCountGroup q (gOf [(46, a)] (A.envAt c.k g st.data)) st' ∧
      gOf [(46, a)] (A.envAt c.k g st.data) 46 = reg st'.data .r12 := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro h.at2.wf hmem
  have hnx := (hS.it.next h.tab.tab.shape hz).1
  have hr12 : reg st'.data .r12 = x.ctrl + BitVec.ofNat 64 (16 * (G + 1)) := hS.next
  have e46 : gOf [(46, a)] (A.envAt c.k g st.data) 46 = reg st'.data .r12 := ha
  have hal : (reg st'.data .r12).toNat % 16 = 0 := by
    have hmw : x.T.mask < 2 ^ 64 := wordAt8_lt h.tab.tab.maskW
    have hnx' : 16 * (G + 1) + 16 ≤ x.T.mask + 1 := hnx
    have h := toNat_add_mod16 h.tab.tab.align (o := 16 * (G + 1)) (by omega)
    rw [Nat.zero_add, Nat.mul_mod_right] at h
    rw [hr12]
    exact h
  refine ⟨h.window hL hrs hm (writes_nil hmem) (B := cCountGroup) rfl (sz := 16) (a := .reg .r12) (off := 0)
    (bd := [alignFact 14 16]) rfl rfl rfl rfl (by decide) hpc (by simp) hok hcov rfl ?_ ?_ fun hg' q hq ↦ ?_, e46⟩
  · rw [e46, hr12, hdm]
    exact h.ev.overGrp hL hK h.h176 h.tab (.inr ⟨h.tab.tab.mask_ne hS.lt, hnx⟩)
  · rw [e46]
    exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.mp hq
    refine align16 ?_
    have hb14 : (cCountGroup.envAt c.k (gOf [(46, a)] (A.envAt c.k g st.data)) st'.data).base 14 =
        reg st'.data .r12 := (Env.base_eq (n := 16) (show (cCountGroup.regions _)[14]? = _ from rfl)).trans e46
    rw [hb14]
    exact hal

/-- **To a bucket** (`3511`), the first of the mask in `RBP`: `RAX` its offset, the window (ghost `46`, `RAX + R15`
less 48) at its 48 bytes. -/
theorem CountSt.bucket [ObPin] (hL : Layout c) {A : Cut2} (h : CountSt c x A q g st)
    {rest : List (Nat × Nat)} (hrs : A.rs = Serial.baseRs ++ outR :: rest) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (c.k + cCountBucket.i)) {a b : Sym}
    (hok : edgeOk2 [(46, .bin .sub .W64 (.bin .add .W64 a (off48S b)) (.lit 48))] A cCountBucket 14 S
      Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all
      (covered [(46, .bin .sub .W64 (.bin .add .W64 a (off48S b)) (.lit 48))] [] A cCountBucket) = true)
    (ha : a.eval (A.envAt c.k g st.data) = reg st'.data .r15)
    (hb : b.eval (A.envAt c.k g st.data) = reg st'.data .rbp)
    (hrax : S.reg .rax = some (off48S b)) (hS : CountScan x st'.data G j0 v)
    (hnz : (reg st'.data .rbp).toNat % 2 ^ 16 ≠ 0) :
    ∃ (y : Nat) (g' : Nat → BitVec 64), CountSt c x cCountBucket q g' st' ∧ CountBkt x st'.data G j0 v y ∧
      g' 46 = bucketAt x.ctrl y := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro h.at2.wf hmem
  have hB : CountBkt x st'.data G j0 v (16 * G + tz (reg st'.data .rbp)) := ⟨hS, hnz, rfl⟩
  obtain ⟨-, hy, -⟩ := hB.facts
  have eoff : (off48S b).eval (A.envAt c.k g st.data) = -BitVec.ofNat 64 (48 * tz (reg st'.data .rbp)) := by
    rw [← hb]
    exact off48_apply _
  have erax : reg st'.data .rax = -BitVec.ofNat 64 (48 * tz (reg st'.data .rbp)) := (hm.regs .rax _ hrax).trans eoff
  -- the bucket's end
  have hend : reg st'.data .r15 + reg st'.data .rax =
      bucketAt x.ctrl (16 * G + tz (reg st'.data .rbp)) + BitVec.ofNat 64 48 := by
    have h1 : reg st'.data .r15 = x.ctrl - BitVec.ofNat 64 (768 * G) := hS.bend
    unfold bucketAt
    rw [erax, h1, ← BitVec.sub_eq_add_neg, sub_sub_ofNat,
      show 48 * (16 * G + tz (reg st'.data .rbp) + 1) = 768 * G + 48 * tz (reg st'.data .rbp) + 48 by ring,
      BitVec.ofNat_add _ 48, ← BitVec.sub_sub]
    exact (BitVec.sub_add_cancel _ _).symm
  have e46 : gOf [(46, .bin .sub .W64 (.bin .add .W64 a (off48S b)) (.lit 48))] (A.envAt c.k g st.data) 46 =
      bucketAt x.ctrl (16 * G + tz (reg st'.data .rbp)) := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (a.eval (A.envAt c.k g st.data))
      ((off48S b).eval (A.envAt c.k g st.data))) (BitVec.ofNat 64 48) = _
    rw [sub_apply64, ProverX64V3Clmul.Trace.add_apply, ha, eoff, ← erax, hend]
    exact BitVec.add_sub_cancel _ _
  refine ⟨_, _, h.window hL hrs hm (writes_nil hmem) (B := cCountBucket) rfl (sz := 48)
    (a := .bin .add .W64 (.reg .r15) (.reg .rax)) (off := 48) (bd := evAligned) rfl rfl rfl rfl (by decide) hpc
    (by simp) hok hcov rfl ?_ ?_ fun hg' ↦ evAligned_ok hL hg' ?_, hB, e46⟩
  · rw [e46, hdm]
    exact (h.ev.overBucket hL h.h176 h.tab (h.tab.tab.mask_ne hS.lt) hy).ok
  · rw [e46]
    show BinOp.apply .add .W64 (reg st'.data .r15) (reg st'.data .rax) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hend]
    rfl
  · show (cCountBucket.regions _)[0]? = _
    rw [regions_of hg' (C := cCountBucket) (rest := [outR, (46, 48)]) rfl]
    rfl

/-! ## The groups -/

/-- **The head** (`3496`): the mask gives a bucket (`kB`) or none (`kG`). -/
theorem ctest_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c) (h : CountSt c x (evJ 3496) q g st)
    (hS : CountScan x st.data G j0 v) {R : MachineState → Prop}
    (kB : ∀ (y : Nat) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x cCountBucket q g' st' →
      CountBkt x st'.data G j0 v y → g' 46 = bucketAt x.ctrl y → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x cCountGroup q g' st' →
      g' 46 = reg st'.data .r12 → CountScan x st'.data G j0 v → fullBits (oview x.T) G >>> j0 <<< j0 = 0 →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨m0, r1, r2, r3, r4, r5⟩, m1, s1, s2, s3, s4⟩ := wTJ3496_regs
  refine At2.walkB hp h.at2 wTJ3496 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- a bucket
    have hs : SameScan st.data st'.data := ⟨hm.regs _ _ r2, hm.regs _ _ r3, hm.regs _ _ r4, hm.regs _ _ r5⟩
    have hnz : (reg st'.data .rbp).toNat % 2 ^ 16 ≠ 0 := by
      rw [hs.2.1]
      exact (cond_ne16 hc.1).mpr rfl
    obtain ⟨y, g', h1, h2, h3⟩ := h.bucket hL (rest := []) rfl hm m0 hpc (a := .reg .r15) (b := .reg .rbp)
      wTJ3496_edges.1 wTJ3496_cov.1 hs.2.2.1.symm hs.2.1.symm r1 (hS.keep hs) hnz
    exact kB y g' st' h1 h2 h3
  · -- none in this group
    have hs : SameScan st.data st'.data := ⟨hm.regs _ _ s1, hm.regs _ _ s2, hm.regs _ _ s3, hm.regs _ _ s4⟩
    have hz : fullBits (oview x.T) G >>> j0 <<< j0 = 0 := by
      rw [← hS.mask]
      by_contra h
      exact absurd ((cond_ne16 (x := .reg .rbp) hc.1).mp h) (by decide)
    obtain ⟨h1, h2⟩ := h.group hL hK (rest := []) rfl hm m1 hpc wTJ3496_edges.2 wTJ3496_cov.2 hs.2.2.2.symm
      (hS.keep hs) hz
    exact kG _ st' h1 h2 (hS.keep hs) hz

/-- **The next group** (`3500`), to itself or a bucket. -/
theorem cgroup_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c) (h : CountSt c x cCountGroup q g st)
    (h46 : g 46 = reg st.data .r12) (hS : CountScan x st.data G j0 v)
    (hz : fullBits (oview x.T) G >>> j0 <<< j0 = 0) {R : MachineState → Prop}
    (kB : ∀ (y : Nat) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x cCountBucket q g' st' →
      CountBkt x st'.data (G + 1) 0 v y → g' 46 = bucketAt x.ctrl y → Eventually (step1 Host.exe) R st')
    (kG : ∀ (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x cCountGroup q g' st' →
      g' 46 = reg st'.data .r12 → CountScan x st'.data (G + 1) 0 v → fullBits (oview x.T) (G + 1) >>> 0 <<< 0 = 0 →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hF := h.tab.tab
  have hnx : 16 * (G + 1) + 16 ≤ x.T.mask + 1 := (hS.it.next hF.shape hz).1
  have hb14 : (cCountGroup.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 16) (show (cCountGroup.regions g)[14]? = _ from rfl)
  have hgrp : CtrlAt (cCountGroup.envAt c.k g st.data) 14 (oview x.T) (16 * (G + 1)) := fun i hi ↦ by
    show st.data.dmem.get? ((cCountGroup.envAt c.k g st.data).base 14 + BitVec.ofNat 64 i) = _
    rw [hb14, h46, show reg st.data .r12 = x.ctrl + BitVec.ofNat 64 (16 * (G + 1)) from hS.next, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    have hlt : 16 * (G + 1) + i < x.T.mask + 16 := by omega
    exact hF.bytes _ hlt
  have hlow := mergeGrp_low16 hF.shape (show 16 * (G + 1) ≤ (oview x.T).mask by
    show 16 * (G + 1) ≤ x.T.mask
    omega) hgrp
  obtain ⟨⟨m0, r1, r2, r3, r4⟩, m1, s1, s2, s3, s4, s5⟩ := wCountGroup_regs
  -- the scan at group `G + 1`
  have hS1 : ∀ {st' : MachineState}, reg st'.data .r14 = reg st.data .r14 →
      reg st'.data .rbp = (Worker.mergeGrpS 14).eval (cCountGroup.envAt c.k g st.data) →
      reg st'.data .r15 = grpEndS.eval (cCountGroup.envAt c.k g st.data) →
      reg st'.data .r12 = grpNextS.eval (cCountGroup.envAt c.k g st.data) → CountScan x st'.data (G + 1) 0 v :=
    fun e1 e2 e3 e4 ↦ DScan.nextGroup hS hF.shape hz e1
      ((congrArg (fun z : BitVec 64 ↦ z.toNat % 2 ^ 16) e2).trans hlow) e3 e4
  refine At2.walkB hp h.at2 wCountGroup ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no full bucket
    have hz1 : fullBits (oview x.T) (G + 1) >>> 0 <<< 0 = 0 := by
      rw [Nat.shiftRight_zero, Nat.shiftLeft_zero, ← hlow]
      exact (cond_merge16 (X := Worker.grpMaskS 14) hc.1).mpr rfl
    have hS' := hS1 (hm.regs _ _ r1) (hm.regs _ _ r2) (hm.regs _ _ r3) (hm.regs _ _ r4)
    obtain ⟨h1, h2⟩ := h.group hL hK (rest := [(46, 16)]) rfl hm m0 hpc wCountGroup_edges.1 wCountGroup_cov.1
      (hm.regs _ _ r4).symm hS' hz1
    exact kG _ st' h1 h2 hS' hz1
  · -- a bucket of group `G + 1`
    have hS' := hS1 (hm.regs _ _ s2) (hm.regs _ _ s3) (hm.regs _ _ s4) (hm.regs _ _ s5)
    have hnz : (reg st'.data .rbp).toNat % 2 ^ 16 ≠ 0 := by
      rw [show reg st'.data .rbp = _ from hm.regs _ _ s3]
      exact fun h ↦ absurd ((cond_merge16 (X := Worker.grpMaskS 14) hc.1).mp h) (by decide)
    obtain ⟨y, g', h1, h2, h3⟩ := h.bucket hL (rest := [(46, 16)]) rfl hm m1 hpc (a := grpEndS)
      (b := Worker.mergeGrpS 14) wCountGroup_edges.2 wCountGroup_cov.2 (hm.regs _ _ s4).symm (hm.regs _ _ s3).symm s1
      hS' hnz
    exact kB y g' st' h1 h2 h3

/-- **Past the groups without a full bucket**, to the next bucket: by induction on the groups left. -/
theorem cgroups_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c) {R : MachineState → Prop}
    (kB : ∀ (G j0 y : Nat) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x cCountBucket q g' st' →
      CountBkt x st'.data G j0 v y → g' 46 = bucketAt x.ctrl y → Eventually (step1 Host.exe) R st') :
    ∀ (N G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), x.T.mask < 16 * G + N →
      CountSt c x cCountGroup q g st → g 46 = reg st.data .r12 → CountScan x st.data G j0 v →
      fullBits (oview x.T) G >>> j0 <<< j0 = 0 → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro G j0 g st hN h _ hS hz
    have h1 : 16 * (G + 1) + 16 ≤ x.T.mask + 1 := (hS.it.next h.tab.tab.shape hz).1
    omega
  | succ N ih =>
    intro G j0 g st hN h h46 hS hz
    exact cgroup_step hp hL hK h h46 hS hz (kB (G + 1) 0) fun g' st' h1 h2 h3 h4 ↦
      ih (G + 1) 0 g' st' (by omega) h1 h2 h3 h4

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
