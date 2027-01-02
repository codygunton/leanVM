module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.ArgsCall
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the scan of the arguments' table, bucket by bucket

The iterator over the full buckets (`Merge.Scan`, `Merge.Bkt`) in a2's ghosts: the items left 256, the group's mask
257, the next group 258, the group's buckets' end 259, `-5 tzcnt` 263, the bucket 264 (`ren` renames them).

- `ta_walk`: 1372 to the head (1383); `hl_step`: the head, to a bucket (1399), the next group (1388) or the end (1436);
- `hg_step`: the next group; `groups_walk`: past the groups without a full bucket.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits notGrp_low16 mergeGrp_low16 cond_ne16 cond_merge16 CtrlAt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (Scan Bkt bucketEnd cond_none)

@[expose] public section

/-- **a2's ghosts of the iterator** under the names of `Merge.Scan` and `Merge.Bkt`. -/
def ren (g : Nat → BitVec 64) : Nat → BitVec 64
  | 80 => g 256
  | 81 => g 257
  | 82 => g 259
  | 83 => g 258
  | 46 => g 264
  | _ => 0

/-- `-tzcnt(x) · 5` (ghost 263). -/
def stp (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (UnOp.apply .neg .W64 (UnOp.apply .ctz .W32 x))
    (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (UnOp.apply .ctz .W32 x)) (BitVec.ofNat 64 4))

section

variable (mm : Mem GPow) (ctrl : BitVec 64) (T : RawTable Nat Cell)

/-- At the head (1383). -/
def HeadQ (G j0 v : Nat) (g : Nat → BitVec 64) : Prop := Scan T mm ctrl (ren g) G j0 v v

/-- At the next group (1388): an item left, none in group `G` from bit `j0`. -/
def GroupQ (G j0 v : Nat) (g : Nat → BitVec 64) : Prop :=
  Scan T mm ctrl (ren g) G j0 v (v + 1) ∧ v < T.fullList.length ∧ fullBits T G >>> j0 <<< j0 = 0

/-- At a bucket (1399). -/
def BucketQ (G j0 v i : Nat) (g : Nat → BitVec 64) : Prop :=
  Scan T mm ctrl (ren g) G j0 v (v + 1) ∧ Bkt T ctrl (ren g) G v i ∧ g 263 = stp (g 257)

end

end

public section

variable [Host] {X : Px a2Fx} {nb : List Region} {g : Nat → BitVec 64} {st : MachineState} {mm : Mem GPow} {hd : MemHdrs}
  {ctrl : BitVec 64} {T : RawTable Nat Cell} {R : MachineState → Prop} {G j0 v i u : Nat}

omit [Host] in
/-- **The bucket's address** (`r9 + 8 r11`) is 40 bytes above its window. -/
theorem bucket_alias [Host] (S : Scan T mm ctrl (ren g) G j0 v u) (B : Bkt T ctrl (ren g) G v i)
    (h263 : g 263 = stp (g 257)) {E : Env} (hE : E.vars = g) (hb : E.base 13 = g 264) :
    (Sym.bin .add .W64 (.var 259) (.bin .mul .W64 (.var 263) (.lit 8))).eval E = E.base 13 + BitVec.ofInt 64 40 := by
  have h := B.alias S (E := { E with vars := ren g }) rfl (r := 13) hb
  have e : (Sym.bin .add .W64 (.var 259) (.bin .mul .W64 (.var 263) (.lit 8))).eval E =
      bucketEnd.eval { E with vars := ren g } := by
    show BinOp.apply .add .W64 (E.vars 259) (BinOp.apply .mul .W64 (E.vars 263) (BitVec.ofNat 64 8)) =
      BinOp.apply .add .W64 (g 259) (BinOp.apply .mul .W64 (stp (g 257)) (BitVec.ofNat 64 8))
    rw [hE, h263]
  rw [e]
  exact h

/-- **A bucket reached**: its window and its address at 1399. -/
theorem to_bucket (hX : X.Ok) {σ : RtState} {d : DataMem} (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    (hD : TabD ctrl T nb d) {g' : Nat → BitVec 64} (h : BucketQ mm ctrl T G j0 v i g') {m : MachineData} :
    (∀ q ∈ ([(264, 40)] : List (Nat × Nat)), Win X.c d (g' q.1) q.2) ∧
      ∀ q ∈ hk.aliases, q.1.eval (hk.envAt X.c.k g' m) = (hk.envAt X.c.k g' m).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨S, B, h263⟩ := h
  constructor
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    have e : g' 264 = ctrl - BitVec.ofNat 64 (40 * (i + 1)) := B.win
    show Win X.c d (g' 264) 40
    rw [e]
    exact hD.winBucket hX hS (hD.mask_ne B.lt) (B.facts S).2.1
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact bucket_alias S B h263 rfl (Env.base_eq (n := 40) (show (hk.regions g')[13]? = _ from rfl))

/-- **A group's window** at 1388: the next group's address is the ghost 258. -/
theorem to_group (hX : X.Ok) {σ : RtState} {d : DataMem} (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    (hD : TabD ctrl T nb d) {g' : Nat → BitVec 64} (h : GroupQ mm ctrl T G j0 v g') {m : MachineData} :
    (∀ q ∈ ([(258, 16)] : List (Nat × Nat)), Win X.c d (g' q.1) q.2) ∧
      (∀ q ∈ hg.aliases, q.1.eval (hg.envAt X.c.k g' m) = (hg.envAt X.c.k g' m).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      ∀ q ∈ [alignFactAt 13 0 16], (q.1.eval (hg.envAt X.c.k g' m)).toNat < q.2 := by
  obtain ⟨S, hv, hz⟩ := h
  have hnx := ((S.it hv).next hD.shape hz).1
  have e : g' 258 = ctrl + BitVec.ofNat 64 (16 * (G + 1)) := S.next
  have hb : (hg.envAt X.c.k g' m).base 13 = g' 258 :=
    Env.base_eq (n := 16) (show (hg.regions g')[13]? = _ from rfl)
  have hm := hD.mask_ne hv
  have hsz : T.mask < 2 ^ 63 := by
    have hw := (hS.sofar.apart.2.2 _ (hS.live (by
      rw [(hD.nb_eq hm).2]
      exact List.mem_singleton_self (tabBlk 40 ctrl T.mask)))).2.1
    have hw' : _ + (40 * (T.mask + 1) + T.mask + 1 + 16) ≤ 2 ^ 64 := hw
    omega
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hq
    show Win X.c d (g' 258) 16
    rw [e]
    exact hD.winGroup hX hS (.inr ⟨hm, hnx⟩)
  · obtain rfl := List.mem_singleton.mp hq
    show g' 258 = _ + BitVec.ofInt 64 0
    rw [hb]
    exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.mp hq
    refine ProverX64V3Clmul.Execute.ExecOnce.MemDrop.align16 ?_
    rw [hb, e]
    have h := toNat_add_mod16 hD.align (o := 16 * (G + 1)) (by omega)
    rwa [Nat.zero_add, Nat.mul_mod_right] at h

omit [Host] in
/-- The scan's ghosts at its start. -/
theorem ta_ghosts [Host] {E : Env} (hs : T.Shape) (hc : E.vars 253 = ctrl)
    (h255 : E.vars 255 = BitVec.ofNat 64 T.fullList.length) (hgrp : CtrlAt E 13 T (16 * 0)) :
    HeadQ mm ctrl T 0 0 0 (gOf σTa0 E) := by
  have e81 : ren (gOf σTa0 E) 81 = (Worker.notGrpS 13).eval E := rfl
  have e82 : ren (gOf σTa0 E) 82 = E.vars 253 := rfl
  have e83 : ren (gOf σTa0 E) 83 = BinOp.apply .add .W64 (E.vars 253) (BitVec.ofNat 64 16) := rfl
  refine ⟨Nat.zero_le _, Nat.zero_le _, fun h ↦ It.start h, h255, ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [e81, Nat.shiftRight_zero, Nat.shiftLeft_zero]
    exact notGrp_low16 hs (G := 0) (Nat.zero_le _) hgrp
  · rw [e82, hc]
    exact (BitVec.sub_zero ctrl).symm
  · rw [e83, hc, ProverX64V3Clmul.Trace.add_apply]
  · rw [List.take_zero] at hi
    exact absurd hi List.not_mem_nil

omit [Host] in
/-- The `Mem`'s words in the scan's ghosts. -/
theorem ta_mem [Host] {E : Env} : gOf σTa0 E 260 = (Sym.load 3 736 8).eval E ∧
    gOf σTa0 E 261 = (Sym.load 3 8 8).eval E ∧ gOf σTa0 E 262 = (Sym.load 3 16 8).eval E := ⟨rfl, rfl, rfl⟩

/-- **The scan's start** (1372 to 1383). -/
theorem ta_walk (hX : X.Ok) (M : MemL X mm hd) {p : Prediction Arg} {k : Nat} (hA : X.At ta nb (ArgT p k nb) g st)
    (kH : ∀ (ctrl : BitVec 64) (T : RawTable Nat Cell), T.Rep ProverAsm.Model.Segments.foldHash
        (seedMap (ProverAsm.Model.Segments.predArgs p k)) → ∀ g' st',
      X.At hl nb (TQ mm hd ctrl T nb (HeadQ mm ctrl T 0 0 0)) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, ctrl, T, hD, hrep, h253, h254, h255⟩ := hA.p
  obtain ⟨w1, w2, w3⟩ := M.words hX hS
  have hb3 : (ta.envAt X.c.k g st.data).base 3 = X.c.ma :=
    Env.base_eq (n := 768) ((base_get (B := ta) (ws := [(253, 16)]) (hgs.base hX) rfl (by decide)).trans rfl)
  have hb13 : (ta.envAt X.c.k g st.data).base 13 = ctrl :=
    (Env.base_eq (n := 16) (show (ta.regions g)[13]? = _ from rfl)).trans h253
  have hgrp : CtrlAt (ta.envAt X.c.k g st.data) 13 T (16 * 0) := fun i hi ↦ by
    show st.data.dmem.get? ((ta.envAt X.c.k g st.data).base 13 + BitVec.ofNat 64 i) = some (T.ctrl (0 + i))
    rw [hb13, Nat.zero_add]
    exact hD.bytes i (by omega)
  refine At2.walkB hX.placed hA wTa ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hd' : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes ok_Ta.1))
  refine kH ctrl T hrep _ st' (Px.next0 (B := hl) (ws0 := [(253, 16)]) (bd := []) hX hA rfl rfl rfl rfl rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc (by decide) ok_Ta.1 ok_Ta.2 (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ ⟨by rw [hd']; exact hD, ⟨h253, h254, ?_, ?_, ?_⟩, ta_ghosts
        hD.shape h253 h255 hgrp⟩)
  · rw [ta_mem.1]
    exact load_of (env := ta.envAt X.c.k g st.data) hb3 w1
  · rw [ta_mem.2.1]
    exact (load_of (env := ta.envAt X.c.k g st.data) hb3 w2).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  · rw [ta_mem.2.2]
    exact load_of (env := ta.envAt X.c.k g st.data) hb3 w3

/-- **The head** (1383): no item left and every bucket memory's cell (`kE`), a bucket (`kB`), or none in this group
(`kG`). -/
theorem hl_step (hX : X.Ok) (hA : X.At hl nb (TQ mm hd ctrl T nb (HeadQ mm ctrl T G j0 v)) g st)
    (kE : AllEq mm T → ∀ g' st', X.At fr nb (TQ mm hd ctrl T nb fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kB : ∀ i g' st', X.At hk nb (TQ mm hd ctrl T nb (BucketQ mm ctrl T G j0 v i)) g' st' →
      Eventually (step1 Host.exe) R st')
    (kG : ∀ g' st', X.At hg nb (TQ mm hd ctrl T nb (GroupQ mm ctrl T G j0 v)) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, hD, -, hSc'⟩ := hA.p
  have hSc : Scan T mm ctrl (ren g) G j0 v v := hSc'
  have hle : v ≤ T.fullList.length := hSc.le
  have e256 : (Sym.var 256).eval (hl.envAt X.c.k g st.data) = BitVec.ofNat 64 (T.fullList.length - v) := hSc.items
  have hno : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.var 256) (.lit 1)).eval (hl.envAt X.c.k g st.data) = b →
      (T.fullList.length - v = 0 ↔ b = true) := fun h ↦
    cond_none e256 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hD.len) h
  have hlt : (SBool.cmp .ult .W64 (.var 256) (.lit 1)).eval (hl.envAt X.c.k g st.data) = false → v < T.fullList.length :=
    fun h ↦ by
      have h' : ¬ T.fullList.length - v = 0 := fun h' ↦ absurd ((hno h).mp h') (by decide)
      omega
  refine At2.walkB hX.placed hA wHl ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the end
    have hv : T.fullList.length ≤ v := by
      have h := (hno hc.1).mpr rfl
      omega
    refine kE (fun i hi hf ↦ hSc.done i (by
      rw [List.take_of_length_le hv]
      exact Worker.mem_fullList hi hf)) _ st' (tab_next (B := fr) (ws0 := []) (ws := []) (ro := []) (bd := []) hX hA rfl rfl
        rfl (by decide) (by decide) rfl hm hpc free_nil ok_Hl.1 ok_Hl.2.1 ⟨rfl, rfl, rfl, rfl, rfl⟩
        (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
        (fun q hq ↦ absurd hq List.not_mem_nil) trivial)
  · -- a bucket
    have hv := hlt hc.2.1
    have hnz : (g 257).toNat % 2 ^ 16 ≠ 0 := (cond_ne16 hc.1).mpr rfl
    have hSc1 : Scan T mm ctrl (ren (gOf σHl1 (hl.envAt X.c.k g st.data))) G j0 v (v + 1) :=
      hSc.take hv (Merge.sub_apply64 _ _) rfl rfl rfl
    have B := Bkt.mk' hSc1 hv hnz (E := { hk.envAt X.c.k (gOf σHl1 (hl.envAt X.c.k g st.data)) st'.data with
      vars := ren (gOf σHl1 (hl.envAt X.c.k g st.data)) }) rfl (Merge.sub_apply64 _ _)
    have hQ : BucketQ mm ctrl T G j0 v _ (gOf σHl1 (hl.envAt X.c.k g st.data)) := ⟨hSc1, B, rfl⟩
    exact kB _ _ st' (tab_next (B := hk) (ws0 := []) (ws := [(264, 40)]) (ro := [13]) (bd := []) hX hA rfl rfl rfl
      (by decide) (by decide) rfl hm hpc (by decide) ok_Hl.2.2.1 ok_Hl.2.2.2.1 ⟨rfl, rfl, rfl, rfl, rfl⟩
      (to_bucket hX hS hD hQ (m := st'.data)).1 (to_bucket hX hS hD hQ).2 (fun q hq ↦ absurd hq List.not_mem_nil) hQ)
  · -- none in this group
    have hv := hlt hc.2.1
    have hz : fullBits T G >>> j0 <<< j0 = 0 := by
      rw [← hSc.mask]
      by_contra h
      exact absurd ((cond_ne16 hc.1).mp h) (by decide)
    have hQ : GroupQ mm ctrl T G j0 v (gOf σHl2 (hl.envAt X.c.k g st.data)) :=
      ⟨hSc.take hv (Merge.sub_apply64 _ _) rfl rfl rfl, hv, hz⟩
    exact kG _ st' (tab_next (B := hg) (ws0 := []) (ws := [(258, 16)]) (ro := [13]) (bd := [alignFactAt 13 0 16]) hX hA rfl
      rfl rfl (by decide) (by decide) rfl hm hpc (by decide) ok_Hl.2.2.2.2.1 ok_Hl.2.2.2.2.2 ⟨rfl, rfl, rfl, rfl, rfl⟩
      (to_group hX hS hD hQ (m := st'.data)).1 (to_group hX hS hD hQ).2.1 (to_group hX hS hD hQ).2.2 hQ)

/-- **The next group** (1388 to itself or 1399). -/
theorem hg_step (hX : X.Ok) (hA : X.At hg nb (TQ mm hd ctrl T nb (GroupQ mm ctrl T G j0 v)) g st)
    (kB : ∀ i g' st', X.At hk nb (TQ mm hd ctrl T nb (BucketQ mm ctrl T (G + 1) 0 v i)) g' st' →
      Eventually (step1 Host.exe) R st')
    (kG : ∀ g' st', X.At hg nb (TQ mm hd ctrl T nb (GroupQ mm ctrl T (G + 1) 0 v)) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, hD, -, hSc, hv, hz⟩ := hA.p
  obtain ⟨hnx, -⟩ := (hSc.it hv).next hD.shape hz
  have hb13 : (hg.envAt X.c.k g st.data).base 13 = g 258 :=
    Env.base_eq (n := 16) (show (hg.regions g)[13]? = _ from rfl)
  have e258 : g 258 = ctrl + BitVec.ofNat 64 (16 * (G + 1)) := hSc.next
  have hgrp : CtrlAt (hg.envAt X.c.k g st.data) 13 T (16 * (G + 1)) := fun i hi ↦ by
    show st.data.dmem.get? ((hg.envAt X.c.k g st.data).base 13 + BitVec.ofNat 64 i) = _
    rw [hb13, e258, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hD.bytes _ (by omega)
  have hlow := mergeGrp_low16 hD.shape (G := G + 1) (by omega) hgrp
  -- the scan at group `G + 1`, the ghosts as the walk leaves them
  have hSc1 : ∀ {g' : Nat → BitVec 64}, g' 256 = g 256 →
      g' 257 = (Worker.mergeGrpS 13).eval (hg.envAt X.c.k g st.data) →
      g' 259 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550976) (g 259) →
      g' 258 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 258) →
      Scan T mm ctrl (ren g') (G + 1) 0 v (v + 1) := fun e80 e81 e82 e83 ↦
    hSc.nextGroup hD.shape hv hz e80 (by
      show (_ : BitVec 64).toNat % 2 ^ 16 = _
      rw [show ren _ 81 = _ from e81]
      exact hlow) e82 e83
  refine At2.walkB hX.placed hA wHg ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no full bucket
    have hz1 : fullBits T (G + 1) >>> 0 <<< 0 = 0 := by
      rw [Nat.shiftRight_zero, Nat.shiftLeft_zero, ← hlow]
      exact (cond_merge16 (X := Worker.grpMaskS 13) hc.1).mpr rfl
    have hQ : GroupQ mm ctrl T (G + 1) 0 v (gOf σHg0 (hg.envAt X.c.k g st.data)) := ⟨hSc1 rfl rfl rfl rfl, hv, hz1⟩
    exact kG _ st' (tab_next (B := hg) (ws0 := [(258, 16)]) (ws := [(258, 16)]) (ro := [13]) (bd := [alignFactAt 13 0 16])
      hX hA rfl rfl rfl (by decide) (by decide) rfl hm hpc (by decide) ok_Hg.1 ok_Hg.2.1 ⟨rfl, rfl, rfl, rfl, rfl⟩
      (to_group hX hS hD hQ (m := st'.data)).1 (to_group hX hS hD hQ).2.1 (to_group hX hS hD hQ).2.2 hQ)
  · -- a bucket of group `G + 1`
    have hnz : (gOf σHg1 (hg.envAt X.c.k g st.data) 257).toNat % 2 ^ 16 ≠ 0 := fun h ↦
      absurd ((cond_merge16 (X := Worker.grpMaskS 13) hc.1).mp h) (by decide)
    have hS1 : Scan T mm ctrl (ren (gOf σHg1 (hg.envAt X.c.k g st.data))) (G + 1) 0 v (v + 1) := hSc1 rfl rfl rfl rfl
    have B := Bkt.mk' hS1 hv hnz (E := { hk.envAt X.c.k (gOf σHg1 (hg.envAt X.c.k g st.data)) st'.data with
      vars := ren (gOf σHg1 (hg.envAt X.c.k g st.data)) }) rfl (Merge.sub_apply64 _ _)
    have hQ : BucketQ mm ctrl T (G + 1) 0 v _ (gOf σHg1 (hg.envAt X.c.k g st.data)) := ⟨hS1, B, rfl⟩
    exact kB _ _ st' (tab_next (B := hk) (ws0 := [(258, 16)]) (ws := [(264, 40)]) (ro := [13]) (bd := []) hX hA rfl rfl rfl
      (by decide) (by decide) rfl hm hpc (by decide) ok_Hg.2.2.1 ok_Hg.2.2.2 ⟨rfl, rfl, rfl, rfl, rfl⟩
      (to_bucket hX hS hD hQ (m := st'.data)).1 (to_bucket hX hS hD hQ).2 (fun q hq ↦ absurd hq List.not_mem_nil) hQ)

/-- **Past the groups without a full bucket**, by induction on the groups left. -/
theorem groups_walk (hX : X.Ok)
    (kB : ∀ G i j0 g' st', X.At hk nb (TQ mm hd ctrl T nb (BucketQ mm ctrl T G j0 v i)) g' st' →
      Eventually (step1 Host.exe) R st') : ∀ (N G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), T.mask < 16 * G + N →
      X.At hg nb (TQ mm hd ctrl T nb (GroupQ mm ctrl T G j0 v)) g st → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro G j0 g st hN hA
    obtain ⟨-, -, -, hD, -, hSc, hv, hz⟩ := hA.p
    have h := ((hSc.it hv).next hD.shape hz).1
    omega
  | succ N ih =>
    intro G j0 g st hN hA
    exact hg_step hX hA (fun i g' st' h ↦ kB (G + 1) i 0 g' st' h) fun g' st' h ↦ ih (G + 1) 0 g' st' (by omega) h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
