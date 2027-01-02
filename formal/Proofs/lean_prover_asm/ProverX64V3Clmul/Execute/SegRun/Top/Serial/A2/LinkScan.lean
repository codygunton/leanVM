module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.LinkDef
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the scan of the links' keys

- `ow0_walk`: from 1711 to the scan's head (1722);
- `lk_step`: the head, to a bucket (1739), the next group (1727) or the end; `lg_step`; `lb_step`: a key in an own
  range frees the bounds' block and drops the prediction;
- `links_walk`: from 1711 to the frames' scan (1782 or 1826) without a key in the own ranges, or to 1545 with one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg low)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.Ends (cT_eval ofNat_eq_zero)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemHdrs)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits notGrp_low16 mergeGrp_low16 cond_ne16 cond_merge16 CtrlAt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (cond_none)

@[expose] public section

/-- **An own cell of the iterations `5..n-1`**, at or above `LOW`. -/
def OwnC (p : Prediction Arg) (n k : Nat) : Prop :=
  inR (max (p.start 5).fp low) (max (p.start (n - 1)).fp low) k ∨
    inR (max (p.start 5).nextFree low) (max (p.start (n - 1)).nextFree low) k

/-- **The four ends are `u32`s.** -/
structure End32 (p : Prediction Arg) (n : Nat) : Prop where
  f5 : (p.start 5).fp < 2 ^ 32
  fn : (p.start (n - 1)).fp < 2 ^ 32
  h5 : (p.start 5).nextFree < 2 ^ 32
  hn : (p.start (n - 1)).nextFree < 2 ^ 32

/-- At a cut of the links' scan. -/
def LQ (b : BitVec 64) (n s : Nat) (p : Prediction Arg) (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64)
    (d : DataMem) : Prop := OwQ b n s p g d ∧ Q g

/-- At the next group (1727). -/
def LgQ (p : Prediction Arg) (n : Nat) (ctrl : BitVec 64) (T : RawTable Nat Cell) (G j0 v : Nat) (g : Nat → BitVec 64) :
    Prop := LSc T (OwnC p n) ctrl g G j0 v (v + 1) ∧ v < T.fullList.length ∧ fullBits T G >>> j0 <<< j0 = 0

/-- At a bucket (1739). -/
def LbQ (p : Prediction Arg) (n : Nat) (ctrl : BitVec 64) (T : RawTable Nat Cell) (G j0 v i : Nat) (g : Nat → BitVec 64) :
    Prop := LSc T (OwnC p n) ctrl g G j0 v (v + 1) ∧ LBk T ctrl g G v i

/-- **No key is an own cell.** -/
def NoOwn (p : Prediction Arg) (n : Nat) (T : RawTable Nat Cell) : Prop :=
  ∀ i ≤ T.mask, T.Full i → ¬ OwnC p n (T.key i)

/-- **At a middle bound `i`** (1782, 1826): its address (299, 303), the cells' count (300), the pages (301, 302). -/
def FsQ (b : BitVec 64) (n s : Nat) (p : Prediction Arg) (mm : Mem GPow) (hd : MemHdrs) (i : Nat) (g : Nat → BitVec 64)
    (d : DataMem) : Prop :=
  OwQ b n s p g d ∧ g 299 = b + BitVec.ofNat 64 (8 * i) ∧ g 303 = b + BitVec.ofNat 64 (8 * i) ∧
    g 300 = BitVec.ofNat 64 mm.used ∧ g 301 = hd.pt.ptr ∧ g 302 = BitVec.ofNat 64 mm.pages

end

public section

variable [Host] {X : Px a2Fx} {nb : List Region} {g : Nat → BitVec 64} {st : MachineState} {mm : Mem GPow} {hd : MemHdrs}
  {ctrl : BitVec 64} {T : RawTable Nat Cell} {R : MachineState → Prop} {G j0 v i s n : Nat} {b : BitVec 64}
  {p : Prediction Arg} {σ : RtState} {d : DataMem}

/-- **A group's window** at 1727. -/
theorem to_lg (hX : X.Ok) (L : LinkL X ctrl T) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    {g' : Nat → BitVec 64} (h : LgQ p n ctrl T G j0 v g') {m : MachineData} :
    (∀ q ∈ ([(296, 16)] : List (Nat × Nat)), Win X.c d (g' q.1) q.2) ∧
      (∀ q ∈ lg.aliases, q.1.eval (lg.envAt X.c.k g' m) = (lg.envAt X.c.k g' m).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      ∀ q ∈ [alignFactAt 13 0 16], (q.1.eval (lg.envAt X.c.k g' m)).toNat < q.2 := by
  obtain ⟨S, hv, hz⟩ := h
  have hnx := ((S.it hv).next L.shape hz).1
  have hb : (lg.envAt X.c.k g' m).base 13 = g' 296 :=
    Env.base_eq (n := 16) (show (lg.regions g')[13]? = _ from rfl)
  have hm := L.mask_ne hv
  have hsz : T.mask < 2 ^ 63 := by
    have hw := (hX.sofar.apart.2.2 _ (hX.sofar.live_of_lv (List.mem_append_left _ (L.blk hm)))).2.1
    have hw' : _ + (32 * (T.mask + 1) + T.mask + 1 + 16) ≤ 2 ^ 64 := hw
    omega
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hq
    show Win X.c d (g' 296) 16
    rw [S.next]
    exact (L.group hX hS (.inr ⟨hm, hnx⟩)).1
  · obtain rfl := List.mem_singleton.mp hq
    show g' 296 = _ + BitVec.ofInt 64 0
    rw [hb]
    exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.mp hq
    refine ProverX64V3Clmul.Execute.ExecOnce.MemDrop.align16 ?_
    rw [hb, S.next]
    have h := toNat_add_mod16 L.align (o := 16 * (G + 1)) (by omega)
    rwa [Nat.zero_add, Nat.mul_mod_right] at h

/-- **A bucket's window** at 1739. -/
theorem to_lb (hX : X.Ok) (L : LinkL X ctrl T) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    {g' : Nat → BitVec 64} (h : LbQ p n ctrl T G j0 v i g') {m : MachineData} :
    (∀ q ∈ ([(298, 4)] : List (Nat × Nat)), Win X.c d (g' q.1) q.2) ∧
      ∀ q ∈ lb.aliases, q.1.eval (lb.envAt X.c.k g' m) = (lb.envAt X.c.k g' m).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨S, B⟩ := h
  obtain ⟨-, hi, hf, -⟩ := B.facts S
  constructor
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    show Win X.c d (g' 298) 4
    rw [B.win]
    exact (L.keyAt hX hS (L.mask_ne B.lt) hi hf).2
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [Env.base_eq (env := lb.envAt X.c.k g' m) (r := 13) (n := 4) (show (lb.regions g')[13]? = _ from rfl)]
    show g' 297 = g' 298 + BitVec.ofInt 64 32
    rw [B.fin, B.win, show 32 * (i + 1) = 32 * i + 32 from rfl, ← ProverX64V3Clmul.Execute.ExecOnce.MemDrop.sub_sub_ofNat]
    exact (BitVec.sub_add_cancel _ _).symm

omit [Host] in
/-- The scan's ghosts at its start. -/
theorem ow_ghosts [Host] {E : Env} (hs : T.Shape) (hc : E.vars 314 = ctrl)
    (h321 : E.vars 321 = BitVec.ofNat 64 T.fullList.length) (hgrp : CtrlAt E 13 T (16 * 0)) :
    LSc T (OwnC p n) ctrl (gOf σOw0 E) 0 0 0 0 := by
  have e2 : gOf σOw0 E 295 = (Worker.notGrpS 13).eval E := rfl
  have e3 : gOf σOw0 E 293 = E.vars 314 := rfl
  have e4 : gOf σOw0 E 296 = BinOp.apply .add .W64 (E.vars 314) (BitVec.ofNat 64 16) := rfl
  refine ⟨Nat.zero_le _, fun h ↦ It.start h, h321, ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [e2, Nat.shiftRight_zero, Nat.shiftLeft_zero]
    exact notGrp_low16 hs (G := 0) (Nat.zero_le _) hgrp
  · rw [e3, hc]
    exact (BitVec.sub_zero ctrl).symm
  · rw [e4, hc, ProverX64V3Clmul.Trace.add_apply]
  · rw [List.take_zero] at hi
    exact absurd hi List.not_mem_nil

/-- **To the scan** (1711 to 1722). -/
theorem ow0_walk (hX : X.Ok) (L : LinkL X ctrl T) (hA : X.At ow0 nb (OwQ b n s p) g st)
    (kH : ∀ g' st', X.At lk nb (LQ b n s p fun g ↦ LSc T (OwnC p n) ctrl g 0 0 0 0) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, hO⟩ := hA.p
  obtain ⟨w1, w2⟩ := L.words hX hS
  have hb3 : (ow0.envAt X.c.k g st.data).base 3 = X.c.ma :=
    Env.base_eq (n := 768) ((base_get (B := ow0) (ws := []) (hgs.base hX) rfl (by decide)).trans rfl)
  have g314 : gOf σOw00 (ow0.envAt X.c.k g st.data) 314 = ctrl :=
    (load_of (env := ow0.envAt X.c.k g st.data) hb3 w1).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have g321 : gOf σOw00 (ow0.envAt X.c.k g st.data) 321 = BitVec.ofNat 64 T.fullList.length :=
    load_of (env := ow0.envAt X.c.k g st.data) hb3 w2
  have W := L.group hX hS (G := 0) (.inl rfl)
  rw [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl] at W
  refine At2.walkB hX.placed hA wOw0 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hb13 : ∀ m : MachineData, (ow.envAt X.c.k (gOf σOw00 (ow0.envAt X.c.k g st.data)) m).base 13 = ctrl := fun m ↦
    (Env.base_eq (n := 16) (show (ow.regions _)[13]? = _ from rfl)).trans g314
  have h1 := Px.nextRo (B := ow) (ws0 := []) (ws := [(314, 16)]) (ro := [13]) (bd := [alignFactAt 13 0 16])
    (Q' := fun g d ↦ OwQ b n s p g d ∧ g 314 = ctrl ∧ g 321 = BitVec.ofNat 64 T.fullList.length) hX hA rfl rfl rfl
    (by decide) (by decide) rfl hm hpc (by decide) ok_Ow0.1 ok_Ow0.2 (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      show Win X.c st.data.dmem (gOf σOw00 (ow0.envAt X.c.k g st.data) 314) 16
      rw [g314]
      exact W.1) (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      show gOf σOw00 (ow0.envAt X.c.k g st.data) 314 = _ + BitVec.ofInt 64 0
      rw [hb13, g314]
      exact (BitVec.add_zero _).symm) (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      refine ProverX64V3Clmul.Execute.ExecOnce.MemDrop.align16 ?_
      rw [hb13]
      exact L.align) ⟨hO, g314, g321⟩
  have hd1 : st1.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes ok_Ow0.1))
  clear hm hpc
  generalize gOf σOw00 (ow0.envAt X.c.k g st.data) = g1 at h1 hb13
  obtain ⟨-, -, -, hO1, k314, k321⟩ := h1.p
  refine At2.walkB hX.placed h1 wOw ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine kH _ st2 (Px.nextRo (B := lk) (ws0 := [(314, 16)]) (ws := []) (ro := []) (bd := []) hX h1 rfl rfl rfl
    (by decide) (by decide) rfl hm hpc (by decide) ok_Ow.1 ok_Ow.2 (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hO1, ow_ghosts L.shape k314 k321
      fun i hi ↦ ?_⟩)
  show st1.data.dmem.get? ((ow.envAt X.c.k g1 st1.data).base 13 + BitVec.ofNat 64 i) = some (T.ctrl (0 + i))
  rw [hb13, hd1]
  exact W.2 i hi

/-! ## The end of the scan -/

/-- **What the head reads at the end of the scan**: more than one segment, few cursors, the `Mem`'s words. -/
structure LkE (X : Px a2Fx) (b : BitVec 64) (s m lc ld : Nat) (nb : List Region) : Prop where
  two : 2 ≤ s
  lt : s < 2 ^ 59
  h209 : X.g0 209 = BitVec.ofNat 64 lc
  h213 : X.g0 213 = BitVec.ofNat 64 ld
  l1 : lc < 2 ^ 64
  l2 : ld < 2 ^ 64
  min : m = Nat.min lc ld
  m60 : m < 2 ^ 60
  mem : (b, 8 * (s + 1)) ∈ nb

/-- The words of the `Mem` at a template. -/
theorem mem_loads (hX : X.Ok) (M : MemL X mm hd) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ st.data.dmem)
    {C : Cut2} {Q : (Nat → BitVec 64) → DataMem → Prop} (hA : X.At C nb Q g st) {ws : List (Nat × Nat)}
    (hrs : C.rs = baseRs ++ ws) : (Sym.load 3 736 8).eval (C.envAt X.c.k g st.data) = BitVec.ofNat 64 mm.used ∧
      (Sym.load 3 8 8).eval (C.envAt X.c.k g st.data) = hd.pt.ptr ∧
      (Sym.load 3 16 8).eval (C.envAt X.c.k g st.data) = BitVec.ofNat 64 mm.pages := by
  obtain ⟨w1, w2, w3⟩ := M.words hX hS
  have hb3 : (C.envAt X.c.k g st.data).base 3 = X.c.ma :=
    Env.base_eq (n := 768) ((base_get (hA.p.1.base hX) hrs (by decide)).trans rfl)
  exact ⟨load_of hb3 w1, (load_of hb3 w2).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _), load_of hb3 w3⟩

/-- **The head** (1722). -/
theorem lk_step (hX : X.Ok) (M : MemL X mm hd) (L : LinkL X ctrl T) {m lc ld : Nat} (K : LkE X b s m lc ld nb)
    (hA : X.At lk nb (LQ b n s p fun g ↦ LSc T (OwnC p n) ctrl g G j0 v v) g st)
    (kF : NoOwn p n T → ∀ g' st', X.At fs nb (FsQ b n s p mm hd 1) g' st' ∨ X.At fs' nb (FsQ b n s p mm hd 1) g' st' →
      Eventually (step1 Host.exe) R st')
    (kB : ∀ i g' st', X.At lb nb (LQ b n s p (LbQ p n ctrl T G j0 v i)) g' st' → Eventually (step1 Host.exe) R st')
    (kG : ∀ g' st', X.At lg nb (LQ b n s p (LgQ p n ctrl T G j0 v)) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, hO, S⟩ := hA.p
  have h2 := K.two
  have hlt := K.lt
  have hle := S.le
  have hlen : T.fullList.length < 2 ^ 64 := Merge.wordAt8_lt L.items
  have hno : ∀ {q : Bool}, (SBool.cmp .ult .W64 (.var 294) (.lit 1)).eval (lk.envAt X.c.k g st.data) = q →
      (T.fullList.length - v = 0 ↔ q = true) := fun h ↦
    cond_none (show (Sym.var 294).eval (lk.envAt X.c.k g st.data) = _ from S.items) (Nat.lt_of_le_of_lt (Nat.sub_le _
        _) hlen) h
  have hlt' : (SBool.cmp .ult .W64 (.var 294) (.lit 1)).eval (lk.envAt X.c.k g st.data) = false → v < T.fullList.length :=
    fun h ↦ by
      have h' : ¬ T.fullList.length - v = 0 := fun h' ↦ absurd ((hno h).mp h') (by decide)
      omega
  -- the two refuted leaves
  have hseg : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 282) (.lit 2))
      (.lit 8))
      (.lit 18446744073709551600)) (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 282) (.lit 2)) (.lit 8))
      (.lit 18446744073709551600))) (.lit 0)).eval (lk.envAt X.c.k g st.data) = false := by
    refine (cT_eval _ (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 282) (.lit 2)) (.lit 8))
      (.lit 18446744073709551600))).trans (decide_eq_false ?_)
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 282) (BitVec.ofNat 64 2))
        (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 18446744073709551600) ≠ 0
    rw [hO.2.2.1, ProverX64V3Clmul.Trace.add_apply (BitVec.ofNat 64 (s - 1)), ← BitVec.ofNat_add, mul8_of (i := s - 1
        + 2) rfl,
      ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
    intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, show 8 * (s - 1 + 2) + 18446744073709551600 = 8 * (s - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h'
    have : 8 * (s - 1) = 0 := h'
    omega
  have eM := min_eval (E := lk.envAt X.c.k g st.data) ((hgs 209 rfl).trans K.h209) ((hgs 213 rfl).trans K.h213) K.l1
      K.l2 K.min
  have hcap := cap_ok eM K.m60
  -- a leaf to the frames' scan
  have done : (SBool.cmp .ult .W64 (.var 294) (.lit 1)).eval (lk.envAt X.c.k g st.data) = true → NoOwn p n T := fun h
      i hi hf ↦ by
    have hv : T.fullList.length ≤ v := by
      have h := (hno h).mpr rfl
      omega
    exact S.done i (by
      rw [List.take_of_length_le hv]
      exact Worker.mem_fullList hi hf)
  obtain ⟨m1, m2, m3⟩ := mem_loads hX M hS hA (ws := []) rfl
  have g299 : gOf σLk2 (lk.envAt X.c.k g st.data) 299 = b + BitVec.ofNat 64 (8 * 1) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 280) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hO.2.1, BitVec.add_comm]
  have fin : ∀ {st' : MachineState}, Match (lk.envAt X.c.k g st.data) wLk.S2 st'.data →
      ∀ σ', Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ' st'.data.dmem →
        FsQ b n s p mm hd 1 (gOf σLk2 (lk.envAt X.c.k g st.data)) st'.data.dmem ∧
        Win X.c st'.data.dmem (b + BitVec.ofNat 64 (8 * 1)) 8 := fun {st'} hm σ' hS' ↦
    ⟨⟨⟨hO.1.keep fun q hq ↦ Px.leaf_keep hX hA (ws0 := []) rfl hm (edgeOk2_writes ok_Lk.2.2.1) (by decide) K.mem hq,
        hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2⟩, g299, g299, m1, m2, m3⟩,
      (bl_win hX hS' K.mem (i := 1) (m := 1) (by decide) (by omega)).1⟩
  refine At2.walkC hX.placed hA (by decide +kernel) wLk ⟨fun _ ↦ trivial, fun hc ↦ absurd (hc.1.symm.trans hcap) (by decide),
    fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hseg) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcap) (by decide), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no cursors
    refine kF (done hc.2.2.2.1) _ st' (.inr (Px.next (B := fs') (ws0 := []) (ws := [(303, 8)]) (ro := [13]) (bd := [])
        hX hA rfl
      rfl rfl (by decide) rfl hm hpc (by decide) ok_Lk.2.2.1 ok_Lk.2.2.2.1 (by decide) (fun q hq ↦ .inl hq) (fun σ' hS' _ ↦
        ⟨Wins.ro (fun w hw ↦ ?_) (fun i hi ↦ (by decide : ∀ i < 1, 13 + i ∈ fs'.ro) i (by simpa using hi)), fun q hq ↦ ?_,
          fun q hq ↦ absurd hq List.not_mem_nil⟩) fun σ' hS' _ _ ↦ (fin hm σ' hS').1))
    · obtain rfl := List.mem_singleton.mp hw
      show Win X.c st'.data.dmem (gOf σLk2 (lk.envAt X.c.k g st.data) 299) 8
      rw [g299]
      exact (fin hm σ' hS').2
    · obtain rfl := List.mem_singleton.mp hq
      rw [Env.base_eq (env := fs'.envAt X.c.k (gOf σLk2 (lk.envAt X.c.k g st.data)) st'.data) (r := 13) (n := 8)
        (show (fs'.regions _)[13]? = _ from rfl)]
      exact (BitVec.add_zero _).symm
  · -- with cursors
    refine kF (done hc.2.2.2.1) _ st' (.inl (Px.next (B := fs) (ws0 := []) (ws := [(303, 8)]) (ro := [13]) (bd := [])
        hX hA rfl
      rfl rfl (by decide) rfl hm hpc (σs := σLk2) (by decide) ok_Lk.2.2.2.2.1 ok_Lk.2.2.2.2.2.1 (by decide) (fun q hq
          ↦ .inl hq)
      (fun σ' hS' _ ↦ ⟨Wins.ro (fun w hw ↦ ?_) (fun i hi ↦ (by decide : ∀ i < 1, 13 + i ∈ fs.ro) i (by simpa using hi)),
        fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩) fun σ' hS' _ _ ↦ (fin hm σ' hS').1))
    · obtain rfl := List.mem_singleton.mp hw
      show Win X.c st'.data.dmem (gOf σLk2 (lk.envAt X.c.k g st.data) 299) 8
      rw [g299]
      exact (fin hm σ' hS').2
    · obtain rfl := List.mem_singleton.mp hq
      rw [Env.base_eq (env := fs.envAt X.c.k (gOf σLk2 (lk.envAt X.c.k g st.data)) st'.data) (r := 13) (n := 8)
        (show (fs.regions _)[13]? = _ from rfl)]
      exact (BitVec.add_zero _).symm
  · -- a bucket
    have hv := hlt' hc.2.1
    have hnz : (g 295).toNat % 2 ^ 16 ≠ 0 := (cond_ne16 hc.1).mpr rfl
    have S1 : LSc T (OwnC p n) ctrl (gOf σLk4 (lk.envAt X.c.k g st.data)) G j0 v (v + 1) :=
      S.take hv (Merge.sub_apply64 _ _) rfl rfl rfl
    have hQ : LbQ p n ctrl T G j0 v _ (gOf σLk4 (lk.envAt X.c.k g st.data)) := ⟨S1, LBk.mk' S1 hv hnz rfl rfl⟩
    exact kB _ _ st' (Px.nextRo (B := lb) (ws0 := []) (ws := [(298, 4)]) (ro := [13]) (bd := []) hX hA rfl rfl rfl
      (by decide) (by decide) rfl hm hpc (by decide) ok_Lk.2.2.2.2.2.2.1 ok_Lk.2.2.2.2.2.2.2.1 (to_lb hX L hS hQ (m :=
          st'.data)).1
      (to_lb hX L hS hQ).2 (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hO, hQ⟩)
  · -- none in this group
    have hv := hlt' hc.2.1
    have hz : fullBits T G >>> j0 <<< j0 = 0 := by
      rw [← S.mask]
      by_contra h
      exact absurd ((cond_ne16 hc.1).mp h) (by decide)
    have hQ : LgQ p n ctrl T G j0 v (gOf σLk5 (lk.envAt X.c.k g st.data)) :=
      ⟨S.take hv (Merge.sub_apply64 _ _) rfl rfl rfl, hv, hz⟩
    exact kG _ st' (Px.nextRo (B := lg) (ws0 := []) (ws := [(296, 16)]) (ro := [13]) (bd := [alignFactAt 13 0 16]) hX hA rfl
      rfl rfl (by decide) (by decide) rfl hm hpc (by decide) ok_Lk.2.2.2.2.2.2.2.2.1 ok_Lk.2.2.2.2.2.2.2.2.2
      (to_lg hX L hS hQ (m := st'.data)).1 (to_lg hX L hS hQ).2.1 (to_lg hX L hS hQ).2.2 ⟨hO, hQ⟩)

/-- **The next group** (1727 to itself or 1739). -/
theorem lg_step (hX : X.Ok) (L : LinkL X ctrl T) (hA : X.At lg nb (LQ b n s p (LgQ p n ctrl T G j0 v)) g st)
    (kB : ∀ i g' st', X.At lb nb (LQ b n s p (LbQ p n ctrl T (G + 1) 0 v i)) g' st' → Eventually (step1 Host.exe) R st')
    (kG : ∀ g' st', X.At lg nb (LQ b n s p (LgQ p n ctrl T (G + 1) 0 v)) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, hO, S, hv, hz⟩ := hA.p
  obtain ⟨hnx, -⟩ := (S.it hv).next L.shape hz
  have hb13 : (lg.envAt X.c.k g st.data).base 13 = g 296 :=
    Env.base_eq (n := 16) (show (lg.regions g)[13]? = _ from rfl)
  have hgrp : CtrlAt (lg.envAt X.c.k g st.data) 13 T (16 * (G + 1)) := fun i hi ↦ by
    show st.data.dmem.get? ((lg.envAt X.c.k g st.data).base 13 + BitVec.ofNat 64 i) = _
    rw [hb13, S.next]
    exact (L.group hX hS (.inr ⟨L.mask_ne hv, hnx⟩)).2 i hi
  have hlow := mergeGrp_low16 L.shape (G := G + 1) (by omega) hgrp
  have S1 : ∀ {g' : Nat → BitVec 64}, g' 294 = g 294 → g' 295 = (Worker.mergeGrpS 13).eval (lg.envAt X.c.k g st.data) →
      g' 293 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551104) (g 293) →
      g' 296 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 296) →
      LSc T (OwnC p n) ctrl g' (G + 1) 0 v (v + 1) := fun e1 e2 e3 e4 ↦
    S.nextGroup L.shape hv hz e1 (by rw [e2]; exact hlow) e3 e4
  refine At2.walkB hX.placed hA wLg ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz1 : fullBits T (G + 1) >>> 0 <<< 0 = 0 := by
      rw [Nat.shiftRight_zero, Nat.shiftLeft_zero, ← hlow]
      exact (cond_merge16 (X := Worker.grpMaskS 13) hc.1).mpr rfl
    have hQ : LgQ p n ctrl T (G + 1) 0 v (gOf σLg0 (lg.envAt X.c.k g st.data)) := ⟨S1 rfl rfl rfl rfl, hv, hz1⟩
    exact kG _ st' (Px.nextRo (B := lg) (ws0 := [(296, 16)]) (ws := [(296, 16)]) (ro := [13]) (bd := [alignFactAt 13 0
        16]) hX
      hA rfl rfl rfl (by decide) (by decide) rfl hm hpc (by decide) ok_Lg.1 ok_Lg.2.1 (to_lg hX L hS hQ (m := st'.data)).1
      (to_lg hX L hS hQ).2.1 (to_lg hX L hS hQ).2.2 ⟨hO, hQ⟩)
  · have hnz : (gOf σLg1 (lg.envAt X.c.k g st.data) 295).toNat % 2 ^ 16 ≠ 0 := fun h ↦
      absurd ((cond_merge16 (X := Worker.grpMaskS 13) hc.1).mp h) (by decide)
    have S2 : LSc T (OwnC p n) ctrl (gOf σLg1 (lg.envAt X.c.k g st.data)) (G + 1) 0 v (v + 1) := S1 rfl rfl rfl rfl
    have hQ : LbQ p n ctrl T (G + 1) 0 v _ (gOf σLg1 (lg.envAt X.c.k g st.data)) := ⟨S2, LBk.mk' S2 hv hnz rfl rfl⟩
    exact kB _ _ st' (Px.nextRo (B := lb) (ws0 := [(296, 16)]) (ws := [(298, 4)]) (ro := [13]) (bd := []) hX hA rfl rfl rfl
      (by decide) (by decide) rfl hm hpc (by decide) ok_Lg.2.2.1 ok_Lg.2.2.2 (to_lb hX L hS hQ (m := st'.data)).1
      (to_lb hX L hS hQ).2 (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hO, hQ⟩)

/-- **A bucket's key** (1739) against the two own ranges. -/
theorem lb_step (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (L : LinkL X ctrl T) (E32 : End32 p n)
    (hA : X.At lb [(b, 8 * (s + 1))] (LQ b n s p (LbQ p n ctrl T G j0 v i)) g st)
    (kP : ¬ NoOwn p n T → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kS : ∀ j1 g' st', X.At lk [(b, 8 * (s + 1))] (LQ b n s p fun g ↦ LSc T (OwnC p n) ctrl g G j1 (v + 1) (v + 1)) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, hO, S, B⟩ := hA.p
  obtain ⟨-, hi, hf, -⟩ := B.facts S
  obtain ⟨hk, -⟩ := L.keyAt hX hS (L.mask_ne B.lt) hi hf
  have hk32 : T.key i < 2 ^ 32 := Merge.wordAt4_lt hk
  have hb13 : (lb.envAt X.c.k g st.data).base 13 = g 298 :=
    Env.base_eq (n := 4) (show (lb.regions g)[13]? = _ from rfl)
  have ek : (Sym.load 13 0 4).eval (lb.envAt X.c.k g st.data) = BitVec.ofNat 64 (T.key i) := by
    refine load_of hb13 ?_
    rw [show g 298 + BitVec.ofNat 64 0 = g 298 from BitVec.add_zero _, B.win]
    exact hk
  have hlw : ProverAsm.Model.Segments.low < 2 ^ 32 := by decide
  have b1 : max (p.start 5).fp low < 2 ^ 32 := max_lt E32.f5 hlw
  have b2 : max (p.start (n - 1)).fp low < 2 ^ 32 := max_lt E32.fn hlw
  have b3 : max (p.start 5).nextFree low < 2 ^ 32 := max_lt E32.h5 hlw
  have b4 : max (p.start (n - 1)).nextFree low < 2 ^ 32 := max_lt E32.hn hlw
  obtain ⟨e1, e2⟩ := half_eval (E := lb.envAt X.c.k g st.data) (j := 291) hO.2.2.2.1 b1 b2
  obtain ⟨e3, e4⟩ := half_eval (E := lb.envAt X.c.k g st.data) (j := 292) hO.2.2.2.2 b3 b4
  have c1 := gt32_eval e1 ek b1 hk32
  have c2 := lt32_eval ek e2 hk32 b2
  have c3 := gt32_eval e3 ek b3 hk32
  have c4 := lt32_eval ek e4 hk32 b4
  have c4' : (SBool.not (.cmp .ult .W32 (.load 13 0 4) (.un (.bytes 4 4) .W64 (.var 292)))).eval (lb.envAt X.c.k g st.data) =
      !decide (T.key i < max (p.start (n - 1)).nextFree low) := by
    show (!SBool.eval _ _) = _
    rw [c4]
  have go : ∀ {U : SState} {st' : MachineState}, ¬ OwnC p n (T.key i) → Match (lb.envAt X.c.k g st.data) U st'.data →
      st'.pc = Host.addrOf (X.c.k + 1722) → edgeOk2 σLb0 lb lk 13 U [] = true → Eventually (step1 Host.exe) R st' :=
    fun hno hm hpc hok ↦ kS _ _ _ (Px.nextRo (B := lk) (ws0 := [(298, 4)]) (ws := []) (ro := []) (bd := []) hX hA rfl rfl rfl
      (by decide) (by decide) rfl hm hpc (by decide) hok ok_Lb.2.1 (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hO, S.pass B hno rfl rfl rfl rfl⟩)
  have fail : ∀ {U : SState} {st' : MachineState}, OwnC p n (T.key i) → Match (lb.envAt X.c.k g st.data) U st'.data →
      st'.pc = Host.addrOf (X.c.k + 1541) → edgeOk2 σLb2 lb d184 13 U [] = true → Eventually (step1 Host.exe) R st' :=
    fun hyes hm hpc hok ↦ d184_walk hX hfree (B := (b, 8 * (s + 1))) (Px.next0 (B := d184) (ws0 := [(298, 4)]) (bd :=
        []) hX hA
      rfl rfl rfl rfl rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc (by decide) hok ok_Lb.2.2.2.2.2.1
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ hO.2.1)
      (kP fun h ↦ h i hi hf hyes)
  unfold OwnC inR at go fail
  refine At2.walkB hX.placed hA wLb ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h1 := of_decide_eq_true (c3.symm.trans hc.1)
    have h2 := of_decide_eq_true (c1.symm.trans hc.2.1)
    exact go (by omega) hm hpc ok_Lb.1
  · have h1 := c4'.symm.trans hc.1
    have h2 := of_decide_eq_true (c1.symm.trans hc.2.2.1)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact go (by omega) hm hpc ok_Lb.2.2.1
  · have h1 := c4'.symm.trans hc.1
    have h2 := of_decide_eq_false (c3.symm.trans hc.2.1)
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    exact fail (.inr (by omega)) hm hpc ok_Lb.2.2.2.2.1
  · have h1 := of_decide_eq_true (c2.symm.trans hc.1)
    have h2 := of_decide_eq_false (c1.symm.trans hc.2.1)
    exact fail (.inl (by omega)) hm hpc ok_Lb.2.2.2.2.2.2.1
  · have h1 := of_decide_eq_true (c3.symm.trans hc.1)
    have h2 := of_decide_eq_false (c2.symm.trans hc.2.1)
    exact go (by omega) hm hpc ok_Lb.2.2.2.2.2.2.2.2.1
  · have h1 := c4'.symm.trans hc.1
    have h2 := of_decide_eq_false (c2.symm.trans hc.2.2.1)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact go (by omega) hm hpc ok_Lb.2.2.2.2.2.2.2.2.2.2.1
  · have h1 := c4'.symm.trans hc.1
    have h2 := of_decide_eq_false (c3.symm.trans hc.2.1)
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    exact fail (.inr (by omega)) hm hpc ok_Lb.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## The loops -/

/-- Past the groups without a full bucket. -/
theorem lgroups_walk (hX : X.Ok) (L : LinkL X ctrl T)
    (kB : ∀ G i j0 g' st', X.At lb nb (LQ b n s p (LbQ p n ctrl T G j0 v i)) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (N G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), T.mask < 16 * G + N →
      X.At lg nb (LQ b n s p (LgQ p n ctrl T G j0 v)) g st → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro G j0 g st hN hA
    obtain ⟨-, -, -, -, S, hv, hz⟩ := hA.p
    have h := ((S.it hv).next L.shape hz).1
    omega
  | succ N ih =>
    intro G j0 g st hN hA
    exact lg_step hX L hA (fun i g' st' h ↦ kB (G + 1) i 0 g' st' h) fun g' st' h ↦ ih (G + 1) 0 g' st' (by omega) h

/-- **The scan of the links' keys** (1711) to the frames' scan, or to 1545 with a key in the own ranges. -/
theorem links_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (M : MemL X mm hd) (L : LinkL X ctrl T)
    (E32 : End32 p n) {m lc ld : Nat} (K : LkE X b s m lc ld [(b, 8 * (s + 1))])
    (hA : X.At ow0 [(b, 8 * (s + 1))] (OwQ b n s p) g st)
    (kP : ¬ NoOwn p n T → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kF : NoOwn p n T → ∀ g' st', X.At fs [(b, 8 * (s + 1))] (FsQ b n s p mm hd 1) g' st' ∨
      X.At fs' [(b, 8 * (s + 1))] (FsQ b n s p mm hd 1) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have key : ∀ (N v G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), T.fullList.length ≤ v + N →
      X.At lk [(b, 8 * (s + 1))] (LQ b n s p fun g ↦ LSc T (OwnC p n) ctrl g G j0 v v) g st →
      Eventually (step1 Host.exe) R st := by
    intro N
    induction N with
    | zero =>
      intro v G j0 g st hN hA
      refine lk_step hX M L K hA kF (fun _ _ _ h ↦ ?_) fun _ _ h ↦ ?_
      · obtain ⟨-, -, -, -, -, B⟩ := h.p
        exact absurd B.lt (by omega)
      · obtain ⟨-, -, -, -, -, hv, -⟩ := h.p
        omega
    | succ N ih =>
      intro v G j0 g st hN hA
      have kB : ∀ G i j0 g' st', X.At lb [(b, 8 * (s + 1))] (LQ b n s p (LbQ p n ctrl T G j0 v i)) g' st' →
          Eventually (step1 Host.exe) R st' := fun G i j0 g' st' h ↦
        lb_step hX hfree L E32 h kP fun j1 g2 st2 h2 ↦ ih (v + 1) G j1 g2 st2 (by omega) h2
      exact lk_step hX M L K hA kF (fun i g' st' h ↦ kB G i j0 g' st' h) fun g' st' h ↦
        lgroups_walk hX L kB (T.mask + 1) G j0 g' st' (by omega) h
  exact ow0_walk hX L hA fun g' st' h ↦ key T.fullList.length 0 0 0 g' st' (by omega) h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
