module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Setup
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Model
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Run
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): the cell and `heap_base`

- `aSym_eval`, `cellC_eval`, `bytes_eval`, `hbLo_eval`, `runC_eval`: the numbers the code tests;
- `oom_err`: `a ≥ MAX_CELLS`: `ExecError::new` from the entry, then the error exit 10079;
- `hb_at`: `a < MAX_CELLS`, from the entry to the call of `heap_base` (599) with `PA`;
- `hb_call`: the call (`HeapBaseSpec`, through `PutKit.stepped_callW`), back at 606 with `PHb`:
  the machine stepped from the entry as `heapBaseS` says, its result at `2672(%rsp)`;
- `hb_err`: `heap_base`'s fault: `ExecError::new` of it, then the error exit 9580;
- `hb_ok`: `heap_base`'s `Ok`, at 608 with `PHbOk`; `run_err`: `hb + lo + len > MAX_CELLS`,
  `ExecError::new`, then the error exit 9593; `chk_at`: else the pop's `chk` (626) with `PC`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run heapBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open FrameAddress (Out NoH frameBytes outOfMemoryTag niche_ne toNat_ofNat_lt ult_ofNat frame_sub
  frame_byte RcIns rc_frame edgeOk2_lim)
open CellAddress (ErrIn errIn_of)
open WitnessStack (Gh GhR GhP P0 PC ghK blk rsH3 regions_gh3 regions_ghx base_gh rs_mapped
  lim_frame step_same cut_rsp tagT_eval wordOf_add4 frame_not_own0 PopCode)

@[expose] public section

/-- **At the call of `heap_base`**: the entry's ghosts, memory as at the entry, the cell within
`MAX_CELLS`. -/
def PA [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (ptr lo len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhH c r sp ptr lo len g ∧ (∀ p, d.dmem.get? p = c.m0.dmem.get? p) ∧ d.df = false ∧
    c.fp + ptr < maxCells

/-- **Back from `heap_base`**: the entry's ghosts, the cell within `MAX_CELLS`; the machine stepped
from the entry to `s1` (the handler's writes); `heapBaseS`'s `Ok (hb, s1)` with its result
(`u32::MAX`, `hb`) at `2672(%rsp)`, or a fault, `s1`'s rows the entry's, the fault's tag `2` or `3`
at `2672(%rsp)`. -/
def PHb [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (ptr lo len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhH c r sp ptr lo len g ∧ d.df = false ∧ c.fp + ptr < maxCells ∧
    ∃ σ1 h1 s1 tb1, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1
      h1 s1 tb1 c.m0 d ∧
      match heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s with
      | .ok (hb, s') => s1 = s' ∧ WordAt d.dmem (c.R + BitVec.ofNat 64 2672) 4 (2 ^ 32 - 1) ∧
          WordAt d.dmem (c.R + BitVec.ofNat 64 2672 + 4#64) 4 hb
      | .error _ => s1.seg.rows = c.s.seg.rows ∧
          ∃ t, WordAt d.dmem (c.R + BitVec.ofNat 64 2672) 4 t ∧ (t = 2 ∨ t = 3)

/-- **At `heap_base`'s `Ok`**: the entry's ghosts, the cell within `MAX_CELLS`; `heapBaseS`'s
`Ok (hb, s1)`, ghost 48 its result's first 8 bytes (`u32::MAX`, `hb`); the machine stepped from
the entry to `s1`. -/
def PHbOk [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (ptr lo len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhH c r sp ptr lo len g ∧ d.df = false ∧ c.fp + ptr < maxCells ∧
    ∃ hb s1, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) ∧ hb < 2 ^ 32 ∧
      (g 48).toNat = 2 ^ 32 - 1 + 2 ^ 32 * hb ∧
      ∃ σ1 h1 tb1, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1
        h1 s1 tb1 c.m0 d

end

public section

variable [Host] {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {ptr lo len : Nat}

/-! ## The numbers -/

omit [Host] in
/-- A `u32` as its low four bytes. -/
theorem bytes04 {x : Nat} (hx : x < 2 ^ 32) : Sym.bytesOf (BitVec.ofNat 64 x) 0 4 = BitVec.ofNat 64 x := by
  unfold Sym.bytesOf
  rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (show x < 2 ^ (8 * 4) by omega)]

omit [Host] in
/-- **The cell `a = fp + ptr`**, both `u32`s. -/
theorem aSym_eval [Kraken.Labels] {env : Env} {fp a : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 a)
    (hfp : fp < 2 ^ 32) (ha : a < 2 ^ 32) : aSym.eval env = BitVec.ofNat 64 (fp + a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [aSym, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h30, h33, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, bytes04 ha]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

omit [Host] in
/-- **The test `a < MAX_CELLS`.** -/
theorem cellC_eval [Kraken.Labels] {env : Env} {fp a : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 a)
    (hfp : fp < 2 ^ 32) (ha : a < 2 ^ 32) : cellC.eval env = decide (fp + a < maxCells) := by
  show CmpOp.apply .ult .W64 (aSym.eval env) (BitVec.ofNat 64 268435456) = _
  rw [aSym_eval h30 h33 hfp ha, ult_ofNat (by omega) (by decide)]
  rfl

omit [Host] in
/-- **The run's base `hb + lo`**: ghost 48 `u32::MAX` then `hb`, `lo` a `u32`. -/
theorem hbLo_eval [Kraken.Labels] {env : Env} {hb l : Nat}
    (h48 : (env.vars 48).toNat = 2 ^ 32 - 1 + 2 ^ 32 * hb) (h34 : env.vars 34 = BitVec.ofNat 64 l)
    (hl : l < 2 ^ 32) : hbLoSym.eval env = BitVec.ofNat 64 (hb + l) := by
  have e : Sym.bytesOf (env.vars 48) 4 4 = BitVec.ofNat 64 hb := by
    unfold Sym.bytesOf
    rw [h48, show (2 : Nat) ^ (8 * 4) = 2 ^ 32 from rfl]
    congr 1
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [hbLoSym, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h34, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, bytes04 hl, e]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

omit [Host] in
/-- **The test `hb + lo + len ≤ MAX_CELLS`** (`< MAX_CELLS + 1`). -/
theorem runC_eval [Kraken.Labels] {env : Env} {hb l n : Nat}
    (h48 : (env.vars 48).toNat = 2 ^ 32 - 1 + 2 ^ 32 * hb) (h34 : env.vars 34 = BitVec.ofNat 64 l)
    (h36 : env.vars 36 = BitVec.ofNat 64 n) (hl : l < 2 ^ 32)
    (hn : n < 2 ^ 32) : runC.eval env = decide (hb + l + n ≤ maxCells) := by
  have e : (Sym.bin .add .W64 hbLoSym (.un (.bytes 0 4) .W64 (.var 36))).eval env =
      BitVec.ofNat 64 (hb + l + n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add]
    rw [show hbLoSym.eval env = _ from hbLo_eval h48 h34 hl, h36, bytes04 hn,
      toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  show CmpOp.apply .ult .W64 (Sym.eval env (.bin .add .W64 hbLoSym (.un (.bytes 0 4) .W64 (.var 36))))
    (BitVec.ofNat 64 268435457) = _
  rw [e, ult_ofNat (by omega) (by decide)]
  unfold maxCells
  simp only [decide_eq_decide]
  omega

/-- **`heap_base`'s result at `hbRet`**, ghost 48: its tag `t` and its base `hb`. -/
theorem hb_word {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH hbRet P g st) (hg : GhR c sp g) {t hb : Nat}
    (ht : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2672) 4 t)
    (hhb : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2672 + 4#64) 4 hb) :
    (g 48).toNat = t + 2 ^ 32 * hb := by
  have hw := PutKit.cut_word hA (r := 0) (off := 2680) (n := 8) (v := .var 48)
    (by simp [hbRet, WitnessStack.mkCutD, wordsH, hbWord]) (x := (g 48).toNat) rfl (g 48).isLt
  have e : c.R - 8#64 + BitVec.ofNat 64 2680 = c.R + BitVec.ofNat 64 2672 :=
    FrameAddress.sub8_add _ _ (by decide)
  rw [(base_gh (k := k) (B := hbRet) rfl hg).1, e] at hw
  have hs := wordOf_add4 st.data.dmem (c.R + BitVec.ofNat 64 2672) 4 4
  rw [show (4 + 4 : Nat) = 8 from rfl, hw.2, ht.2, show BitVec.ofNat 64 4 = 4#64 from rfl,
    hhb.2] at hs
  exact hs

/-- The ghosts after `heap_base` beside its result are the cut's. -/
theorem gC_hb {E : Env} {d : MachineData} {j : Nat} (h48 : j ≠ 48) :
    gC [] [] resHb E d j = E.vars j := by
  have e48 : (48 == j) = false := beq_false_of_ne fun h ↦ h48 h.symm
  simp only [gC, List.find?_nil, resHb, List.find?_cons, e48]
  rfl

theorem GhH.hb {g : Nat → BitVec 64} (hg : GhH c r sp ptr lo len g) {B : Cut2}
    {d d' : MachineData} : GhH c r sp ptr lo len (gC [] [] resHb (B.envAt k g d) d') :=
  ⟨hg.1.of_eq fun j hj ↦ gC_hb (by rintro rfl; simp [ghK] at hj),
    (gC_hb (by decide)).trans hg.2⟩

/-! ## A frame range as a call's result -/

/-- **A frame range is apart from what the frame is apart from.** -/
theorem apart_sub (H : HFrame c) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ 2800) {x : BitVec 64}
    {m : Nat} (h : Apart (frameReg c.R).1 (frameReg c.R).2 x m) :
    Apart (c.R + BitVec.ofNat 64 o) n x m := by
  obtain ⟨-, he, -⟩ := frame_sub H (j := o + 8) (n := n) (by omega)
    (by simp only [frameRegBytes]; omega) hn
  rw [Nat.add_sub_cancel] at he
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hR8 : (frameReg c.R).1.toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold Apart at h ⊢
  rw [he]
  rw [hR8] at h
  simp only [frameReg, frameRegBytes] at h
  omega

/-- **`heap_base`'s result at `2672(%rsp)`, a call's `SegOutOk`**, the machine on the segment at
the call (`FrameOk`), RSP `R - 8`. -/
theorem hb_outOk (H : HFrame c) {σ2 : RtState} {h2 : SegHdrs} {tb2 : Option GPowHdr}
    {W : BitVec 64 → Prop} {d1 : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ2 h2 c.s tb2
      c.m0 d1) (hr1 : rspOf d1 = c.R - 8#64) :
    SegOutOk σ2 d1 c.S c.sa c.ga c.pgt c.n c.pg h2 c.gh c.s.mem.g tb2
      (c.R + BitVec.ofNat 64 2672) faultBytes := by
  have F := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  obtain ⟨hnwO, hO, inO⟩ := frame_sub H (j := 2680) (n := faultBytes) (by decide) (by decide)
    (by decide)
  rw [show 2680 - 8 = 2672 from rfl] at hnwO hO inO
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hk : Kept c.m0.dmem d1.dmem := hs.frame.1
  refine ⟨⟨fun i hi ↦ hk _ (frame_byte H (inO _ (inRange_off0 hi))).1, hnwO,
      fun p ⟨x, hx, hin⟩ ho ↦ ?_, fun l hl i hi hin ↦ H.frame.got l hl i hi (inO _ hin), ?_⟩,
    fun x hx ↦ apart_sub H (by decide) (by decide) (F.seg x hx),
    fun x hx ↦ ?_, fun e he ↦ apart_sub H (by decide) (by decide) (F.empty e he)⟩
  · rw [List.mem_singleton.1 hx] at hin
    exact frame_not_own0 H hs (inO p hin) ho
  · have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
    rw [hr1]
    unfold Apart
    right
    rw [e2, hO]
    omega
  · rw [List.mem_singleton.1 hx]
    have hT := F.table _ (List.mem_singleton_self _)
    exact ⟨apart_sub H (o := 2672) (n := faultBytes) (by decide) (by decide) hT.1,
      fun hb e b hb' ↦ apart_sub H (o := 2672) (n := faultBytes) (by decide) (by decide)
        (hT.2 hb e b hb')⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
