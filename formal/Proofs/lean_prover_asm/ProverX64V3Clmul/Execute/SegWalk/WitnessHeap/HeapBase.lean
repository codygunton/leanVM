module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Setup
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Model
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Run
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): the cell and `heap_base`

- `aSym_eval`, `cellC_eval`, `bytes_eval`, `hbLo_eval`, `runC_eval`: the numbers the code tests;
- `oom_err`: `a ≥ MAX_CELLS`: `ExecError::new` from the entry, then the error exit 10079;
- `hb_at`: `a < MAX_CELLS`, from the entry to the call of `heap_base` (599) with `PA`;
- `hb_call`: the call (`HeapBaseE ρ`, through `PutKit.stepped_callW`), back at 606 with `PHb`:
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
open WitnessStack (Gh GhR GhP P0 PC ghK blk rsH3 regions_gh3 regions_ghx base_gh rs_mapped
  lim_frame step_same cut_rsp tagT_eval wordOf_add4 frame_not_own0 PopCode WOn)

@[expose] public section

/-- **At the call of `heap_base`**: the entry's ghosts, memory as at the entry, the cell within
`MAX_CELLS`. -/
def PA [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (ptr lo len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhH c r sp ptr lo len g ∧ (∀ p, d.dmem.get? p = c.m0.dmem.get? p) ∧ d.df = false ∧
    c.fp + ptr < maxCells

/-- **Back from `heap_base`**: the entry's ghosts, the cell within `MAX_CELLS`; the machine stepped
from the entry to `s1` (the handler's writes); `heapBaseS`'s `Ok (hb, s1)` with its result
(`u32::MAX`, `hb`) at `2672(%rsp)`, or a fault, `s1`'s rows and own ranges the entry's, the fault's
tag `2` or `3` at `2672(%rsp)`. -/
def PHb [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (ptr lo len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhH c r sp ptr lo len g ∧ d.df = false ∧ c.fp + ptr < maxCells ∧
    ∃ σ1 h1 s1 tb1, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1
      h1 s1 tb1 c.m0 d ∧
      match heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s with
      | .ok (hb, s') => s1 = s' ∧ WordAt d.dmem (c.R + BitVec.ofNat 64 2672) 4 (2 ^ 32 - 1) ∧
          WordAt d.dmem (c.R + BitVec.ofNat 64 2672 + 4#64) 4 hb
      | .error _ => (s1.seg.rows = c.s.seg.rows ∧ s1.seg.own = c.s.seg.own) ∧
          ∃ t, WordAt d.dmem (c.R + BitVec.ofNat 64 2672) 4 t ∧ (t = 2 ∨ t = 3)

/-- **`HeapBaseE ρ`'s postcondition** at a machine on the segment `c.s`, its runtime at `σ2`, its
tables `h2`, `TABLE` `tb2`. -/
def HbQ [Kraken.Labels] (c : HCtx) (σ2 : RtState) (h2 : SegHdrs) (tb2 : Option GPowHdr)
    (m m' : MachineData) : Prop :=
  let post (s' : SegMem GPow) (ret : MachineData → Prop) :=
    SegCallPost c.rt c.S σ2 (reg m .rsi) h2 c.s c.pg c.pgt c.ga c.n c.gh tb2 s'
      (InRange (reg m .rdi) faultBytes) (fun _ ↦ ret) m m'
  match heapBaseS (M := SegMem GPow) (u32Arg m .rdx) c.s with
  | .ok (b, s') => post s' fun m' ↦
      WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (reg m .rdi + 4#64) 4 b
  | .error _ => ∃ s', s'.seg.rows = c.s.seg.rows ∧ s'.seg.own = c.s.seg.own ∧
      post s' fun m' ↦ ∃ t, WordAt m'.dmem (reg m .rdi) 4 t ∧ (t = 2 ∨ t = 3)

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

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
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
      c.m0 d1) (hr1 : rspOf d1 = c.R - 8#64) (hk : Kept c.m0.dmem d1.dmem) :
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

/-! ## The return slot -/

/-- **A walk's write of the return slot** (`WitnessStack.limRet`) is in the 8 bytes at `R - 8`. -/
theorem limRet_slot (H : HFrame c) {B : Cut2} {ex : List (Nat × Nat)} (hrs : B.rs = rsH3 ++ ex)
    {g : Nat → BitVec 64} (hg : GhR c sp g) {d : MachineData} {p : BitVec 64}
    (h : InLim (B.envAt k g d) WitnessStack.limRet p) : InRange (c.R - 8#64) 8 p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [WitnessStack.limRet, List.mem_singleton] at hq
  subst hq
  rw [regions_ghx hrs hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  dsimp only at h1 h2
  have hnw : NoWrap (c.R - 8#64) 8 := by
    have h2808 : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
    unfold NoWrap at h2808 ⊢
    omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- **The bytes at `o(%rsp)` are not the return slot.** -/
theorem not_slot (H : HFrame c) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 o) n p) (hq : InRange (c.R - 8#64) 8 p) : False := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  obtain ⟨hnwO, hO, -⟩ := frame_sub H (j := o + 8) (n := n) (by omega)
    (by simp only [frameRegBytes]; omega) hn
  rw [Nat.add_sub_cancel] at hnwO hO
  have hnw : NoWrap (c.R - 8#64) 8 := by
    have h2808 : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
    unfold NoWrap at h2808 ⊢
    omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnwO, hO] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hq
  omega

/-! ## `a ≥ MAX_CELLS` -/

/-- **The error exit 10079** from the cut after the cell's `ExecError::new`. -/
theorem oom_exit (hp : WOn ρ k c rd sp) (H : WitnessPre c rd r sp es) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr0
      (PErr c c.s outOfMemoryTag (GhH c r sp ptr lo len)) g st) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 10079) ∧
      ErrOut c (fw c) WitnessStack.kept c.s (CellAddress.ErrIn c .rax .rdx outOfMemoryTag) st'.data) st := by
  obtain ⟨hg, -, hcap, -⟩ := hA.p
  refine hp.walk hA (hp.cut3 hg.1.toGhR rfl rfl _) wAfterErr0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hg' : GhH c r sp ptr lo len (gOf [] (afterErr0.envAt k g st.data)) := hg.over (by decide)
    obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitOom) (d := st'.data) H rfl (Or.inl rfl) rfl
      hg'.1.toGhR
    obtain ⟨hB, hE⟩ := err_out (E := exitOom) (p := 3) (kept := WitnessStack.kept) H.toHFrame hA
      hm hpc ok_oomExit.1 ok_oomExit.2 (by decide) rfl (fun _ h ↦ by cases h) hg' h0 rfl
      (fun x hx ↦ by simp only [WitnessStack.kept, List.mem_singleton] at hx; subst hx; rfl) hd
    have hR := errIn_of (ra := .rax) (rb := .rdx) hB h0 (by decide) (by decide) rfl rfl
    exact .done _ ⟨hpc, ErrOut.of_body hE.toHandlerEnd (ErrBodyS.res hE.err
      fun _ h ↦ ⟨h, hR.1, hR.2⟩)⟩
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
        (afterErr0.envAt k g st.data) = false := hc.1
    rw [niche_ne (env := afterErr0.envAt k g st.data) hcap] at h0
    exact absurd h0 (by decide)

/-- **`a ≥ MAX_CELLS`**: the call of `ExecError::new` from the entry, then the error exit 10079,
or a stop entry in the call. -/
theorem oom_err (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q ptr lo len) {st1 : MachineState}
    (hm : Match (entry.envAt k (gE c r sp ptr lo len) c.m0) wEntry.S1 st1.data)
    (hpc : Stop.Ok (entry.envAt k (gE c r sp ptr lo len) c.m0) k st1
      (.call execErrorNewLabel 594)) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 10079) ∧
      ErrOut c (fw c) WitnessStack.kept c.s (CellAddress.ErrIn c .rax .rdx outOfMemoryTag) st.data) ∨
      ρ.Stp st) st1 := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (ptr := ptr) (lo := lo) (len := len) H.toHandlerPre
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_entryErr
  refine (err_call hp.ok hp.full hp.hin (tag := 6) (B := afterErr0) (Q := GhH c r sp ptr lo len) hE H.toPieceCore hA
    rfl (by rw [regions_gh3 rfl hg.1.toGhR]; rfl) (rs_mapped H rfl (Or.inl rfl) hg.1.toGhR)
    (CellAddress.step_refl H.toHandlerPre fun _ ↦ rfl) rfl H.rsp H.on.df
    hm hpc rfl hok hlim (lim_frame H rfl hg.1.toGhR (by decide)) hcov hrsp hrdi hrcx
    ((hm.regs .rsi _ hrsi).trans hg.1.prog) htag rfl (by decide) (by decide) (by decide) rfl
    (fun _ q hq ↦ by cases hq) (fun _ ↦ hg.err)).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (oom_exit hp H h2).monoR fun _ h ↦ .inl h
  · exact .done _ (.inr h2)

/-! ## `heap_base` -/

/-- **From the entry to `heap_base`'s call** (599), `a < MAX_CELLS`: the machine as at the
entry. -/
theorem hb_at (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q ptr lo len)
    {st' : MachineState}
    (hm : Match (entry.envAt k (gE c r sp ptr lo len) c.m0) wEntry.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 599))
    (hc : cellC.eval (entry.envAt k (gE c r sp ptr lo len) c.m0) = true) :
    At2 k c.m0 8 (Out c) NoH hbCall (PA c r sp ptr lo len)
      (gOf [] (entry.envAt k (gE c r sp ptr lo len) c.m0)) st' := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (ptr := ptr) (lo := lo) (len := len) H.toHandlerPre
  obtain ⟨hfp, hpt, -, -⟩ := nums H hh
  rw [cellC_eval hg.1.fp hg.1.bs hfp hpt] at hc
  have hsame : ∀ q, st'.data.dmem.get? q = c.m0.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim ok_entryHb.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
  refine hA.next (B := hbCall) (σ := []) (p := 3) (lim := []) hm hpc ok_entryHb.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_entryHb.2
      (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
    ⟨hg.over (by decide), hsame, hm.df.trans H.on.df, of_decide_eq_true hc⟩

/-- **`heap_base`'s call** (`HeapBaseE ρ`, a call on the segment through
`PutKit.stepped_callW`, writing also its result's 72 bytes at `2672(%rsp)`): back at `hbRet`
with `PHb`, or a stop entry. -/
theorem hb_call (hp : WOn ρ k c rd sp) (hcs : CacheSound c.s) (hHB : HeapBaseE ρ c.rt c.S) (H : WitnessPre c rd r sp es)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hbCall (PA c r sp ptr lo len) g st)
    (hm : Match (hbCall.envAt k g st.data) wHbCall.S0 st1.data)
    (hpc : Stop.Ok (hbCall.envAt k g st.data) k st1 (.call heapBaseLabel 606)) :
    Eventually ρ.tr (fun st2 ↦ At2 k c.m0 8 (Out c) NoH hbRet (PHb c r sp ptr lo len)
      (gC [] [] resHb (hbCall.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  obtain ⟨hg, hsame, hdf, hcell⟩ := hA.p
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_hbCall
  have HF := H.toHFrame
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hreg := regions_gh3 (k := k) (B := hbCall) rfl hg.1.toGhR (d := st.data)
  obtain ⟨b0, b1, -⟩ := base_gh (k := k) (B := hbCall) rfl hg.1.toGhR (d := st.data)
  have hr0 : rspOf st.data = c.R := cut_rsp rfl rfl hA hg.1.toGhR
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  -- The call's arguments.
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (hbCall.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = c.R + BitVec.ofNat 64 2672 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (hbCall.envAt k g st.data).base 0 + BitVec.ofInt 64 2680 = _
    rw [b0]
    exact FrameAddress.sub8_add _ 2680 (by decide)
  have hrsi1 : reg st1.data .rsi = c.sa := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show (hbCall.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [b1]
    exact BitVec.add_zero _
  have hcell32 : c.fp + ptr < 2 ^ 32 := by unfold maxCells at hcell; omega
  have hrdx1 : u32Arg st1.data .rdx = c.fp + ptr := by
    show ((st1.data.regs.get64 .rdx).setWidth 32).toNat = _
    rw [hm.regs .rdx _ hrdx, aSym_eval hg.1.fp hg.1.bs H.locals.fpLt (by omega)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcell32 (by decide)), Nat.mod_eq_of_lt hcell32]
  -- The call on the segment: the piece `X` at the entry, its frame range the result.
  let X : PutKit.PCtx := ⟨c, 0, 0, []⟩
  have hfr : PutKit.FrIn X [(2672, 72)] := PutKit.frIn_of (X := X) HF (by simp)
  have hst : PutKit.Stepped X [(2672, 72)] c.s (fun _ ↦ True) st.data :=
    ⟨c.σ, c.h, c.tb, step_same HF hsame, trivial⟩
  obtain ⟨σ2, h2, tb2, -, hs1, hPre, hpost⟩ := PutKit.stepped_callW (X := X) hp.full hp.hin HF hfr hst hr0 hA.kept hdf
    rfl hr1 hdf1 hk1 (hm.sameOutside_within hA.wf hlim)
    (fun p hp ↦ by
      have hs := limRet_slot HF rfl hg.1.toGhR hp
      exact ⟨PutKit.slot_frame (X := X) HF hs, .inr (.inl hs)⟩)
    (W' := InRange (c.R + BitVec.ofNat 64 2672) faultBytes)
    (fun p hp ↦ .inr (.inr ⟨_, List.mem_cons_self, hp⟩))
  have hPc : SegCallPre c.rt c.S σ2 (reg st1.data .rsi) h2 c.s c.pg c.pgt c.ga c.n c.gh tb2
        st1.data ∧
      SegOutOk σ2 st1.data c.S (reg st1.data .rsi) c.ga c.pgt c.n c.pg h2 c.gh c.s.mem.g tb2
        (reg st1.data .rdi) faultBytes := by
    rw [hrsi1, hrdi1]
    exact ⟨hPre, hb_outOk HF hs1 hr1 (hA.kept.trans hk1)⟩
  -- The result's 72 bytes and the segment: the call's ranges.
  obtain ⟨hnwO, hO, inO⟩ := frame_sub HF (j := 2680) (n := faultBytes) (by decide) (by decide)
    (by decide)
  rw [show 2680 - 8 = 2672 from rfl] at hnwO hO inO
  have post : ∀ {s'' : SegMem GPow} {ret : MachineData → Prop} {st2 : MachineState},
      SegCallPost c.rt c.S σ2 c.sa h2 c.s c.pg c.pgt c.ga c.n c.gh tb2 s''
        (InRange (c.R + BitVec.ofNat 64 2672) faultBytes) (fun _ ↦ ret) st1.data st2.data →
      CallEff (hbCall.envAt k g st.data) (Out c) c.m0 hbRet
          (gC [] [] resHb (hbCall.envAt k g st.data) st2.data) 3 climHb
          (WitnessStack.RcOut (hbCall.envAt k g st.data) c) st1.data st2.data ∧
        st2.data.df = false ∧
        (∃ σ3 h3 tb3, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
          σ3 h3 s'' tb3 c.m0 st2.data) ∧ ret st2.data := by
    intro s'' ret st2 hp
    obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, hret⟩, chg⟩ := hpost hp
    refine ⟨⟨WitnessStack.rc_frameN hA rfl (rs_mapped H rfl (Or.inl rfl) hg.1.toGhR)
        fun a hne ↦ ?_, fun a h ↦ h.1, fun _ _ _ hb _ hi h ↦ h.2 _ _ _ hb _ hi rfl, hsv.2,
        hsv.1⟩, hdf2, ⟨σ3, h3, tb3, hs3.mono fun p hp ↦ ?_⟩, hret⟩
    · rcases chg a hne with (h | h | h) | h
      · have := (ProverX64V3Clmul.Runtime.inRange_iff
          (H.on.held.disj.1 _ List.mem_cons_self)).1 h
        exact .inl ⟨(1, 0, 272), by simp [climHb], c.sa, 272, by rw [hreg]; rfl, this.1, this.2⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · rw [ProverX64V3Clmul.Runtime.inRange_iff hnwO, hO] at h
        refine .inl ⟨(0, 2680, 2752), by simp [climHb], c.R - 8#64, frameBytes + 8,
          by rw [hreg]; rfl, ?_, ?_⟩ <;> dsimp only <;> rw [hR8] <;> simp only [faultBytes] at h <;>
          omega
    · rcases hp with hp | hp | ⟨q, hq, hin⟩
      · exact .inl hp
      · exact .inr (PutKit.slot_frame (X := X) HF hp)
      · exact .inr (hfr q hq p hin)
  have hIn : SegIn ρ c.S (reg st1.data .rsi) h2 c.s c.pg c.pgt c.ga c.n c.gh st1.data ∧ Owns ρ (InRange (reg st1.data .rdi) faultBytes) ∧ CacheSound c.s ∧ Room ρ c.s 1 1 := by
    rw [hrsi1, hrdi1]
    exact ⟨hp.hin.segIn hr1 rfl rfl hs1.g hs1.empty, fun d q hq ↦ hp.ok.stk d q (hp.hin.frame q (inO q hq)), hcs, hp.hin.room⟩
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := hbRet) (σ := []) (res := [])
    (resM := resHb) (p := 3) (cp := []) (H' := NoH) (P' := PHb c r sp ptr lo len)
    (Rc := WitnessStack.RcOut (hbCall.envAt k g st.data) c) (Qc := HbQ c σ2 h2 tb2) hm hpc
    (fun m hm ↦ hHB σ2 h2 c.s c.pg c.pgt c.ga c.n c.gh tb2 m hm) ⟨hPc, hIn⟩ rfl hok ?_) fun st2 h ↦ .done _ h
  intro st2 hQ
  unfold HbQ at hQ
  dsimp only at hQ
  rw [hrdx1, hrsi1, hrdi1] at hQ
  cases hhb : heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s with
  | ok q =>
    obtain ⟨hbv, s'⟩ := q
    rw [hhb] at hQ
    dsimp only at hQ
    obtain ⟨ce, hdf2, ⟨σ3, h3, tb3, hs3⟩, hw⟩ := post hQ
    exact ⟨ce, (fun q hq ↦ by cases hq), fresh2_none (by decide),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (gC_gok [] [] resHb _ _) hcov (ha.elim id False.elim)),
      ⟨hg.hb, hdf2, hcell, σ3, h3, s', tb3, hs3, by rw [hhb]; exact ⟨rfl, hw⟩⟩⟩
  | error e =>
    rw [hhb] at hQ
    dsimp only at hQ
    obtain ⟨s', hrows, hown, hQ'⟩ := hQ
    obtain ⟨ce, hdf2, ⟨σ3, h3, tb3, hs3⟩, hw⟩ := post hQ'
    exact ⟨ce, (fun q hq ↦ by cases hq), fresh2_none (by decide),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (gC_gok [] [] resHb _ _) hcov (ha.elim id False.elim)),
      ⟨hg.hb, hdf2, hcell, σ3, h3, s', tb3, hs3, by rw [hhb]; exact ⟨⟨hrows, hown⟩, hw⟩⟩⟩

/-- **`heap_base`'s tag at `hbRet`**: ghost 48's low half is the `u32` at `2672(%rsp)`. -/
theorem hb_tag {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH hbRet P g st) (hg : GhR c sp g) {t : Nat}
    (ht : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2672) 4 t) :
    ((hbRet.envAt k g st.data).vars 48).toNat % 2 ^ 32 = t := by
  have hw := PutKit.cut_word hA (r := 0) (off := 2680) (n := 8) (v := .var 48)
    (by simp [hbRet, WitnessStack.mkCutD, wordsH, hbWord]) (x := (g 48).toNat) rfl (g 48).isLt
  have e : c.R - 8#64 + BitVec.ofNat 64 2680 = c.R + BitVec.ofNat 64 2672 :=
    FrameAddress.sub8_add _ _ (by decide)
  rw [(base_gh (k := k) (B := hbRet) rfl hg).1, e] at hw
  have hs := wordOf_add4 st.data.dmem (c.R + BitVec.ofNat 64 2672) 4 4
  rw [show (4 + 4 : Nat) = 8 from rfl, hw.2, ht.2] at hs
  show (g 48).toNat % 2 ^ 32 = t
  rw [hs, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (ht.2 ▸ FrameAddress.wordOfN_lt _ _ 4)]

/-- **The error exit 9580** from the cut after `heap_base`'s fault's `ExecError::new`. -/
theorem hb_exit (hp : WOn ρ k c rd sp) (H : WitnessPre c rd r sp es) {s1 : SegMem GPow}
    {tag : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErrHb (PErr c s1 tag (GhH c r sp ptr lo len)) g st) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 9580) ∧
      ErrOut c (fw c) WitnessStack.kept s1 (ErrStored c tag) st'.data) st := by
  obtain ⟨hg, -, -, -⟩ := hA.p
  refine hp.walk hA (hp.cut3 hg.1.toGhR rfl rfl _) wAfterErrHb ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hg' : GhH c r sp ptr lo len (gOf [] (afterErrHb.envAt k g st.data)) := hg.over (by decide)
  obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitHb) (d := st'.data) H rfl (Or.inl rfl) rfl
    hg'.1.toGhR
  obtain ⟨-, hE⟩ := err_out (E := exitHb) (p := 3) (kept := WitnessStack.kept) H.toHFrame hA hm
    hpc ok_hbExit.1 ok_hbExit.2 (by decide) rfl (fun _ h ↦ by cases h) hg' h0 rfl
    (fun x hx ↦ by simp only [WitnessStack.kept, List.mem_singleton] at hx; subst hx; rfl) hd
  exact .done _ ⟨hpc, hE⟩

/-- **From `heap_base`'s return**: its `Ok`, at `hbOk` with `PHbOk`; its fault, `ExecError::new`
of it (`err_callCore`, the fault in memory at `2672(%rsp)`), then the error exit 9580; or a stop
entry. -/
theorem hb_ret (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S) (H : WitnessPre c rd r sp es)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hbRet (PHb c r sp ptr lo len) g st) :
    Eventually ρ.tr (fun st' ↦
      (∃ g', At2 k c.m0 8 (Out c) NoH hbOk (PHbOk c r sp ptr lo len) g' st') ∨
      (st'.pc = Host.addrOf (k + 9580) ∧
        (∃ e, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .error e) ∧
        ∃ s' tag, s'.seg.rows = c.s.seg.rows ∧ (tag = 2 ∨ tag = 3) ∧
          ErrOut c (fw c) WitnessStack.kept s' (ErrStored c tag) st'.data) ∨
      ρ.Stp st') st := by
  obtain ⟨hg, hdf, hcell, σ1, h1, s1, tb1, hs, hres⟩ := hA.p
  have HF := H.toHFrame
  have hwf := hA.wf
  have hreg := regions_gh3 (k := k) (B := hbRet) rfl hg.1.toGhR (d := st.data)
  obtain ⟨b0, -, -⟩ := base_gh (k := k) (B := hbRet) rfl hg.1.toGhR (d := st.data)
  have hr0 : rspOf st.data = c.R := cut_rsp rfl rfl hA hg.1.toGhR
  refine hp.walk hA (hp.cut3 hg.1.toGhR rfl rfl _) wHbRet ⟨rfl, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `heap_base`'s fault: `ExecError::new` of it
    obtain ⟨hm, hc, hpc⟩ := hl
    have hT : hbTagC.eval (hbRet.envAt k g st.data) = true := hc.1
    cases hhb : heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s with
    | ok q =>
      obtain ⟨hbv, s'⟩ := q
      rw [hhb] at hres
      dsimp only at hres
      obtain ⟨-, ht, -⟩ := hres
      rw [hbTagC, tagT_eval (hb_tag hA hg.1.toGhR ht)] at hT
      exact absurd hT (by decide)
    | error e =>
      rw [hhb] at hres
      dsimp only at hres
      obtain ⟨⟨hrows, hown⟩, t, ht, ht23⟩ := hres
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := ok_hbErr
      have hr1 : rspOf st1.data = c.R - 8#64 := by
        show st1.data.regs.get64 .rsp = _
        rw [hm.regs .rsp _ hrsp]
        show (hbRet.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
        rw [b0]
        exact BitVec.add_zero _
      have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
      have hw1 : SameOutside st.data.dmem st1.data.dmem
          (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
        hm.sameOutside_within hwf hlim p fun hq ↦ hp (lim_frame H rfl hg.1.toGhR (by decide) p hq)
      -- The machine at the cut, on its segment; the call's precondition.
      have O := H.on.of_step hs (by rw [hr0, H.rsp]) hdf fun p hp ↦ W_ro HF hp
      have F := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
      have hdf1 : st1.data.df = false := hm.df.trans hdf
      have hPc := SegOn.call O F hr0 H.align hr1 hdf1 hk1 hw1
      have hnoF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ σ1.own p := fun p hp ho ↦ by
        obtain ⟨hmp, hno, hnb⟩ := frame_byte HF hp
        rcases hs.own ho with h | h | h
        · exact hno h
        · exact not_isNone_of_isSome hmp h
        · exact hnb h
      have hs1 := hs.toOpStep.extend hk1 hw1 (fun _ hp ↦ .inr hp) hnoF
        (fun l hl i hi hp ↦ H.frame.got l hl i hi hp) hPc.held
        (HoleKept.of_sameOutside hw1 fun p hp ↦ mapped_byte F.mapped hp)
      -- The fault, kept by the walk to the call.
      have hfault1 : FaultAt st1.data.dmem (c.R + BitVec.ofNat 64 2672) t [] :=
        ⟨ht.of_agree fun i hi ↦ hm.sameOutside_within hwf hlim _ fun hq ↦
            not_slot HF (o := 2672) (n := 4) (by decide) (by decide) (inRange_off0 hi)
              (limRet_slot HF rfl hg.1.toGhR hq),
          fun h5 ↦ absurd h5 (by omega), fun _ ↦ rfl⟩
      refine (err_callCore (eo := 192) (fo := 2672) (gc := 40) (gp := 42) (tag := t)
        (Q := GhH c r sp ptr lo len) hp.ok hp.full hp.hin hE H.toPieceCore (by decide) (by decide) (.inl (by decide))
        hA rfl (by rw [hreg]; rfl) (rs_mapped H rfl (Or.inl rfl) hg.1.toGhR) hm hpc rfl hok hcov
        hrsp hrdi hrcx ((hm.regs .rsi _ hrsi).trans hg.1.prog) hs1 hown hPc
        (FrameOk.of_opStep H.on H.frame H.lookupsOff hs1 (fun _ _ ↦ not_inRegions_nil)
          (fun _ _ ↦ not_inRegions_nil)).1
        (H.toPieceCore.sitesOff_stepO hs1 hr1 fun _ _ ↦ rfl)
        (H.toPieceCore.errConstsAt_stepO hs1 hr1 fun _ _ ↦ rfl) (hA.kept.trans hk1)
        (H.toPieceCore.sitesRead hp.hin hs1 fun _ _ ↦ rfl) hfault1
        (by decide) rfl (fun _ q hq ↦ by cases hq) (fun _ ↦ hg.err)).bindR fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact (hb_exit hp H h2).monoR fun _ h ↦
          .inr (.inl ⟨h.1, ⟨e, rfl⟩, s1, t, hrows, ht23, h.2⟩)
      · exact .done _ (.inr (.inr h2))
  · -- `heap_base`'s `Ok`: to `hbOk`
    obtain ⟨hm, hc, hpc⟩ := hl
    have hT : hbTagC.eval (hbRet.envAt k g st.data) = false := hc.1
    cases hhb : heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s with
    | error e =>
      rw [hhb] at hres
      dsimp only at hres
      obtain ⟨-, t, ht, ht23⟩ := hres
      rw [hbTagC, tagT_eval (hb_tag hA hg.1.toGhR ht)] at hT
      rcases ht23 with rfl | rfl <;> exact absurd hT (by decide)
    | ok q =>
      obtain ⟨hbv, s'⟩ := q
      rw [hhb] at hres
      dsimp only at hres
      obtain ⟨hs1e, ht, hhv⟩ := hres
      subst hs1e
      have h48 := hb_word hA hg.1.toGhR ht hhv
      have hbLt : hbv < 2 ^ 32 := by
        have := FrameAddress.wordAt_lt hhv; simpa using this
      have hsame : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
        hm.sameOutside_within hwf (edgeOk2_lim ok_hbOk.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
      exact .done _ (.inl ⟨_, hA.next (B := hbOk) (σ := []) (p := 3) (lim := []) hm hpc
        ok_hbOk.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
        (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_hbOk.2
          (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
        ⟨hg.over (by decide), hm.df.trans hdf, hcell, hbv, s1, hhb, hbLt, h48, σ1, h1, tb1,
          hs.of_same hsame⟩⟩)

/-! ## The run -/

/-- **The error exit 9593** from the cut after the run's `ExecError::new`. -/
theorem run_exit (hp : WOn ρ k c rd sp) (H : WitnessPre c rd r sp es) {s1 : SegMem GPow}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErrRun
      (PErr c s1 outOfMemoryTag (GhH c r sp ptr lo len)) g st) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 9593) ∧
      ErrOut c (fw c) WitnessStack.kept s1 (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st'.data) st := by
  obtain ⟨hg, -, hcap, -⟩ := hA.p
  refine hp.walk hA (hp.cut3 hg.1.toGhR rfl rfl _) wAfterErrRun ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hg' : GhH c r sp ptr lo len (gOf [] (afterErrRun.envAt k g st.data)) :=
      hg.over (by decide)
    obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitRun) (d := st'.data) H rfl (Or.inl rfl) rfl
      hg'.1.toGhR
    obtain ⟨hB, hE⟩ := err_out (E := exitRun) (p := 3) (kept := WitnessStack.kept) H.toHFrame hA
      hm hpc ok_runExit.1 ok_runExit.2 (by decide) rfl (fun _ h ↦ by cases h) hg' h0 rfl
      (fun x hx ↦ by simp only [WitnessStack.kept, List.mem_singleton] at hx; subst hx; rfl) hd
    have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide) rfl rfl
    exact .done _ ⟨hpc, ErrOut.of_body hE.toHandlerEnd (ErrBodyS.res hE.err
      fun _ h ↦ ⟨h, hR.1, hR.2⟩)⟩
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
        (afterErrRun.envAt k g st.data) = false := hc.1
    rw [niche_ne (env := afterErrRun.envAt k g st.data) hcap] at h0
    exact absurd h0 (by decide)

/-- **`hb + lo + len > MAX_CELLS`**: the call of `ExecError::new` from `hbOk`, then the error exit
9593, or a stop entry in the call. -/
theorem run_err (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hlo : lo < 2 ^ 32) (hl : len < 2 ^ 32) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 8 (Out c) NoH hbOk (PHbOk c r sp ptr lo len) g st)
    (hm : Match (hbOk.envAt k g st.data) wHbOk.S1 st1.data)
    (hpc : Stop.Ok (hbOk.envAt k g st.data) k st1 (.call execErrorNewLabel 622))
    (hc : runC.eval (hbOk.envAt k g st.data) = false) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 9593) ∧
      ∃ hb s1, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) ∧
        maxCells < hb + lo + len ∧
        ErrOut c (fw c) WitnessStack.kept s1 (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st'.data) ∨
      ρ.Stp st') st1 := by
  obtain ⟨hg, hdf, -, hbv, s1, hhb, -, h48, σ1, h1, tb1, hs⟩ := hA.p
  rw [runC_eval h48 hg.2 hg.1.len hlo hl] at hc
  have hgt : maxCells < hbv + lo + len := by
    have := of_decide_eq_false hc
    omega
  have hr0 : rspOf st.data = c.R := cut_rsp rfl rfl hA hg.1.toGhR
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_runErr
  refine (err_call hp.ok hp.full hp.hin (tag := 6) (B := afterErrRun) (Q := GhH c r sp ptr lo len) hE H.toPieceCore hA
    rfl (by rw [regions_gh3 rfl hg.1.toGhR]; rfl) (rs_mapped H rfl (Or.inl rfl) hg.1.toGhR)
    hs (heapBaseS_own hhb) hr0 hdf hm hpc rfl hok hlim (lim_frame H rfl hg.1.toGhR (by decide))
    hcov hrsp hrdi hrcx ((hm.regs .rsi _ hrsi).trans hg.1.prog) htag rfl (by decide) (by decide)
    (by decide) rfl (fun _ q hq ↦ by cases hq) (fun _ ↦ hg.err)).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (run_exit hp H h2).monoR fun _ h ↦ .inl ⟨h.1, hbv, s1, hhb, hgt, h.2⟩
  · exact .done _ (.inr h2)

/-- **`hb + lo + len ≤ MAX_CELLS`**: from `hbOk` to the pop's `chk` (626) with `PC`, the run's
base `hb + lo` as ghost 47, the machine `heap_base`'s. -/
theorem chk_at (hlo : lo < 2 ^ 32) (hl : len < 2 ^ 32)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hbOk (PHbOk c r sp ptr lo len) g st)
    (hm : Match (hbOk.envAt k g st.data) wHbOk.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 626))
    (hc : runC.eval (hbOk.envAt k g st.data) = true) :
    ∃ hb s1, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) ∧
      At2 k c.m0 8 (Out c) NoH popAt.chk (PC c r sp (hb + lo) len s1)
        (gOf [(47, hbLoSym)] (hbOk.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, -, hbv, s1, hhb, -, h48, σ1, h1, tb1, hs⟩ := hA.p
  rw [runC_eval h48 hg.2 hg.1.len hlo hl] at hc
  have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim ok_hbChk.1) q fun ⟨_, hq, _⟩ ↦ by cases hq
  have h47 : gOf [(47, hbLoSym)] (hbOk.envAt k g st.data) 47 = BitVec.ofNat 64 (hbv + lo) := by
    show hbLoSym.eval (hbOk.envAt k g st.data) = _
    exact hbLo_eval h48 hg.2 hlo
  have hg' : GhP c r sp (hbv + lo) len (gOf [(47, hbLoSym)] (hbOk.envAt k g st.data)) :=
    (hg.1.over (σ := [(47, hbLoSym)]) (by decide)).toP h47
  exact ⟨hbv, s1, hhb, hA.next (B := popAt.chk) (σ := [(47, hbLoSym)]) (p := 3) (lim := []) hm hpc
    ok_hbChk.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun a ha ↦ .inl (covered_all (σ := [(47, hbLoSym)]) (ex := []) (fun _ _ ↦ rfl) ok_hbChk.2
      (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
    ⟨hg', hm.df.trans hdf, of_decide_eq_true hc, σ1, h1, tb1, hs.of_same hsame⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
