module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StopSpecs
public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Model.Segments.Reorder
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Walks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRo
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverAsm.Model.Segments.E1
public import Elf.X64.Sym.Cfg.Rt

/-!
# `segments::run`'s dispatch's preparation (x86-64): `Prediction::own`'s call

`own_step`: from part (b)'s first template `cReady` (`Prep.Entry.at2_ready`), `wReady`'s call leaf
calls `Prediction::own(bounds[0], bounds[segs])` with RSP `R - 8` (`wReady_callRegs`) and returns to
`1880` (`cOwn`, the result's two words the ghosts `50`, `51`), or the run stops.

- the callee's precondition (`ownPre_ready`): the runtime's (`Sofar.rtPre_callee`); the result's
  `16` bytes at body `1024` and the prediction's `96` at `328`, frame windows from `R` on, off the
  callee's stack (`frame_notCallee`) and not the runtime's (`frame_area`); the cursors' `Vec`s in
  live blocks (`vec_area`, `Ready.pred`'s blocks among the function's own); `LOW` among
  `segments::run`'s read-only objects (`SegRunPre.segRoArea`, `SegRunRoAt`); `bounds[0]` and
  `bounds[segs]` at least `firstIter`;
- the leaf writes only the return address's slot (`hsoL`, `inLim_ret`), apart from all of these
  (`notRet_frame`, `notRet_live`, `notRet_off`);
- the call's effect (`CallEff.of_rt_in`): its result in the leaf's frame range `1032`-`1048`
  (`hGin`), the template's other regions neither the runtime's nor on the callee's stack
  (`cReady_ro`, as `Merge.cHead_ro`);
- `Sofar` after the call (`Sofar.call`, no block handed out: `OwnPost`'s live blocks are the
  caller's).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt NotOwned InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions runRoData)
open ProverX64V3Clmul.Execute.SegRun (OwnPre OwnArea ownFrame ownLowLabel own32 PredAt
  predBytes)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)
open ProverAsm.Commit.X64 (inRange_sub not_inRange_of_apart')

/-- `omega` with `2 ^ 64` generalized (rule 34). -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

public section

/-! ## Addresses -/

/-- `a + k`, not wrapping. -/
theorem ownToNat_add {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k _) h), Nat.mod_eq_of_lt h]

/-- The callee's stack and its return address end at the caller's: `F` the caller's frame and the callee's stack `W`
(`segRunFrame_eq`), below the bound `N`. -/
theorem calleeRet_le {r s F W N : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) (h2 : r + 8 ≤ N) :
    r - (s + F) + (s + W + 8) ≤ N := by
  omega

/-- The byte `b + i` is one of the `n` from `b`, `i < n`. -/
theorem inRange_base_add {b : BitVec 64} {n i : Nat} (h : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- **A `Vec<usize>`'s block**, with elements (`0 < len`): `(ptr, 8 cap)`, one of the blocks `hl`
gives, and `len ≤ cap`. -/
theorem vec_live {d : DataMem} {a : BitVec 64} {h : VecHdr} {len : Nat}
    (hv : VecHdrAt d a h len) {σ : RtState} (hl : ∀ b ∈ h.block 8, b ∈ σ.live) (hpos : 0 < len) :
    (h.ptr, 8 * h.cap.toNat) ∈ σ.live ∧ len ≤ h.cap.toNat := by
  have hle : len ≤ h.cap.toNat := hv.2.2.2
  have hcap : h.cap ≠ 0 := fun e ↦ by
    rw [e] at hle
    simp at hle
    omega
  refine ⟨hl _ ?_, hle⟩
  simp [VecHdr.block]
  exact hcap

/-- **The ghosts past `Prediction::own`'s call**: but its result's two words (`50`, `51`), the
source's. -/
theorem gC_own [Kraken.Labels] {env : Env} {d : MachineData} {g : Nat → BitVec 64}
    (hv : ∀ j, env.vars j = g j) {j : Nat} (h50 : j ≠ 50) (h51 : j ≠ 51) :
    gC [] [] [(0, 1032, 50), (0, 1040, 51)] env d j = g j := by
  rw [gC_gok [] [] [(0, 1032, 50), (0, 1040, 51)] env d j
    (Bool.eq_false_iff.mpr fun h ↦ by simp [exOf] at h; omega)]
  exact hv j

end

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}

/-! ## The frame from `R` on -/

/-- **The frame's byte `R + o`** (`o < 2448`) is in region `0` (`R - 8`, `2456` bytes). -/
theorem frame_in (o : Nat) (ho : o < 2448) :
    InRange (c.R - 8#64) 2456 (c.R + BitVec.ofNat 64 o) := by
  rw [← Merge.frame_add c o]
  exact inRange_base_add (by omega)

/-- **A window of the frame from `R` on** is in region `0`. -/
theorem frame_win_in {o n : Nat} (hon : o + n ≤ 2448) {q : BitVec 64}
    (hq : InRange (c.R + BitVec.ofNat 64 o) n q) : InRange (c.R - 8#64) 2456 q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame_in _ (by omega)

/-- **The frame's byte `R + o`** is off the return address's slot at `R - 8`. -/
theorem notRet_frame {d : DataMem} (h : Sofar c σ lv tb d) {o : Nat} (ho : o < 2448) :
    ¬ InRange (c.R - 8#64) 8 (c.R + BitVec.ofNat 64 o) := by
  obtain ⟨-, hR8, hR, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega64), hR8,
    ownToNat_add (by rw [hR]; omega64), hR]
  omega

/-- **A live block's byte** is off the return address's slot at `R - 8`
(`frame_apart_live`). -/
theorem notRet_live {d : DataMem} (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live)
    {p : BitVec 64} (hp : InRange x.1 x.2 p) : ¬ InRange (c.R - 8#64) 8 p := fun hr ↦ by
  obtain ⟨-, hR8, -, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  have hnw : NoWrap (c.R - 8#64) 2456 := by
    unfold NoWrap at h2 ⊢
    rw [hR8]
    omega64
  exact not_inRange_of_apart' (frame_apart_live h hx) hnw (h.apart.2.2 x hx).2.1
    (inRange_sub hr (Nat.le_refl _) (by omega)) hp

/-- **A byte off the call's stack** is off the return address's slot at `R - 8`. -/
theorem notRet_off {d : DataMem} (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : ¬ scratchRet c.m0 (c.S + segRunFrame) p) : ¬ InRange (c.R - 8#64) 8 p := fun hr ↦
  hp (h.frame_stack (inRange_sub hr (Nat.le_refl _) (by omega)))

/-- **A leaf's write in region `0`'s first `8` bytes** is in the return address's slot. -/
theorem inLim_ret {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456))
    (hnw : NoWrap (c.R - 8#64) 8) {q : BitVec 64} (hl : InLim E [(0, 0, 8)] q) :
    InRange (c.R - 8#64) 8 q := by
  obtain ⟨r, hr, b, sz, hb, hlo, hhi⟩ := hl
  rw [List.mem_singleton] at hr
  subst hr
  have hb' : E.regions[0]? = some (b, sz) := hb
  have hlo' : b.toNat + 0 ≤ q.toNat := hlo
  have hhi' : q.toNat < b.toNat + 8 := hhi
  rw [h0] at hb'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb')
  exact (ProverX64V3Clmul.Runtime.inRange_iff hnw).mpr ⟨by omega, by omega⟩

/-! ## The callee's stack -/

/-- **The callee's stack and its return address** (RSP `R - 8`) are the call's own stack. -/
theorem calleeRet_stack {m : MachineData} (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64}
    (hp : scratchRet m (c.S + WalkMem.walkFrame) p) : scratchRet c.m0 (c.S + segRunFrame) p := by
  unfold scratchRet at hp
  rw [hrsp, c.callStk_base] at hp
  show InRange c.sb (c.S + segRunFrame + 8) p
  exact inRange_sub hp (Nat.le_refl _) (Nat.add_le_add_left (by rw [segRunFrame_eq]; omega) _)

/-- **The frame's byte `R + o`** is off the callee's stack and its return address (RSP `R - 8`). -/
theorem frame_notCallee {d : DataMem} (h : Sofar c σ lv tb d) {m : MachineData}
    (hrsp : rspOf m = c.R - 8#64) {o : Nat} (ho : o < 2448) :
    ¬ scratchRet m (c.S + WalkMem.walkFrame) (c.R + BitVec.ofNat 64 o) := fun hs ↦ by
  obtain ⟨hsb, -, hR, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2
  have hw : c.sb.toNat + (c.S + WalkMem.walkFrame + 8) ≤ 2 ^ 64 := by
    rw [hsb]
    exact calleeRet_le (s := c.S) (F := segRunFrame) (W := WalkMem.walkFrame) hn h1 h2
  have hr : c.R.toNat + o < 2 ^ 64 := by
    clear hs
    rw [hR]
    omega64
  unfold scratchRet at hs
  rw [hrsp, c.callStk_base] at hs
  rw [ProverX64V3Clmul.Runtime.inRange_iff hw, hsb, ownToNat_add hr, hR] at hs
  omega

/-- `Prediction::own`'s stack: `c.S + walkFrame` bytes below RSP `R - 8`, its frame among them. -/
theorem own_stack : c.S + WalkMem.walkFrame - ownFrame + ownFrame = c.S + WalkMem.walkFrame :=
  Nat.sub_add_cancel (show 128 ≤ c.S + 2688 by omega)

/-- **A window of the frame from `R` on** is an area `Prediction::own` may read (RSP `R - 8`). -/
theorem frame_area {m : MachineData} (h : Sofar c σ lv tb m.dmem) (hrsp : rspOf m = c.R - 8#64)
    {o n : Nat} (hon : o + n ≤ 2448) :
    OwnArea (c.S + WalkMem.walkFrame - ownFrame) σ m (c.R + BitVec.ofNat 64 o) n := by
  have e : ∀ i, c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (o + i) :=
    fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [e]
    exact h.stack_mapped (h.frame_stack (frame_in _ (by omega)))
  · obtain ⟨-, -, hR, h1, h2⟩ := h.toNats
    have hn := segRunFrame_eq
    unfold NoWrap at h2 ⊢
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hlt := (c.R + BitVec.ofNat 64 o).isLt
      rw [h0]
      exact Nat.le_of_lt hlt
    rw [ownToNat_add (by rw [hR]; omega64), hR]
    omega64
  · rw [own_stack, e]
    exact frame_notCallee h hrsp (by omega)
  · rw [e]
    exact h.rtPre.2.2.2.1 _ (h.frame_stack (frame_in _ (by omega)))

/-- **A `Vec<usize>`'s elements** in a live block (`hl`) are an area `Prediction::own` may read
(RSP `R - 8`), fewer than `2 ^ 60`. -/
theorem vec_area {m : MachineData} (h : Sofar c σ lv tb m.dmem) (hrsp : rspOf m = c.R - 8#64)
    {a : BitVec 64} {hv : VecHdr} {len : Nat} (hva : VecHdrAt m.dmem a hv len)
    (hl : ∀ b ∈ hv.block 8, b ∈ σ.live) :
    OwnArea (c.S + WalkMem.walkFrame - ownFrame) σ m hv.ptr (8 * len) ∧ len < 2 ^ 60 := by
  rcases Nat.eq_zero_or_pos len with h0 | hpos
  · subst h0
    have hp := hv.ptr.isLt
    refine ⟨⟨fun i hi ↦ absurd hi (by omega), ?_, fun i hi ↦ absurd hi (by omega),
      fun i hi ↦ absurd hi (by omega)⟩, by norm_num⟩
    unfold NoWrap
    omega64
  obtain ⟨hx, hle⟩ := vec_live hva hl hpos
  obtain ⟨hmB, hnwB, -, hlt, -, -⟩ := h.apart.2.2 _ hx
  have hin : ∀ i < 8 * len, InRange (hv.ptr, 8 * hv.cap.toNat).1 (hv.ptr, 8 * hv.cap.toNat).2
      (hv.ptr + BitVec.ofNat 64 i) := fun i hi ↦ inRange_base_add (show i < 8 * hv.cap.toNat by omega)
  refine ⟨⟨fun i hi ↦ hmB i (show i < 8 * hv.cap.toNat by omega), ?_, fun i hi ↦ ?_,
    fun i hi ↦ (Merge.live_off h hx (hin i hi)).1⟩, ?_⟩
  · have hnw' : hv.ptr.toNat + 8 * hv.cap.toNat ≤ 2 ^ 64 := hnwB
    unfold NoWrap
    omega64
  · rw [own_stack]
    exact fun hs ↦ (Merge.live_off h hx (hin i hi)).2 (calleeRet_stack hrsp hs)
  · have hlt' : 8 * hv.cap.toNat < 2 ^ 63 := hlt
    omega

/-! ## `Prediction::own`'s precondition -/

/-- **`Prediction::own`'s precondition at `wReady`'s call** (RSP `R - 8`, `Sofar` at the call):
the result at `R + 1024`, the prediction at `R + 328` (`PredAt`, its cursors' blocks live), `LOW`
read-only data off the call's stack and not the runtime's, `bounds[0]` and `bounds[segs]` at
least `2`. -/
theorem ownPre_ready (hL : Layout c) {m : MachineData} (h : Sofar c σ lv tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) {p : Prediction Arg} {hc hd : VecHdr}
    (hpr : PredAt m.dmem (c.R + 328#64) hc hd p) (hcL : ∀ b ∈ hc.block 8, b ∈ σ.live)
    (hdL : ∀ b ∈ hd.block 8, b ∈ σ.live)
    (hlowA : Mapped m.dmem (addrOf ownLowLabel) 4 ∧ NoWrap (addrOf ownLowLabel) 4 ∧
      (∀ i < 4, ¬ scratchRet c.m0 (c.S + segRunFrame) (addrOf ownLowLabel + BitVec.ofNat 64 i)) ∧
      ∀ i < 4, ¬ σ.own (addrOf ownLowLabel + BitVec.ofNat 64 i))
    (hlowB : BytesAt m.dmem (addrOf ownLowLabel) [0, 0, 1, 0])
    (hrdi : reg m .rdi = c.R + 1024#64) (hrsi : reg m .rsi = c.R + 328#64)
    (ha : 2 ≤ (reg m .rdx).toNat) (hb : 2 ≤ (reg m .rcx).toNat) :
    OwnPre c.rt (c.S + WalkMem.walkFrame - ownFrame) σ p hc hd m := by
  obtain ⟨hsb, hR8, hR, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2
  have hnwF : NoWrap (c.R - 8#64) 2456 := by
    unfold NoWrap
    rw [hR8]
    omega64
  have hA1 : c.R.toNat + 1024 < 2 ^ 64 := by rw [hR]; omega64
  have hA2 : c.R.toNat + 328 < 2 ^ 64 := by rw [hR]; omega64
  have hout := frame_area h hrsp (o := 1024) (n := 16) (by omega)
  have hcA := vec_area h hrsp hpr.cursors hcL
  -- the result's bytes are apart from a live block's
  have hliveOut : ∀ {x : Region}, x ∈ σ.live → ∀ {q : BitVec 64}, InRange x.1 x.2 q →
      ¬ InRange (c.R + 1024#64) 16 q := by
    intro x hx q hq hin
    exact not_inRange_of_apart' (frame_apart_live h hx) hnwF (h.apart.2.2 _ hx).2.1
      (frame_win_in (o := 1024) (n := 16) (by omega) hin) hq
  refine
    { rt := ?_
      df := hdf
      align := ?_
      pred := by rw [hrsi]; exact hpr
      out := by rw [hrdi]; exact hout.1
      outNoWrap := by rw [hrdi]; exact hout.2.1
      outStack := ?_
      outOwn := ?_
      outGot := ?_
      predArea := by
        rw [hrsi]
        exact frame_area h hrsp (o := 328) (n := predBytes) (by show 328 + 96 ≤ 2448; omega)
      cursArea := hcA.1
      dcurArea := (vec_area h hrsp hpr.dcurs hdL).1
      low := ⟨hlowA.1, hlowA.2.1, fun i hi ↦ by
        rw [own_stack]
        exact fun hs ↦ hlowA.2.2.1 i hi (calleeRet_stack hrsp hs), hlowA.2.2.2⟩
      lowBytes := hlowB
      outPred := ?_
      outCurs := ?_
      outDcur := ?_
      outLow := ?_
      a2 := ha
      b2 := hb
      cursors := lt_of_le_of_lt (Nat.min_le_left _ _) hcA.2 }
  · rw [own_stack]
    exact h.rtPre_callee hrsp
  · rw [hrsp, c.R_sub8]
    exact toNat_sub2448_mod16 hL.align
  · rw [hrdi, hrsp, own_stack, c.callStk_base]
    unfold Apart
    rw [ownToNat_add hA1, hR, hsb]
    omega
  · rintro q ⟨r, hr, hq⟩
    rw [List.mem_singleton] at hr
    subst hr
    dsimp only at hq
    rw [hrdi] at hq
    exact h.rtPre.2.2.2.1 q (h.frame_stack (frame_win_in (o := 1024) (by omega) hq))
  · intro l hl i hi hin
    rw [hrdi] at hin
    exact h.rtPre.2.2.2.2.2 l hl i hi (h.frame_stack (frame_win_in (o := 1024) (by omega) hin))
  · rw [hrdi, hrsi]
    unfold Apart predBytes
    rw [ownToNat_add hA1, ownToNat_add hA2]
    omega
  · intro i hi hin
    rw [hrdi] at hin
    obtain ⟨hx, hle⟩ := vec_live hpr.cursors hcL (by omega)
    exact hliveOut hx (inRange_base_add (show i < 8 * hc.cap.toNat by omega)) hin
  · intro i hi hin
    rw [hrdi] at hin
    obtain ⟨hx, hle⟩ := vec_live hpr.dcurs hdL (by omega)
    exact hliveOut hx (inRange_base_add (show i < 8 * hd.cap.toNat by omega)) hin
  · rw [hrdi]
    exact apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hlowA.2.2.1 i hi (h.frame_stack (frame_win_in (o := 1024) (by omega) hin))

/-! ## The template's read-only regions -/

/-- **The base regions but the writable ones** are neither the runtime's nor on the call's stack
(as `Merge.cHead_ro`). -/
theorem base_ro (hL : Layout c) {d : DataMem} (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (baseRegions c)[r]? = some (b, n)) (hw : r ∉ wIdx)
    {i : Nat} (hi : i < n) :
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := by
  have hlt : r < 13 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [baseRegions] using this
  have hgot : ∀ l ∈ runtimeSyms, (b, n) = (gotAddr l, 8) →
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := fun l hl he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(h.got.1 l hl).2.2 i hi, h.rtPre.2.2.2.2.2 l hl i hi⟩
  have hro : ∀ q ∈ runRoData, (b, n) = (addrOf q.1, 16) →
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := fun q hq he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨-, -, hs, ho⟩ := (henv.runRo q hq).1
    exact ⟨ho i hi, hs i hi⟩
  have e : ∀ x, (baseRegions c)[r]? = some x → x = (b, n) :=
    fun x hx ↦ Option.some.inj (hx.symm.trans hr)
  interval_cases r
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · -- the plan's header
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    refine ⟨Merge.entry0_not_own hL h ⟨_, List.mem_cons_self, inRange_base_add hi⟩, ?_⟩
    by_cases h8 : i < 8
    · exact hL.planHeadOff i h8
    · obtain ⟨ph, hsh, -⟩ := henv.shared
      have hrd := (c.K.shared_hdr _ _ _ _ _ hsh).2 (i - 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at hrd
      exact (henv.readsOk _ hrd).2.2.1
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact hgot "malloc" (by decide) (e _ rfl).symm
  · exact hgot "free" (by decide) (e _ rfl).symm
  · exact hgot "calloc" (by decide) (e _ rfl).symm
  · exact hgot "bcmp" (by decide) (e _ rfl).symm
  · exact hro _ List.mem_cons_self (e _ rfl).symm
  · exact hro _ (List.mem_cons_of_mem _ List.mem_cons_self) (e _ rfl).symm
  · -- `TOPOLOGY`
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    obtain ⟨h1, h2, -⟩ := h.reads _ (c.E.topoReads _ (c.virt d) c.threads h.pool i hi)
    exact ⟨h1, h2⟩

/-- **A runtime symbol's GOT slot** is neither the runtime's nor on the call's stack. -/
theorem got_ro {d : DataMem} (h : Sofar c σ lv tb d) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨(h.got.1 l hl).2.2 i hi, h.rtPre.2.2.2.2.2 l hl i hi⟩

/-- **`cReady`'s regions but the writable ones** are neither the runtime's nor on the call's stack:
the base's (`base_ro`), `memcpy`'s GOT slot (ghost `45`), the bounds' windows (ghosts `47`, `49`)
in live blocks. -/
theorem cReady_ro (hL : Layout c) {d : DataMem} (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) (g45 : g 45 = gotAddr "memcpy")
    (hw47 : ∀ i < 8, ∃ x ∈ σ.live, InRange x.1 x.2 (g 47 + BitVec.ofNat 64 i))
    (hw49 : ∀ i < 8, ∃ x ∈ σ.live, InRange x.1 x.2 (g 49 + BitVec.ofNat 64 i)) :
    ∀ r b n, (cReady.regions g)[r]? = some (b, n) → r ∉ wIdx → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := by
  have hRg : cReady.regions g = baseRegions c ++ [(g 45, 8), (g 47, 8), (g 49, 8)] :=
    hg.regions 1873 [(.rbx, .var 47)] (pw ++ []) [(45, 8), (47, 8), (49, 8)]
      [(.var 47, 14, 0), (lastAt, 15, 0)] (13 :: [14, 15]) [] [] 1880 [(gotLabel "memcpy", 13)] [] []
  intro r b n hr hw i hi
  rw [hRg] at hr
  by_cases h13 : r < 13
  · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at hr
    exact base_ro hL h henv hr hw hi
  rw [List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length] at hr
  rcases (show r - 13 = 0 ∨ r - 13 = 1 ∨ r - 13 = 2 ∨ 3 ≤ r - 13 by omega) with e | e | e | e
  · rw [e] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    rw [g45]
    exact got_ro h (by decide) hi
  · rw [e] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    obtain ⟨x, hx, hin⟩ := hw47 i hi
    exact Merge.live_off h hx hin
  · rw [e] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    obtain ⟨x, hx, hin⟩ := hw49 i hi
    exact Merge.live_off h hx hin
  · rw [List.getElem?_eq_none (by simp; omega)] at hr
    cases hr

/-! ## The call -/

/-- **`wReady`'s call of `Prediction::own(bounds[0], bounds[segs])`**, from `cReady` (ghosts `g`,
`BaseG`, `memcpy`'s GOT slot at `45`, the bounds' pointer `bp` at `47` and at the frame's word
`112`, `&bounds[segs]` at `49`) at `Ready`'s machine `st`: from the call leaf (the leaf writes only
the return address's slot, `hsoL`), the call returns to `cOwn` with the facts `P'`, given from
`OwnPost` (the runtime's post with the result's `16` bytes at `R + 1024` written, the live blocks
kept, the result's words `own32`), `Sofar` after it and the direction flag clear (`hP'`); or the run
stops. -/
theorem own_step (hL : Layout c)
    (hown : OwnSpecA c.rt (c.S + WalkMem.walkFrame - ownFrame))
    {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st : MachineState}
    (hR : Ready c s t yp p n es' bl own σ tb st) {it bp : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) (g45 : g 45 = gotAddr "memcpy") (g47 : g 47 = bp)
    (g49 : g 49 = bp + BitVec.ofNat 64 (8 * segmentCount n c.threads))
    (h112 : WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cReady P g st c.rel)
    {st1 : MachineState} (hm : Match (cReady.envAt c.k g st.data) wReady.S0 st1.data)
    (hsoL : SameOutside st.data.dmem st1.data.dmem
      (InLim (cReady.envAt c.k g st.data) [(0, 0, 8)]))
    (hpc : Stop.Ok (cReady.envAt c.k g st.data) c.k st1
      (.call "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segmentsNtB2_10Prediction3own" 1880))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ (st2 : MachineState) (σ' : RtState),
      RtPost c.rt (c.S + WalkMem.walkFrame) σ σ' (InRange (c.R + 1024#64) 16) st1.data st2.data →
      (∀ b, b ∈ σ'.live ↔ b ∈ σ.live) → Sofar c σ' (bl ++ own) tb st2.data.dmem →
      (∀ i (hi : i < 4), WordAt st2.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 (4 * i)) 4
        ((own32 p ((Pass.bs n c.threads).getD 0 0)
          ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0))[i]'(by
            simp [own32]; omega))) →
      st2.data.df = false →
      P' (gC [] [] [(0, 1032, 50), (0, 1040, 51)] (cReady.envAt c.k g st.data) st2.data)
        st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cOwn P'
      (gC [] [] [(0, 1032, 50), (0, 1040, 51)] (cReady.envAt c.k g st.data) st2.data) st2 c.rel ∨
      AllocAbort st2) st1 := by
  set E := cReady.envAt c.k g st.data
  obtain ⟨hrspS, hrdiS, hrsiS, hrdxS, hrcxS⟩ := wReady_callRegs
  have hso := hR.base.sofar
  have htb := hR.env.1.table.1
  obtain ⟨-, hR8, -, -, h2⟩ := hso.toNats
  have hnw8 : NoWrap (c.R - 8#64) 8 := by
    unfold NoWrap at h2 ⊢
    rw [hR8]
    omega64
  -- the template's regions
  have hRg : cReady.regions g = baseRegions c ++ [(g 45, 8), (g 47, 8), (g 49, 8)] :=
    hg.regions 1873 [(.rbx, .var 47)] (pw ++ []) [(45, 8), (47, 8), (49, 8)]
      [(.var 47, 14, 0), (lastAt, 15, 0)] (13 :: [14, 15]) [] [] 1880 [(gotLabel "memcpy", 13)] [] []
  have hreg0 : E.regions[0]? = some (c.R - 8#64, 2456) :=
    show (cReady.regions g)[0]? = _ by rw [hRg]; rfl
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq hreg0
  have hb14 : E.base 14 = bp :=
    Env.base_eq (n := 8) (show (cReady.regions g)[14]? = _ by rw [hRg, g47]; rfl)
  have hb15 : E.base 15 = bp + BitVec.ofNat 64 (8 * segmentCount n c.threads) :=
    Env.base_eq (n := 8) (show (cReady.regions g)[15]? = _ by rw [hRg, g49]; rfl)
  -- the bounds
  obtain ⟨bp', hbp', -, hbw, hbo, -⟩ := hR.bounds
  have ebp : bp' = bp := BitVec.eq_of_toNat_eq (hbp'.2.symm.trans h112.2)
  rw [ebp] at hbw hbo
  have hσB : (bp, 8 * (segmentCount n c.threads + 1)) ∈ σ.live := (hR.ownLive _ hbo).1
  have e0 : bp + BitVec.ofNat 64 0 = bp := BitVec.add_zero bp
  have hw0 : WordAt st.data.dmem bp 8 ((Pass.bs n c.threads).getD 0 0) := by
    have := hbw 0 (by omega)
    rwa [Nat.mul_zero, e0] at this
  have hwL : WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * segmentCount n c.threads)) 8
      ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0) := hbw _ (by omega)
  have eL : bp + BitVec.ofNat 64 (8 * segmentCount n c.threads) + BitVec.ofNat 64 0 =
      bp + BitVec.ofNat 64 (8 * segmentCount n c.threads) := BitVec.add_zero _
  have htwo : ∀ j ≤ segmentCount n c.threads, 2 ≤ (Pass.bs n c.threads).getD j 0 := fun j hj ↦ by
    show 2 ≤ (ProverAsm.Model.Segments.bounds n (segmentCount n c.threads)).getD j 0
    rw [ProverAsm.Model.Segments.bounds_getD hj]
    exact Nat.le_trans (by decide) (ProverAsm.Model.Segments.firstIter_le_bound _ _ _)
  -- the call's registers
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspS]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = c.R + 1024#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdiS, show (Sym.ptr 0 1032 : Sym) = Sym.ptr 0 ((1032 : Nat) : Int) from rfl,
      eval_ptr hreg0]
    exact Merge.frame_add c 1024
  have hrsi1 : reg st1.data .rsi = c.R + 328#64 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsiS, show (Sym.ptr 0 336 : Sym) = Sym.ptr 0 ((336 : Nat) : Int) from rfl,
      eval_ptr hreg0]
    exact Merge.frame_add c 328
  have hrdx1 : (reg st1.data .rdx).toNat = (Pass.bs n c.threads).getD 0 0 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdxS]
    show (E.load 14 0 8).toNat = _
    rw [ProverX64V3Clmul.Trace.eval_load (show WordAt E.mem0 (E.base 14 + BitVec.ofNat 64 0) 8 _ by
        rw [hb14, e0]; exact hw0), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Merge.wordAt8_lt hw0)]
  have hrcx1 : (reg st1.data .rcx).toNat =
      (Pass.bs n c.threads).getD (segmentCount n c.threads) 0 := by
    show (st1.data.regs.get64 .rcx).toNat = _
    rw [hm.regs .rcx _ hrcxS]
    show (E.load 15 0 8).toNat = _
    rw [ProverX64V3Clmul.Trace.eval_load (show WordAt E.mem0 (E.base 15 + BitVec.ofNat 64 0) 8 _ by
        rw [hb15, eL]; exact hwL), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Merge.wordAt8_lt hwL)]
  -- the leaf writes only the return address's slot
  have hkeep : ∀ q, ¬ InRange (c.R - 8#64) 8 q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ hsoL q fun hl ↦ hq (inLim_ret hreg0 hnw8 hl)
  have hW : ∀ q, InLim E [(0, 0, 8)] q → Wable c (bl ++ own) q := fun q hq ↦
    .inl (Merge.frameLim_scratch hso hreg0 (by decide) hq)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 : Sofar c σ (bl ++ own) tb st1.data.dmem := hso.write hW hsoL hk1
  have htb1 : DlogTableAt σ st1.data.dmem tb :=
    htb.of_agree fun q hq ↦ hsoL q fun hl ↦ (hso.wOk q (hW q hl)).2.1 hq
  -- the prediction and `LOW`, kept by the leaf
  obtain ⟨hc, hd, -, hpr, -, hcO, hdO, -⟩ := hR.pred
  have hcL : ∀ b ∈ hc.block 8, b ∈ σ.live := fun b hb ↦ (hR.ownLive b (hcO hb)).1
  have hdL : ∀ b ∈ hd.block 8, b ∈ σ.live := fun b hb ↦ (hR.ownLive b (hdO hb)).1
  have hpr1 : PredAt st1.data.dmem (c.R + 328#64) hc hd p := hpr.agree
    (fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkeep _ (notRet_frame hso (by omega)))
    (fun i hi j hj ↦ by
      obtain ⟨hx, hle⟩ := vec_live hpr.cursors hcL (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkeep _ (notRet_live hso hx (inRange_base_add (show 8 * i + j < 8 * hc.cap.toNat by
        omega))))
    (fun i hi j hj ↦ by
      obtain ⟨hx, hle⟩ := vec_live hpr.dcurs hdL (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkeep _ (notRet_live hso hx (inRange_base_add (show 8 * i + j < 8 * hd.cap.toNat by
        omega))))
  have hlowM : (addrOf ownLowLabel, 4) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hlowA := hR.pre.segRoArea hlowM
  have hlowB : BytesAt st.data.dmem (addrOf ownLowLabel) [0, 0, 1, 0] := hR.pre.segRo.1.2.2.2.1
  have hpre : OwnPre c.rt (c.S + WalkMem.walkFrame - ownFrame) σ p hc hd st1.data :=
    ownPre_ready hL hso1 hrsp1 (hm.df.trans hR.base.df) hpr1 hcL hdL
      ⟨fun i hi ↦ hk1 _ (hlowA.1 i hi), hlowA.2.1, fun i hi ↦ hlowA.2.2.1 i hi,
        fun i hi ↦ hlowA.2.2.2 i hi⟩
      (fun i hi ↦ (hkeep _ (notRet_off hso (hlowA.2.2.1 i (by simpa using hi)))).trans (hlowB i hi))
      hrdi1 hrsi1 (by rw [hrdx1]; exact htwo 0 (Nat.zero_le _))
      (by rw [hrcx1]; exact htwo _ (Nat.le_refl _))
  -- the call's effect: its result in the frame's range `1032`-`1048`
  have hGin : ∀ a, InRange (c.R + 1024#64) 16 a → InLim E [(0, 1032, 1048)] a := fun a ha ↦ by
    obtain ⟨-, -, hR, h1, -⟩ := hso.toNats
    have hn := segRunFrame_eq
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
    have e : c.R + 1024#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (1024 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hlt : c.R.toNat + (1024 + i) < 2 ^ 64 := by
      unfold NoWrap at h2
      rw [hR]
      omega64
    refine ⟨(0, 1032, 1048), List.mem_singleton_self _, c.R - 8#64, 2456, hreg0, ?_, ?_⟩
    · show (c.R - 8#64).toNat + 1032 ≤ (c.R + 1024#64 + BitVec.ofNat 64 i).toNat
      rw [e, ownToNat_add hlt, hR, hR8]
      omega
    · show (c.R + 1024#64 + BitVec.ofNat 64 i).toNat < (c.R - 8#64).toNat + 1048
      rw [e, ownToNat_add hlt, hR, hR8]
      omega
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) →
      ∀ i < k, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b k hr i hi ↦ hk1 _ (hA.wf.mapped r b k hr i hi)
  have hro := cReady_ro hL hso hR.env.1 hg g45
    (fun i hi ↦ ⟨_, hσB, by
      rw [g47]
      exact inRange_base_add (show i < 8 * (segmentCount n c.threads + 1) by omega)⟩)
    (fun i hi ↦ ⟨_, hσB, by
      rw [g49, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_base_add
        (show 8 * segmentCount n c.threads + i < 8 * (segmentCount n c.threads + 1) by omega)⟩)
  have happ : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) → ∀ i < k,
      ¬ (σ.own (b + BitVec.ofNat 64 i) ∨
        scratch st1.data (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 i)) := by
    intro r b k hr i hi
    by_cases hw : r ∈ wIdx
    · have hb : (baseRegions c)[r]? = some (b, k) :=
        (hg.region_base (i := 1873) (regs := [(.rbx, .var 47)]) (words := pw ++ [])
          (rs := [(45, 8), (47, 8), (49, 8)]) (al := [(.var 47, 14, 0), (lastAt, 15, 0)])
          (ro := 13 :: [14, 15]) (born := []) (vregs := []) (ret := 1880)
          (labs := [(gotLabel "memcpy", 13)]) (bnds := []) (dty := []) (wIdx_lt r hw)).symm.trans hr
      have hno := not_out_of_wIdx hw hb hi
      rintro (ho | hs)
      · exact hno (hso1.out_of_own ho)
      · exact hno (hso1.out_of_calleeScratch hL hrsp1 hs)
    · obtain ⟨h1, h2⟩ := hro r b k hr hw i hi
      rintro (ho | hs)
      · exact h1 ho
      · exact h2 (scratchRet_of_scratch (scratch_callee hrsp1 hs))
  refine At2.callS (Stp := AllocAbort) (B := cOwn) (P' := P') (H' := NoH) hA hm hpc
    (hown σ p hc hd) hpre rfl (σ := []) (res := []) (resM := [(0, 1032, 50), (0, 1040, 51)])
    (p := 14) (lim := [(0, 0, 2400)]) (clim := [(0, 1032, 1048)]) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + WalkMem.walkFrame) a ∨
      (st1.data.dmem.get? a).isNone) ok_Ready.1 fun st2 hpost ↦ ?_
  obtain ⟨σ', hpost', hgift, hlive, hwords, hdf2, hhole⟩ := hpost
  rw [own_stack, hrdi1] at hpost'
  rw [hrdi1, hrdx1, hrcx1] at hwords
  -- `Sofar` after the call: no block handed out
  have hso2 : Sofar c σ' (bl ++ own) tb st2.data.dmem :=
    Sofar.call hso1 (S' := c.S + WalkMem.walkFrame) (G := InRange (c.R + 1024#64) 16) rfl
      (fun q hq ↦ scratch_callee hrsp1 hq)
      (fun q hq ↦ .inl (Merge.frameLim_scratch hso1 hreg0 (by decide) (hGin q hq))) htb1 hpost'
      hgift hhole (nb := []) (fun b hb ↦ by cases hb) fun x ↦ by rw [hlive x]; simp
  set g' := gC [] [] [(0, 1032, 50), (0, 1040, 51)] E st2.data
  have hg' : BaseG c it g' :=
    Merge.baseG_of_low hg fun j hj ↦ gC_own (fun _ ↦ rfl) (by omega) (by omega)
  have hRb : ∀ r, r < 13 → (cOwn.envAt c.k g' st2.data).regions[r]? = (baseRegions c)[r]? :=
    fun r hr ↦ hg'.region_base (i := 1880) (regs := []) (words := pw ++ ownW) (rs := [(45, 8)])
      (al := []) (ro := [13]) (born := []) (vregs := []) (ret := 1932)
      (labs := [(gotLabel "memcpy", 13)]) (bnds := []) (dty := []) hr
  refine ⟨CallEff.of_rt_in hpost' hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
      (fun a ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha)) hGin hmapped happ,
    (fun q hq ↦ by cases hq), fresh2_none (by decide), (fun q hq ↦ by cases hq), fun q hq ↦ ?_,
    fun a h ↦ ?_, hP' st2 σ' hpost' hlive hso2 hwords hdf2⟩
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ Serial.spillAligned ++ [] := hq
    rw [List.append_nil] at hq'
    exact spill_ok hg' hL ((hRb 0 (by decide)).trans rfl) ((hRb 10 (by decide)).trans rfl)
      ((hRb 11 (by decide)).trans rfl) q hq'
  · -- the frame
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) ok_Ready.2.1
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
