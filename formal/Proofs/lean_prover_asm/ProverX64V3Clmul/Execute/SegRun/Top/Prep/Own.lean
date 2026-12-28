module

public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.Reorder
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRo
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Runtime.Common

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
- the call's effect (`CallEff.of_rtpost_in`): its result in the leaf's frame range `1032`-`1048`
  (`hGin`), the template's other regions neither the runtime's nor on the callee's stack
  (`cReady_ro`, as `Merge.cHead_ro`);
- `Sofar` after the call (`Sofar.call`, no block handed out: `OwnPost`'s live blocks are the
  caller's).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt NotOwned InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions runRoData)
open ProverX64V3Clmul.Execute.SegRun (ownLowLabel PredAt predBytes)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)
open ProverAsm.Commit.X64 (inRange_sub not_inRange_of_apart')
/-- `omega` with `2 ^ 64` generalized (rule 34). -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))
public section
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
end
public section
variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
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
    obtain ⟨h1, h2, -⟩ := h.reads _ (c.E.topoReads σ (c.virt d) c.threads h.pool i hi)
    exact ⟨h1, h2⟩

/-- **A runtime symbol's GOT slot** is neither the runtime's nor on the call's stack. -/
theorem got_ro {d : DataMem} (h : Sofar c σ lv tb d) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨(h.got.1 l hl).2.2 i hi, h.rtPre.2.2.2.2.2 l hl i hi⟩

end
end ProverX64V3Clmul.Execute.SegRun.Top.Prep
