module

public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Mem
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.State
public import Elf.X64.Sym.Types
public import Elf.X64.Sym.Walk
public import ProverAsm.FieldLanes.X4
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.Execute.MemFacts
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.Common

/-!
# `segments::run`'s tail (x86-64): its walks' environment

Every walk of the tail runs in one environment (`tEnv`): the frame (`2456` bytes from `R - 8`), the
GOT slots of `free` and `memcpy`, the result's bytes (through the frame's word `320`); all but the
frame and the result read-only. `tS` is the symbolic state at each walk's start.

- `tEnv_wf`, `tEnv_match`: well formed, and matched by a machine of the tail's run;
- `tload`, `tgot`: the frame's words and the slots as the walks load them;
- `leaf_call`: a call leaf's memory and RSP;
- `TRun.at_leaf`: the run at a leaf that wrote nothing.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
/-- The walks' symbolic state: RSP at `R` (`8` into region `0`), the two GOT slots, the result's
address in the frame's word `320`. -/
def tS : SState :=
  initRo [1, 2] [2456, 8, 8, 104] [(.rsp, .ptr 0 8)] [(gotLabel "free", 1), (gotLabel "memcpy", 2)]
    [] [(.load 0 328 8, 3, 0)]
/-- The environment's regions. -/
def tRegions [Kraken.Labels] (c : Ctx) : List Region :=
  [(c.R - 8#64, 2456), (gotAddr "free", 8), (gotAddr "memcpy", 8), (c.res, 104)]
/-- **The walks' environment** at the machine `m`, their calls returning to `ret`. -/
def tEnv [Kraken.Labels] (c : Ctx) (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m (tRegions c) (ret := ret) with roRegions := [1, 2] }
end
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds : List Region} {tb : Option GPowHdr}
  {me m : MachineData} {X : BitVec 64 → Prop} {ret : BitVec 64}
/-- The result's bytes are apart from a GOT slot. -/
theorem res_got (hso : Sofar c σ lv tb me.dmem) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart c.res 104 (gotAddr l) 8 :=
  apart_of_inRange (by decide) (by decide) fun q h1 h2 ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.exists h2
    exact (hso.wOk _ (.inr ⟨(c.res, walkResBytes), List.mem_append_left _ List.mem_cons_self,
      h1⟩)).2.2.2.1 l hl i hi rfl
/-- The frame is apart from a GOT slot. -/
theorem frame_got (hso : Sofar c σ lv tb me.dmem) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart (c.R - 8#64) 2456 (gotAddr l) 8 :=
  apart_of_inRange (by decide) (by decide) fun q h1 h2 ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.exists h2
    exact hso.rtPre.2.2.2.2.2 l hl i hi (hso.frame_stack h1)
/-- **The environment is well formed.** -/
theorem tEnv_wf (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv) (D : TRun c σ X me ds σ' m) :
    (tEnv c m ret).WFRo := by
  have hg : ∀ l ∈ runtimeSyms, Mapped m.dmem (gotAddr l) 8 ∧ NoWrap (gotAddr l) 8 := fun l hl ↦
    have h := D.frame.2.2.2.2.2.1.1 l hl
    ⟨h.1.1, h.2.1⟩
  have hf : (("free" : Label)) ∈ runtimeSyms := by decide
  have hm : (("memcpy" : Label)) ∈ runtimeSyms := by decide
  have hFR : Apart (c.R - 8#64) 2456 c.res 104 :=
    hL.apart 0 1 (c.R - 8#64, 2456) (c.res, 104) (by decide) (by decide) rfl rfl
  have hfm : Mapped m.dmem (c.R - 8#64) 2456 := fun i hi ↦
    have hs := hso.frame_stack (ProverX64V3Clmul.Hints.inRange_off0 hi)
    D.frame.1 _ (fun h ↦ h.elim (hso.rtPre.2.2.2.1 _ hs) (stk_off hso hd hs)) (hso.stack_mapped hs)
  have hrm : Mapped m.dmem c.res 104 := fun i hi ↦
    have hq := ProverX64V3Clmul.Hints.inRange_off0 (b := c.res) hi
    have hs := (hso.obj_safe hL (r := (c.res, walkResBytes)) List.mem_cons_self hq).1
    D.frame.1 _ (fun h ↦ h.elim hs.1 fun ⟨b, hb, hin⟩ ↦ KeccakGkr.not_inRange_of_apart'
      (hL.objs_noWrap (c.res, walkResBytes) List.mem_cons_self) (hso.apart.2.2 b (hso.live_of_lv (hd b hb))).2.1
      (hso.objsLive (c.res, walkResBytes) List.mem_cons_self b (hso.live_of_lv (hd b hb))) hq hin) hs.2
  refine Env.wf_of_ro ⟨⟨hfm, Prep.frame_noWrap hL⟩, hg _ hf, hg _ hm,
    ⟨hrm, hL.objs_noWrap (c.res, 104) List.mem_cons_self⟩, trivial⟩
    fun r r' b b' n n' hro hne hb hb' ↦ ?_
  change r ∉ [1, 2] at hro
  change (tRegions c)[r]? = some (b, n) at hb
  change (tRegions c)[r']? = some (b', n') at hb'
  have key : ∀ {k : Nat} {x : Region}, (tRegions c)[k]? = some x → k < 4 := fun h ↦
    (List.getElem?_eq_some_iff.mp h).1
  have h1 := key hb
  have h2 := key hb'
  have hr : r = 0 ∨ r = 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hro
    omega
  have hr' : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 := by omega
  rcases hr with rfl | rfl <;> cases hb <;> rcases hr' with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | cases hb'
  · exact frame_got hso hf
  · exact frame_got hso hm
  · exact hFR
  · exact Merge.apart_swap hFR
  · exact res_got hso hf
  · exact res_got hso hm
/-- **A frame's word, as the walks load it.** -/
theorem tload {o n v : Nat} (h : WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v) :
    (Sym.load 0 (o + 8) n).eval (tEnv c m ret) = BitVec.ofNat 64 v := by
  show (tEnv c m ret).load 0 (o + 8) n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf,
    show (tEnv c m ret).base 0 = c.R - 8#64 from Env.base_eq rfl, ← h.2]
  congr 2
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
/-- **A GOT slot's function, as the walks load it**: region `r` the slot of `l`. -/
theorem tgot (D : TRun c σ X me ds σ' m) {l : Label} (hl : l ∈ runtimeSyms) {r : Nat}
    (hr : (tEnv c m ret).base r = gotAddr l) :
    (Sym.load r 0 8).eval (tEnv c m ret) = (Kraken.label! l).toBitVec := by
  have h : WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat :=
    (D.frame.2.2.2.2.2.1.1 l hl).1
  show (tEnv c m ret).load r 0 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hr, show (tEnv c m ret).mem0 = m.dmem from rfl,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.2]
  simp
/-- **A machine of the run matches the walks' state.** -/
theorem tEnv_match (D : TRun c σ X me ds σ' m) (h320 : WordAt m.dmem (c.R + 320#64) 8 c.res.toNat) :
    Match (tEnv c m ret) tS m := by
  have e : (Sym.load 0 328 8).eval (tEnv c m ret) = c.res := by
    have h := tload (ret := ret) (o := 320) h320
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h
  exact match_ofMachine_ro (m := m) (vars := fun _ ↦ 0) (ret := ret) (ro := [1, 2])
    (sregions := [2456, 8, 8, 104]) (bounds := []) (aliases := [(.load 0 328 8, 3, 0)])
    (known := [(.rsp, .ptr 0 8)]) (labels := [(gotLabel "free", 1), (gotLabel "memcpy", 2)])
    (LoopEnv.regionsOk_snd (tRegions c))
    ⟨(D.rsp.trans (Ends.R_sub_add c.R).symm).trans
      (by show _ = (tEnv c m ret).base 0 + BitVec.ofInt 64 8; rfl), trivial⟩
    ⟨rfl, rfl, trivial⟩ trivial
    ⟨e.trans (by
      show c.res = (tEnv c m ret).base 3 + BitVec.ofInt 64 0
      rw [show (tEnv c m ret).base 3 = c.res from Env.base_eq rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]), trivial⟩
/-- RSP at a leaf whose RSP is `.ptr 0 8`: `R`. -/
theorem tEnv_rsp : (Sym.ptr 0 8).eval (tEnv c m ret) = c.R := by
  show (tEnv c m ret).base 0 + BitVec.ofInt 64 8 = c.R
  rw [show (tEnv c m ret).base 0 = c.R - 8#64 from Env.base_eq rfl]
  exact Ends.R_sub_add c.R
/-- **A leaf that wrote nothing**, RSP `R`: the run at it. -/
theorem TRun.at_leaf (D : TRun c σ X me ds σ' m) (hwf : (tEnv c m ret).WFRo) {lf : Leaf}
    {sp : LSpec} (his : LeafIs lf sp) {m' : MachineData} (hm : Match (tEnv c m ret) lf.S m')
    (hmem : sp.mem = []) (hrsp : (.rsp, .ptr 0 8) ∈ sp.regs) : TRun c σ X me ds σ' m' :=
  D.congr (hm.dmem_eq_ro hwf (his.2.2.1.trans hmem))
    ((his.reg hm hrsp).trans (tEnv_rsp.trans D.rsp.symm)) hm.df
/-- **A call leaf**: its only write the return address at `R - 8`, RSP `R - 8`. -/
theorem leaf_call (hwf : (tEnv c m ret).WFRo) {S : SState} {m' : MachineData}
    (hm : Match (tEnv c m ret) S m') (hmem : S.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrsp : S.reg .rsp = some (.ptr 0 0)) : Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (InRange (c.R - 8#64) 8) ∧ rspOf m' = c.R - 8#64 := by
  have hb0 : (tEnv c m ret).base 0 = c.R - 8#64 := Env.base_eq rfl
  refine ⟨hm.kept_ro hwf, fun q hq ↦ hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ hq ?_, ?_⟩
  · rw [hmem, List.mem_singleton] at hw
    subst hw
    have hb : (tRegions c)[0]? = some (b', sz) := hb'
    cases hb
    have hnw := hwf.noWrap 0 _ _ hb'
    rw [ProverX64V3Clmul.Runtime.inRange_iff (Nat.le_trans (Nat.add_le_add_left (by decide) _) hnw)]
    change (c.R - 8#64).toNat + 0 ≤ q.toNat at h1
    change q.toNat < (c.R - 8#64).toNat + 0 + 8 at h2
    omega
  · show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (tEnv c m ret).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
