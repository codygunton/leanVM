module

public import ProverAsm.Contract.Prove.PublishAdmit
public import ProverAsm.Contract.Prove.LayoutCall
import ProverAsm.Heavy

/-!
# From any entry of `cpu::prove` to the entry of `layout::build`

- `AtBuildStart`: the state at directive 118 of `prove_execution`, for a pool that is set up or not;
- `ExecEntry.buildStart`: it holds after `layout_of`'s stretch, from `prove_execution`'s entry. It is a fact of the state, not of the way there;
- **`publish_to_build`**: a call of `cpu::prove` reaches 23, 69 and 118 with one number of pages `P`, or the range refusal, or a stop. Each arrival is a state that the run
  passes. It is not said to be the first one with its pc.

`entry_at118` has the same cut for the call in Prove. Here the entry is any state with `PublishStart`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headRepr_run)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-- **At directive 118** of `prove_execution`, at `m1` with the runtime at `σ1`, in the call of `cpu::prove` from `m0` (`σ0`), after `layout_of`'s stretch from `d` (`σ`):

- `layout` to `rate`: the stretch's postcondition, the registers and the frame; `same`: the program's and the public input's bytes are the caller's, the input's address is in
  the frame (`slot`);
- `prog` to `nodup`: the program, the run and the lanes in their blocks, all live, the run's each listed once;
- `state`, `image`: the shared memory's state and the image;
- `args` to `inputs`: `a` is the build's argument for this run, in each memory with the same input bytes, off the runtime's memory and the build's stack;
- `owned` to `seedOff`: what the build reads, drops and leaves alone is live and apart;
- `pool`: the pool before its first use or between two dispatches, off all these regions. -/
structure AtBuildStart [Host] {Block : Type} (rt : Runtime) (tb : BitVec 64) (tlsOff S : Nat) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData)
    (σ1 : RtState) (H : BitVec 64 → Prop) (a : BuildArgs) (m1 : MachineData) : Prop where
  layout : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1
  rsp : rspOf m1 = rspOf d
  df : m1.df = false
  align : (rspOf m1).toNat % 16 = 0
  liveIn : proveBuildLoc.liveIn m1
  frame : OwnFrame σ1 2888 m1
  run : RtPre rt (S + 8) σ1 m1
  progPtr : proveBuildLoc.program m1 = reg m0 .rsi
  rate : (reg m1 .r13).toNat = ρ
  slot : WordAt m1.dmem (frameAt m1 472) 8 (reg m0 .r8).toNat
  same : ∀ q, InRange (reg m0 .rsi) 216 q ∨ InRange (reg m0 .r8) 48 q → m1.dmem.get? q = m0.dmem.get? q
  prog : shimRepr.programAt m1.dmem (reg m0 .rsi) program bl
  exec : (runRepr Block).execAt m1.dmem (proveBuildLoc.exec m1) e ebl
  lanes : (runRepr Block).vecAt m1.dmem (proveBuildLoc.blocks m1) ks kbl
  wrap : NoWrap (proveBuildLoc.exec m1) 296 ∧ NoWrap (proveBuildLoc.blocks m1) 24
  live : ∀ b ∈ bl ++ (ebl ++ kbl), b ∈ σ1.live
  nodup : (ebl ++ kbl).Nodup
  state : (publishVocab tb tlsOff σ0 m0 m0.dmem).topoed.Sh.At σ1 m1.dmem H
  image : ImageHere proveImage (S + 8) σ1 tb tlsOff m1
  args : ∃ g buf cap inputs, a = argsOf e g program ks buf cap (proveLayoutOfLoc.layoutRs d) inputs
  at_ : ∀ d', (∀ q, a.inputs q → d'.get? q = m1.dmem.get? q) → a.At proveBuildLoc m1 d'
  layoutOff : LayoutOff proveBuildLoc a m1
  inputs : ∀ q, a.inputs q → ¬ σ1.own q ∧ ¬ scratchRet m1 (S + 8) q ∧ (InRange (rspOf m1) 2888 q → InRange (proveBuildLoc.layout m1) 208 q)
  owned : ∀ b ∈ dropBlocks a m1 ++ layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) ++ (bl ++ gPowBlocks m1.dmem), b ∈ σ1.live
  heldOff : RegionsApart (bl ++ gPowBlocks m1.dmem) (dropBlocks a m1)
  frameOff : RegionsApart [(rspOf m1, 2888)] (buildReads proveBuildLoc m1 ++ dropBlocks a m1)
  regions : Regions σ1 m1 (S + 8) (buildReads proveBuildLoc m1 ++ dropBlocks a m1)
  progOwned : ProverAsm.Contract.Layout.vecBlock m1.dmem (proveBuildLoc.program m1) 48 ∈ bl ++ gPowBlocks m1.dmem
  stackLive : StackOffLive σ1 (buildStack (S + 8) m1).1 (S + 8 + 8)
  stackImage : RegionsApart (imageRegions proveImage tb) [buildStack (S + 8) m1]
  seedWrap : ∀ r ∈ seedBytes (reg m0 .r8) m1, NoWrap r.1 r.2
  seedImage : RegionsApart (seedBytes (reg m0 .r8) m1) (proveImage.writable ++ proveImage.cells tb)
  seedOff : ∀ q, InRegions (seedBytes (reg m0 .r8) m1) q →
    ¬ σ1.own q ∧ ¬ scratchRet m1 (S + 8) q ∧ ¬ InRange (rspOf m1) 2888 q ∧ ∀ b ∈ σ1.live, ¬ InRange b.1 b.2 q
  pool : (∃ line, ColdAt proveImage rt σ1 tb tlsOff line m1 ∧
      RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line] (buildRegions (S + 8) (reg m0 .r8) bl a m1)) ∨
    ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ T < 2 ^ 64 ∧ PoolReady σ1 T pool wp (tb + addrOf workerIdDtpoffLabel) sc m1.dmem ∧
      (2 ≤ T → PoolPlaces σ1 T pool wp (tb + addrOf workerIdDtpoffLabel) sc m1.dmem) ∧ ScratchPre T sc (buildRegions (S + 8) (reg m0 .r8) bl a m1) ∧
      BlocksOffPool σ1 pool wp T sc.tbs m1.dmem (buildRegions (S + 8) (reg m0 .r8) bl a m1)

end

public section

variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S So Sc Sl : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ0 σ σ1 : RtState} {H0 H : BitVec 64 → Prop} {m0 mx d m1 : MachineData}

/-- **The state at 118 from `prove_execution`'s entry**, for a run with no unwritten reads. -/
theorem ExecEntry.buildStart (E : ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx)
    (ha : ExecutionArgs m0 mx) (hA : At69 mx d) (hn : (ebl ++ kbl).Nodup) (hu : e.unconstrainedReads = []) (hok : LayoutOfFragOkAt rt (S + 8) σ σ1 d m1) :
    ∃ a, AtBuildStart rt tb off S program bl e ks ebl kbl ρ σ0 m0 σ d σ1 H a m1 := by
  obtain ⟨⟨-, -, hprog, hex, hvec, hlive, -, -, hr9, -, -, hobj⟩, -⟩ := id E.pre
  rw [List.append_assoc] at hlive
  obtain ⟨bs, F⟩ := E.facts118 hA hok
  obtain ⟨-, -, -, -, hregs, hslots, -⟩ := id hok
  obtain ⟨-, p118, x118, v118⟩ := run_at118 F hprog hex hvec
  obtain ⟨g, buf, cap, inputs, B⟩ := argBytes_of_at118 F hu hprog hex hvec
  obtain ⟨-, hoff⟩ := layout_facts118 F B
  obtain ⟨hrt, hfrm, hlv⟩ := frame_facts118 F
  have hst := E.state118 hA hok
  have hI := E.image118 hA hok
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := E.admit118 hA hok hst.1.1 F B
  have hpool := pool_admit hst.1.1 hI F.rt1 k6
  rw [ha.r8] at k9 k10 k11 hpool
  have fr : ∀ {i}, i < 2888 + 8 → Fragment.InFrag m1 2888 (Statement.Commit.off (rspOf m1 - BitVec.ofNat 64 8) i) := fun hi ↦ inRange_offset hi
  have mine : ∀ {q}, CallerByte noHold (S + hF.P + 8) mx σ1 m1 q →
      ¬ σ1.own q ∧ ¬ scratchRet m1 (S + 8) q ∧ (InRange (rspOf m1) 2888 q → InRange (proveBuildLoc.layout m1) 208 q) := fun hc ↦
    ⟨hc.own, fun hx ↦ hc.stack (E.stack118 hA F.rsp (Nat.lt_of_lt_of_le hx (by omega))), fun hx ↦ absurd (F.stack1 _ (.inr (rsp_frag hx))) hc.stack⟩
  refine ⟨_, {
    layout := hok
    rsp := F.rsp
    df := F.layout.df
    align := by rw [F.rsp]; exact F.align
    liveIn := F.liveIn
    frame := {
      low := by rw [F.rsp]; exact F.own.low
      top := by rw [F.rsp]; exact F.own.top
      map := fun i hi ↦ (hfrm _ (rsp_frag (inRange_offset hi))).1
      own := fun i hi ↦ (hfrm _ (fr hi)).2.1
      got := fun l hl i hi hx ↦ (hfrm _ hx).2.2 l hl i hi (inRange_self (by decide))
      live := hlv }
    run := hrt
    progPtr := F.program.trans ha.rsi
    rate := by
      rw [show reg m1 .r13 = reg d .r9 from hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc]), show reg d .r9 = reg mx .r9 from hA.args .r9 (by simp)]
      exact hr9
    slot := by
      have h := hslots (frameAt d 472, 8, (reg d .r8).toNat) (by simp [proveLayoutOfLoc])
      rw [show reg d .r8 = reg m0 .r8 from (hA.args .r8 (by simp)).trans ha.r8] at h
      rwa [show frameAt m1 472 = frameAt d 472 from by unfold frameAt; rw [F.rsp]]
    same := fun q hq ↦ by
      refine Eq.trans ?_ (ha.same q hq)
      rw [← ha.rsi, ← ha.r8] at hq
      have key : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], InRange o.1 o.2 q →
          m1.dmem.get? q = mx.dmem.get? q := fun o ho hin ↦ by
        obtain ⟨i, hi, rfl⟩ := range_offset hin
        exact ((E.carry118 hA hok).1 _ ((hobj o ho).1 i hi) ((hobj o ho).2.2 i hi).1 ((hobj o ho).2.2 i hi).2).1
      exact hq.elim (key (reg mx .rsi, 216) (by simp)) (key (reg mx .r8, 48) (by simp))
    prog := by rw [← ha.rsi]; exact p118
    exec := by rw [F.exec]; exact x118
    lanes := by rw [F.lanes]; exact v118
    wrap := by rw [F.exec, F.lanes]; exact ⟨(hobj (reg mx .rdx, 296) (by simp)).2.1, (hobj (reg mx .rcx, 24) (by simp)).2.1⟩
    live := fun b hb ↦ (F.old b hb).2.1
    nodup := hn
    state := hst
    image := hI
    args := ⟨g, buf, cap, inputs, rfl⟩
    at_ := B.at_
    layoutOff := hoff
    inputs := fun q hq ↦ ?_
    owned := k1
    heldOff := k2
    frameOff := k3
    regions := k4
    progOwned := k5
    stackLive := k7
    stackImage := k8
    seedWrap := k9
    seedImage := k10
    seedOff := k11
    pool := hpool }⟩
  rcases (B.inputs q).1 hq with hx | hx | hx | ⟨b, hb, hx⟩ | hx | ⟨b, hb, hx⟩
  · exact mine ((F.objs (reg mx .rdx, 296) (by simp)).2 q hx).1
  · exact mine ((F.objs (reg mx .rcx, 24) (by simp)).2 q hx).1
  · exact mine ((F.objs (reg mx .rsi, 216) (by simp)).2 q hx).1
  · exact mine (F.blks b hb q hx).1
  · have hf : InRange (rspOf m1) 2888 q := by
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      unfold frameAt
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    refine ⟨(hfrm q (rsp_frag hf)).2.1, fun hs ↦ ?_, fun _ ↦ hx⟩
    have h0 := hrt.1.1
    have ht : (rspOf m1).toNat + 2888 ≤ 2 ^ 64 := by have := F.own.top; rw [← F.rsp] at this; exact this
    have e2 := Fragment.sub_toNat (x := rspOf m1) (n := S + 8) h0
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    have e3 : (frameAt m1 2432 + BitVec.ofNat 64 i).toNat = (rspOf m1).toNat + (2432 + i) := by
      unfold frameAt
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    unfold scratchRet at hs
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e3] at hs
    omega
  · exact mine ((F.news b hb).2.2.2 q hx)

/-- **From an entry of `cpu::prove` to the build's**, for the run `e` with the lanes `ks` that `execute_once` gives (`once`), or the run ends in `Stp`. The run in memory has `P`
pages, at least `e`'s, at all three cuts.

- 23: `AtPublished`. From that state, if `e` has no unwritten reads:
- 69: `AtLayoutCall`. From that state, under the contracts of `layout_of` and of its stretch:
- 118 with `AtBuildStart`; or 112, the range refusal; or a stop of `layout_of`.

The premises are `publish_run`'s; `Sl` bytes of the stack are for `layout_of`. -/
theorem publish_to_build {k kx ke : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx)
    (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) {Stp : MachineState → Prop}
    (once : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hdk : NativeRustcX64.DfKept) (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc) (hSl : Sl + hF.P + 8 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ P ≥ e.mem.pages, ∃ ebl kbl σ H,
      AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
      (e.unconstrainedReads = [] → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ σL HL,
        AtLayoutCall rt (publishVocab tb off σ0 m0 m0.dmem).topoed Sl program bl (withPages e P) ks ebl kbl m0 σL HL st'.data ∧
        (LayoutOfSpec rt Sl → LayoutOfFragSpec rt (Sl + 8) Sl (Host.addrOf (ke + 69)) (Host.addrOf (ke + 118)) (Host.addrOf (ke + 112)) proveLayoutOfLoc →
          Eventually (step1 Host.exe) (fun next ↦
            (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a,
              AtBuildStart rt tb off Sl program bl (withPages e P) ks ebl kbl ρ σ0 m0 σL st'.data σB HL a next.data) ∨
            (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr rt (Sl + 8) σL proveLayoutOfLoc st'.data next.data) ∨ AtStop next) st')) st))
      ⟨m0, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  (publish_run hp hpx hpe h once hpl hml hrl hdk hmc hSo (by omega) hS).mono fun _ ↦ Or.imp_right fun ⟨P, ebl, kbl, σ, H, hP, A, h69⟩ ↦
    ⟨P, hP, ebl, kbl, σ, H, A, fun hu ↦ (h69 hu).mono fun st' ⟨hpc, _, σL, HL, ha, hA, E0⟩ ↦ by
      obtain ⟨d, pc⟩ := st'
      obtain rfl : pc = _ := hpc
      have E := E0.mono hSl
      refine ⟨rfl, σL, HL, E.layoutCall ha hA A.nodup, fun hlo hfr ↦ (hfr (Nat.le_refl _) hlo σL d (E.at69 hA)).mono fun next ↦ Or.imp_left fun ⟨hpc', σB, hok⟩ ↦ ?_⟩
      obtain ⟨a, B⟩ := E.buildStart ha hA A.nodup hu hok
      exact ⟨hpc', σB, a, B⟩⟩

end

#guard_axioms ExecEntry.buildStart
#guard_axioms publish_to_build

end ProverAsm.Contract.Prove.EntryImage
