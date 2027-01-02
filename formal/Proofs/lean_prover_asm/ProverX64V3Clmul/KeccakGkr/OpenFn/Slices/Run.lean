module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.AccOut
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.TabHigh
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Contract
import ProverAsm.Heavy

/-!
# `open`'s slices at the steps' point (x86-64)

`StepsCut.slices`: from the steps' end (directive 1883) to the reduced slices (directive 2497), or to a refused allocation of a call that the code names.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.SlotSlices (sliceCalls slotK slotW SlotVec valE accOf slots_total)
open ProverAsm.Contract.Prove.Cut (allocsOf sitesOf callsIn)

set_option Elab.async false

@[expose] public section

/-- **What the stretch takes**: the codes that it runs, at their places; the contracts of the functions that it calls, with stacks that fit; what the dispatch needs of the linked file; a bound of the number of threads. -/
structure SlicesCtx [Host] (k S Sq Sf Sj Sr : Nat) (c : OCall) : Prop where
  code : Placed openCode k
  /-- The codes of the jobs whose allocations the contract names; the slices' closure is the last. -/
  jobs : ∃ ks : List Nat, List.Forall₂ (fun F k ↦ Placed F k) openJobCodes ks
  lib : SliceLib c S Sq Sf
  alloc : RustAllocSpec c.rt Sr
  allocRoom : Fits c Sr
  site : SiteLib c Sj
  siteRoom : 5376 + 8 + c.rt.budget ≤ Sj
  file : SliceFile c
  threads : 128 * c.X.T < 2 ^ 63

end

public section

theorem call_claim : (525, "malloc@GOTPCREL") ∈ (callsIn ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code 0 ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code.length).map fun c ↦ (c.1, c.2.getD "") := by decide +kernel

section
variable [Host] {k S Sq Sf Sj Sr : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {inP ptP : BitVec 64} {x : StepState}

/-- The slices' closure is at the last place. -/
theorem jobs_last {ks : List Nat} (h : List.Forall₂ (fun F k ↦ Placed F k) openJobCodes ks) :
    ∃ k1, Placed ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code k1 ∧ ∀ st, ClaimNull (sliceCalls k1) st → ∃ calls, openJobAllocs calls ∧ ClaimNull calls st := by
  have hk := h
  unfold openJobCodes at h
  obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨h4, _ | _⟩⟩⟩⟩ := h
  rename_i k1
  refine ⟨k1, h4, fun st ⟨t, ht, r, h1, h2, h3, h5⟩ ↦ ⟨_, ⟨_, hk, rfl⟩, ?_⟩⟩
  rw [List.mem_singleton.mp ht] at h1 h2 h5
  refine ⟨⟨"malloc", Host.addrOf (k1 + (525 + 1)), (· = 0), ProverAsm.Contract.Prove.Cut.RefusedExit, fun _ _ ↦ True⟩, List.mem_flatMap.mpr ⟨(ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code, k1), by simp [openJobCodes], ?_⟩, r, h1, h2, h3, .inl h5⟩
  exact List.mem_filterMap.mpr ⟨(525, "malloc@GOTPCREL"), call_claim, rfl⟩

/-- **From the steps' end to the reduced slices.** -/
theorem StepsCut.slices (C : SlicesCtx k S Sq Sf Sj Sr c) (he : OEntry c) (H : StepsCut c lines inP ptP x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 1883)) (h0 : Reaches s st) :
    Eventually (step1 Host.exe) (OutL k s fun st' ↦ Reaches s st' ∧ st'.pc = Host.addrOf (k + 2497) ∧ ∃ lines' slP σ', SlicesCut c lines' inP ptP slP x sp pf pv σ' st'.data) st := by
  obtain ⟨ks, hks⟩ := C.jobs
  obtain ⟨k1, h1, hnull⟩ := jobs_last hks
  have hp := C.code
  have L := C.lib.lib
  have hT0 : 0 < c.X.T := by obtain ⟨-, -, -, -, -, -, h⟩ := H.body.run.disp.pub.topo; exact h
  have hrl : x.rs.length = c.nv := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  refine H.tables C.lib hp he hpc h0 fun s1 σ1 l1 Q A1 b13 b15 K1 T1 Y1 r1 ↦ ?_
  refine slices_head L hp he C.threads hrl r1 A1 b13 b15 K1 T1 (Y1.fw (by decide) H.wordsB.colPtr) (Y1.fw (by decide) H.wordsB.colLen) (Y1.fw (by decide) H.wordsD.lim) (Y1.fw (by decide) H.wordsB.inTask) (Y1.fw (by decide) H.wordsB.steps)
    fun s2 σ2 sl H2 p2 Y2 r2 ↦ ?_
  refine (eventually_reaches (H2.dispatch hp h1 he C.file C.site C.siteRoom hrl p2)).bind fun s3 ⟨h3, r3⟩ ↦ ?_
  rcases h3 with h3 | ⟨p3, ⟨l3, σ3, v, a, H3⟩, Y3⟩
  · exact .done _ (.inr (.inr (hnull _ h3)))
  refine H3.acc hp he L C.alloc C.allocRoom hT0 C.threads (r2.trans r3) p3 fun s4 acc A4 g1 g2 g3 r4 ↦ ?_
  refine sum_slots hp he L C.threads (fun s5 A5 r5 ↦ ?_) (c.X.T - 1) 0 s4 (by omega) ⟨A4, g1, g2, g3, r4⟩
  have hbT : ∀ b ∈ c.baseB inP ptP, b ∈ tabsBl c inP ptP Q := fun _ h ↦ List.mem_append_right _ h
  have hqT : ∀ b ∈ Q.blocks c, b ∈ tabsBl c inP ptP Q := fun _ h ↦ List.mem_append_left _ h
  have K5 := H3.kept.keep hrl A5.stay hbT (by decide)
  have T5 := H3.tabs.keep A5.stay hqT (by decide)
  refine A5.out hp he L C.alloc C.allocRoom hT0 C.threads r5 K5.cwLen K5.wordsA.ps fun s6 slP A6 r6 ↦ ?_
  have K6 := K5.keep hrl A6.stay hbT (by decide)
  refine slices_free hp he L r6 A6 (T5.keep A6.stay hqT (by decide)) fun s7 σ7 A7 c1 c2 c3 c4 c5 Y7 r7 ↦ ?_
  have K7 := K5.keep hrl Y7 (fun _ h ↦ h) (by decide)
  have hb : ∀ b ∈ c.tabs, b ∈ c.baseB inP ptP := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine .done _ (.inl ⟨r7, A7.pc, l3, slP, σ7, ?_⟩)
  exact
    { body := ⟨A7.rsp.trans (of_eq c 0).symm, A7.df, A7.saved, A7.run.perm ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))⟩
      rbx := c1
      r13 := c2
      r15 := c3
      wordsA := K7.wordsA
      wordsC := K7.wordsC
      cwLen := K7.cwLen
      bwLen := K7.bwLen
      inLen := K7.inLen
      gamma := K7.gamma
      point := K7.point
      onInputs := K7.onInputs
      onInstance := K7.onInstance
      slPtr := c4
      inputs := K7.inputs
      slices := by
        rw [slot0_slices c he.facts.steps x hrl]
        refine esAt_of (n := 4096) (by rw [Array.length_toList]; exact slices_size c x.rs) (A7.run.block_reg he (b := (slP, 98304)) (List.mem_cons_self ..)).2.2.1 (c5.congr fun i hi ↦ ?_)
        rw [accF_val, H3.sum i hi]
        simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
      held := fun b h q hq ↦ by
        rw [Y7.bl b (hb b h) q hq, A5.stay.bl b (hbT b (hb b h)) q hq, Y3.bl b (hb b h) q hq, Y2.bl b (hb b h) q hq, Y1.bl b (hb b h) q hq]
        exact H.held b h q hq
      drive := H.drive }

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.StepsCut.slices
