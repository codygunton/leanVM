module

public import ProverAsm.Contract.Prove.Handoff.ExecutionOnPath
public import ProverAsm.Contract.Prove.FillsInCuts118
import all ProverAsm.Contract.Prove.Handoff.Retained
import all ProverAsm.Contract.Prove.Handoff.PacketRun
import all ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Contract.Prove.Handoff.RetainedBack
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Contract.Prove.Handoff.WindowRun
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Contract.Prove.LateBuild
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Contract.Prove.WindowBack
import ProverAsm.Bus.X64.Fams.F
import ProverAsm.Heavy
public import ProverAsm.Contract.Prove.Handoff.ExecutionInCuts
public import ProverAsm.Contract.Prove.Handoff.LateError

/-!
# `prove_execution` where the stack of the layout is too large (x86-64): 69, 112, the return

**`execution_late_cut`**: from `prove_execution`'s entry, for a run with no unconstrained reads whose layout has a stack that is too large, each path goes through 69 to the error exit at 112, with `layout_of`'s
error there (`LayoutOfFragErr`), and then to the return of `prove_execution` with that error (`LateError`); or to a stop inside `layout_of`. The steps are those of `execution_late_error_causes`; the end
at 118 cannot be (`no_result_at118`).
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Commit.X64.Ood.Entry (LendOff)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run prove_head)
open ProverX64V3Clmul.DispKit (Runs Can LegRead namedLeg firstLeg first_or leg_first)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone)
open ProverX64V3Clmul.Runtime (holeRt)
open scoped List
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Shim.ProveExec (headPre_of head_spec range_exit ErrPost all_sub)

public section

variable [Host] {b0 : MachineState} {C0 : List MachineState}

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **From `prove_execution`'s entry to 69 and to its error exit at 112** and its return with the error, for the run `e` in `P` pages. `hu`, `hlate`: the run has no unconstrained reads, and its layout has a stack that is too large. The entry `mx` is for named blocks `ebl`, `kbl` and one state `σ1` of the runtime, and the error at 112 is for the same `σ1`. `W69`: what follows from `At69`. `X`: what comes after the return. -/
theorem execution_late_cut {Bs : HeapBlock → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m mx : MachineData}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {W69 : MachineData → Prop}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {P : Nat} {σ1 : RtState} {H : BitVec 64 → Prop} {ebl kbl : List HeapBlock}
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok (withPages e P), ks)) (hu : e.unconstrainedReads = []) (hlate : LateResult (lateCallees e ks) x program e ks)
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl (withPages e P) ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (w69 : ∀ {d}, At69 mx d → W69 d)
    -- From the return with the error each path goes on to one with `X`.
    {X : List MachineState → List MachineState → Prop} (next : ∀ {C' : List MachineState} {u : MachineState}, LateError Bs m b.rt (b.S - 1024) σ1 H (withPages e P) ebl kbl mx u → Can b0 C' u (fun L ↦ X L (C' ++ [u]))) :
    Can b0 C0 ⟨mx, Host.addrOf cd⟩ (fun L ↦ ∃ d : MachineData, C0 ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨d, Host.addrOf (cd + 69)⟩] <+ L ∧ At69 mx d ∧ W69 d ∧ ∃ s, C0 ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨d, Host.addrOf (cd + 69)⟩] ++ [s] <+ L ∧
      (LayoutStopOf Lc b.rt (execStack b) cd d s ∨ s.pc = Host.addrOf (cd + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σ1 proveLayoutOfLoc d s.data ∧
        ∃ u, C0 ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨d, Host.addrOf (cd + 69)⟩] ++ [s] ++ [u] <+ L ∧ LateError Bs m b.rt (b.S - 1024) σ1 H (withPages e P) ebl kbl mx u ∧
          X L (C0 ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨d, Host.addrOf (cd + 69)⟩] ++ [s] ++ [u]))) := by
  have h1 := B.build
  have h2 := B.layout
  have hP : ProverX64V3Clmul.Shim.ProveExec.hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨hrun, -⟩ := hX _ _ hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, -, -⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hlo := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_, _, _, _, _, W, hT, hpre, -, -, -⟩ := pool_shared he' A.shared.image A.shared.writes A.shared.hole L.path ht
  obtain ⟨_, hp2⟩ := K.dropTrace
  obtain ⟨_, hp3⟩ := K.dropLayout
  obtain ⟨_, hp4⟩ := K.dropCoords
  obtain ⟨a, Bf, hH, hlen, hin⟩ := headPre_of (headRepr_run Block) hpre.1
  have hF : ∀ c ∈ a.all Bf mx.dmem (reg mx .rdx), c ∈ ebl ++ kbl := fun c hc ↦ (hin c).mp ((all_sub a Bf mx.dmem _).subset hc)
  -- what each error exit leaves
  have left : ∀ {st' : MachineState} {σ' : RtState} {rbl : List HeapBlock} {err : _}, st'.pc = retOf mx → rspOf st'.data = rspOf mx + 8#64 → IsLateError (withPages e P) mx err →
      ProverAsm.Model.End.ResultAt (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.pc)
        (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.fault) (fieldOf st'.data.dmem (reg mx .rdi)) st'.data.dmem (.error err) rbl →
      rbl.Nodup → (∀ c ∈ rbl, 0 < c.2 ∧ c ∈ σ'.live ∧ c ∈ ebl ++ kbl ∧ c ∉ a.all Bf mx.dmem (reg mx .rdx)) →
      ((withPages e P).unconstrainedReads ≠ [] → ∀ c ∈ ebl ++ kbl, c ∈ a.all Bf mx.dmem (reg mx .rdx) ∨ c ∈ rbl) →
      ErrPost b.rt (execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ1 σ' (a.all Bf mx.dmem (reg mx .rdx)) mx st'.data →
      LateError Bs m b.rt (b.S - 1024) σ1 H (withPages e P) ebl kbl mx st' := fun {st' σ' rbl err} k1 k2 k3 k4 k5 k6 k7 hE ↦ by
    rw [hS]
    refine ⟨k1, k2, err, σ', _, rbl, ⟨k3, k4, hE, hF, k5, k6, k7⟩, fun c hc ↦ ?_⟩
    obtain ⟨j1, j2, j3, j4⟩ := hkb c hc
    have hnF : c ∉ a.all Bf mx.dmem (reg mx .rdx) := fun hx ↦ j3 (hF c hx)
    refine ⟨hE.keeps c j1 hnF, j2, fun q hq hnr ↦ (hE.post.2.2.2.1 q fun hx ↦ ?_).trans (j4 q hq).2⟩
    have hla := hpre.1.1.1.2.2.1
    rcases hx with hx | hx | (hx | ⟨f, hf, hx⟩) | hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact hla.1 c j1 i hi hx
    · exact (j4 _ hq).1 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact hnr hx
    · exact hnF (liveApart_eq hla j1 (hpre.1.1.2.2.2.2.2.1 f (by
        rw [List.append_assoc]
        exact List.mem_append_right _ (hF f hf))) hq hx ▸ hf)
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact isNone_not_some hx ((hla.2.2 c j1).1 i hi)
  refine .next (head_spec K.main hp2 B.df (by omega) hlib.2.2.2.2.2.2.2.2.1 hH) fun s hs _ _ ↦ ?_
  rcases hs with ⟨h0, hpc, hA⟩ | hs
  swap
  · exact absurd (hlen.trans (List.length_eq_zero_iff.mpr hu)) hs.1
  obtain ⟨d, pc⟩ := s
  obtain rfl : pc = _ := hpc
  refine .next (front_cut_alloc W hT hpre.1.1.1.2.2.1 K.main (headRepr_run Block) hlo hpre hL hM hu hA (powLens_of hrun hpre.1 hL hA)) fun s' hs' _ _ ↦ ?_
  rcases hs' with ⟨-, _, h1'⟩ | ⟨hpc, σ', ⟨bs, hE⟩, -⟩ | hs'
  · exact absurd hlate (no_result_at118 (S := execStack b) h1' he'.1)
  · have hlt := hE.2.2.2.2.2.2.2.2.1
    refine .next (range_exit K.main hp2 hp3 hp4 B.df (by omega) hlib.2.2.2.2.2.2.2.2.1 hH hA (hA.layoutPre hH hL) h0 ⟨σ', bs, hE⟩ hpc) fun u ⟨k1, k2, σ2, k3, k4, _⟩ _ _ ↦ ?_
    have hu' : LateError Bs m b.rt (b.S - 1024) σ1 H (withPages e P) ebl kbl mx u :=
      left (rbl := []) k1 k2 (.inr ⟨hu, d, hA, hlt, rfl⟩) ⟨k4, rfl⟩ List.nodup_nil (fun _ hc ↦ absurd hc List.not_mem_nil) (fun hx ↦ absurd hu hx) k3
    refine (next hu').mono fun _ hL hx ↦ ?_
    have hL' := (List.sublist_append_left _ _).trans hL
    exact ⟨d, (List.sublist_append_left _ _).trans hL', hA, w69 hA, s', hL', .inr ⟨hpc, ⟨σ', bs, hE⟩, u, hL, hu', hx⟩⟩
  · exact .pure fun _ hL ↦ ⟨d, (List.sublist_append_left _ _).trans hL, hA, w69 hA, s', hL, .inl (hs'.to hLc)⟩

end

#guard_axioms execution_late_cut

end ProverAsm.Contract.Prove.Handoff
