module

public import ProverX64V3Clmul.Execute.ExecOnce.CallObjs
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
import ProverAsm.Runtime.Hole
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): clauses of `SegRunPre` at 1229 from the memory and the model

Each theorem has the name of its clause of `SegRunPre`:

- `counts_call`, `cnts_call`, `fpLt_call`: the walk's first state has no access, no step, and `fp = 0`;
- `countsLen_call`: the counts' length;
- `rowsAligned_call`: the empty tables' `Vec`s are aligned;
- `hole_call`: the hole is unmapped, from the start of the run.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (CountsOk RowSetAt)
open LeanVM.Parameters (E)

public section

section Model
variable {x : PCx} {mf nc : Nat} {v0 v1 : E}

/-- No cell of the first memory has been read. -/
private theorem pub_count (i : Nat) : (pubCells v0 v1 i).count = 0 := by
  unfold pubCells putC
  split
  · rfl
  · split <;> rfl

theorem cnts_call : (callState x mf nc v0 v1).1.cnt = ProverAsm.Model.Trace.esCnt [] ∧
    (callState x mf nc v0 v1).2.1.bytecodeCount = ProverAsm.Model.Trace.esBc [] :=
  ⟨funext fun i ↦ pub_count i, rfl⟩

theorem counts_call : CountsOk (callState x mf nc v0 v1).1 (callState x mf nc v0 v1).2.1 := by
  refine ⟨⟨fun i ↦ Nat.le_of_eq (pub_count i), Nat.zero_le _, fun _ ↦ Nat.le_refl _⟩, fun i hi ↦ ?_⟩
  have hi' : max mf 2 ≤ i := hi
  show pubCells v0 v1 i = _
  unfold pubCells putC
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem fpLt_call : (callState x mf nc v0 v1).2.1.fp < ProverAsm.Model.Execute.maxCells := by
  show 0 < ProverAsm.Model.Execute.maxCells
  decide

end Model

variable [Kraken.Labels] {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {lp : BitVec 64}
  {L : Nat} {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {G : DataMem → Prop} {mf nc : Nat} {v0 v1 : E}
  {g : Nat → BitVec 64} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64} {d0 d : MachineData} {σ' : RtState}
  {bl : List Region}

theorem countsLen_call (hd : SegIn c d0 d) (hC : CallMem c x H ss ps hsv lp L lq ln fs G mf nc v0 v1 g h pt pg d.dmem)
    (h31 : g 31 = BitVec.ofNat 64 nc) (hnc : nc < 2 ^ 64) : WordAt d.dmem (reg d .rcx + 40#64) 8 nc := by
  have h1 := hC.run.cLen
  rw [h31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc] at h1
  have e : runA c + BitVec.ofNat 64 40 = c.fr.base + BitVec.ofNat 64 848 := addr_add _ _ _
  rw [hd.rcx]
  exact e.symm ▸ h1

theorem rowsAligned_call (hd : SegIn c d0 d)
    (hC : CallMem c x H ss ps hsv lp L lq ln fs G mf nc v0 v1 g h pt pg d.dmem) :
    ∀ rh, RowSetAt d.dmem (reg d .rcx + 48#64) rh → SegRun.RhAligned rh := by
  have hr := hC.rows
  rw [← hd.rcx] at hr
  have hal := SegRun.Top.rowsAligned hr fun r hr' ↦ by
    obtain rfl := List.eq_of_mem_replicate hr'
    exact ⟨by decide, fun _ h ↦ by cases h⟩
  intro rh hrh r hr'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
  obtain ⟨n, hn⟩ := hrh.2 j hj
  exact hal j (hrh.1 ▸ hj) _ n hn

theorem hole_call (hro : LoopRo c) (hrt : c.fr.RtNow σ' bl d) : HoleUnmapped d.dmem :=
  hro.hole.of_kept hrt.hole

#guard_axioms counts_call
#guard_axioms countsLen_call
#guard_axioms rowsAligned_call
#guard_axioms hole_call

end

end ProverX64V3Clmul.Execute.ExecOnce
