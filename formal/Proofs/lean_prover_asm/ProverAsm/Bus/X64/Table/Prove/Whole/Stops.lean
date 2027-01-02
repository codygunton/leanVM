module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.Table.Jobs.Evals
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The ends of `table_sumcheck::prove` at a refused allocation, as a row names them

`table_stop`: a refused allocation of the function, of one that it calls, or of a claim is a named stop of its stage with the claims' calls (`StageStop`). `evals_job`: the calls of the claims that evaluate the columns are among `tableJobAllocs`.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Contract.Bus.Rows (tableCode tableJobAllocs)

set_option Elab.async false

public section
variable [Host] {k km kp kx ke : Nat} {s0 st : MachineState} {calls cs : List LibSite}

/-- A stop of a stage is one of the stage with a dispatch more. -/
theorem stop_disps {G : Stage} {D : List ClaimSite} (hG : G.disps = []) (h : StageStop G s0 st) : StageStop { G with disps := D } s0 st := by
  cases h with
  | lib a b c => exact .lib a b c
  | sub a b c d => exact .sub a b c d
  | claim a => rw [hG] at a; exact absurd a List.not_mem_nil
  | record a b c d e => exact .record a b c d e

/-- **A named stop of the function**, entered at `s0`. -/
theorem table_stop (h0 : s0.pc = Kraken.label! tableProveLabel) (hr : Reaches s0 st) (h : TableRefused k s0 st ∨ ClaimNull calls st) :
    StageStop { stageOf tableCode k 0 tableCode.length with disps := [⟨Kraken.label! tableProveLabel, calls⟩] } s0 st :=
  h.elim (stop_disps rfl) fun h ↦ .claim (d := ⟨_, calls⟩) (.head _) (.refl _) h0 hr h

/-- A claim's stop, for a list that has its calls. -/
theorem claims_sub (h : ClaimNull cs st) (hs : ∀ s ∈ cs, ∃ s' ∈ calls, s'.ret = s.ret ∧ s'.fails = s.fails ∧ ∀ st, s.exit st → s'.exit st) : ClaimNull calls st := by
  obtain ⟨s, hm, r, h1, h2, h3, h4⟩ := h
  obtain ⟨s', hm', e1, e2, e3⟩ := hs s hm
  exact ⟨s', hm', r, h1.trans e1.symm, e2 ▸ h2, h3, e3 _ h4.1, h4.2⟩

/-- An allocation that the code calls by its name. -/
theorem site_mem {F : List Directive} {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hm : ((callsIn F 0 F.length).contains (i, some l)) = true) (hl : allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ allocsOf F k 0 F.length :=
  List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨(i, some l), List.contains_iff_mem.mp hm, rfl⟩, by simp only [hl, Option.map_some]⟩

omit [Host] in
theorem mle_calls : ((callsIn ProverX64V3Clmul.Field.MultilinearMleEval.code 0 ProverX64V3Clmul.Field.MultilinearMleEval.code.length).contains (47, some "malloc@GOTPCREL") &&
    (callsIn ProverX64V3Clmul.Field.MultilinearMleEval.code 0 ProverX64V3Clmul.Field.MultilinearMleEval.code.length).contains (177, some "malloc@GOTPCREL")) = true := by decide +kernel

omit [Host] in
theorem eq_calls : ((callsIn ProverX64V3Clmul.Field.MultilinearPackedEq.code 0 ProverX64V3Clmul.Field.MultilinearPackedEq.code.length).contains (13, some "malloc@GOTPCREL") &&
    (callsIn ProverX64V3Clmul.Field.MultilinearPackedEq.code 0 ProverX64V3Clmul.Field.MultilinearPackedEq.code.length).contains (33, some "posix_memalign@GOTPCREL")) = true := by decide +kernel

/-- **The jobs' allocations**, from the placed code. -/
theorem jobs_of (hx : Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code kx) (hm : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km) (hp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (he : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code ke) : ∃ calls, tableJobAllocs calls ∧ (∀ st, ClaimNull (evalsCalls km kp) st → ClaimNull calls st) ∧
      ∀ st, ClaimNull (allocsOf ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code kx 0 ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code.length) st → ClaimNull calls st := by
  refine ⟨_, ⟨kx, km, kp, ke, hx, hm, hp, he, rfl⟩, fun st h ↦ claims_sub h fun s hs ↦ ?_, fun st h ↦ claims_sub h fun s hs ↦ ⟨s, ?_, rfl, rfl, fun _ h ↦ h⟩⟩
  · have a := mle_calls
    have b := eq_calls
    rw [Bool.and_eq_true] at a b
    simp only [evalsCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (site_mem a.1 rfl))), rfl, rfl, fun _ h ↦ .inl h⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (site_mem a.2 rfl))), rfl, rfl, fun _ h ↦ .inl h⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (site_mem b.1 rfl)), rfl, rfl, fun _ h ↦ .inl h⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (site_mem b.2 rfl)), rfl, rfl, fun _ h ↦ .inl h⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs))

end

#guard_axioms table_stop
#guard_axioms jobs_of

end ProverAsm.Bus.X64.Table.Prove
