module

public import ProverAsm.Contract.Prove.Assembly
public import ProverAsm.Contract.Prove.PublishEntry
import ProverAsm.Heavy

/-!
# The caller's clauses of `front_run`, from `ExecEntry`

`front_run` asks two facts of `prove_execution`'s caller beside the precondition: `LayoutPre` (`ExecEntry.layoutPre`) and `LateCaller` (`ExecEntry.lateCaller`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverX64V3Clmul.Shim.ProveExec (hF)

public section

variable [Kraken.Labels] {Block : Type} {rt : Runtime} {V : ExecVocab} {tb : BitVec 64} {off S : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ : RtState} {H : BitVec 64 → Prop} {mx : MachineData}

/-- **`LateCaller` at `prove_execution`'s entry.** -/
theorem ExecEntry.lateCaller (E : ExecEntry rt V tb off S x program bl e ks ebl kbl ρ σ H mx) : LateCaller σ mx := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, hobj⟩, -⟩ := id E.pre
  obtain ⟨p1, p2, -⟩ := hobj (reg mx .rsi, 216) (by simp)
  obtain ⟨-, x2, -⟩ := hobj (reg mx .rdx, 296) (by simp)
  have sub : ∀ {o n : Nat}, o + n ≤ 216 → ∀ q, InRange (ProverAsm.Statement.Commit.off (reg mx .rsi) o) n q → InRange (reg mx .rsi) 216 q := fun {o n} ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  intro r hr
  simp only [lateObjs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨fun i hi' ↦ ?_, fun l hl i hi' hx ↦ E.caller.got l hl i hi' (sub (o := 184) (n := 32) (by decide) _ hx), fun q hq ↦ ?_⟩
    · rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
      exact p1 _ (by dsimp only at hi' ⊢; omega)
    · have h1 := sub (o := 184) (n := 32) (by decide) q hq
      refine ⟨E.input q (.inl h1), fun hx ↦ ?_, E.result q h1, fun hx ↦ Fragment.not_apart p2 x2 h1 hx E.caller.exec⟩
      -- offsets `184..216` and `16..24` of the program
      unfold NoWrap at p2
      dsimp only at p2
      have e : ∀ {o}, o < 216 → (ProverAsm.Statement.Commit.off (reg mx .rsi) o).toNat = (reg mx .rsi).toNat + o := fun ho ↦
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
      rw [ProverX64V3Clmul.KeccakGkr.inRange_num (e (by decide)) (by omega)] at hq hx
      omega
  · exact ⟨(hobj (reg mx .r8, 48) (by simp)).1, E.inputGot, fun q hq ↦ ⟨E.input q (.inr hq), fun hx ↦ (E.inputOff q hq).1 (sub (o := 16) (n := 8) (by decide) q hx), (E.inputOff q hq).2.1, (E.inputOff q hq).2.2⟩⟩

end

#guard_axioms ExecEntry.lateCaller

end ProverAsm.Contract.Prove.EntryImage
