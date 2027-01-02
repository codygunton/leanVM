module

public import ProverAsm.Contract.Prove.ColdJoin
public import ProverAsm.Layout.X64.Build.NamedRun
import ProverAsm.Heavy

/-!
# From 2009 with the pool that the build set up to 2656

`Cx.movedEnd9`: the arm `MovedEnd9` of the join. The dispatch of `run` (D3) or an earlier one set the pool up; S4's
facts are from the start
that has it. The rest is the ready pool's (`run_2009P`), to its result from that start, or to a stop.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

/-- The tables' fills where each failed allocation is a stop (`hF`). -/
theorem _root_.ProverAsm.Layout.X64.Build.FillsRun.named [Host] {Stp : MachineState → Prop} {rt : Runtime} {S cd T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} (hF : ∀ e, FailStop e → Stp e)
    (h : FillsRun Stp rt S cd T pool wp cell tb sc) : FillsRunP Stp rt S cd T pool wp cell tb sc := fun rt₀ Q σ0 a m0 st h1 h2 hst ↦ h rt₀ Q σ0 a m0 st h1 h2 ⟨hF, hst.panic⟩

/-- **2009 to 2656 with a pool, from the start that has it.** `hfills`: the tables' fills for each place of the pool. -/
theorem Cx.movedEnd9 [Host] {c : Cx} [∀ i, PanicOk c.Stp { c.a with inputs := i }] {Sr Sd Sm kc km : Nat}
    (hp : NativeRustcX64.Sym.PlacedBut 2656 ProverX64V3Clmul.Prove.CpuProveExecution.code c.cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (hd : DrainSpecMachine c.rt Sd c.cell c.off) (hbud : c.rt.budget + 480 ≤ Sd) (hSf : Sd + drainFrame + 8 ≤ c.S)
    (hSr : Sr + 8 ≤ c.S) (hSm : Sm + 488 ≤ c.S) (hfree : FreeSpec c.rt Sr) (hcpy : MemcpySpec c.rt Sr)
        (hcpyM : MemcpySpec c.rt Sm)
    (hκ : ∃ κ, c.a.mem.len = 2 ^ κ) (hτ : TausFit c.a.layout)
    (hfills : ∀ T p wp sc, sc.off = c.off → FillsRunP c.Stp c.rt c.S c.cd T p wp c.cell c.tb sc) : c.MovedEnd9 := by
  rintro s e ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, s1, St, hL, hQ, J⟩
  obtain ⟨κ, hκ⟩ := hκ
  obtain ⟨i, rfl | rfl⟩ := St.args
  swap
  · exact absurd rfl hL
  exact (run_2009P (Stp := c.Stp) hp hpC hpM St.pre hL (St.off.symm ▸ hd) hbud hSf hSr hSm hfree hcpy hcpyM
      (κ := κ) hκ hτ
    (hfills T p wp sc St.off) (.inr ⟨g, s1, hQ, J⟩)).mono fun st hx ↦ hx.imp_right fun ⟨h1, h2, h3⟩ ↦
      ⟨h1, h2, h3.mono fun _ ⟨h4, h5⟩ ↦ ⟨h4, rt₀, σ1, T, p, wp, sc, _, m1, St, h5⟩⟩

end

#guard_axioms Cx.movedEnd9

end ProverAsm.Contract.Prove.EntryImage
