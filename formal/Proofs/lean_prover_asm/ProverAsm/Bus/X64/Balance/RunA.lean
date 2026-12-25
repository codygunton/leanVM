module

public import ProverAsm.Bus.X64.Balance.EntryStep
public import ProverAsm.Bus.X64.Balance.TuplesStep
public import ProverAsm.Bus.X64.Balance.LayoutsStep
public import ProverAsm.Bus.X64.Balance.ShapeMain
public import ProverAsm.Bus.X64.Balance.SamplesRun

/-!
# `leaf::prove_balance`: part A's run so far

From the entry: the bytecode's tuples (`entry_step`, `tuples_step`), the three layouts (`layouts_step`),
`check_bus_shape` (`shape_run`), the samples (`samples_from432`): a stop, or after `β`'s draw (`cB`, 776) with every
push and pull block of at most 16 coordinates (`ShQ`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Statement.TranscriptTier (duplexStack DuplexSpec)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **Part A from the entry to `β`'s draw** (0 to 776): a stop, or at `cB` after the seventeen draws, every push and
pull block of at most 16 coordinates. -/
theorem run_to776 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hlay : LeafLayoutSpec rt Sr) (hD : DuplexSpec)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hDS : duplexStack + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB
      (PSm rt σ0 m0 a (ShQ a) (2 ^ a.L.logBytecode) 17) g st) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  refine Eventually.bind (entry_step hp hmal hSr h) fun _ h1 => h1.elim (fun h1 => .done _ (.inl h1)) fun ⟨_, h1⟩ => ?_
  refine Eventually.bind (tuples_step hp h hS h1) fun _ h2 => h2.elim (fun h2 => .done _ (.inl h2)) fun ⟨_, h2⟩ => ?_
  refine Eventually.bind (layouts_step hp hlay h hS hSr h2) fun _ h3 =>
    h3.elim (fun h3 => .done _ (.inl h3)) fun ⟨_, h3⟩ => ?_
  refine Eventually.bind (shape_run hp h hS h3) fun _ h4 => h4.elim (fun h4 => .done _ (.inl h4)) fun ⟨_, h4⟩ => ?_
  exact samples_from432 hp hmal hD h hS hSr hDS (fun _ _ he hq => hq.congr he) h4

end

end

end ProverAsm.Bus.X64.Balance
