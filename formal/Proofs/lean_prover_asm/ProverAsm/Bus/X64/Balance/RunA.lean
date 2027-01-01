module

public import ProverAsm.Bus.X64.Balance.ShapeMain
public import ProverAsm.Bus.X64.Balance.PoolQuiet
import ProverAsm.Heavy

/-!
# `leaf::prove_balance`: from the entry to the end of the samples (0 to 776)

`run_to776` chains the bytecode's tuples (`entry_step`, `tuples_step`), the three layouts (`layouts_step`),
`check_bus_shape` (`shape_run`) and the samples (`samples_from432`): a stop, or `cB` after the draw of `β`, with every
push and pull block of at most 16 coordinates (`ShQ`), the hole left alone and the pool ready for the first dispatch.

Open premises: `BalanceInputs`, `BalancePool` (writer: the call of `prove_balance`), `MallocSpec` (the C library),
`LeafLayoutSpec` (the proof of `leaf::layout`), `DuplexSpec` (proved for placed code).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Statement.TranscriptTier (duplexStack DuplexSpec)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- **The state at 776**, the runtime at `σ`: the samples' facts after the seventeen draws (`PSmAt`: the layouts, the
`ProverState` but its sponge, the hole and the new live blocks), every push and pull block of at most 16 coordinates,
and the pool ready with the entry's lines. -/
def P776 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (a : BalanceArgs) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PSmAt rt σ0 m0 a (ShQ a) (2 ^ a.L.logBytecode) 17 σ g d ∧ PoolReady σ T pool wp cell sc d.dmem

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr T : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {a : BalanceArgs} {m0 : MachineData}

/-- **From the entry to the end of the samples** (0 to 776), over the outer memory of the code that does not dispatch.
-/
theorem quiet_to776 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hlay : LeafLayoutSpec rt Sr) (hD : DuplexSpec)
    (h : BalanceInputs rt S σ0 a m0) (hi : rt.Inv σ0 m0.dmem) (hSr : Sr + fsz ≤ S) (hDS : duplexStack + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB
      (PSm rt σ0 m0 a (ShQ a) (2 ^ a.L.logBytecode) 17) g st (rtRel σ0.own)) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  refine Eventually.bind (entry_step hp hmal hSr h hi) fun _ h1 =>
    h1.elim (fun h1 => .done _ (.inl h1)) fun ⟨_, h1⟩ => ?_
  refine Eventually.bind (tuples_step hp h hS h1) fun _ h2 =>
    h2.elim (fun h2 => .done _ (.inl h2)) fun ⟨_, h2⟩ => ?_
  refine Eventually.bind (layouts_step hp hlay h hS hSr h2) fun _ h3 =>
    h3.elim (fun h3 => .done _ (.inl h3)) fun ⟨_, h3⟩ => ?_
  refine Eventually.bind (shape_run hp h hS h3) fun _ h4 =>
    h4.elim (fun h4 => .done _ (.inl h4)) fun ⟨_, h4⟩ => ?_
  exact samples_from432 hp hmal hD h hS hSr hDS (fun _ _ he hq => hq.congr he) h4

/-- **From the entry to the end of the samples** (0 to 776): a stop, or `cB` with the pool ready for the first dispatch
(`P776`), over the outer memory of the code that dispatches. -/
theorem run_to776 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hlay : LeafLayoutSpec rt Sr) (hD : DuplexSpec)
    (h : BalanceInputs rt S σ0 a m0) (hi : rt.Inv σ0 m0.dmem) (hpool : BalancePool S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ σ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB
      (P776 rt σ0 T pool wp cell sc m0 a σ) g st (rtRel σ0.own)) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  refine (quiet_to776 hp hmal hlay hD h hi hSr hDS).mono fun st hst => hst.imp_right fun ⟨g, hA⟩ => ?_
  obtain ⟨σ, hP⟩ := hA.p
  have hrt : RtAt rt σ0 m0 σ st.data := hP.1.1.2.2.2.2.2.2.2.1
  have hk := hP.1.2.1
  have hready := pool_quiet h.toBalanceEntry hpool hS hA (rest := [(30, 240), (79, 384)]) rfl rfl (by
    intro q hq
    simp only [cB, dirtyF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inl ⟨rfl, le_refl _⟩)
    · exact .inr (.inr ⟨by decide, 30, 240, rfl, by decide⟩)
    · exact .inr (.inr ⟨by decide, 79, 384, rfl, by decide⟩)) hrt hk.1 hk.2.2.2
  exact ⟨σ, g, quiet_widen h.toBalanceEntry hS (hA := { hA with p := ⟨hP, hready⟩ })
    (rest := [(30, 240), (79, 384)]) rfl rfl (by decide)⟩

#guard_axioms run_to776

end

end

end ProverAsm.Bus.X64.Balance
