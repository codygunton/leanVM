module

public import ProverAsm.Bus.X64.Balance.ShapeMain
public import ProverAsm.Bus.X64.Balance.PoolQuiet
import ProverAsm.Heavy

/-!
# `leaf::prove_balance`: from the entry to the end of the samples (0 to 776)

`run_to776` chains the bytecode's tuples (`entry_step`, `tuples_step`), the three layouts (`layouts_step`),
`check_bus_shape` (`shape_run`) and the samples (`samples_from432`): a refused allocation (`Refused776`), or `cB` after
the draw of `β`, with every push and pull block of at most 16 coordinates (`ShQ`), the hole left alone and the pool ready
for the first dispatch.

Open premises: `BalanceInputs`, `BalancePool` (writer: the call of `prove_balance`), `MallocSpec` (the C library),
`LeafLayoutOr` (the proof of `leaf::layout`), `DuplexSpec` (proved for placed code).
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

/-- **The ends of the run from `s0` to 776**: `malloc` answered null at 45 or at 436, or `layout` ended at a state
of `Stp`, its refused allocations. -/
def Refused776 [Host] (Stp : MachineState → Prop) (k : Nat) (s0 st : MachineState) : Prop :=
  (∃ i c r, (i = 45 ∨ i = 436) ∧ Reaches s0 c ∧ Returned k i "malloc" c r ∧ NativeRustcX64.reg r.data .rax = 0 ∧ Reaches r st ∧
    VecExit st) ∨
  ∃ c, Reaches s0 c ∧ c.pc = Kraken.label! leafLayoutLabel ∧ Reaches c st ∧ Stp st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr T : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {a : BalanceArgs} {m0 : MachineData}

/-- **From the entry to the end of the samples** (0 to 776), over the outer memory of the code that does not dispatch.
-/
theorem quiet_to776 {Stp : MachineState → Prop} (hp : Placed code k) (hmal : MallocSpec rt Sr) (hlay : LeafLayoutOr Stp rt Sr) (hD : DuplexSpec)
    (h : BalanceInputs rt S σ0 a m0) (hi : rt.Inv σ0 m0.dmem) (hSr : Sr + fsz ≤ S) (hDS : duplexStack + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st => Refused776 Stp k ⟨m0, Host.addrOf (k + c0.i)⟩ st ∨ ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB
      (PSm rt σ0 m0 a (ShQ a) (2 ^ a.L.logBytecode) 17) g st (rtRel σ0.own)) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  refine Eventually.bind (entry_step hp hmal hSr h hi) fun s1 ⟨c, r0, hc, _, h1⟩ => ?_
  have r1 := r0.trans hc.run
  refine Eventually.bind (eventually_reaches (tuples_step hp h hS h1)) fun s2 ⟨h2, r2⟩ =>
    h2.elim (fun h2 => .done _ (.inl (.inl ⟨45, c, s1, .inl rfl, r0, hc, h2.1, r2, h2.2⟩))) fun ⟨_, h2⟩ => ?_
  have r2 := r1.trans r2
  refine Eventually.bind (eventually_reaches (layouts_step hp hlay h hS hSr h2)) fun s3 ⟨h3, r3⟩ =>
    h3.elim (fun ⟨c, h3, h4⟩ => .done _ (.inl (.inr ⟨c, r2.trans h3, h4⟩))) fun ⟨_, h3⟩ => ?_
  have r3 := r2.trans r3
  refine Eventually.bind (eventually_reaches (shape_run hp h hS h3)) fun s4 ⟨⟨_, h4⟩, r4⟩ => ?_
  have r4 := r3.trans r4
  exact (samples_from432 hp hmal hD h hS hSr hDS (fun _ _ he hq => hq.congr he) h4).mono fun _ h5 =>
    h5.imp_left fun ⟨c, r, h5, h6⟩ => .inl ⟨436, c, r, .inr rfl, r4.trans h5, h6⟩

/-- **From the entry to the end of the samples** (0 to 776): a refused allocation, or `cB` with the pool ready for the
first dispatch (`P776`), over the outer memory of the code that dispatches. -/
theorem run_to776 {Stp : MachineState → Prop} (hp : Placed code k) (hmal : MallocSpec rt Sr) (hlay : LeafLayoutOr Stp rt Sr) (hD : DuplexSpec)
    (h : BalanceInputs rt S σ0 a m0) (hi : rt.Inv σ0 m0.dmem) (hpool : BalancePool S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) :
    Eventually (step1 Host.exe) (fun st => Refused776 Stp k ⟨m0, Host.addrOf (k + c0.i)⟩ st ∨ ∃ σ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) cB
      (P776 rt σ0 T pool wp cell sc m0 a σ) g st (rtRel σ0.own)) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  refine (quiet_to776 hp hmal hlay hD h hi hSr hDS).mono fun st hst => hst.imp_right fun ⟨g, hA⟩ => ?_
  obtain ⟨σ, hP⟩ := hA.p
  have hrt : RtAt rt σ0 m0 σ st.data := hP.1.1.2.2.2.2.2.2.2.1
  have hk := hP.1.2.1
  have hready := pool_quiet h.toBalanceEntry hpool hS hA (rest := [(30, 240), (79, 384)]) rfl rfl (by
    intro q hq
    simp only [cB, dirtyE, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inr ⟨by decide, 30, 240, rfl, by decide⟩)
    · exact .inr (.inr ⟨by decide, 79, 384, rfl, by decide⟩)) hrt hk.1 hk.2.2.2
  exact ⟨σ, g, quiet_widen h.toBalanceEntry hS (hA := { hA with p := ⟨hP, hready⟩ })
    (rest := [(30, 240), (79, 384)]) rfl rfl (by decide)⟩

#guard_axioms run_to776

end

end

end ProverAsm.Bus.X64.Balance
