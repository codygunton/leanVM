module

public import ProverAsm.Bus.X64.Balance.RunA
public import ProverAsm.Bus.X64.Balance.Build.Run
public import ProverAsm.Bus.X64.Balance.Steps.RunGroups
import ProverAsm.Heavy

/-!
# `leaf::prove_balance`: from the entry to the tasks' first `next` (0 to 2280)

`quiet_to2280` chains `quiet_to776`, `build_run` (the model's `LeafBlock`s of the three sides, `lbsUp a 3 0`) and
`steps_run` (their groups): a stop, or the tasks iterator over the model's groups (`Q2280`). `run_to2280` adds the pool,
ready for the first dispatch (`pool_quiet`): the live blocks since the entry (`LiveSince`) are what it needs.

Open premises: `BalanceInputs`, `BalancePool` (the call of `prove_balance`), `MallocSpec`, `RustAllocSpec`, `FreeSpec`
(the allocator), `MemcpySpec` (the C library), `DuplexSpec` (proved for placed code), and the contracts of the callees
proved in their own modules: `LeafLayoutSpec`, `PushTermsSpec`, `ReserveSpecFor`, `LeafBlockGrowOneSpec`,
`TermGrowOneSpec`, `InsertionUUSpec`, `IpnsortUUSpec`, `InsertionBlocksSpec`, `DriftsortBlocksSpec`.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Contract.Bus.Callees (PushTermsSpec)
open ProverAsm.Contract.Bus.BalanceCallees (LeafBlockGrowOneSpec TermGrowOneSpec)
open ProverAsm.Contract.Sort (InsertionUUSpec IpnsortUUSpec InsertionBlocksSpec DriftsortBlocksSpec)
open ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (duplexStack DuplexSpec)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sp : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData}

/-- **From the entry to the tasks' first `next`** (0 to 2280), over the outer memory of the code that does not dispatch:
a stop, or the tasks iterator over the groups of the model's `LeafBlock`s. -/
theorem quiet_to2280 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) (hSp : Sp + 112 + fsz ≤ S) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hD : DuplexSpec) (hlay : LeafLayoutSpec rt Sr)
    (hpt : PushTermsSpec rt Sp) (hres16 : ReserveSpecFor coreReserveSym 16 8 true rt Sr)
    (hres8 : ReserveSpecFor coreReserveSym 8 8 true rt Sr) (hgb : LeafBlockGrowOneSpec rt Sr)
    (hgt : TermGrowOneSpec rt Sr) (hins : InsertionUUSpec rt Sr) (hipn : IpnsortUUSpec rt Sr)
    (hinb : InsertionBlocksSpec rt Sr) (hdri : DriftsortBlocksSpec rt Sr) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2280
      (Steps.BaseB rt S σ0 m0 a c2280 (Steps.Q2280 (lbsUp a 3 0))) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  refine (quiet_to776 hp hmal hlay hD h hSr hDS).bind fun st1 h1 => ?_
  rcases h1 with h1 | ⟨g1, h1⟩
  · exact .done _ (.inl h1)
  refine (Steps.build_run hp h hSr hSp hmal hral hcpy hpt hgb h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | h2
  · exact .done _ (.inl h2)
  exact Steps.steps_run hp h hSr hmal hral hfree hcpy hres16 hres8 hgb hgt hins hipn hinb hdri h2

/-- **From the entry to the tasks' first `next`** (0 to 2280): a stop, or the tasks iterator over the groups of the
model's `LeafBlock`s, the pool ready for the first dispatch, over the outer memory of the code that dispatches. -/
theorem run_to2280 {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} (hp : Placed code k)
    (h : BalanceInputs rt S σ0 a m0) (hpool : BalancePool S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) (hSp : Sp + 112 + fsz ≤ S) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hD : DuplexSpec) (hlay : LeafLayoutSpec rt Sr)
    (hpt : PushTermsSpec rt Sp) (hres16 : ReserveSpecFor coreReserveSym 16 8 true rt Sr)
    (hres8 : ReserveSpecFor coreReserveSym 8 8 true rt Sr) (hgb : LeafBlockGrowOneSpec rt Sr)
    (hgt : TermGrowOneSpec rt Sr) (hins : InsertionUUSpec rt Sr) (hipn : IpnsortUUSpec rt Sr)
    (hinb : InsertionBlocksSpec rt Sr) (hdri : DriftsortBlocksSpec rt Sr) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2280
      (Steps.BaseB rt S σ0 m0 a c2280 fun σ L g d => Steps.Q2280 (lbsUp a 3 0) σ L g d ∧
        PoolReady σ T pool wp cell sc d.dmem) g st (rtRel σ0.own)) ⟨m0, Host.addrOf (k + c0.i)⟩ := by
  have hS : fsz ≤ S := by omega
  refine (quiet_to2280 hp h hSr hDS hSp hmal hral hfree hcpy hD hlay hpt hres16 hres8 hgb hgt hins hipn hinb
    hdri).mono fun st hst => hst.imp_right fun ⟨g, hA⟩ => ?_
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  have hrs : c2280.rs = rsF ++ [] := (List.append_nil _).symm
  have hready := pool_quiet h.toBalanceEntry hpool hS hA hrs rfl (by
    intro q hq
    simp only [c2280, dirtyF, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inl ⟨rfl, le_refl _⟩)) hs.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  exact ⟨g, quiet_widen h.toBalanceEntry hS (hA := { hA with p := ⟨hdf, hargs, σ, L, hs, hreg, hq, hready⟩ }) hrs rfl
    (by decide)⟩

#guard_axioms run_to2280

end

end

end ProverAsm.Bus.X64.Balance
