module

public import ProverAsm.Layout.X64.Build.D4First
public import ProverAsm.Layout.X64.Build.D4Site

/-!
# The memory image's dispatch (D4's large path) through lane B's kit

`d4Big_of`: D4's large path (`D4Big`, from the dispatch's head `cH4` to S5's start or a stop) from the kit's dispatch
for D4's site (`d4D`, `d4I`, `Build.D4Site`) with the task count `len >> 10` (positive: the large path has at least a
block of cells), given at the head the kit's head facts (`AtHeadK`) in some context, the job's bytes and effect
(`Bf`, `Val`), `drain`'s and the closure's contracts in the kit's shape with their preconditions at the calls, and
the hand-off from the kit's end (`AtDoneK`) to S5's start (`D4Head`).

The dispatch's own code stops nowhere: its walks' slow paths carry `lockBad`'s and `unlockBad`'s conditions, which the
kit refutes (`lock_step`, `unlock_step`); `IN_TASK` set and `TOPOLOGY` not initialized are the head's leaves, which
`HeadInv` refutes (`head_step`). The stops left are `drain`'s and the closure's, as their contracts allow.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

section
variable [Host]

/-- **What the kit's dispatch needs at D4's head, and the hand-off at its end** (in the state `st` at `cH4`): a
context `c` of the kit (`S` bytes of callees' stack below the frame), the runtime `σc` and the scratches' `lines`,
the head's facts (`AtHeadK`) with the count `len >> 10`; the job's output bytes `Bf` (off the call's stack and the
dispatch's shared bytes) and effect `Val`; `drain`'s contract on the published job (`Sd` bytes for the claims, its
precondition `PreD` at `drain`'s entry) and the closure's (`Si` bytes, `PreI` at its entry), each stopping only at a
stop entry; the futex wake's (`Sw` bytes); and from the kit's end, S5's start with `P6` or a stop. -/
def D4Head (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) (st : MachineState) : Prop :=
  ∃ (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop),
    AtHeadK d4K k c σc lines (a.mem.len / 1024) st ∧
    Sd + drainFrame + 8 ≤ c.S ∧ Si + 8 ≤ c.S ∧ Sw + 8 ≤ c.S ∧ FutexWakeSpec Sw ∧
    (∀ q, Bf q → ¬ d4K.Stk c q ∧ ¬ c.X.Shared lines st.data.dmem q) ∧
    CallOrStop AtStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (d4K.job c (a.mem.len / 1024)) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') ∧
    (∀ st', AtDrain d4K k c (a.mem.len / 1024) Sd st.data st' → PreD σc lines st'.data) ∧
    CallOrStop AtStop (Kraken.label! d4K.tramp)
      (fun m ↦ reg m .rdi = d4K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 (a.mem.len / 1024) ∧
        0 < a.mem.len / 1024 ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val) ∧
    (∀ st', AtTramp d4K k c (a.mem.len / 1024) st.data st' → PreI σc lines st'.data) ∧
    ∀ st' σ' lines', AtDoneK d4K k c σc lines Bf Val st.data σ' lines' st' →
      Eventually (step1 Host.exe) (Done6 k S σs T pool wp sc tb a m0 R₂ M) st'

variable {k S : Nat} {σs : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {tb : BitVec 64}
  {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}

/-- **D4's large path from the kit's dispatch**, given `D4Head` at the dispatch's head. -/
theorem d4Big_of (hp : Placed code k)
    (hhead : ∀ g st, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cH4
      (PH4 R₂ σs T sc pool wp k tb m0 M a) g st → D4Head k S σs T pool wp sc tb a m0 R₂ M st) :
    D4Big k S σs T pool wp sc tb a m0 R₂ M := by
  intro g st hA
  have hn0 : 0 < a.mem.len / 1024 := Nat.div_pos hA.p.2.2 (by decide)
  obtain ⟨c, σc, lines, Sd, Si, Sw, Bf, Val, PreD, PreI, hh, hSd, hSi, hSw, hwake, hBf, hdrain, hpreD, htr, hpreI,
    hend⟩ := hhead g st hA
  refine Eventually.bind (disp_specN AtStop d4D d4I hp hSd hSi hSw hwake hn0 hBf hdrain hpreD htr hpreI hh)
    fun st' h ↦ ?_
  rcases h with hs | ⟨σ', lines', hD⟩
  · exact .done _ (.inr hs)
  · exact hend st' σ' lines' hD

end

end

end ProverAsm.Layout.X64.Build
