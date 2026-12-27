module

public import ProverX64V3Clmul.Trace.Append.Body.XCall
public import ProverAsm.Runtime.QuietKit

/-!
# The `XOR` table's wait after `drain` returns, checked (x86-64)

From `drain`'s return (block 57) `RowSet::append` closes `Pool::entry` (the `lock cmpxchgq` loop of `.LBB507_52`, setting
`CLOSED`) and spins (`.LBB507_54`, `pause`) until `Pool::exited` is the joined count; the wait ends at `.LBB507_55` (directive 19
from the return). `xwait_check`: the wait checker (`Quiet.check`, the pool in R13, no own slot) accepts these 20 directives;
`xwait_quiet`: so the site meets the pool's contract's `QuietWait`, for any states `J` before the call whose callee-saved registers
at `drain`'s entry are the view's (`hJ`). The view's facts it takes (`Quiet.Ctx.Ok`) hold at `drain`'s entry (`AtXDrainEntry.waitOk`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The wait's directives, from `drain`'s return. -/
def xwaitCode : List Directive := (code.drop b57Offset).take 20

/-- The checker's states of the wait. -/
def xwaitTable : List (Nat × Quiet.AS) := Quiet.table .r13 [] xwaitCode 19 (Quiet.start [])

/-- The site: its call entered at `m`, for the pool at `p`, held in R13. -/
abbrev xwaitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r13, []⟩

theorem xwait_check : Quiet.check .r13 [] xwaitCode 19 (Quiet.start []) = true := by decide +kernel

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `md` with the pool `p` in R13, `J` its states before the call. -/
theorem xwait_quiet {K0 : Nat} (hp : Placed code K0) {p : BitVec 64} {md : MachineData} {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf md → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = md.regs.get64 g) (hK : (xwaitCtx p md).Ok)
    (hret : retOf md = Host.addrOf (K0 + b57Offset)) :
    QuietWait Host.exe p (xwaitCtx p md).Slot md J (Host.addrOf (K0 + b57Offset + 19))
      (Quiet.Inv (xwaitCtx p md) (K0 + b57Offset) xwaitTable) :=
  Quiet.quietWait_of (K := xwaitCtx p md) (o := 19) (kn := []) (Quiet.Frag.of_placed hp b57Offset 20) hK hJ
    (fun _ _ h ↦ nomatch h) hret xwait_check

/-- **The wait's view facts at `drain`'s entry**: the pool in R13, its counts not wrapping around, no own slot. -/
theorem AtXDrainEntry.waitOk {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) : (xwaitCtx C.p st.data).Ok := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, hT, -, -, -, -, -, -, -, h13, -⟩ := hs
  have hnw := (PoolAt.bytes (h.pool hT).pool).2
  unfold NoWrap ProverAsm.Runtime.poolBytes at hnw
  have hne : Reg64.r13 ≠ Reg64.rsp := by decide
  have hpx : C.p.toNat + (poolExited + 8) ≤ 2 ^ 64 := by unfold poolExited; omega
  exact ⟨h13, hne, hpx, nofun, nofun, nofun⟩

end

end

#guard_axioms xwait_check
#guard_axioms xwait_quiet
#guard_axioms AtXDrainEntry.waitOk

end ProverX64V3Clmul.Trace.Append.Body
