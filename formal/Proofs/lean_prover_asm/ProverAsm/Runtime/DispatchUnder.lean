module

public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.X64.MaskedStepIn

/-! # A dispatch on a host with the same labels -/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

/-- **A dispatch on the host `H`**, its facts given with other labels that are the same: only the site's two clauses speak of `H`'s program. -/
theorem DispatchAt.of_labels {H : Host} {lb : Kraken.Labels} (e : @instLabelsOfHost H = lb) {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop}
    (pre : @DrainPre lb S T job cell 0 0 m) (cellEq : cell = tbs 0 + @addrOf lb workerIdDtpoffLabel) (rtAt : @RtAt lb rt σ m.dmem) (tls : @TlsScratch lb σ T tbs off lines m.dmem)
    (cells : @CellsGot lb T tbs off) (loc : ∀ p, scratchRet m (S + drainFrame) p → @OffRt lb σ T tbs off lines p) (there : @PoolThere lb S T tbs off cell σ lines job wp m)
    (room : CounterRoom T job.tasks 0) (entry0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0) (exited0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0)
    (opened : ∃ μ, @QuietOpen lb (@Host.exe H) rt S T wp σ slot priv o m J μ) (quiet : @QuietWait lb (@Host.exe H) (reg m .rdi) slot m J out I) (stops : @StopsOk lb stop)
    (slots : ∀ stk mem, @Disp.SlotsOk lb (@dispOf lb rt S T tbs off job cell σ lines 0 m slot priv stop stk mem))
    (pool : ∀ stk mem, @BarFix lb (@dispOf lb rt S T tbs off job cell σ lines 0 m slot priv stop stk mem)) :
    @DispatchAt H rt S T tbs off job cell σ lines wp o m slot priv out J I stop := by
  subst e
  exact ⟨pre, cellEq, rtAt, tls, cells, loc, there, room, entry0, exited0, opened, quiet, stops, slots, pool⟩

end

end ProverAsm.Runtime
