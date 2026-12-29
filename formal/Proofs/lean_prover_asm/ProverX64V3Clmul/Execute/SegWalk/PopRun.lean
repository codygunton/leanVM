module

public import ProverX64V3Clmul.Execute.Pop
public import ProverX64V3Clmul.Runtime.Ghost.Cfg

/-!
# `Stream::pop` under a run (x86-64)

`PopE E`: `Stream::pop`'s contract on its success path (`Pop.PopPre`, `Pop.PopPost`) under the run `E`, whose stack holds
the frame, which owns the result and the stream and may read the next entry's `Vec` (`PopOn`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.Pop

@[expose] public section

/-- **The bytes `Stream::pop` uses**: the frame of the run's stack, the result and the stream written, the entry read. -/
structure PopOn (E : RunCfg) (m : MachineData) : Prop where
  stk : E.OnStk popFrame m
  out : ∀ q, InRange (reg m .rdi) 24 q → E.Rd m.dmem q ∧ E.Wr m.dmem q
  self : ∀ q, InRange (reg m .rsi) 40 q → E.Rd m.dmem q ∧ E.Wr m.dmem q
  entry : ∀ q, InRange (entryOf m) 24 q → E.Rd m.dmem q

/-- **`Stream::pop`'s contract on its success path** under the run `E`. -/
def PopE [Kraken.Labels] (E : RunCfg) : Prop :=
  SpecR E.tr (Kraken.label! ProverX64V3Clmul.Execute.StreamPop.entryLabel) (fun m ↦ PopPre m ∧ PopOn E m) PopPost

end

public section

/-- **`Stream::pop` meets its contract** under every run. -/
theorem pop_E [Host] {E : RunCfg} {k : Nat} (hE : E.Ok) (hp : Placed ProverX64V3Clmul.Execute.StreamPop.code k) :
    PopE E := fun m ⟨h, ho⟩ ↦
  hE.run ⟨m, _⟩ _ (pop_acc hp h (fun q hq ↦ hq.elim (fun h ↦ hE.stk _ _ (ho.stk q h)) (·.elim (ho.out q) (ho.self q)))
    ho.entry)

end

end ProverX64V3Clmul.Execute.SegWalk
