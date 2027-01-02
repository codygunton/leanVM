module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
public import ProverX64V3Clmul.Shim.StartK.StartAt
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverAsm.Heavy

/-!
# One given execution from Prove's entry, where the system may refuse random bytes to `start` (x86-64)

`entry_on_trace` takes a contract of `start` that has no end for a refused request for random bytes. Here the contract is for the one execution `t'`, and it has such ends as places of `t'`:

- `StartOnTrace t' Refused`: `start` returns, or an allocation fails, or `t'` comes to a place in `Refused`;
- **`entry_on_start`**: `entry_on_trace` with this contract;
- **`startOnTrace_calls`**: it holds, from the contracts of the single calls of the five functions that ask for random bytes (`HrkCallsOn`). `Refused` then has three cases: the system refused a request (`StartRefusedAt`), a request is asked again for ever (`StartEndlessAt`), or it has no return (`StartBlockedAt`).

`StartEndlessAt` does not say that the requests are of this call: it can hold for an execution that has returned from it and calls again on the same stack.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlacedBut)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open ProverX64V3Clmul.DispKit (Later Runs Trace later_of_eventually)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt start_of_leaf leafLater_on randomPlaced_of_list)

@[expose] public section

/-- **`start`'s contract at the call that Prove makes from `b`, on the execution `t`**. `G`: a set of places with all of `Refused` and all places of a failed allocation. If `t` comes to `G` from each return of the call, then it comes to `G` from the
call. -/
def StartOnTrace [Host] (t : Nat → MachineState) (Refused : Nat → Prop) (PR : ProverAsm.Model.End.ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : ProverAsm.Statement.Input) (R : BitVec 64 → Prop) : Prop :=
  ∀ G : Nat → Prop, (∀ k, Refused k → G k) → (∀ k, AllocAbort (t k) → G k) → StartCont (Later t 0 G) PR b tb x R

end

public section

variable [Host] {t' : Nat → MachineState} {Refused : Nat → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- **The run from Prove's entry on one execution**: what follows `start`'s return is `h`. -/
theorem entry_on_start {G : Nat → Prop} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink) (I : LegalCall b x R tb cell off M t)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract at the call that Prove makes, on `t'`. It allows a refusal.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    (hG : ∀ k, Refused k → G k) (hA : ∀ k, AllocAbort (t' k) → G k)
    (h : ∀ r, StartReturned shimRepr b tb x r → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ r → Eventually (step1 Host.exe) (Later t' 0 G) r) : ∃ k, G k := by
  have := (later_of_eventually ht hbase (entry_started_cont I.hyp I.image hp (hstart G hG hA) L.path I.hole I.ready.random I.live (fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr ↦ later_at ht h0 (h r hr))) 0 (Nat.le_refl _) h0
  exact this.imp fun _ h ↦ h.2

/-- **`start`'s contract on the execution `t'`, from the contracts of the single calls that ask for random bytes**: they may refuse, ask for the same call again for ever, or have no return. `hmask`: the bytes of the path's constant at Prove's entry. -/
theorem startOnTrace_calls {So : Nat} {V : Hrk.Seen} {eno : BitVec 64} (hl : ListPlacedBut) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (hL : HrkCallsOn t' b.rt b.rt.budget eno V)
    (himg : CallImage proveImageAll b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) :
    StartOnTrace t' (fun k ↦ StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k ∨ StartBlockedAt b t' k) shimRepr b tb x R :=
  fun _ hR hA m hat hpre K ↦ .done _ (start_of_leaf hl B hT0 himg hmask ht hbase (fun k _ h ↦ hA k h) hat (fun a _ hs ↦ leafLater_on (randomPlaced_of_list hl) hL ht hbase
    (fun i k mh h1 h2 h3 ↦ hR k (.inl ⟨a, i, m, mh, h1, h2, hs, hat, h3⟩)) (fun i mh h1 h2 ↦ hR i (.inr (.inl ⟨a, m, mh, h1, hs, hat, h2⟩))) fun i k mh h1 h2 ↦ hR k (.inr (.inr ⟨a, i, m, mh, h1, let ⟨_, _, _, _, _, h, _⟩ := h2; h, hs, hat, h2⟩))) hpre K)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.entry_on_start
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.startOnTrace_calls
