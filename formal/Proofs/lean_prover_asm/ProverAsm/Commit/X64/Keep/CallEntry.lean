module

public import ProverAsm.Commit.X64.Keep.CallWord
public import ProverX64V3Clmul.Ntt.Transform.Entry
import ProverAsm.Heavy

/-!
# `transform`'s first call, from its entry to `.L…_11`

`first_call_entry`: from `commit_keeping`'s start, the machine reaches a stop, or directive 66 of `transform` (`c66`) in
`transform`'s first invocation, with the entry's facts (`Call.P66`). `first_call_word` gives the entry with
`TransformPre` and the stack argument's place, and `Pre.entry_step` the walk. The premise `624 ≤ Sr` is arithmetic on
the stack that the caller leaves to `transform`: its frame's bytes. It says nothing of the runtime.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host]

/-- **`transform`'s first invocation** as a `Call`: entered with the data `d`, the runtime at `σ`, the scratches `sc`,
for the topmost window of the pins `pin`, with the sink's job `j`, its bytes `Jb` and heap `H`. -/
abbrev firstInvocation (rt : Runtime) (Sr Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K) (pin : JPins) (j : SinkJob) (Jb : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (d : MachineData) : ProverX64V3Clmul.Ntt.Transform.Call where
  rt := rt
  exe := Host.exe
  S := Sr
  Ss := Ss
  σ := σ
  T := T
  pool := pool
  wp := wp
  cell := cell
  sc := sc
  a := keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf
  j := j
  J := Jb
  H := H
  m0 := d

variable {k kt : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx}

/-- **From `commit_keeping`'s start to `c66` of `transform`'s first invocation**: under `first_call_word`'s premises,
`transform`'s code placed and its frame's `624` bytes in the stack `Sr`, a stop, or the machine at directive 66. There
`e` is the state at `transform`'s entry (its label), with the call's precondition `Pre`, and the cut's facts `P66` hold
of the invocation from `e`. -/
theorem first_call_entry (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hcx : KeepCtx cx T lanes m0 msg)
    {Sn Sd Sa : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hfr : 624 ≤ Sr)
    {j : JPins → SinkJob} {Jb : JPins → BitVec 64 → Prop} {H : JPins → DataMem → List (BitVec 64 × Nat)}
    (hJR : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg (j pin) (Jb pin) (H pin)
        (firstJ cx σ0 T sc lanes m0 msg pin)) :
    Eventually (step1 Host.exe) (fun s => (∃ pin e σ lines,
        FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e ∧
        DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data ∧
        (∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (j pin).Fresh p) ∧
        let c := firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin (j pin) (Jb pin)
          (H pin) e.data
        ProverX64V3Clmul.Ntt.Transform.Pre c ∧
          ∃ g, At2 kt e.data ProverX64V3Clmul.Ntt.Transform.fsz c.Out (fun _ _ => False)
            ProverX64V3Clmul.Ntt.Transform.c66 c.P66 g s) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  refine (first_call_word hp h hcx hSn hnew hSd hstd hSa hmal hSr hJR).bind fun e he => ?_
  rcases he with ⟨pin, hs, hw, σ, lines, hrt, hpre, hfresh⟩ | hstop
  · have hl : Kraken.label! transformLabel = Host.addrOf kt := (hpt.label (j := 0) rfl).trans (by rw [Nat.add_zero])
    have hpc : e.pc = Host.addrOf kt := hs.2.1.trans hl
    have hc : ProverX64V3Clmul.Ntt.Transform.Pre (firstInvocation rt Sr Ss σ T pool wp cell
        { sc with lines := lines } m0 msg pin (j pin) (Jb pin) (H pin) e.data) := ⟨hpre, hfr, hw.1, hw.2.1⟩
    have he : e = ⟨e.data, Host.addrOf kt⟩ := by rw [← hpc]
    rw [he]
    exact (hc.entry_step hpt).mono fun _ hg => .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, hg⟩
  · exact .done _ (.inr hstop)

end

end

#guard_axioms first_call_entry

end ProverAsm.Commit.X64.Keep
