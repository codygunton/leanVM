module

public import ProverAsm.Contract.Whir.X64
public import ProverAsm.Model.Whir.Recursive.Queries
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Transcript.X64Tier.NewVec

/-!
# `whir::sample_queries_ordered`'s contract

`sample_queries_ordered(out, ch, block_len, count)`: RDI the result, RSI the `ProverState`, RDX `block_len = 2^D`, RCX
`count`. `CallPre` is `NewVec.Base` (the runtime, the transcript, the result's 24 bytes, the round constants) with
`0 < D < 64`, `0 < count < 2^60`. The recursive prover's calls have these: `block_len` is a codeword's length and
`count` a level's number of queries.

`CallPost` says the result on the model: the positions, the sponge and the proof's bytes are what the moves of
`Model.Whir.Recursive.sampleQueriesOrdered` leave (`driveSS`). `sampleQueriesOrdered_eq` says that this is the
specification's `sampleQueries`, as the prover follows it.

`CallSpec`: the call returns as `CallPost`, or stops at a failed allocation. No other stop is reached.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize)
open LeanVM.Protocol.Compile

@[expose] public section

/-- `sample_queries_ordered`'s symbol. -/
def sampleQueriesSym : Label := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir22sample_queries_ordered"

section
variable [Kraken.Labels]

/-- **The call's precondition**, with `N` bytes of stack and `block_len = 2^D`. -/
structure CallPre (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8))
    (h : PsHeap) (D : Nat) (m : MachineData) : Prop where
  base : NewVec.Base rt N σ sp pf os h m
  len : reg m .rdx = BitVec.ofNat 64 (2 ^ D)
  d1 : 0 < D
  d64 : D < 64
  n1 : 0 < (reg m .rcx).toNat
  n60 : (reg m .rcx).toNat < 2 ^ 60

/-- **The call's postcondition**: the positions `qs` at the result, in a new live block of `8 count` bytes, the sponge
`sp'` in the transcript, the runtime given nothing, the hole left alone. -/
def CallPost (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8))
    (h : PsHeap) (D : Nat) (m m' : MachineData) : Prop :=
  let n := (reg m .rcx).toNat
  ∃ (σ' : RtState) (qs : List Nat) (sp' : Sponge) (ptr : BitVec 64),
    Contract.Whir.driveSS (Model.Whir.Recursive.sampleQueriesOrdered (2 ^ D) n) sp pf = some (qs, sp', pf) ∧
    qs.length = n ∧ (∀ q ∈ qs, q < 2 ^ D) ∧
    RtPost rt N σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (reg m .rsi) psSize p) m m' ∧ NoGift σ σ' m ∧
    m'.df = false ∧ Statement.TranscriptTier.ProverStateAt σ' m'.dmem (reg m .rsi) sp' pf os h ∧
    Statement.Whir.VecUsizesAt m'.dmem (reg m .rdi) ptr qs ∧ Statement.Commit.UsizeAt m'.dmem (reg m .rdi) n ∧
    σ'.live = (ptr, 8 * n) :: σ.live ∧ (∀ q, InRange ptr (8 * n) q → σ.own q ∨ (m.dmem.get? q).isNone) ∧
    HoleKept m m'

end

/-- **`sample_queries_ordered`'s contract**, with `N` bytes of stack: it returns as `CallPost`, or stops at a failed
allocation. -/
def CallSpec [Host] (rt : Runtime) (N : Nat) : Prop :=
  ∀ σ sp pf os h D m, CallPre rt N σ sp pf os h D m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CallPost rt N σ sp pf os h D m st.data) ∨
      AllocStop st) ⟨m, Kraken.label! sampleQueriesSym⟩

end

end ProverAsm.Transcript.X64Tier.SampleQueries
