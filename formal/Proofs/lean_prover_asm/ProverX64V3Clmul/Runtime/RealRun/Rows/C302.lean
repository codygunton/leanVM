module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.ProveFrame
public import ProverX64V3Clmul.Runtime.RealRun.Input
public import Spec.Verifier.Lib
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir

/-!
# C3.02: the seed and the eight sizes

`Deployment.C3.C302InitAnnounce`. `prove_execution`, from `.LBB325_466` (directive 2950) to `commit_keeping`'s start (3267): the raw seed `duplex` and the eight sizes in schema order. The row checks the entry of the fragment: the stop
`start` is the first arrival at directive 2950; the stop `call` is the entry of `leanvm_prover_prove` (directive 0, the first arrival), whose input at RDI gives the program and the public input.

The variables, and how each is read from the record:

- `k`, `kd`, `kr`, `kf : ℕ`: the directives where the codes are placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `Sr : ℕ`: `libStackW2`, the stack that `malloc` and `realloc` are given, as in the other rows
- `S : ℕ`: `Sr + 96 = 2144` (`c302S`), the least that `Sr + 96 ≤ S` allows; `duplexStack + 16 ≤ S` then holds too
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it
- `program : LeanIsaProgram`, `pi : PublicInput`: the input of the prove call, decoded from its 24 words at RDI at `call` (`decodeInput`): `program` is its instructions, `pi` its four lanes
- `logMem`, `rows`, `ρ`: the frame words themselves (`ProveSizes`)
- `m : MachineData`: the state at `start` (`Stop.data`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun st => (st.pc = addrOf (k + 3267) ∧ ∃ σ' pv, StartPost rt S σ (fiatShamirIv (bytecodeWords program)) (publicInputDigest pi) m st.data σ' pv ∧ ProverStateAt σ' st.data.dmem (frameAt m 960) (foldl Transcri …

`StartPre.init` (`initPreIv_of`): `InitPre S iv digest m` with `iv := fiatShamirIv (bytecodeWords program)` and `digest := publicInputDigest pi`, the program and the public input decoded at `call`: `initPreB` at `start`, and the four IV words
at `rbp + 184` and the public input's words at `r9` are these two digests, recomputed from the decoded program (Keccak-256 of the version tag and the bytecode's words). `StartPre.base` is `ProveFrame` in one check (`proveFrameB`,
`proveFrame_of`): RSP modulo 16, `RtPre` but the runtime's invariant, the frame's 2888 bytes mapped, not wrapping, not the runtime's and apart from the GOT slots, the round constants in place, not wrapping, not the runtime's and apart from
the stack and the frame. `ProveSizes`: the ghosts `logMem`, `rows`, `ρ` are the frame words themselves; the check is that the words are mapped.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `S`: `Sr + 96` for `Sr = libStackW2`, the stack that `malloc` and `realloc` are given. -/
def c302S : Nat := libStackW2 + 96

/-- The IV that the text names, of the program `p`: `fiatShamirIv (bytecodeWords p)`. -/
def c302Iv (p : LeanVM.Semantics.LeanIsaProgram) : LeanVM.Protocol.Digest256 :=
  LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords p)

/-- **`initPreB` and the two digests give the text's `InitPre`.** -/
theorem initPreIv_of [Kraken.Labels] {s : Stop} {S : Nat} {iv pi : LeanVM.Protocol.Digest256} (h : initPreB s S = true)
    (hiv : ivOf s = iv) (hpi : piOf s = pi) : ProverAsm.Contract.Transcript.InitPre S iv pi s.data :=
  hiv ▸ hpi ▸ initPre_of h

/-- `StartPre.init` at `S = c302S`: `initPreB` at `e`, and the IV and the public input that memory holds are `c302Iv` and `publicInputDigest` of the input decoded at
`call` (`initPreIv_of`). -/
def initPreP (call e k : String) : Premise :=
  { name := k, stops := [call, e]
    check := fun c ↦ c.at call fun s0 ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      match decodeInput s0 (s0.reg .rdi) with
      | .error err => (.fails s!"the input at rdi = {(s0.reg .rdi).toNat} does not decode: {err}", "")
      | .ok D =>
        let iv := c302Iv D.x.prog
        let pi := LeanVM.publicInputDigest D.x.input
        let ghosts := s!"S = {c302S}; program: the decoded input's, 2^{D.x.prog.logSize} instructions; iv = fiatShamirIv (bytecodeWords program) = {iv.toList}; pi: its lanes, digest {pi.toList}"
        (verdictOf (initPreB s c302S && decide (ivOf s = iv) && decide (piOf s = pi))
          s!"initPreB {initPreB s c302S}; memory's iv at rbp + 184 {(ivOf s).toList}, the text's {iv.toList}; memory's pi at r9 {(piOf s).toList}, the text's {pi.toList}", ghosts) }

/-- `StartPre.base` (`ProveFrame`) at `S = c302S`, with its clauses on the runtime's ownership of the frame and of the round constants. -/
def proveFrameS (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (proveFrameB c.rcd s c302S) s!"rsp {s.reg .rsp}", s!"S = {c302S}; {s.σText c.rcd}") }

def rowC302 : Row :=
  let c_p := symOf (ProverX64V3Clmul.Prove.CpuProveExecution.code)
  let s_p := s!"{c_p}@2950"
  let call : StopReq := { id := "call", sym := some "leanvm_prover_prove", directive := some 0 }
  { id := "C3.02", thm := "Deployment.C3.C302InitAnnounce", draft := true, work := ["C3.02"]
    stops := [call, { id := s_p, sym := some c_p, directive := some 2950 }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Prove.CpuProveExecution.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Runtime.ReserveFiatShamir.code),
      placedPremise "Placed#4" (ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code),
      .notChecked "MallocSpec" "a contract over all states",
      .notChecked "ReallocSpec" "a contract over all states",
      atStop s_p "le" (fun _ ↦ decide (ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ c302S)) argsText s!"S = {c302S}",
      atStop s_p "le#2" (fun _ ↦ decide (libStackW2 + 96 ≤ c302S)) argsText s!"Sr = {libStackW2}, S = {c302S}",
      initPreP "call" s_p "StartPre.init",
      proveFrameS s_p "StartPre.base",
      frameMappedK s_p "ProveSizes.logMem" [2104],
      frameMappedK s_p "ProveSizes.rows" [2056, 2064, 2072, 2080, 2088, 2096],
      frameMappedK s_p "ProveSizes.rate" [136],
      codeAt c_p s_p] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
