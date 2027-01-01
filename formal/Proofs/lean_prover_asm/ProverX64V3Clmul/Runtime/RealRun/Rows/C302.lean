module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.ProveFrame
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir

/-!
# C3.02: 

`Deployment.C3.C302InitAnnounce`. `prove_execution`, from `.LBB325_466` (directive 2950) to `commit_keeping`'s start (3267): the raw seed `duplex` and the eight sizes in schema order. The row checks the entry of the fragment: the stop `start` is the first arrival at directive 2950.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kd : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kr : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kf : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `program : LeanIsaProgram`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `pi : PublicInput`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `logMem : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `rows : Vector ℕ 6`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `ρ : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m : MachineData`: the state at the stop (`Stop.data`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun st => (st.pc = addrOf (k + 3267) ∧ ∃ σ' pv, StartPost rt S σ (fiatShamirIv (bytecodeWords program)) (publicInputDigest pi) m st.data σ' pv ∧ ProverStateAt σ' st.data.dmem (frameAt m 960) (foldl Transcri …

`ProveSizes`: the ghosts `logMem`, `rows`, `ρ` are the frame words themselves; the check is that the words are mapped. `StartPre.base` is `ProveFrame` in one check (`proveFrameB`, `proveFrame_of`): RSP modulo 16, `RtPre` but the runtime's invariant, the frame's 2888 bytes mapped, not wrapping, not the runtime's and apart from the GOT slots, the round constants in place, not wrapping, not the runtime's and apart from the stack and the frame. `S = libStackW2 + 96` (`Sr + 96 ≤ S` and `duplexStack + 16 ≤ S`, a choice), for `StartPre.init` too.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `S`: `Sr + 96` for `Sr = libStackW2`, the stack that `malloc` and `realloc` are given. -/
def c302S : Nat := libStackW2 + 96

/-- `InitPre` at `S = c302S`, with the IV and the public input as the words in memory hold them. It is no check of the text's `StartPre.init`: the text's IV is `fiatShamirIv (bytecodeWords program)`, and the record has no `program`, so that the
words are not compared with it. -/
def initPreS (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (initPreB s c302S) (argsText s), s!"S = {c302S}; iv: the four words at rbp + 184; pi: words 0, 1, 3, 4 at r9") }

/-- `StartPre.base` (`ProveFrame`) at `S = c302S`, with its five clauses on the runtime's ownership and the round constants. -/
def proveFrameS (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (proveFrameB c.rcd s c302S) s!"rsp {s.reg .rsp}", s!"S = {c302S}; {s.σText c.rcd}") }

def rowC302 : Row :=
  let c_p := symOf (ProverX64V3Clmul.Prove.CpuProveExecution.code)
  let s_p := s!"{c_p}@2950"
  { id := "C3.02", thm := "Deployment.C3.C302InitAnnounce", work := ["C3.02"]
    stops := [{ id := s_p, sym := some c_p, directive := some 2950 }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Prove.CpuProveExecution.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Runtime.ReserveFiatShamir.code),
      placedPremise "Placed#4" (ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code),
      .notChecked "MallocSpec" "a contract over all states",
      .notChecked "ReallocSpec" "a contract over all states",
      atStop s_p "le" (fun _ ↦ decide (ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ c302S)) argsText s!"S = {c302S}",
      atStop s_p "le#2" (fun _ ↦ decide (libStackW2 + 96 ≤ c302S)) argsText s!"Sr = {libStackW2}, S = {c302S}",
      .notChecked "StartPre.init" "open: the text's iv is fiatShamirIv (bytecodeWords program) and its digest is publicInputDigest pi, for a program and a public input that the record does not have; the IV and the public input as the words in memory hold them are checked in the line below, but not compared with these",
      initPreS s_p "+ InitPre S (the IV, the public input) as memory holds them, not the text's IV",
      proveFrameS s_p "StartPre.base",
      frameMappedK s_p "ProveSizes.logMem" [2104],
      frameMappedK s_p "ProveSizes.rows" [2056, 2064, 2072, 2080, 2088, 2096],
      frameMappedK s_p "ProveSizes.rate" [136],
codeAt c_p s_p] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
