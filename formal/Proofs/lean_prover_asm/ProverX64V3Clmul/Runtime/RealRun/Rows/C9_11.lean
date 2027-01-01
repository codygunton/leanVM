module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.FromCommittedAt
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# C9.11

`ProverFv.Draft.C9.RebuildWitnessReturn` (a draft, text only): `prove_execution`'s call of `Witness::from_committed` (directive 6326) on the window of `q_keccak` in the committed stack returns with the model's witness.
The text is one existence, of the stack `K` of the pinned functions: its premises are inside, and `run.py premises` has no key for them. So there are two rows, with the same checks:

- **C9.11**, the draft: each check is a line with `+`, and the premises on the call are there too.
- **C9.11:spec**, `fromCommitted_spec_placed`, from which the draft is derived: with the key of each premise.

The variables, and how each is read from the record:

- `k`, `f : ℕ`: the places on the record's host. `cpu`: the state at the call; `st`: at the function's entry.
- `rt : Runtime`: the model's runtime; its invariant is a free predicate, and its stack `rt.budget` is free.
- `S : ℕ`: the thread's stack below RSP that is mapped at the entry (`buildStack`; 128944 bytes in `plain` and `keccak`, 128928 in `recursion`). The kernel maps more when the thread uses more, so a larger `S`
  was not checked. `B : ℕ`: `S - 2484`, the most that `hS` allows. `cell`, `tb`, `off`, `σ`, `T` (`threads`), `pool`, `wp`, `sc`: as `Pool.lean` reads them at the entry.
- `l : Layout`: the layout that the build had in memory at 118, of which the text reads the window of `q_keccak` alone. `steps` (`instances`): RCX. `sh`: RSI and RDX.
- `stackAddr`: R8 less the window's offset. `stack`: the words there, as many as the layout says. `col`: the R9 words at R8.

**`FromCommittedPre.Regions` FAILS on each trace.** It asks that all read-only tables are pairwise apart, and the linker merges equal constants: the transpose's mask and the swap masks of the trampoline, of
`block_lanes_into` and of their closures are at one address each. The line with `RegionsRo` is the clause that `BuildPre` has for the same data.

What the theorem claims: the run from the entry to the return. The lemmas: `FromCommittedAtOf.lean`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

namespace C911

def sym (code : List Directive) : String := match code.head? with | some (.label l) => l | _ => ""

def proveCode : List Directive := ProverX64V3Clmul.Prove.CpuProveExecution.code
def fcCode : List Directive := ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code

/-- The directive of the call (`C9Calls.fromCommittedCall` of the draft). -/
def site : Nat := 6326

def start : String := s!"{sym proveCode}@118"
def call : String := s!"{sym proveCode}@{site}=<{start}"
def entry : String := s!"{sym fcCode}=<{call}"

def stops : List StopReq := [
  { id := start, sym := some (sym proveCode), directive := some 118 },
  { id := call, sym := some (sym proveCode), directive := some site, after := some start, sameThread := true },
  { id := entry, sym := some (sym fcCode), after := some call, sameThread := true }]

/-- The clauses of `FromCommittedPre` that are checked. -/
def clauses : List String := ["df", "eq_hMod", "PoolReady", "Valid", "le", "KsAt", "le#2", "lt", "Mapped", "TablesAt", "forall", "VtablesAt", "RcAt", "Mapped#2", "WordAt", "WordAt#2", "Regions", "ScratchPre",
  "PanicFree", "RodataSafe", "SharedApart", "forall#2", "HoleUnmapped"]

/-- The clauses that hold by the choice of `sh`, `instances` and `col`. -/
def chosen : List (String × String) := [("toNat", "sh.nLog := RSI"), ("toNat#2", "sh.depth := RDX"), ("toNat#3", "instances := RCX"), ("toNat#4", "col: as many words as R9 says")]

/-- `FromCommittedPre`, its keys made by `key`. -/
def pre (key : String → String) : List Premise :=
  { fcPremise (key "RtPre") entry "RtPre" with name := key "RtPre" } :: clauses.map (fun p ↦ fcPremise (key p) entry p) ++ chosen.map fun c ↦ atStop entry (key c.1) (fun _ ↦ true) (fun _ ↦ "") c.2

def callees : List (String × List Directive) := [
  ("hpT", ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code), ("hpL", ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code), ("hpB", ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code),
  ("hpBL", ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code), ("hpLin", ProverX64V3Clmul.Keccak.WitnessXor.code)]

end C911

open C911

def rowC9_11 : Row where
  id := "C9.11"
  thm := "ProverFv.Draft.C9.RebuildWitnessReturn"
  work := ["C9.11"]
  stops := C911.stops
  premises := [
    RealRun.placedAt "+ Placed of prove_execution" call proveCode,
    RealRun.placedAt "+ Placed of from_committed" entry fcCode,
    { name := "+ Env: all pinned functions are placed", check := fun c ↦ c.onHost fun h ↦ letI : Host := h
        let bad := (ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMore).filter fun f ↦ !placedB f.2
        (verdictOf bad.isEmpty (", ".intercalate (bad.map (·.1))), s!"{(ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMore).length} functions") },
    .notChecked "+ Env: LoneLib, RuntimeContracts, DrainSpecMachine" "contracts over all states",
    .notChecked "+ Env: rt.budget ≤ S0" "free: rt.budget",
    atStop entry "+ Env: S0 + K ≤ Sd, Sd + K ≤ S" (fun s ↦ decide (2 * 42484 + 2048 ≤ buildStack s)) (fun s ↦ s!"S = {buildStack s}") "K = 42484, the least for which fromCommitted_spec_placed gives the text (linearStack + 1500); S0 := 2048",
    { name := "+ cpu.pc, step1, st.pc, retOf", stops := [call, entry], check := fun c ↦ c.at call fun s ↦ c.at entry fun a ↦ c.onHost fun h ↦ letI : Host := h
        match placeOf proveCode, placeOf fcCode with
        | some k, some f => (verdictOf (pcB s (k + site) && pcB a f && decide (Host.addrOf f = Kraken.label! (sym fcCode)) && pushedB s a (Host.addrOf f) (Host.addrOf (k + site + 1)))
            s!"pc {s.pc} and {a.pc}, rsp {s.reg .rsp} and {a.reg .rsp}", s!"k = {k}, f = {f}")
        | _, _ => (.fails "a function is not in the program", "") },
    keccakCallPremise "+ reg st .rdi = rsp + 480" start call entry "rdi",
    keccakCallPremise "+ off + 2 ^ nVars ≤ stack.size" start call entry "the window is in the stack",
    keccakCallPremise "+ reg cpu .rbx = off" start call entry "rbx",
    keccakCallPremise "+ SliceAt of the stack" start call entry "SliceAt",
    keccakCallPremise "+ reg st .r8 = stackAddr + 8 * off" start call entry "r8",
    keccakCallPremise "+ sh is the shape of steps" start call entry "sh",
    keccakCallPremise "+ col is the window of the stack" start call entry "col",
    regionsRoPremise "+ RegionsRo in the place of FromCommittedPre.Regions: the read-only data may share bytes" entry 42484 (fun h s ↦ letI : Host := h
      [(s.reg .rdi, 88), (s.reg .r8, 8 * (s.reg .r9).toNat), (s.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) fun h _ ↦ letI : Host := h; fcRo,
    .notChecked "+ FromCommittedPre: rt.Inv" "a free predicate"] ++
    pre fun p ↦ s!"+ FromCommittedPre.{p}"

def rowC9_11_spec : Row where
  id := "C9.11:spec"
  thm := "ProverAsm.Witness.X64.FromCommitted.fromCommitted_spec_placed"
  work := ["C9.11"]
  stops := C911.stops
  premises := [
    RealRun.placedAt "hp" entry fcCode,
    atHost entry "hl" (fun h _ ↦ letI : Host := h; (placeOf fcCode).any fun k ↦ decide (Kraken.label! ProverAsm.Contract.KeccakGkr.fromCommittedLabel = Host.addrOf k)) fun _ _ ↦ "the label is not the code's place"] ++
    callees.map (fun f ↦ RealRun.placedAt f.1 entry f.2) ++ [
    .notChecked "L" "contracts over all states",
    .notChecked "hB" "free: rt.budget",
    atStop entry "hBl & hS" (fun s ↦ decide (ProverAsm.Statement.Keccak.linearStack + 2484 ≤ buildStack s)) (fun s ↦ s!"S = {buildStack s}") "S := buildStack, B := S - 2484",
    .notChecked "hd" "a contract over all states",
    atStop entry "tbs & off" (fun _ ↦ true) (fun _ ↦ "") "tb := sc.tbs 0, off := sc.off"] ++
    pre fun p ↦ s!"pre.FromCommittedPre.{p}"

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
