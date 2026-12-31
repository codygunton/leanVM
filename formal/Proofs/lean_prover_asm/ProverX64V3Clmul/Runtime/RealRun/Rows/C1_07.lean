module

public import ProverX64V3Clmul.Runtime.RealRun.Commit
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverX64V3Clmul.Code.Field.MleEvalParClosure0
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure02
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec

/-!
# C1.07: from `commit_keeping`'s return to `ood_sample`'s end in `prove_execution`

`rowC1_07` checks `Deployment.C1.Target.entry_ood_holds` (directives 3673 to 3748), `rowC1_07Entry` `ood_entry_holds` (3673 to 3677), `rowC1_07Sample` `ood_spec_libc_holds` (3677 to 3748).
`m0` is the state at `commit_keeping`'s start (3267), `m1` the state at its end (3673); of the last theorem `m` is the state at 3677.

The variables: `S0 = Sx = 2048` and `Sr = 4096` are chosen, and `S = 40000`, which is also enough for `commit_keeping`. `σ0`, `T`, `pool`, `wp`, `cell`, `sc` are of `Pool.lean`; `tb` is `sc.tbs 0`,
`off` is `sc.off`, `rt` is free. `msg`, `sponge`, `proof`, `pv`, `p` are read off the frame (`Commit.lean`).

**`CommitPost` is what `commit_keeping`'s theorem claims, a premise here.** Its parts that the two states decide are checked: the stack pointer, the live registers and slots, and `row_words`.

**`CommitPre.Regions` fails on every linked program**: it asks that the read-only tables are pairwise apart, and the linker gives equal tables one address. `+ CommitPre.Regions, the tables may share bytes`
is the clause of `CommitPreRo` (`Contract/Prove/LateStartRo.lean`), without that condition.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The functions of `ood_sample`'s theorem, in its order. -/
def oodCodes : List (List Directive) :=
  [ProverX64V3Clmul.Prove.CpuProveExecution.code,
    ProverX64V3Clmul.Transcript.ProverStateSampleVec.code,
    ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code,
    ProverX64V3Clmul.Runtime.ReserveFiatShamir.code,
    ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code,
    ProverX64V3Clmul.Field.MultilinearMleEvalPar.code,
    ProverX64V3Clmul.Pool.Closure0Closure1.code,
    ProverX64V3Clmul.Field.MleEvalParClosure0.code,
    ProverX64V3Clmul.Field.MultilinearMleEval.code,
    ProverX64V3Clmul.Field.MultilinearPackedEq.code,
    ProverX64V3Clmul.Field.MultilinearFoldLadder.code,
    ProverX64V3Clmul.Field.MultilinearFillEqTable.code,
    ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code,
    ProverX64V3Clmul.Pool.Closure0Closure02.code]

/-- The `i`-th key of the name `n`: `n`, `n#2`, `n#3`. -/
def nthKey (n : String) (i : Nat) : String := if i = 0 then n else s!"{n}#{i + 1}"

/-- `prove_execution`'s directive `d`. -/
def proveAt (d : Nat) (after : Option String := none) : StopReq :=
  { id := s!"prove_execution@{d}", sym := some "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution", directive := some d, after, sameThread := after.isSome }

/-- `ood_sample`'s stack. -/
def oodStack : Nat := 40000

/-- The contracts and the numbers of `ood_sample`'s theorem, at the stop `e`. -/
def oodLibc (e : String) : List Premise :=
  let libc := fun (k : String) ↦ Premise.notChecked k "a contract of the C library over all states"
  oodCodes.mapIdx (fun i code ↦ placedAt (nthKey "Placed" i) e code) ++
    [ .notChecked "le" "free: rt.budget, the C library's stack; S0 = 2048 is chosen",
      libc "MallocSpec", libc "ReallocSpec", libc "PosixMemalignSpec", libc "FreeSpec", libc "TlsGetAddrSpec",
      .notChecked "PltJmp" "a contract of the linker's jump over all states", .notChecked "DrainSpec" "a contract over all states",
      -- `closedStack S0 = 1744 + (max S0 24 + 152 + drainFrame)`, `frameSize = 3136` (`CommitConsts.lean`)
      atStop e "le#2 & le#3 & le#4" (fun _ ↦ decide (1744 + (max 2048 24 + 152 + drainFrame) ≤ 4096 ∧ ProverAsm.Statement.TranscriptTier.duplexStack + 3136 ≤ 4096 ∧ 4096 + 8 ≤ oodStack)) (fun _ ↦ "") "S0 = 2048, Sr = 4096, S = 40000",
      atStop e "tbs & off" (fun _ ↦ true) (fun _ ↦ "") "tb and off are chosen as sc.tbs 0 and sc.off" ]

/-- `AddRootSpec` and its stack. -/
def addRoot (e key : String) : List Premise :=
  [ .notChecked "AddRootSpec" "a contract over all states",
    atStop e key (fun _ ↦ decide (ProverAsm.Statement.TranscriptTier.addRootStack 2048 + 8 ≤ oodStack)) (fun _ ↦ "") "Sx = 2048, S = 40000" ]

/-- The premises on the two states around `commit_keeping`. -/
def commitStates (e x : String) : List Premise :=
  let two := fun (name : String) (f : Stop → Stop → Bool) (t : Stop → Stop → String) ↦
    ({ name, stops := [e, x], check := fun c ↦ c.at e fun a ↦ c.at x fun b ↦ (verdictOf (f a b) (t a b), "") } : Premise)
  commitPrePremises "CommitPre." e oodStack ++ oodEntryPremises "OodEntry." e oodStack ++
    [ regionsRoPremise "+ CommitPre.Regions, the tables may share bytes" e oodStack (fun h s ↦ letI : Host := h; commitMsg s :: commitResults s ++
        vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) fun h _ ↦ letI : Host := h; tableRegions commitTables, .notChecked "CommitPost" "the runtime's state after the call, the tables and the tree in memory: `commit_keeping`'s claim, checked in part below",
      two "+ CommitPost: RSP" (fun a b ↦ decide (b.reg .rsp = a.reg .rsp)) fun a b ↦ s!"{a.reg .rsp} and {b.reg .rsp}",
      two "+ CommitPost: RegsAt" (fun a b ↦ decide (b.reg .rbp = BitVec.ofNat 64 (a.frameWord 1696) ∧ b.reg .r13 = BitVec.ofNat 64 (a.frameWord 136) ∧
        b.reg .r14 = BitVec.ofNat 64 (a.frameWord 1840))) fun a b ↦ s!"rbp {b.reg .rbp}, r13 {b.reg .r13}, r14 {b.reg .r14}; {a.frameWord 1696} {a.frameWord 136} {a.frameWord 1840}",
      two "+ CommitPost: SlotsAt" (fun a b ↦ wordAtB b (a.frameAt 120) 8 (a.frameWord 1992) && wordAtB b (a.frameAt 160) 8 (a.frameWord 1832)) fun a b ↦
        s!"{b.frameWord 120} {b.frameWord 160}; {a.frameWord 1992} {a.frameWord 1832}",
      two "+ CommitPost: rowWords" (fun a b ↦ usizeAtB b (a.frameAt 2880) (rowWordsOf (a.frameWord 1840 / 2 ^ (a.frameWord 1992 - 6)))) fun _ b ↦ s!"{b.frameWord 2880}",
      atStop x "df" dfB fun _ ↦ "df is set" ]

def rowC1_07 : Row :=
  let a := proveAt 3267; let b := proveAt 3673 (some a.id)
  { id := "C1.07", thm := "Deployment.C1.Target.entry_ood_holds", stops := [a, b]
    premises := oodLibc b.id ++ addRoot b.id "le#5" ++ commitStates a.id b.id }

def rowC1_07Entry : Row :=
  let a := proveAt 3267; let b := proveAt 3673 (some a.id)
  { id := "C1.07:entry", thm := "Deployment.C1.Target.ood_entry_holds", work := ["C1.07"], stops := [a, b]
    premises := placedAt "Placed" b.id ProverX64V3Clmul.Prove.CpuProveExecution.code :: addRoot b.id "le" ++ commitStates a.id b.id }

def rowC1_07Sample : Row :=
  let e := proveAt 3677
  { id := "C1.07:sample", thm := "Deployment.C1.Target.ood_spec_libc_holds", work := ["C1.07"], stops := [e]
    premises := oodLibc e.id ++ oodPrePremises "OodPre." e.id oodStack }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
