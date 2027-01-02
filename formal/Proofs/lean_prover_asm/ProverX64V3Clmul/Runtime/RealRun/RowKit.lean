module

public import ProverX64V3Clmul.Runtime.RealRun.SpecFast
public import ProverX64V3Clmul.Runtime.RealRun.Kinds
public import ProverX64V3Clmul.Runtime.RealRun.Code
public import ProverX64V3Clmul.Runtime.RealRun.Fast

/-!
# Premises that many rows have

- `codeAt sym stop`: the bytes of the pinned function `sym` in the memory at the stop are its code (`codeVerdict`). `Placed` alone holds on the record's host by construction, as the host is made of the
  pinned code: a row that has a `Placed` premise has this one too.
- `placedAt`: both in one premise.
- `gotRow`: the row of a call of a library function through its GOT slot, with the state at the call and the one at the function's entry.
- `atStop`, `atHost`: a check at one stop, and one that also reads labels or the program.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The premise under another statement's key: `keys` has the pairs (a name that is not in it stays). -/
def Premise.renameTo (keys : List (String × String)) (p : Premise) : Premise := { p with name := (keys.lookup p.name).getD p.name }

/-- The contracts of `RuntimeContracts`, by the keys below `key`: of each callee, over all states. `RuntimeFits` and `eq_cell` are the row's. -/
def contractsOf (key : String) : List Premise :=
  (["MemcpySpec", "MemmoveSpec", "MemsetSpec", "BcmpSpec", "MallocSpec", "CallocSpec", "ReallocSpec", "PosixMemalignSpec", "FreeSpec", "FutexWakeSpec", "TlsGetAddrSpec", "PltJmp", "Log10Spec",
    "CxaThreadAtexitSpec", "TopologyInitSpec", "PoolInitSpec", "DrainSpec", "OnceCallSpec"].map ("Contracts." ++ ·) ++ ["forall", "forall#2"]).map fun k ↦
    .notChecked s!"{key}.{k}" "a contract over all states"

/-- `cell = tb + addrOf workerIdDtpoffLabel`: it holds by the row's choice of the two, `tb := sc.tbs 0` and `cell := Stop.workerIdCell`, which is
`tbs 0 + addrOf workerIdDtpoffLabel` by its definition (`Pool.lean`). -/
def eqCellK (key : String) : Premise :=
  { name := key, check := fun _ ↦ (.holds, "holds by the row's choice of cell and tb: tb := sc.tbs 0, cell := Stop.workerIdCell = tbs 0 + addrOf workerIdDtpoffLabel") }

/-- The premise `p`, which checks all of its statement's premise but `what`: when it holds, its ghosts say `partly: what not checked`. -/
def Premise.partly (what : String) (p : Premise) : Premise :=
  { p with check := fun c ↦ match p.check c with
      | (.holds, g) => (.holds, s!"partly: {what} not checked; {g}")
      | r => r }

/-- A premise on the state at one stop: its check, and the values to print when it fails. -/
def atStop (id name : String) (f : Stop → Bool) (values : Stop → String) (ghosts : String := "") : Premise :=
  { name, stops := [id], check := fun c ↦ c.at id fun s ↦ (verdictOf (f s) (values s), ghosts) }

/-- A premise on the state at one stop and the host's labels or program. -/
def atHost (id name : String) (f : Host → Stop → Bool) (values : Host → Stop → String) (ghosts : String := "") : Premise :=
  { name, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ (verdictOf (f h s) (values h s), ghosts) }

/-- The code of `sym` in the memory at the stop `id` is the pinned code. -/
def codeAt (sym id : String) : Premise :=
  { name := "+ the code in memory", stops := [id]
    check := fun c ↦ c.at id fun s ↦
      match c.rcd.fns.find? (·.1.1 == sym) with
      | none => (.notChecked "not a pinned function of the image", "")
      | some fn =>
        let tab := c.rcd.labelMap
        codeVerdict c.rcd s (fun l ↦ tab.get? l) fn }

/-- `∃ k, Placed code k` on the record's host. -/
def placedPremise (name : String) (code : List Directive) : Premise :=
  { name, check := fun c ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (placedB code) "the code is not placed", s!"k = {placeOf code}") }

/-- `∃ k, Placed code k` on the record's host, and the function's bytes in the memory at the stop `id` are this code: `placedPremise` and `codeAt` in one. -/
def placedAt (name id : String) (code : List Directive) : Premise :=
  let sym := match code.head? with
    | some (.label l) => l
    | _ => ""
  { name, stops := [id], check := fun c ↦
      match (placedPremise name code).check c with
      | (.holds, g) => let (v, t) := (codeAt sym id).check c; (v, if t.isEmpty then g else s!"{g}; {t}")
      | r => r }

/-- **The row of a call of `l` through its GOT slot**: `code` is the function `sym` of the call, at its directive `d`; `pre e` has the premises on the state `a` at the entry `e` of `l`. -/
def gotRow (id thm l sym : String) (code : List Directive) (d : Nat) (contract : String) (pre : String → List Premise) : Row :=
  let call := s!"{sym}@{d}"; let entry := s!"{l}=<{call}"
  { id, thm
    stops := [{ id := call, sym := some sym, directive := some d }, { id := entry, sym := some l, after := some call, sameThread := true }]
    premises := [
      .notChecked contract "a contract of the C library over all states",
      { name := "getElem?", stops := [call]
        check := fun c ↦ c.at call fun s ↦ c.onHost fun h ↦ letI : Host := h
          match placeOf code with
          | none => (.fails "the function is not in the program", "")
          | some k => (verdictOf (instrAtB (k + d) (gotCall l) && pcB s (k + d)) s!"pc {s.pc}", s!"k = {k + d}") },
      codeAt sym call,
      { name := "SlotBound", stops := [call]
        check := fun c ↦ c.at call fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (slotBoundB s l) s!"the slot at {(gotAddr l).toNat} holds {wordVal s (gotAddr l) 8}, the function is at {(Kraken.label! l).toBitVec.toNat}", "") },
      { name := "StackOk", stops := [call], check := fun c ↦ c.at call fun s ↦ (verdictOf (stackB s 8) s!"rsp {s.reg .rsp}", "") },
      { name := "c2:step1", stops := [call, entry]
        check := fun c ↦ c.at call fun s ↦ c.at entry fun a ↦ c.onHost fun h ↦ letI : Host := h
          match placeOf code with
          | none => (.fails "the function is not in the program", "")
          | some k => (verdictOf (pushedB s a (Kraken.label! l) (Host.addrOf (k + d + 1))) s!"pc {a.pc}, rsp {s.reg .rsp} and {a.reg .rsp}", "a: the recorded state at the entry") }] ++
      pre entry }

/-- The registers of a call's arguments. -/
def argsText (a : Stop) : String := s!"rdi {a.reg .rdi} rsi {a.reg .rsi} rdx {a.reg .rdx} rsp {a.reg .rsp}"

end

end ProverX64V3Clmul.Runtime.RealRun
