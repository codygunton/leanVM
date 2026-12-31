module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA

/-!
# The kit of the plain rows

The two patterns of `Rows/Plain.lean`, as helpers.

- **A contract's row** (`entryStop F`): one stop, `entry`, the first arrival at the first directive of `F`. The premises are `placedP`
  for each function the theorem places, `contract` for each callee's contract, `model` for each ghost the row chooses (a stack
  size, a runtime state), and one premise per conjunct of the precondition: `onStop` when a check of `Check.lean` decides it on the
  register values, `needs` (with the check's name) when it is not there yet.
- **A call-through-GOT row** (`gotRow`): two stops of one thread, `site` (the call in its caller) and `callee` (its entry, the first
  arrival after `site`).

`onStop stop name regs f` prints the registers `regs` when `f` fails.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- The label that opens `F`: the symbol of the function. -/
def symOf (F : List Directive) : String :=
  match F.head? with
  | some (.label l) => l
  | _ => ""

/-- **The entry stop** of the function `F`: the first arrival at its first directive. -/
def entryStop (F : List Directive) : StopReq := { id := "entry", sym := some (symOf F), directive := some 0 }

/-- A register of the arriving thread, as a number and as a word. -/
def regNat (s : Stop) (r : String) : Nat := (s.thread.r r).toNat

def reg64 (s : Stop) (r : String) : BitVec 64 := (s.thread.r r).toBitVec

/-- The values of the registers `rs`, to print. -/
def showRegs (s : Stop) (rs : List String) : String := ", ".intercalate (rs.map fun r ↦ s!"{r} = {regNat s r}")

/-- **A premise decided at the stop `stop`** by `f`; on failure it prints the registers `regs`. -/
def onStop (stop name : String) (regs : List String) (f : Stop → Bool) : Premise :=
  ⟨name, [stop], fun c ↦ c.at stop fun s ↦ (verdictOf (f s) (showRegs s regs), "")⟩

/-- The direction flag is clear. -/
def dfAt (stop pre : String) : Premise := onStop stop s!"{pre}: df = false" [] dfB

/-- `StackOk` for `n` bytes (`label` as the theorem has it). -/
def stackAt (stop pre label : String) (n : Nat) : Premise :=
  onStop stop s!"{pre}: StackOk m {label}" ["rsp"] (stackB · n)

/-- `RSP` is 8 modulo `m`. -/
def rspModAt (stop pre : String) (m r : Nat) : Premise :=
  onStop stop s!"{pre}: rsp % {m} = {r}" ["rsp"] fun s ↦ decide (regNat s "rsp" % m = r)

/-- `Mapped` of the register `a`'s `n` bytes. -/
def mappedAt (stop pre a : String) (n : Nat) : Premise :=
  onStop stop s!"{pre}: Mapped {a} {n}" [a] fun s ↦ mappedAtB s (reg64 s a) n

/-- `Mapped` of the register `a`'s `len` bytes, `len` a register. -/
def mappedRegAt (stop pre a len : String) : Premise :=
  onStop stop s!"{pre}: Mapped {a} {len}" [a, len] fun s ↦ mappedAtB s (reg64 s a) (regNat s len)

/-- `NoWrap` of the register `a`'s `n` bytes. -/
def noWrapAt (stop pre a : String) (n : Nat) : Premise :=
  onStop stop s!"{pre}: NoWrap {a} {n}" [a] fun s ↦ noWrapB (reg64 s a) n

/-- `NoWrap` of the register `a`'s `len` bytes, `len` a register. -/
def noWrapRegAt (stop pre a len : String) : Premise :=
  onStop stop s!"{pre}: NoWrap {a} {len}" [a, len] fun s ↦ noWrapB (reg64 s a) (regNat s len)

/-- `Apart` of the register `a`'s `n` bytes and the register `b`'s `n'` bytes. -/
def apartAt (stop pre a : String) (n : Nat) (b : String) (n' : Nat) : Premise :=
  onStop stop s!"{pre}: Apart {a} {n} {b} {n'}" [a, b] fun s ↦ apartB (reg64 s a) n (reg64 s b) n'

/-- `Apart` of the register `a`'s `len` bytes (`len` a register) and the register `b`'s `n'` bytes. -/
def apartRegAt (stop pre a len : String) (b : String) (n' : Nat) : Premise :=
  onStop stop s!"{pre}: Apart {a} {len} {b} {n'}" [a, len, b] fun s ↦
    apartB (reg64 s a) (regNat s len) (reg64 s b) n'

/-- `Apart` of the register `a`'s `len` bytes and the register `b`'s `len'` bytes, both lengths registers. -/
def apartRegsAt (stop pre a len b len' : String) : Premise :=
  onStop stop s!"{pre}: Apart {a} {len} {b} {len'}" [a, len, b, len'] fun s ↦
    apartB (reg64 s a) (regNat s len) (reg64 s b) (regNat s len')

/-- `Apart` of the register `a`'s `len` bytes and the return address at RSP. -/
def apartRetAt (stop pre a len : String) : Premise :=
  onStop stop s!"{pre}: Apart {a} {len} rsp 8" [a, len, "rsp"] fun s ↦
    apartB (reg64 s a) (regNat s len) (reg64 s "rsp") 8

/-- A row's check that a register is a number, as the theorem says. -/
def regP (stop name : String) (regs : List String) (f : Stop → Bool) : Premise := onStop stop name regs f

/-- `n` is a power of two, `0 < n`. -/
def isPow2 (n : Nat) : Bool := decide (0 < n) && n &&& (n - 1) == 0

/-- **A call-through-GOT row**: `site` (the call, at `directive` of `caller`) and `callee`'s entry, one step later. The premises:
the callee's contract, the call and slot at `site`, `StackOk m 8`, then `inner`, the checks at `callee`. -/
def gotRow (id thm callee spec : String) (caller : String) (directive : Nat) (inner : List Premise) : Row where
  id := id
  thm := thm
  stops := [
    { id := "site", sym := some caller, directive := some directive },
    { id := "callee", sym := some callee, directive := some 0, after := some "site", sameThread := true }]
  premises := [
    contract spec,
    needs s!"Host.prog[k]? = call through {callee}'s GOT slot (k: site's directive on the host)"
      "callGotB on the host (C1210Producer: labels)",
    needs s!"SlotBound m \"{callee}\" (at site)" "slotBoundB (Kinds.lean)",
    onStop "site" "StackOk m 8 (at site)" ["rsp"] (stackB · 8)] ++ inner

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
