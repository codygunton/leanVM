module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotMem
public import ProverX64V3Clmul.Runtime.RealRun.Rt
public import ProverX64V3Clmul.Runtime.RealRun.Regions

/-!
# The kit of the plain rows

The two patterns of `Rows/Plain.lean`, as helpers.

- **A contract's row** (`entryStop F`): one stop, `entry`, the first arrival at the first directive of `F`. The premises are `placedP`
  for each function the theorem places, `contract` for each callee's contract, `model` for each ghost the row chooses (a stack
  size, a runtime state), and one premise per conjunct of the precondition: `onStop` when a check of `Check.lean` decides it on the
  register values, `needs` (with the check's name) when it is not there yet.
- **A call-through-GOT row** (`gotRowAt`): `GotMem.lean`'s `gotRow` at the first call of the callee in its caller's code, then the
  row's own premises on `site` (the call) and `callee` (the callee's entry).

`onStop stop name regs f` prints the registers `regs` when `f` fails.

The rows name their stops locally (`entry`, `site`, `callee`); `Row.global` renames them to the record's ids (`FORMAT.md`):
`sym` for an entry, `sym@d` for a directive, `callee=<site` for the callee's entry after a call. Rows that share a stop then share
the record's one stop.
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

/-- **`Placed F k`** on the record's host, and `F`'s bytes in the memory at the record's first stop (`codeAt`): the host is made of
the pinned code, so `Placed` alone holds by construction. -/
def placedP (name : String) (F : List Directive) : Premise :=
  { name, check := fun c ↦
      match (placedPremise name F).check c with
      | (.holds, g) =>
        match c.rcd.stops[0]? with
        | none => (.notReached ["the record's first stop"], g)
        | some s => let (v, t) := (codeAt (symOf F) "first").check { c with stop := fun _ ↦ some s }; (v, if t.isEmpty then g else s!"{g}; {t}")
      | r => r }

/-- The premise `p` with its stops renamed by `f`: the check sees the stop `f id` where it asks for `id`. -/
def Premise.rename (f : String → String) (p : Premise) : Premise :=
  { p with stops := p.stops.map f, check := fun c ↦ match p.check { c with stop := fun id ↦ c.stop (f id) } with
      | (.notReached ids, g) => (.notReached (ids.map f), g)
      | r => r }

/-- **The record's ids** for a row's local stop ids (`FORMAT.md`): `sym` (an entry), `sym@d`, `callee=<site`; `#n` after an
`n`-th arrival but the first. -/
def Row.global (r : Row) : Row :=
  let nth (q : StopReq) : String := if q.nth == 1 then "" else s!"#{q.nth}"
  let own (q : StopReq) : String := match q.sym, q.directive with
    | some s, some 0 | some s, none => s ++ nth q
    | some s, some d => s!"{s}@{d}" ++ nth q
    | none, _ => q.id
  let first := r.stops.filterMap fun q ↦ if q.after.isNone then some (q.id, own q) else none
  let ids := r.stops.map fun q ↦ (q.id, match q.after with
    | none => own q
    | some a => s!"{q.sym.getD q.id}=<{(first.lookup a).getD a}")
  let f (id : String) : String := (ids.lookup id).getD id
  { r with
    stops := r.stops.map fun q ↦ { q with id := f q.id, after := q.after.map f }
    premises := r.premises.map (Premise.rename f) }

/-- `Row.global` for a row with local stop names; the others have the record's already. -/
def Row.named (r : Row) : Row := if r.stops.any fun q ↦ ["entry", "site", "callee"].contains q.id then Row.global r else r

/-- The directive of the first call of `l` through its GOT slot in `code`. -/
def gotSite (code : List Directive) (l : String) : Nat := (code.findIdx? (· == gotCall l)).getD code.length

/-- **A call-through-GOT row** at the call of `l` at directive `site` of `code` (default: its first call there): `GotMem.lean`'s
`gotRow` (the call, the slot, `StackOk m 8`, the pushed return), then `inner`, the row's premises on `site` and `callee`. -/
def gotRowAt (id thm l spec : String) (code : List Directive) (site : Option Nat) (inner : List Premise) : Row :=
  let sym := symOf code; let d := site.getD (gotSite code l)
  let call := s!"{sym}@{d}"; let entry := s!"{l}=<{call}"
  let r := gotRow id thm l sym code d spec fun _ ↦ []
  { r with premises := r.premises ++ inner.map (Premise.rename fun
      | "site" => call
      | "callee" => entry
      | x => x) }

/-- A register of the arriving thread, as a number and as a word. -/
def regNat (s : Stop) (r : String) : Nat := (s.thread.r r).toNat

def reg64 (s : Stop) (r : String) : BitVec 64 := (s.thread.r r).toBitVec

/-- The values of the registers `rs`, to print. -/
def showRegs (s : Stop) (rs : List String) : String := ", ".intercalate (rs.map fun r ↦ s!"{r} = {regNat s r}")

/-- **A premise decided at the stop `stop`** by `f`; on failure it prints the registers `regs`. -/
def onStop (stop name : String) (regs : List String) (f : Stop → Bool) : Premise :=
  { name := name, stops := [stop], check := fun c ↦ c.at stop fun s ↦ (verdictOf (f s) (showRegs s regs), "") }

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

/-- **The host's labels, with their table built once.** A check with an instance argument is compiled specialized to
the instance's expression, which it then evaluates at each lookup: for the host's labels, a walk of its 450,000
directives each time. The checks below take the labels as a value instead (`nospecialize`), built once per premise. -/
@[noinline, instance_reducible] def labelsOnce (h : Host) : Kraken.Labels := labelsOf (labelTable h)

@[nospecialize, noinline] def rtPreL (L : Kraken.Labels) (R : Rec) (s : Stop) (S : Nat) : Bool := @rtPreB L R s S

@[nospecialize, noinline] def gotApartL (L : Kraken.Labels) (a : BitVec 64) (n : Nat) : Bool := @gotApartB L a n

@[nospecialize, noinline] def slotBoundL (L : Kraken.Labels) (s : Stop) (l : Label) : Bool := @slotBoundB L s l

/-- The C library's stack in the rows' model: `S`, as `GotMem.lean` takes it. -/
def libStack : Nat := 2048

/-- **`RtPre rt S σ a`** at the stop, `S = libStack`, `σ` chosen from the stop (`Stop.σ`), but the runtime's invariant. -/
def rtPreAt (stop pre : String) : Premise :=
  { name := s!"{pre}: RtPre rt S σ a (but rt.Inv σ)", stops := [stop]
    check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦
      (verdictOf (rtPreL (labelsOnce h) c.rcd s libStack) s!"rsp = {(s.reg .rsp).toNat}, live: {s.live.isSome}",
        s!"S = {libStack}; {s.σText c.rcd}") }

/-- `GotApart a n`, `a` the register `r`. -/
def gotApartAt (stop pre r : String) (n : Nat) : Premise :=
  { name := s!"{pre}: GotApart {r} {n}", stops := [stop]
    check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦
      (verdictOf (gotApartL (labelsOnce h) (reg64 s r) n) (showRegs s [r]), "") }

/-- `∀ i < n, ¬ σ.own (a + i) ∧ ¬ scratchRet m S (a + i)`, `a` the register `r`, `S = libStack`, `σ` as `rtPreAt`'s. -/
def notOwnedOffStackAt (stop pre r : String) (n : Nat) : Premise :=
  { name := s!"{pre}: ∀ i < {n}, ¬ σ.own ({r} + i) ∧ ¬ scratchRet m S ({r} + i)", stops := [stop]
    check := fun c ↦ c.at stop fun s ↦
      (verdictOf (notOwnedB c.rcd s (reg64 s r) n && offStackRangeB s libStack (reg64 s r) n) (showRegs s [r, "rsp"]),
        s!"S = {libStack}") }

/-- A row's check that a register is a number, as the theorem says. -/
def regP (stop name : String) (regs : List String) (f : Stop → Bool) : Premise := onStop stop name regs f

/-- `n` is a power of two, `0 < n`. -/
def isPow2 (n : Nat) : Bool := decide (0 < n) && n &&& (n - 1) == 0

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
