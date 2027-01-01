module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import ProverX64V3Clmul.Runtime.RealRun.Rt

/-!
# The kit of the open Wave 2 rows (lane A: C3, C4, C7, C8, C10)

The two patterns of `Rows/Plain.lean`, for statements that start at a directive inside a function or at a call site:

- `atD id F d`: the stop `id` at directive `d` of the function `F` (the first arrival); `afterD id F d prev`: the first arrival at
  directive `d` of `F` after the stop `prev`, on the same thread; `atLabel id label`: a local label of a function (the recorder
  looks `label` up in `image.json`'s labels).
- `callHead`: the first four conjuncts every call's precondition has: `df`, the alignment of RSP, `RtPre` (but the runtime's
  invariant) and `PoolReady`.
- `tlsGroup`, `rodataGroup`: the conjuncts that `TableFillPre`, `TablePre`, `BalancePre`, `ProductsPre`, `MleEvalParPre`, `RowsPre`
  share: the `tls_index` and `IN_TASK` words; the read-only data, vtables, panic-freedom, shared-apartness and region facts.
- `retIsAt stop pre F d`: the return address at RSP is the address of directive `k + d`, `k` the directive where `F` is placed.
- `frameMappedAt`: the frame words (offsets from RSP) that `frameWord` reads are mapped.

Every premise that needs a check that is not in `Check.lean` is `needs <check>`; the checks are listed in each file's docstring.
Each row lists its CONTRACTS (`contract ...`): premises over all states that no run decides, to be read for "true for every state of
the precondition" before the row is ready to prove.
-/

/-!
# The checks that the open Wave 2 rows share

A premise's name is its key (`run.py premises CONSTANT`). Each helper takes the stop `e` and the key `k`.

- `libStack`: the `S` of `RtPre rt S σ m` where a row has no other value: the C library's stack in the rows' model.
- `dfK`, `rspK`, `rtPreK`, `noWrapK`, `mappedK`, `mappedOffK`, `gotApartK`, `notOwnedK`, `rcAtK`: the first conjuncts of a call's
  precondition (`df`, RSP modulo 16, `RtPre` but the runtime's invariant, `NoWrap`, `Mapped` at a register or at RSP + n, `GotApart`,
  `NotOwned`, `RcAt`).
- `proveFrameK`: `ProveFrame rt S σ m` (`TranscriptAnnounce.lean`), all conjuncts but the three about the runtime's ownership of the frame
  and of the round constants (`σ.own` has none of them by construction of `Stop.σ`).
- `ksFrameK`: `KsAt m.dmem p msg` with `p` the frame word at `ptrO` and `msg` its `lenO`-word many scalars.
- `retIsK`: the return address at RSP is the address of directive `d` of the function placed where `F` is.
- `frameMappedK`: the frame words at the offsets from RSP are mapped.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section


/-- The stop `id` at directive `d` of `F`. -/
def atD (id : String) (F : List Directive) (d : Nat) : StopReq := { id, sym := some (symOf F), directive := some d }

/-- The first arrival at directive `d` of `F` after the stop `prev`, on its thread. -/
def afterD (id : String) (F : List Directive) (d : Nat) (prev : String) : StopReq :=
  { id, sym := some (symOf F), directive := some d, after := some prev, sameThread := true }

/-- The stop at a local label (the recorder resolves it in `image.json`'s labels). -/
def atLabel (id label : String) (prev : Option String := none) : StopReq :=
  { id, sym := some label, directive := some 0, after := prev, sameThread := prev.isSome }

/-- `PoolReady σ T pool wp cell sc m.dmem`. -/
def poolReady (_stop pre : String) : Premise :=
  needs s!"{pre}: PoolReady σ T pool wp cell sc m.dmem"
    "poolReadyB (POOL's and TOPOLOGY's words, the workers' cells and scratch lines; T, pool, wp, cell, sc read from the record's threads and image.json's dtpoff)"

/-- The head every call's precondition has: `df`, RSP modulo 16, `RtPre`, `PoolReady`. -/
def callHead (stop pre : String) (r : Nat) : List Premise :=
  [dfAt stop pre, rspModAt stop pre 16 r, rtPreAt stop pre, poolReady stop pre]

/-- The head without the pool. -/
def callHeadNoPool (stop pre : String) (r : Nat) : List Premise :=
  [dfAt stop pre, rspModAt stop pre 16 r, rtPreAt stop pre]

/-- The `tls_index` of `IN_TASK@TLSLD` mapped with its offset word `0`, and `IN_TASK` clear. -/
def tlsGroup (_stop pre : String) : List Premise := [
  needs s!"{pre}: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16" "tlsIndexB (the host's label)",
  needs s!"{pre}: WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8) 8 0" "tlsIndexB (the host's label)",
  needs s!"{pre}: WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 (IN_TASK clear)" "wordAtB at fs_base + dtpoff(IN_TASK)"]

/-- The region facts of a call's precondition on the read-only data `ro` and the regions `rs`. -/
def rodataGroup (_stop pre ro rs : String) : List Premise := [
  needs s!"{pre}: RodataPre S {ro} {rs} m" "rodataPreB (tablesAtB on each table, apart from rs, off the stack, none of the runtime's)",
  needs s!"{pre}: VtablesAt m.dmem (the site's vtables)" "vtablesAtB (each vtable slot holds its function's address)",
  needs s!"{pre}: RodataSafe σ pool wp T m.dmem {ro}" "rodataSafeB (σ and the pool from the record)",
  needs s!"{pre}: Regions σ m S {rs}" "regionsB (Regions.lean) on the decoded regions",
  needs s!"{pre}: ScratchPre T sc {rs}" "scratchPreB (the workers' lines apart from rs)",
  needs s!"{pre}: PanicFree S ({rs} ++ sc.regions T) m" "panicFreeB (the panic counter's address apart)",
  needs s!"{pre}: SharedApart σ S pool wp T cell sc {rs} m" "sharedApartB (the pool's shared reads apart from rs)"]

/-- The frame words at the offsets `os` from RSP are mapped (so `frameWord` reads data). -/
def frameMappedAt (stop pre : String) (os : List Nat) : Premise :=
  onStop stop s!"{pre}: the frame words at rsp + {os} are mapped" ["rsp"] fun s ↦
    os.all fun o ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 o) 8

/-- The return address at RSP is the address of directive `k + d`, `k` where `F` is placed. -/
def retIsAt (stop pre : String) (F : List Directive) (d : Nat) : Premise :=
  atHost stop s!"{pre}: retOf m = Host.addrOf (k + {d})"
    (fun h s ↦ letI : Host := h
      match @placeOf h F with
      | some k => wordAtB s (s.reg .rsp) 8 (Host.addrOf (k + d)).toBitVec.toNat
      | none => false)
    (fun _ s ↦ s!"rsp = {regNat s "rsp"}")

/-- A register is below a bound. -/
def regLt (stop pre r : String) (n : Nat) : Premise :=
  onStop stop s!"{pre}: {r} < {n}" [r] fun s ↦ decide (regNat s r < n)



/-- The `S` of `RtPre rt S σ m` where a row has no other value. -/
def libStackW2 : Nat := 2048

def dfK (e k : String) : Premise := atStop e k dfB fun _ ↦ "df is set"

/-- `CallRule m`. -/
def callRuleK (e k : String) : Premise := atStop e k callRuleB fun s ↦ s!"rsp {s.reg .rsp}, df {s.df}"

def rspK (e k : String) (r : Nat) : Premise :=
  atStop e k (fun s ↦ decide ((s.reg .rsp).toNat % 16 = r)) fun s ↦ s!"rsp {s.reg .rsp}"

/-- The mappings of the C library's file (`libc.so.6`), where the fixed bytes that `memcpy`, `memmove` and `memset` read are. -/
def libcRegions (s : Stop) : List (Nat × Nat) :=
  (s.regions.filter fun r ↦ decide (1 < (r.name.splitOn "libc.so").length)).map fun r ↦ (r.base, r.size)

/-- The part of `DataRule rt W m` that is not yet in its text (`Runtime.DataOk`): no byte of `W`, the ranges `ws`, is in a
mapping of the C library's file. That the bytes there are the file's is not read. -/
def libcApartK (e : String) (ws : Stop → List (BitVec 64 × Nat)) : Premise :=
  { name := "+ DataRule's fixed bytes (Runtime.DataOk, not yet in its text): W is apart from the C library's mappings", stops := [e]
    check := fun c ↦ c.at e fun s ↦
      let ls := libcRegions s
      let t := s!"W {(ws s).map fun (a, n) ↦ (a.toNat, n)}, libc.so mappings {ls}"
      if ls.isEmpty then (.notChecked "the record names no mapping of libc.so", "")
      else (verdictOf ((ws s).all fun (a, n) ↦ ls.all fun (b, m) ↦ decide (a.toNat + n ≤ b ∨ b + m ≤ a.toNat)) t, "") }

/-- `RtPre rt S σ m` but the runtime's invariant, `S := libStackW2 - extra`, `σ` as `Stop.σ`. -/
def rtPreK (e k : String) (extra : Nat := 0) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (rtPreB c.rcd s (libStackW2 - extra)) s!"rsp {s.reg .rsp}, live: {s.live.isSome}",
        s!"S = {libStackW2 - extra}; {s.σText c.rcd}") }

def noWrapK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  atStop e k (fun s ↦ noWrapB (a s) n) fun s ↦ s!"address {a s}"

def mappedK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  atStop e k (fun s ↦ mappedAtB s (a s) n) fun s ↦ s!"address {a s}"

/-- `Mapped (frameAt m o) n`. -/
def mappedOffK (e k : String) (o n : Nat) : Premise :=
  mappedK e k (fun s ↦ s.reg .rsp + BitVec.ofNat 64 o) n

def gotApartK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (gotApartB (a s) n) s!"address {a s}", "") }

def notOwnedK (e k : String) (a : Stop → BitVec 64) (n : Nat) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ (verdictOf (notOwnedB c.rcd s (a s) n) s!"address {a s}", "") }

def rcAtK (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (rcAtB s) "the round constants are not at their label", "") }

/-- The frame words at the offsets from RSP are mapped. -/
def frameMappedK (e k : String) (os : List Nat) : Premise :=
  atStop e k (fun s ↦ os.all fun o ↦ mappedAtB s (s.reg .rsp + BitVec.ofNat 64 o) 8) fun s ↦ s!"rsp {s.reg .rsp}"

/-- The word at `rsp + o`, as a number. -/
def frameWordK (s : Stop) (o : Nat) : Nat := wordVal s (s.reg .rsp + BitVec.ofNat 64 o) 8

/-- `KsAt m.dmem p msg`, `p` the frame word at `ptrO`, `msg` the words there, as many as the frame word at `lenO`. -/
def ksFrameK (e k : String) (ptrO lenO : Nat) : Premise :=
  atStop e k (fun s ↦
      let p := BitVec.ofNat 64 (frameWordK s ptrO)
      ksAtB s p (ksOf s p (frameWordK s lenO))) fun s ↦
    s!"pointer {frameWordK s ptrO}, length {frameWordK s lenO}" 

/-- The return address at RSP is the address of directive `d` of the function placed where `F` is. -/
def retIsK (e k : String) (F : List Directive) (d : Nat) : Premise :=
  atHost e k
    (fun h s ↦ letI : Host := h
      match @placeOf h F with
      | some p => wordAtB s (s.reg .rsp) 8 (Host.addrOf (p + d)).toBitVec.toNat
      | none => false)
    (fun _ s ↦ s!"rsp {s.reg .rsp}")

/-- `ProveFrame rt S σ m` (`TranscriptAnnounce.lean`): RSP modulo 16, `RtPre`, the frame's 2888 bytes mapped and not wrapping and
apart from the GOT slots, the round constants in place. -/
def proveFrameK (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (decide ((s.reg .rsp).toNat % 16 = 0) && rtPreB c.rcd s libStackW2 && noWrapB (s.reg .rsp) 2888 &&
          mappedAtB s (s.reg .rsp) 2888 && gotApartB (s.reg .rsp) 2888 && rcAtB s) s!"rsp {s.reg .rsp}",
        s!"S = {libStackW2}; {s.σText c.rcd}") }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
