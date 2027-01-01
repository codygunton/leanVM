module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2L0
public import ProverX64V3Clmul.Runtime.RealRun.Commit
public import ProverAsm.Commit.X64.Rows.Pre
public import ProverAsm.Model.Merkle.Complete.Groups

/-!
# `RowsMore` on a record (C4.08)

`RowsMore S σ T pool wp sc N numNtts positions m` (`ProverAsm/Commit/X64/Rows/Pre.lean`) is what `rows`' code needs beside `RowsPre`. No text of
C4.08 has it yet; lane B's proof takes it, and the caller must give it. `rowsMoreParts` evaluates each of its clauses on a record, for the registers
`RowsRegs` of `rows`' entry: at the entry itself (`entryRegs`), or at the group return, directive 3283 of
`recursive_prover_with_prepared_basis`, as the moves 3283 to 3292 make them (`l0Regs`: RSP 8 lower, RDI `rsp + 256`, RSI `rsp + 1576`, RDX the packet at
`rsp + 1504`, RCX the stack's pointer at `664`, R8 its length at `560`, R9 the group's pointer at `344`; the number of positions the group's length at
`352`, the word the caller stores at `rsp + 0`, the callee's stack argument). `σ`, `T`, `pool`, `wp`, `sc` are `Stop.σP` and the pool's words, as in
`PoolKit.lean`; `N` is the packet's `log_d` (`p + 8`), `numNtts` the row words at `p + 160` (`rowWordsOf nLanes` for the row's `w`).

The checks have no lemma yet: they are `+` lines, evidence for the text that will name them.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Rows (rowsRo)

@[expose] public section

/-- The registers of `rows`' entry, and the number of positions (the stack argument's word). -/
structure RowsRegs where
  rsp : BitVec 64
  rdi : BitVec 64
  rsi : BitVec 64
  rdx : BitVec 64
  rcx : BitVec 64
  r8 : BitVec 64
  r9 : BitVec 64
  nPos : Nat

/-- At `rows`' entry: the registers, and the word at `rsp + 8`. -/
def entryRegs (s : Stop) : RowsRegs :=
  ⟨s.reg .rsp, s.reg .rdi, s.reg .rsi, s.reg .rdx, s.reg .rcx, s.reg .r8, s.reg .r9, wordVal s (s.reg .rsp + 8#64) 8⟩

/-- At the group return (3283): what the moves to the call make of the frame. -/
def l0Regs (s : Stop) : RowsRegs :=
  ⟨s.reg .rsp - 8#64, frameW s 256, frameW s 1576, frameW s 1504, l0StackPtr s,
    BitVec.ofNat 64 (wordVal s (frameW s 560) 8), l0GroupPtr s, wordVal s (frameW s 352) 8⟩

/-- The callee's stack argument: 8 bytes above the return address. -/
def RowsRegs.arg (g : RowsRegs) : BitVec 64 := g.rsp + 8#64

/-- `scratchRet m S` of the entry: the `S` bytes below its RSP and the return address. -/
def RowsRegs.stack (g : RowsRegs) (S : Nat) : BitVec 64 × Nat := (g.rsp - BitVec.ofNat 64 S, S + 8)

/-- The dispatcher's `IN_TASK` byte. -/
def inTaskB [Kraken.Labels] (s : Stop) : BitVec 64 := s.tbs 0 + addrOf inTaskDtpoffLabel

/-- What a dispatch reads or the pool's threads write: `DispatchReads` and `WorkerMem` (`Pool.lean`). -/
def readsRanges [Kraken.Labels] (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  poolRanges s ++ dispatchRanges s ++ [panicRange] ++ workerRanges R s

/-- `RowsByte S σ T pool wp sc m q` for each byte `q` of `r`: mapped, not the runtime's, no GOT slot's, off the stack, in no scratch, none
that a dispatch reads or the pool's threads write, not the result's. -/
def rowsByteParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (g : RowsRegs) (r : BitVec 64 × Nat) : List (String × Bool) :=
  [ ("mapped", mappedAtB s r.1 r.2), ("not own", offOwnB R s r), ("no GOT slot", gotApartB r.1 r.2),
    ("off the stack", regionsApartB [r] [g.stack S]), ("in no scratch", regionsApartB [r] (s.scratches.regions s.threadCount)),
    ("none of DispatchReads/WorkerMem", regionsApartB [r] (readsRanges R s)), ("not the result", apartB r.1 r.2 g.rdi 24) ]

/-- The regions `rowsRegions m msgLen nPos ev tb N`, `ev` and `tb` the table's buffers in memory. -/
def rowsRegionsB (s : Stop) (g : RowsRegs) (N : Nat) : List (BitVec 64 × Nat) :=
  [(g.rdi, 24), (g.rdx, codewordBytes), (g.rcx, 8 * g.r8.toNat), (g.r9, 8 * g.nPos)] ++
    (codewordBufOf s g.rdx).toList ++ nttRegions g.rsi (vecPtr s g.rsi) (vecPtr s (off g.rsi 24)) N

/-- The packet's `log_d` and `num_ntts`. -/
def rowsN (s : Stop) (g : RowsRegs) : Nat := wordVal s (g.rdx + 8#64) 8
def rowsNtts (s : Stop) (g : RowsRegs) : Nat := wordVal s (g.rdx + 160#64) 8

/-- **The clauses of `RowsMore`**, named, at the stop `s` for the registers `g` and `S` bytes of stack. -/
def rowsMoreParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (g : RowsRegs) : List (String × Bool) :=
  let it := inTaskB s; let T := s.threadCount; let N := rowsN s g; let n := rowsNtts s g
  let sub := fun (pre : String) (ps : List (String × Bool)) ↦ ps.map fun (k, b) ↦ (s!"{pre}: {k}", b)
  [ ("dispatch.RodataSafe", rodataSafeB R s (vtableRegions (dispatchVtables rowsVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel])),
    ("dispatch: no scratch byte on the stack", regionsApartB (s.scratches.regions T) [g.stack S]),
    ("dispatch: IN_TASK's tls_index mapped", mappedAtB s (addrOf inTaskTlsIndexLabel) 16),
    ("dispatch: its offset word 0", wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0),
    ("dispatch: IN_TASK = 0", wordAtB s it 1 0),
    ("arg: off the stack", noWrapB g.arg 8 && apartB g.arg 8 (g.stack S).1 (g.stack S).2),
    ("arg: not own", offOwnB R s (g.arg, 8)), ("arg: apart from the result", apartB g.arg 8 g.rdi 24) ] ++
  sub "argByte" (rowsByteParts R s S g (g.arg, 8)) ++ sub "inTask" (rowsByteParts R s S g (it, 1)) ++
  [ ("itArg", !decide ((it - g.arg).toNat < 8)),
    ("itArgs", regionsApartB [(it, 1)] (rowsRegionsB s g N ++ tableRegions runLayersTables)),
    ("itRo", decide (T < 2) || regionsApartB threadRoRanges [(it, 1)]) ] ++
  (rowsRo.flatMap fun r ↦ sub s!"ro ({r.1.toNat}, {r.2})" (rowsByteParts R s S g r ++ [("not IN_TASK's", regionsApartB [r] [(it, 1)])])) ++
  [ ("record", mappedAtB s g.rdx codewordBytes),
    ("inTaskIndex", tlsIndexAtB s (addrOf inTaskTlsIndexLabel)), ("scratchIndex", tlsIndexAtB s (addrOf scratchTlsIndexLabel)),
    ("dtpoff", decide (BitVec.ofNat 64 s.scratches.off = addrOf scratchDtpoffLabel)),
    ("cxa", decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)),
    ("size", decide (8 * (g.nPos * n) < 2 ^ 63)), ("few", decide (g.nPos < 2 ^ 51)), ("dim", decide (0 < N)),
    ("fits", decide (n * 2 ^ N < 2 ^ 60)),
    ("subBlocks", !(wordVal s g.rdx 8 == 1) ||
      (let deep := wordVal s (g.rdx + 32#64) 8; let len := wordVal s (g.rdx + 64#64) 8
       (List.range 65).any fun e ↦ decide (N - deep ≤ e) && decide (len = n * 2 ^ e))) ]

/-- The values that `rowsMoreParts` reads, for the ghosts column. -/
def rowsMoreText [Kraken.Labels] (s : Stop) (g : RowsRegs) : String :=
  s!"N {rowsN s g}, num_ntts {rowsNtts s g}, positions {g.nPos}, tag {wordVal s g.rdx 8}, deep_start {wordVal s (g.rdx + 32#64) 8}, words {wordVal s (g.rdx + 64#64) 8}, " ++
    s!"IN_TASK {(inTaskB s).toNat}, stack argument at {g.arg.toNat}, stackPtr {g.rcx.toNat}, msg.length {g.r8.toNat}, groupPtr {g.r9.toNat}"

/-- A `+` check of the parts `sel` of `RowsMore` at the stop `e`: a failure names the parts that fail. -/
def rowsMorePremise (name e : String) (S : Nat) (regs : Stop → RowsRegs) (sel : String → Bool) : Premise :=
  { name, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      let ps := (rowsMoreParts c.rcd s S (regs s)).filter (sel ·.1)
      let bad := ps.filter (!·.2)
      (if bad.isEmpty then .holds else .fails (", ".intercalate (bad.map (·.1))), s!"S = {S}; {rowsMoreText s (regs s)}; {s.poolText c.rcd}") }

/-! ## The clauses that `C4-TEXTS.diff` adds to `L0RowsHandoff` (3283)

At the group return `m` itself, with `S + 8` bytes of stack (`scratchRet m (S + 8)`: the `S + 8` bytes below RSP and the 8 at RSP), the result the
24 bytes at `rsp + 256`. `rs` has the message's region `(stackPtr, 8 * msg.length)` for every tag; `ro` is the two `tls_index`es and the three
vtables of `rowsVtables`, whole (`vtableCall + 8 = 48` bytes each). -/

/-- The stacks of the C4.08 rows: `S = S0 + 3560` (`le`) and `Sw = S0 + 2192` (`le#2`), `S0 = libStackW2` the library's stack, as in the other rows. -/
def c408S0 : Nat := libStackW2
def c408S : Nat := c408S0 + 3560
def c408Sw : Nat := c408S0 + 2192

/-- The text's `ro`. -/
def l0Ro [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++ vtableRegions (dispatchVtables rowsVtables)

/-- The registers for the checks at `m` itself: RSP as it is, the result at `rsp + 256`. -/
def l0Here (s : Stop) : RowsRegs := { l0Regs s with rsp := s.reg .rsp }

/-- The clauses, named, at the group return `s`, `S` the text's `S` (the stack is `S + 8`). -/
def l0NewParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) : List (String × Bool) :=
  let g := l0Here s; let it := inTaskB s; let T := s.threadCount; let k := l0Pk s; let N := k.logN - 6 + k.ρ
  let ts := tableRegions runLayersTables; let rs := l0Rs s; let sp := l0StackPtr s
  let sub := fun (pre : String) (ps : List (String × Bool)) ↦ ps.map fun (x, b) ↦ (s!"{pre}: {x}", b)
  [ ("rs: RegionsRo", regionsRoB R s (S + 8) rs ts), ("rs: ScratchPre", scratchPreB s (rs ++ ts)),
    ("rs: PanicFree", panicFreeB s (S + 8) (rs ++ ts ++ s.scratches.regions T)), ("rs: SharedApart", sharedApartB R s (S + 8) (rs ++ ts) ts),
    ("rs: stackPtr strictly inside no other region", (rs ++ ts).all fun r ↦ r == (sp, 8 * k.len) || !(decide (r.1.toNat < sp.toNat) && decide (sp.toNat < r.1.toNat + r.2))),
    ("InlineDispatchPre: RodataSafe", rodataSafeB R s (vtableRegions (dispatchVtables rowsVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel])),
    ("InlineDispatchPre: no scratch byte in scratchRet m (S + 8)", offStackB s (S + 8) (s.scratches.regions T)),
    ("InlineDispatchPre: IN_TASK's tls_index mapped", mappedAtB s (addrOf inTaskTlsIndexLabel) 16),
    ("InlineDispatchPre: its offset word 0", wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0),
    ("InlineDispatchPre: IN_TASK = 0", wordAtB s it 1 0) ] ++
  ((it, 1) :: l0Ro).flatMap (fun r ↦ sub s!"byte of ({r.1.toNat}, {r.2})" (rowsByteParts R s (S + 8) g r)) ++
  [ ("it in none of rs ++ ts ++ ro", regionsApartB [(it, 1)] (rs ++ ts ++ l0Ro)),
    ("2 ≤ T → it not ThreadRo", decide (T < 2) || regionsApartB threadRoRanges [(it, 1)]),
    ("TlsIndexAt IN_TASK", tlsIndexAtB s (addrOf inTaskTlsIndexLabel)), ("TlsIndexAt SCRATCH", tlsIndexAtB s (addrOf scratchTlsIndexLabel)),
    ("ScratchDtpoff", decide (BitVec.ofNat 64 s.scratches.off = addrOf scratchDtpoffLabel)),
    ("the packet's 72 bytes mapped", mappedAtB s (frameW s 1504) codewordBytes),
    ("8 * (rw * 2^N) < 2^63", decide (8 * (k.rowWords * 2 ^ N) < 2 ^ 63)),
    ("CxaThreadAtexitLinked", decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)) ]

/-- A `+` check of the parts of `l0NewParts` whose names start with one of `pre`. -/
def l0NewPremise (name e : String) (S : Nat) (pre : List String) : Premise :=
  { name, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      let ps := (l0NewParts c.rcd s S).filter fun p ↦ pre.any fun (x : String) ↦ p.1.startsWith x
      let bad := ps.filter (!·.2)
      let k := l0Pk s
      (if ps.isEmpty then .fails "no part has one of these names" else if bad.isEmpty then .holds else .fails (", ".intercalate (bad.map (·.1))),
        s!"S + 8 = {S + 8}; stackPtr = {(l0StackPtr s).toNat} (the word at rsp + 664), tag {k.tag}, msg.length {k.len}; IN_TASK {(inTaskB s).toNat}; {s.poolText c.rcd}") }

/-- The clauses that `C4-TEXTS.diff` added to `L0RowsHandoff` at the group return `e`, keyed (`pre` is the key's prefix), and two `+` lines: the
message's pointer strictly inside no other region, and the 8 bytes at RSP (the word that becomes the callee's stack argument). -/
def l0MorePremises (e pre : String) (S : Nat) : List Premise :=
  [ l0NewPremise (pre ++ "InlineDispatchPre") e S ["InlineDispatchPre"],
    l0NewPremise (pre ++ "forall#4") e S ["byte of"],
    l0NewPremise (pre ++ "not_InRegions") e S ["it in"],
    l0NewPremise (pre ++ "forall#5") e S ["2 ≤ T"],
    l0NewPremise (pre ++ "TlsIndexAt") e S ["TlsIndexAt IN_TASK"],
    l0NewPremise (pre ++ "TlsIndexAt#2") e S ["TlsIndexAt SCRATCH"],
    l0NewPremise (pre ++ "ScratchDtpoff") e S ["ScratchDtpoff"],
    l0NewPremise (pre ++ "Mapped#2") e S ["the packet"],
    l0NewPremise (pre ++ "lt#2") e S ["8 * (rw"],
    l0NewPremise "+ rs: stackPtr strictly inside no other region of rs ++ ts" e S ["rs: stackPtr"],
    { name := "+ the 8 bytes at rsp (the callee's stack argument): mapped, not own, in no scratch, not DispatchReads/WorkerMem", stops := [e]
      check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
        let r := (s.reg .rsp, 8)
        let ps := [("mapped", mappedAtB s r.1 r.2), ("not own", offOwnB c.rcd s r), ("in no scratch", regionsApartB [r] (s.scratches.regions s.threadCount)),
          ("none of DispatchReads/WorkerMem", regionsApartB [r] (readsRanges c.rcd s))]
        let bad := ps.filter (!·.2)
        (if bad.isEmpty then .holds else .fails (", ".intercalate (bad.map (·.1))), s!"rsp {(s.reg .rsp).toNat}") } ]

/-- The keys of `RowsMore` at `rows`' entry (`pre.RowsMore.*`), each with the names of its parts in `rowsMoreParts`. -/
def rowsMoreKeys (e : String) (S : Nat) : List Premise :=
  let k := fun (key : String) (sel : String → Bool) ↦ rowsMorePremise ("pre.RowsMore." ++ key) e S entryRegs sel
  [ k "dispatch" (·.startsWith "dispatch"), k "arg" (·.startsWith "arg:"), k "argByte" (·.startsWith "argByte:"),
    k "inTask" (·.startsWith "inTask:"), k "itArg" (· == "itArg"), k "itArgs" (· == "itArgs"), k "itRo" (· == "itRo"),
    k "ro" (·.startsWith "ro ("), k "record" (· == "record"), k "inTaskIndex" (· == "inTaskIndex"), k "scratchIndex" (· == "scratchIndex"),
    k "dtpoff" (· == "dtpoff"), k "cxa" (· == "cxa"), k "size" (· == "size"), k "few" (· == "few"), k "dim" (· == "dim"),
    k "fits" (· == "fits"),
    k "subBlocks" (· == "subBlocks") ]

/-- `S0 + 3560 ≤ S`, `S0 + 2192 ≤ Sw` on the chosen stacks. -/
def c408StackPremises (e : String) : List Premise :=
  [ atStop e "le" (fun _ ↦ decide (c408S0 + 3560 ≤ c408S)) (fun _ ↦ "") s!"the row's choice: S0 = {c408S0}, S = {c408S}",
    atStop e "le#2" (fun _ ↦ decide (c408S0 + 2192 ≤ c408Sw)) (fun _ ↦ "") s!"the row's choice: S0 = {c408S0}, Sw = {c408Sw}" ]

/-! ## The group's positions and the packet's `ProverData` at the group return -/

/-- The group's positions as the `Vec<usize>` at `rsp + 336` holds them: pointer at `344`, length at `352`. -/
def l0Ps (s : Stop) : List Nat :=
  (List.range (wordVal s (frameW s 352) 8)).map fun i ↦ wordVal s (l0GroupPtr s + BitVec.ofNat 64 (8 * i)) 8

/-- `CutTree::group_positions` of the tree of height `N`: it reads the cut alone (`cutOf N`), not the nodes, so this is `l0Positions logN ρ w qs`
for every `w`. -/
def groupsOf (N : Nat) (qs : List Nat) : List Nat :=
  ProverAsm.Model.Merkle.CutTree.groupPositions ⟨2 ^ N, ProverAsm.Statement.Commit.cutOf N, fun _ _ ↦ default⟩ qs

/-- The premises of `L0RowsHandoff` on the queries `qs`, the group's `Vec<usize>`, the vtables and the packet's `ProverData`, at the group return `e`.
`qs` is the group's positions themselves (`l0Ps`): a group is a union of whole groups, so `groupsOf N qs = qs`, which the check asks. -/
def l0GroupPremises (e pre : String) : List Premise :=
  let N := fun (s : Stop) ↦ let k := l0Pk s; k.logN - 6 + k.ρ
  let text := fun (s : Stop) ↦ s!"N {N s}, cut {ProverAsm.Statement.Commit.cutOf (N s)}, groupPtr {(l0GroupPtr s).toNat}, {(l0Ps s).length} positions, first {(l0Ps s).take 8}"
  let qs := "qs := the group's positions as recorded (the Vec<usize> at rsp + 336)"
  [ atStop e (pre ++ "Ne") (fun s ↦ !(l0Ps s).isEmpty) text qs,
    atStop e (pre ++ "forall") (fun s ↦ (l0Ps s).all fun q ↦ decide (q < 2 ^ N s)) text qs,
    atStop e (pre ++ "lt#3") (fun s ↦ decide ((l0Ps s).length < 2 ^ 51)) text qs,
    atStop e (pre ++ "StackOffLive")
      (fun s ↦ s.liveBV.isSome && (l0Live s).all fun b ↦ apartB b.1 b.2 (s.reg .rsp - 8#64) 16)
      (fun s ↦ s!"rsp {(s.reg .rsp).toNat}; live blocks meeting rsp - 8 .. rsp + 8: {(l0Live s).filter fun b ↦ !apartB b.1 b.2 (s.reg .rsp - 8#64) 16}")
      "σ.live: the traced blocks (Stop.σP)",
    atStop e (pre ++ "VecUsizesAt")
      (fun s ↦ let ps := l0Ps s
        vecAtB s (frameW s 336) (l0GroupPtr s) ps.length && mappedAtB s (l0GroupPtr s) (8 * ps.length) && decide (groupsOf (N s) ps = ps))
      (fun s ↦ s!"{text s}; groupsOf N qs = qs: {decide (groupsOf (N s) (l0Ps s) = l0Ps s)}") qs,
    atHost e (pre ++ "VtablesAt") (fun h s ↦ letI : Host := h; vtablesAtB s rowsVtables) fun _ _ ↦ "rowsVtables",
    atStop e ("+ " ++ pre ++ "ProverDataAt, its part NttAt (off p 72) b.ev b.tb N") (fun s ↦ nttAtB s (frameW s 1576) (N s)) text
      "b.ev, b.tb: the table's buffers, the pointers at rsp + 1584 and rsp + 1608",
    atStop e ("+ " ++ pre ++ "ProverDataAt, its part UsizeAt (off p 160) rw") (fun s ↦ let k := l0Pk s; usizeAtB s (frameW s 1664) k.rw && (k.kept || k.rwOk))
      fun s ↦ (l0Pk s).text,
    .notChecked (pre ++ "ProverDataAt")
      "free: w, the committed witness: tag 1, its stack was freed before the call. Its parts CodewordAt (the rows of w's encoding) and CutTreeAt (the digests of w's committed word) need w and the encoder and the Merkle tree evaluated, which no check does; NttAt and UsizeAt are checked in the two + lines" ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
