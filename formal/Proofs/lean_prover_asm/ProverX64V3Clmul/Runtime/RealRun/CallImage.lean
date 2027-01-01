module

public import ProverX64V3Clmul.Runtime.RealRun.TopoImage
public import ProverX64V3Clmul.Runtime.RealRun.Input
public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import ProverAsm.Contract.Prove.CallImage
public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverAsm.Bus.X64.LayoutTables.Linked

/-!
# The first call of `leanvm_prover_prove` at a stop

The premises of P.05 and P.09/P.10 on the state at Prove's entry, for **the first call of a process**: the loaded image (`LoadedImage`), the thread's fresh `SCRATCH` (`ProcessStart`) and the caller's part
(`ProveInput`), each part checked with a name (`callParts`). `LegalCall` and `ExecOnlyAt` follow from them (`CallImageOf.lean`), with the memory `M` the dispatcher's own thread-locals and no `TABLE` (`t = none`).

The ghosts: `tb` the thread's FS base, `off` `SCRATCH`'s `@DTPOFF`, `σ₀` the choice `Stop.σT`: the traced blocks live, and not the runtime's: the thread-locals that the image lists, and the caller's
objects (the input's areas, the output and its buffer: the caller has them, be they of its heap or not); `x`, `R` the decoded input and its areas; `buf`, `cap` the words at RSI; `S` the mapped stack below the
frame.

`callImg` is the image of both, `proveImageAll` and the executor's objects. `execObjs` copies the list of the latter, as its module imports the executor's proofs; `CallImageOf.lean` checks that the copy is the list.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Statement.Build.X64 (gPowInitVtableLabel gPowTablesLabel)
open ProverX64V3Clmul.Runtime
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-! ## The image -/

/-- An image: the lists of the objects that code reads (`Record.lean` has another `Image`). -/
abbrev ObjImage := ProverAsm.Contract.Prove.EntryImage.Image

/-- **What the executor reads and `proveImageAll` does not list** (`execOnly`). -/
def execObjs : ObjImage :=
  let l := ".Lanon.fa7bb112913a791c48da4d7d7df50f96."; let i := ".Lanon.956c2138a7bb8df15f36d286a72196fe."; let w := ".Lanon.5b0891c04f682e9f79adc2d5f0bf2573.38"
  let sw := ".Lswitch.table._RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB2_3MemEB6_"
  let job := fun (row n : String) ↦
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceINtBI_4RowsNtBI_4" ++ row ++ "E6appendNCNvMs0_BI_NtBI_6RowSet6appends" ++ n ++ "_0Es0_0E0BM_"
  { parts := [(i ++ "35", 0, [60, 117, 110, 107, 110, 111, 119, 110, 32, 102, 110, 62]), (i ++ "36", 0, [192, 7, 32, 40, 108, 105, 110, 101, 32, 192, 1, 41, 0]),
      (l ++ "204", 0, [19, 110, 111, 32, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32, 96, 192, 1, 96, 0]),
      (l ++ "205", 0, [16, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32, 96, 192, 25, 96, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 32, 40, 110, 101, 101, 100, 115, 32,
        101, 110, 116, 114, 121, 32, 192, 6, 44, 32, 104, 97, 115, 32, 192, 1, 41, 0]),
      (l ++ "326", 0, [9, 119, 105, 116, 110, 101, 115, 115, 32, 96, 192, 8, 96, 32, 101, 110, 116, 114, 121, 32, 192, 7, 32, 104, 111, 108, 100, 115, 32, 192, 25, 32, 118, 97, 108, 117, 101, 115, 44, 32,
        116, 104, 101, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111, 110, 32, 192, 0]),
      (l ++ "467", 0, [16, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32, 96, 192, 13, 96, 32, 103, 105, 118, 101, 110, 32, 116, 119, 105, 99, 101, 0]),
      (".LCPI275_0", 0, List.replicate 16 128), (l ++ "456", 0, [68, 66, 71, 95, 80, 82, 79, 70]),
      (l ++ "80", 0, ProverAsm.Model.Execute.keccakCells.flatMap fun c ↦ wordBytes c.1.toUInt64 ++ wordBytes c.2.toUInt64), (l ++ "58", 0, List.replicate 24 0),
      (l ++ "13", 0, wordBytes 0 ++ wordBytes 8 ++ wordBytes 8), (w, 8, wordBytes 24 ++ wordBytes 8)]
    reads := [(sw, 16), (sw ++ ".717.rel", 64), (l ++ "13", 48), (w, 32), (l ++ "21", 48), (l ++ "22", 48), (l ++ "16", 48), (l ++ "27", 48), (l ++ "28", 48), (l ++ "26", 48), (l ++ "23", 48), (l ++ "24", 48),
      (l ++ "25", 48)]
    aligns := [(".LCPI275_0", 16)]
    slots := [(w, 0, "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCsgFX3jaOk65H_5alloc6string6StringEBF_"),
      (w, 24, "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_str"), (l ++ "27", 40, job "Drow" "1"), (l ++ "28", 40, job "Drow" "1"),
      (l ++ "26", 40, job "Srow" "0"), (l ++ "23", 40, job "Drow" "1"), (l ++ "24", 40, job "Drow" "1"), (l ++ "25", 40, job "Krow" "3")] }

/-- **What `format_inner` reads of the program** (`formatImage`, `LayoutFormat.lean`): a copy, as that module's imports are proofs that the
program `realrun` does not need; `CallImageOf.lean` checks that the copy is `formatImage` (`formatObjs_eq`). -/
def formatObjs : ObjImage where
  tables := (fmtDigitsLabel, fmtDigits) :: ProverAsm.Bus.X64.LayoutTables.fmtTemplates
  parts := [(strWriteVtLabel, 8, [24, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0])]
  slots := [(strWriteVtLabel, 0, stringDropLabel), (strWriteVtLabel, 24, writeStrLabel)]

/-- **The image of a call of Prove**: `proveImageAll` and the executor's objects. -/
def callImg : ObjImage := proveImageAll.add execObjs

section
variable [Kraken.Labels]

/-- An entry of a jump table at `a`: the 4 bytes hold the distance of `target` from the table's address `t`. -/
def relWordB (s : Stop) (t a target : BitVec 64) : Bool :=
  let v := BitVec.ofNat 32 (wordVal s a 4)
  wordAtB s a 4 v.toNat && decide (t + v.signExtend 64 = target)

/-- `GroupApart`. -/
def groupApartB (g : List (Label × List UInt8) × List (Label × Nat)) : Bool :=
  decide (g.1.Pairwise fun t t' ↦ t.2 ≠ t'.2 → apartB (addrOf t.1) t.2.length (addrOf t'.1) t'.2.length = true) &&
    decide (g.2.Pairwise fun w w' ↦ apartB (addrOf w.1 + BitVec.ofNat 64 w.2) 8 (addrOf w'.1 + BitVec.ofNat 64 w'.2) 8 = true) &&
    g.1.all fun t ↦ g.2.all fun w ↦ apartB (addrOf t.1) t.2.length (addrOf w.1 + BitVec.ofNat 64 w.2) 8

/-- The GOT slots that the image lists. -/
def gotRangesOf (I : ObjImage) : List (BitVec 64 × Nat) := (I.got ++ I.weak).map fun l ↦ (gotAddr l, 8)
def tlsRangesOf (I : ObjImage) : List (BitVec 64 × Nat) := I.tls.map fun l ↦ (addrOf l, 16)

/-- **The parts of `LinkOk`.** -/
def linkParts (I : ObjImage) : List (String × (Unit → Bool)) :=
  let objs := I.fixed ++ I.writable; let ro := I.readOnly; let got := gotRangesOf I; let tls := tlsRangesOf I
  [("LinkOk.noWrap", fun _ ↦ objs.all fun r ↦ noWrapB r.1 r.2), ("LinkOk.got", fun _ ↦ regionsApartB objs runtimeGotRanges), ("LinkOk.off", fun _ ↦ regionsApartB I.fixed I.writable),
    ("LinkOk.align", fun _ ↦ I.aligns.all fun a ↦ decide ((addrOf a.1).toNat % a.2 = 0)),
    ("LinkOk.apart", fun _ ↦ I.statics.all fun a ↦ I.statics.all fun b ↦ decide (a = b) || apartB (addrOf a.1) a.2 (addrOf b.1) b.2),
    ("LinkOk.gotOff", fun _ ↦ (ro ++ tls).all fun r ↦ got.all fun g ↦ apartB r.1 r.2 g.1 g.2), ("LinkOk.tlsOff", fun _ ↦ tls.all fun t ↦ ro.all fun r ↦ apartB t.1 t.2 r.1 r.2),
    ("LinkOk.groups", fun _ ↦ I.groups.all groupApartB)]

/-- **The parts of `FileAt` and `LoaderAt`.** -/
def fileParts (s : Stop) (I : ObjImage) : List (String × (Unit → Bool)) :=
  [("FileAt.table", fun _ ↦ I.tables.all fun t ↦ bytesB s (addrOf t.1) t.2 && decide ((addrOf t.1).toNat % tableAlign t.1 = 0)),
    ("FileAt.part", fun _ ↦ I.parts.all fun p ↦ bytesB s (addrOf p.1 + BitVec.ofNat 64 p.2.1) p.2.2),
    ("FileAt.slot", fun _ ↦ I.slots.all fun w ↦ wordAtB s (addrOf w.1 + BitVec.ofNat 64 w.2.1) 8 (addrOf w.2.2).toNat),
    ("FileAt.jump", fun _ ↦ I.jumps.all fun j ↦ let t := addrOf j.1; j.2.zipIdx.all fun x ↦ relWordB s t (t + BitVec.ofNat 64 (4 * x.2)) (addrOf x.1)),
    ("LoaderAt.got", fun _ ↦ I.got.all (slotBoundB s)), ("LoaderAt.weak", fun _ ↦ I.weak.all fun l ↦ slotBoundB s l || wordAtB s (gotAddr l) 8 0),
    ("LoaderAt.tls", fun _ ↦ I.tls.all fun l ↦ wordAtB s (addrOf l + 8#64) 8 0), ("LoaderAt.cxa", fun _ ↦ decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0))]

/-! ## The state at the call -/

/-- `b.S`: the mapped stack below Prove's frame, 8 bytes kept back. -/
def callStack (s : Stop) : Nat := (s.reg .rsp).toNat - ProverX64V3Clmul.Shim.frameSize - s.thread.stackLo - 8

/-- The callees' stack, the frame and the return address. -/
def callStackRange (s : Stop) : BitVec 64 × Nat := (s.reg .rsp - BitVec.ofNat 64 (ProverX64V3Clmul.Shim.frameSize + callStack s), ProverX64V3Clmul.Shim.frameSize + callStack s + 8)

/-- `b.buf`, `b.cap`. -/
def outBuf (s : Stop) : BitVec 64 × Nat := (BitVec.ofNat 64 (wordVal s (s.reg .rsi) 8), wordVal s (s.reg .rsi + 8#64) 8)

/-- The call's objects (`CallByte`). -/
def callObjs (s : Stop) (D : InputDec) : List (BitVec 64 × Nat) := D.regs ++ [(s.reg .rsi, 32), outBuf s, callStackRange s]

/-- What is not the runtime's: the dispatcher's thread-locals that the image lists, and the caller's objects. -/
def callOwn (s : Stop) (D : InputDec) : List (BitVec 64 × Nat) := callImg.cells (s.tbs 0) ++ (D.regs ++ [(s.reg .rsi, 32), outBuf s])

/-- **`σ₀`** at a call before any pool. -/
abbrev Stop.σC (R : Rec) (s : Stop) (D : InputDec) : RtState := s.σT R (callOwn s D)

/-- No byte of the region is the runtime's in `Stop.σC`. -/
def offOwnCB (R : Rec) (s : Stop) (D : InputDec) (r : BitVec 64 × Nat) : Bool := notOwnedB R s r.1 r.2 || insideB r.1 r.2 (callOwn s D)

/-- **The parts of `HeldApart`.** -/
def heldParts (R : Rec) (s : Stop) (D : InputDec) (I : ObjImage) : List (String × (Unit → Bool)) :=
  let objs := I.fixed ++ I.writable; let cells := I.cells (s.tbs 0); let live := s.liveBV.getD []; let C := callObjs s D
  [("HeldApart.held: mapped", fun _ ↦ objs.all fun r ↦ mappedAtB s r.1 r.2), ("HeldApart.held: off the runtime", fun _ ↦ objs.all (offOwnCB R s D)),
    ("HeldApart.held: off the heap and the call", fun _ ↦ regionsApartB objs (live ++ C)), ("HeldApart.cells: mapped", fun _ ↦ cells.all fun r ↦ mappedAtB s r.1 r.2),
    ("HeldApart.cells: off the runtime", fun _ ↦ cells.all (offOwnCB R s D)), ("HeldApart.cells: off the heap and the call", fun _ ↦ regionsApartB cells (live ++ C)),
    ("HeldApart.cellsGot", fun _ ↦ regionsApartB cells runtimeGotRanges), ("HeldApart.cellsOff", fun _ ↦ regionsApartB objs cells),
    ("HeldApart.cellsApart", fun _ ↦ I.locals.all fun a ↦ I.locals.all fun b ↦ decide (a = b) || regionsApartB [(s.tbs 0 + addrOf a.1, a.2)] [(s.tbs 0 + addrOf b.1, b.2)])]

/-- **The parts of `FirstState` and `ProcessStart`.** -/
def firstParts (s : Stop) (I : ObjImage) : List (String × (Unit → Bool)) :=
  [("FirstState.once", fun _ ↦ I.onces.all fun o ↦ wordAtB s (addrOf o.1 + BitVec.ofNat 64 o.2) 4 3), ("FirstState.panic", fun _ ↦ noPanicB s), ("FirstState.std", fun _ ↦ stdUsableB s (s.tbs 0)),
    ("FirstState.random", fun _ ↦ randomStaticsB s), ("FirstState.inTask", fun _ ↦ wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0), ("FirstState.worker", fun _ ↦ wordAtB s s.workerIdCell 8 0),
    ("ProcessStart.scratch", fun _ ↦ scratchAtB s (scratchCell (s.tbs 0) scratchOff) scratchEmpty), ("ProcessStart.workers", fun _ ↦ decide (s.threads.length ≤ 1))]

/-- **The parts of `ProveInput`**, and the vtable of `TABLES`' initializer, which `StartStatics` reads. -/
def inputParts (R : Rec) (s : Stop) (D : InputDec) : List (String × (Unit → Bool)) :=
  let out := (s.reg .rsi, 32); let b := outBuf s; let stk := callStackRange s
  [("InputAt", fun _ ↦ inputAtB s (s.reg .rdi) D),
    ("OutputAt", fun _ ↦ decide (s.reg .rsi ≠ 0) && decide ((s.reg .rsi).toNat % 8 = 0) && noWrapB (s.reg .rsi) 32 && bytesB s (s.reg .rsi) (leBytes 8 b.1.toNat) &&
      bytesB s (s.reg .rsi + 8#64) (leBytes 8 b.2) && mappedAtB s (s.reg .rsi) 32 && (decide (b.2 = 0) || (decide (b.1 ≠ 0) && mappedAtB s b.1 b.2 && noWrapB b.1 b.2))),
    ("align", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)), ("df", fun _ ↦ dfB s), ("RtPre", fun _ ↦ rtPreB R s (ProverX64V3Clmul.Shim.frameSize + callStack s)),
    ("HoleUnmapped", fun _ ↦ fits s.dataRegions && holeB s), ("the areas are mapped", fun _ ↦ D.regs.all fun r ↦ mappedAtB s r.1 r.2),
    ("the areas are off the output, the buffer and the stack", fun _ ↦ regionsApartB D.regs [out, b, stk]), ("the areas are not the runtime's", fun _ ↦ D.regs.all (offOwnCB R s D)),
    ("the output is off the buffer and the stack", fun _ ↦ regionsApartB [out] [b, stk]), ("the output is not the runtime's", fun _ ↦ offOwnCB R s D out),
    ("the buffer is off the stack", fun _ ↦ regionsApartB [b] [stk]), ("the buffer is not the runtime's", fun _ ↦ offOwnCB R s D b), ("cap ≠ 0", fun _ ↦ decide (b.2 ≠ 0)),
    ("GotApart", fun _ ↦ regionsApartB (D.regs ++ [out, b]) runtimeGotRanges), ("StackOffLive", fun _ ↦ (s.liveBV.getD []).all fun l ↦ apartB l.1 l.2 stk.1 stk.2),
    ("NoWrap gPowInitVtable", fun _ ↦ noWrapB (addrOf gPowInitVtableLabel) 40)]

/-- **The state at the first call of Prove**, part by part. -/
def callParts (R : Rec) (s : Stop) (D : InputDec) : List (String × (Unit → Bool)) :=
  linkParts callImg ++ (fileParts s callImg ++ (heldParts R s D callImg ++ (firstParts s callImg ++ inputParts R s D)))

/-- `LoadedImage`, `ProcessStart` and `ProveInput` (`legalCall_of`), but the runtime's invariant. -/
def callB (R : Rec) (s : Stop) (D : InputDec) : Bool := (callParts R s D).all (·.2 ())

/-- `BuildLink`, `hrkPathError`'s address and `ExecLink`. -/
def linksB : Bool :=
  regionsApartB (vtableRegions ProverAsm.Contract.Layout.buildVtables ++ [rcRange] ++ (tableRegions buildTabs ++ [powersConstRange])) [(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] &&
    decide (addrOf hrkPathError ≠ 0) && decide ((addrOf ProverAsm.Contract.Prove.EntryImage.dlogTableLabel).toNat % 8 = 0) &&
    decide (0 < (addrOf ProverAsm.Contract.Prove.EntryImage.dlogTableLabel).toNat)

/-- `szs` of `LayoutSecs`: each directive of `callSec`s has the size of its bytes. -/
def callSizes : NativeRustc.ElfWitness.Sizes := { start := 0, instrSize := fun _ ↦ 1, instrSize_pos := fun _ ↦ Nat.one_pos, alignSize := fun _ ↦ 1 }

/-- A section at the label `l` of `n` bytes. -/
def callSec (l : Label) (n : Nat) : NativeRustc.ElfWitness.FlatSec Instr ConstExpr := ⟨(addrOf l).toNat, [.byteArray ⟨Array.replicate n 0⟩], [1], n⟩

def prefixSec := callSec ProverAsm.Bus.X64.LayoutTables.inPrefixLabel 2
def headSec := callSec ProverAsm.Statement.Bus.keccakHeadLabel 288
def writeSec := callSec strWriteVtLabel 32

/-- `secs` of `LayoutSecs`: the sections of the prefix `"in"`, of `KECCAK_HEAD` and of `String`'s `fmt::Write` table, sorted by address. **The premise does not tie them to the program**: it asks only for three
sections at the three labels in a list that `flatSecsOk` accepts. -/
def callSecs : List (NativeRustc.ElfWitness.FlatSec Instr ConstExpr) := [prefixSec, headSec, writeSec].mergeSort fun x y ↦ x.vaddr ≤ y.vaddr

/-- `LayoutSecs callSizes callSecs prefixSec headSec writeSec`. -/
def layoutSecsB : Bool := NativeRustc.ElfWitness.flatSecsOk callSizes callSecs 0 && decide (0 < prefixSec.vaddr) && decide (0 < headSec.vaddr)

end

end

end ProverX64V3Clmul.Runtime.RealRun
