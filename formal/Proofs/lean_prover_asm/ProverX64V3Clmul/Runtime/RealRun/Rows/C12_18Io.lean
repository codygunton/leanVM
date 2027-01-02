module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.CTopology
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteStr
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteAll
public import Bridge.ProverX64V3Clmul.Code.Runtime.StdioEprint

/-!
# C12.18: `ioStopSource` on a record

Two stops, each the first arrival: the entry of `hashmap_random_keys` (c1: `LeafPre rt S σ m`, `PathMaskAt m.dmem`) and the entry of `__eprint` (c2: `EprintPre rt S σ tb M m`).

**Variables**: `rt` free; `σ = Stop.σ`; `S = hrkS = libStack + 832` for c1 (`832 + S0 ≤ S`, `S0 = libStack`); `S = eprintS` for c2 (`112 + S0 ≤ S`, `112 + Sa ≤ S0`, `112 + S1 ≤ Sa`: `S1 = libStack`, `Sa = S1 + 112`, `S0 = Sa + 112`, `S = S0 + 112`); `tb` = the arriving thread's FS base; `T`, `A`, `ps`, `xs`:
the message's template, the argument block and its pieces, chosen as `T = rdi`, `A = rsi` (`EprintPre.rdi` and `.rsi` hold by the choice); `V`, `R`, `e`, `Comes`, `Lowers`: the contracts' ghosts; `r`: the execution, `p` the
place of the stop in it (`eq_r`: `r p` is the state at the stop, by choice, and its `pc` is the function's entry, which is checked).

**Checked** (c1): the six placements, `LeafPre`'s `RtPre`, `df`, `RandomInit`, and the hash-map writes mapped; `PathMaskAt`. (c2): the placements, `EprintPre.call`'s facts that a state has (`RtPre`, `df`, alignment), `.free`, `.ids`, `.rdi`, `.rsi`.
**Not checked**: the contracts, and `Trace r` (a record has states of one run, not all of it). **Open** (c2, which no recorded guest reaches: `not reached` there): `Shape`, `EprintPre.statics`, `.index`, `.msg`, `WriterCode.image`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64

@[expose] public section

def hrkS : Nat := libStack + 832
def eprintSa : Nat := libStack + 112
/-- `S0 + 112` for `S0 = eprintSa + 112`. -/
def eprintS : Nat := eprintSa + 2 * 112

def eprintSym : String := symOf ProverX64V3Clmul.Runtime.StdioEprint.code
def hrkSym : String := symOf ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code

/-- The bytes of the path's constant, `.LCPI1124_0`. -/
def pathMaskBytes : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0]

/-- `StderrFree`'s four words, as a check. -/
def stderrFreeB [Host] (s : Stop) : Bool :=
  let a := addrOf "_RNvNvNtNtCs8ZKwes1zzDd_3std2io5stdio6stderr8INSTANCE"
  wordAtB s a 8 0 && wordAtB s (a + 8#64) 4 0 && wordAtB s (a + 12#64) 4 0 && wordAtB s (a + 16#64) 8 0

/-- `EprintPre.ids`: a thread with no id has a counter that can count one more. -/
def eprintIdsB [Host] (s : Stop) : Bool :=
  let cell := s.tbOf + addrOf "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF"
  !decide (wordVal s cell 8 = 0) ||
    decide (wordVal s (addrOf "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER") 8 + 1 < 2 ^ 64)

/-- **C12.18, `ioStopSource`.** -/
def rowC1218Io : Row where
  id := "C12.18:ioStopSource"
  thm := "Deployment.C12.Target.ioStopSource"
  work := ["C12.18"]
  stops := [{ id := "hrk", sym := some hrkSym, directive := some 0 }, { id := "eprint", sym := some eprintSym, directive := some 0 }]
  premises :=
    let g1 := fun (_ : Stop) ↦ s!"S = {hrkS}, S0 = {libStack}"
    let g2 := fun (s : Stop) ↦ s!"S = {eprintS}, Sa = {eprintSa}, S1 = {libStack}, tb = {s.tbOf.toNat}, T = rdi, A = rsi"
    let at1 := fun (name : String) (f : ∀ [Host], Rec → Stop → Bool) (why : String) ↦
      ({ name, stops := ["hrk"], check := fun c ↦ c.at "hrk" fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (f c.rcd s) why, g1 s) } : Premise)
    let at2 := fun (name : String) (f : ∀ [Host], Rec → Stop → Bool) (why : String) ↦
      ({ name, stops := ["eprint"], check := fun c ↦ c.at "eprint" fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (f c.rcd s) why, g2 s) } : Premise)
    let pl := fun (name stop : String) (code : List Directive) ↦
      ({ name, stops := [stop], check := fun c ↦ c.at stop fun _ ↦ (placedP name code).check c } : Premise)
    [at1 "c1:le" (fun _ _ ↦ decide (832 + libStack ≤ hrkS)) "832 + S0 > S",
     pl "c1:Placed" "hrk" ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code,
     pl "c1:Placed#2" "hrk" ProverX64V3Clmul.Isa.ErrorError.code,
     pl "c1:Placed#3" "hrk" ProverX64V3Clmul.Runtime.DeviceInit.code,
     pl "c1:Placed#4" "hrk" ProverX64V3Clmul.Runtime.FileOpenC.code,
     pl "c1:Placed#5" "hrk" ProverX64V3Clmul.Runtime.IsInterrupted.code,
     pl "c1:Placed#6" "hrk" ProverX64V3Clmul.Isa.OnceCall.code,
     .notChecked "c1:Trace" "free: r, the execution: a record has states of one run, not all of it",
     .notChecked "c1:fsBase" "free: the thread pointer of the host, which the theorem takes as the thread's FS base: no record refutes it",
     .notChecked "c1:HrkCallsOn.errno" "a contract of the C library over all states",
     .notChecked "c1:HrkCallsOn.getrandom" "a contract of the C library and the kernel for each call in the execution",
     .notChecked "c1:HrkCallsOn.syscall" "a contract of the C library and the kernel for each call in the execution",
     .notChecked "c1:HrkCallsOn.read" "a contract of the C library and the kernel for each call in the execution",
     .notChecked "c1:HrkCallsOn.open64" "a contract of the C library and the kernel for each call in the execution",
     at1 "c1:eq_r" (fun _ s ↦ (placeOf ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code).any (pcB s)) "pc is not the entry",
     at1 "c1:LeafPre.RtPre" (fun R s ↦ rtPreB R s hrkS) "RtPre fails",
     at1 "c1:LeafPre.df" (fun _ s ↦ dfB s) "df is set",
     at1 "c1:LeafPre.RandomInit" (fun R s ↦ randomInitB R s [] hrkS) "RandomInit fails",
     at1 "c1:LeafPre.forall" (fun _ s ↦ hrkWrites.all fun r ↦ mappedAtB s r.1 r.2) "a static that the code writes is not data memory",
     at1 "c1:PathMaskAt" (fun _ s ↦ bytesB s (addrOf ".LCPI1124_0") pathMaskBytes) "the path's constant differs",
     at2 "c2:le" (fun _ _ ↦ decide (112 + (eprintSa + 112) ≤ eprintS)) "112 + S0 > S",
     at2 "c2:le#2" (fun _ _ ↦ decide (112 + eprintSa ≤ eprintSa + 112)) "112 + Sa > S0",
     at2 "c2:le#3" (fun _ _ ↦ decide (112 + libStack ≤ eprintSa)) "112 + S1 > Sa",
     pl "c2:Placed" "eprint" ProverX64V3Clmul.Runtime.StdioEprint.code,
     .notChecked "c2:WriterCode.image" "OPEN: needs WriterImage's check (the writer's vtable words and slots)",
     pl "c2:WriterCode.fmt" "eprint" ProverX64V3Clmul.Runtime.FmtWrite.code,
     pl "c2:WriterCode.str" "eprint" ProverX64V3Clmul.Runtime.StderrWriteStr.code,
     pl "c2:WriterCode.all" "eprint" ProverX64V3Clmul.Runtime.StderrWriteAll.code,
     pl "c2:WriterCode.intr" "eprint" ProverX64V3Clmul.Runtime.IsInterrupted.code,
     .notChecked "c2:TlsGetAddrSpec" "a contract of the C library over all states",
     .notChecked "c2:PltJmp" "a contract of the C library over all states",
     .notChecked "c2:Trace" "free: r, the execution: a record has states of one run, not all of it",
     .notChecked "c2:fsBase" "free: the thread pointer of the host, which the theorem takes as the thread's FS base: no record refutes it",
     at2 "c2:eq_r" (fun _ s ↦ (placeOf ProverX64V3Clmul.Runtime.StdioEprint.code).any (pcB s)) "pc is not the entry",
     .notChecked "c2:WriteCalls.errno" "a contract of the C library over all states",
     .notChecked "c2:WriteCalls.write" "a contract of the C library and the kernel over all states",
     .notChecked "c2:Shape.ok" "OPEN: needs the message's pieces (ps), a ghost that no record fixes",
     .notChecked "c2:Shape.count" "OPEN: needs the message's pieces (ps) and arguments (xs)",
     { name := "c2:Shape.even", stops := ["eprint"], check := fun c ↦ c.at "eprint" fun s ↦
         (verdictOf (decide ((s.reg .rsi).toNat % 2 = 0)) s!"rsi = {(s.reg .rsi).toNat}", g2 s) },
     .notChecked "c2:forall" "a contract over all states: each argument's contract",
     at2 "c2:EprintPre.call" (fun R s ↦ rtPreB R s eprintS && dfB s && decide ((s.reg .rsp).toNat % 16 = 8)) "CallPre fails",
     { name := "c2:EprintPre.rdi", stops := ["eprint"], check := fun c ↦ c.at "eprint" fun s ↦ (.holds, g2 s) },
     { name := "c2:EprintPre.rsi", stops := ["eprint"], check := fun c ↦ c.at "eprint" fun s ↦ (.holds, g2 s) },
     { at2 "c2:EprintPre.free" (fun _ s ↦ stderrFreeB s) "stderr is held" with proved := false },
     { at2 "c2:EprintPre.ids" (fun _ s ↦ eprintIdsB s) "the counter of ids is full" with proved := false },
     .notChecked "c2:EprintPre.statics" "OPEN: needs Writable on eprintStatics (CallerBytes, apart, GotApart)",
     .notChecked "c2:EprintPre.index" "OPEN: needs CallerBytes of the ID's tls_index and its word 0",
     .notChecked "c2:EprintPre.msg" "OPEN: needs MessageAt (the writer's words and the message's footprint)"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
