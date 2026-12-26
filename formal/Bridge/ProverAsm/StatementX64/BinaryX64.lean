module

public import Bridge.ProverAsm.StatementX64.Prove
public import Bridge.ProverAsm.StatementX64.Rodata
public import Bridge.Elf.X64.BinaryBridge

/-!
# Linked-ELF statement for the x86-64 prover pin

`proverX64ElfSpec`: the pinned prover's ingested functions (`proverFunctions`), the read-only tables
the contracts state (`proverRodata`), the relocated read-only tables, the contracts' vtables and the
ingested functions' jump tables among them (`proverRelro`), the writable statics the ingested code
names (`proverData`), no GOT slot of `lay` checked against a symbol's address (the slots' contents are
`RuntimeOk`'s hypotheses), the labels the ingested code, the relocated tables and the statics name outside them
unresolved (`proverExtern`), each direct call, jump and conditional jump of the ingested code to one of these
labels checked to reach the address of the symbol of that name that the ELF's `.symtab` defines
(`checkExtTargets`), and each GOT slot the ingested code reads tied to the dynamic loader's binding of its
symbol in the same image (`extGotSyms`), and each call of `_Unwind_Resume@PLT` checked to reach the stub
that jumps through `_Unwind_Resume`'s loader-filled slot (`pltSyms`).

`LinkedElfTheorems`: for every raw ELF64 file that `verifyX64Elf` accepts against it and every runtime `X`
beside its checked sections, the `Host` that `mkX64HostExt` builds puts each table's label at its address in
the layout, the stop entries are told apart and the environmental sites are the code's actual calls, and the
end statements hold there with their placement hypothesis discharged. `LinkedRuntimeInstance`: what makes an
`X` an instance of the actual linked process, against the same ELF and layout (CHECKED versus EXTENSION
labels, each external label's binding, no spurious stop). Whether the end statements are non-vacuous on the
linked host is NOT ESTABLISHED.
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustc NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement

/-! ## The stop entries that the checker tells apart (decision 14 (c)'s sites, for the checker alone)

No contract and no end statement names these: the end statements stop at `AtAllocFailure`. The checker takes
them so that a linked file in which two of these entries share an address is refused, and so that each site is
one actual call of the placed code. -/

/-- `raw_vec::handle_error`, which a failed growth of a `Vec` reaches with its `TryReserveError` in RDI
and RSI. On the `AllocError` arm RDI is the layout's alignment, never zero, and the function calls
`handle_alloc_error`; on the `CapacityOverflow` arm RDI is zero and it calls `capacity_overflow`, an
internal panic (`raw_vec/mod.rs`, the pinned assembly's `testq %rdi, %rdi`). -/
def handleErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- A call site of a stop entry: the entry `entry`, and the return address the call pushes, `back`
bytes below the label `ret` (the label of the directive after the call, or of the one after the `ud2`
that rustc puts after a call that does not return). -/
structure EnvSite where
  entry : Label
  ret : Label
  back : Nat

/-- **The environmental failures past allocation**, each a stop entry called at one site of the
pinned prover's code (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`):

- A thread the pool cannot create: `parallel::pool`'s setup (the `Once` closure of
  `OnceLock<&Pool>::initialize`) calls `std::process::abort` after printing the error when
  `pthread_create` fails (`EAGAIN`: the thread limits, or no memory for the thread's stack), or when
  `pthread_attr_setstacksize` refuses the stack size rounded to pages.
- No entropy: `hashmap_random_keys` (`std::sys::random::linux`) panics when the `getrandom` system
  call fails with an error other than the ones it retries or falls back on (`panic_fmt`), or when
  opening or reading `/dev/urandom` fails (`Result::unwrap_failed`, "failed to generate random data").
- A write to stderr fails: `std::io::stdio::_eprint` panics with "failed printing to stderr"
  (`panic_fmt`) when the write returns an error other than `EBADF`. The prover prints to stderr only
  on its error paths (the executor's diagnostics, the pool's spawn failure). -/
def envSites : List EnvSite := [
    ⟨"_RNvNtCs8ZKwes1zzDd_3std7process5abort", ".LParallelPoolClosure02_144", 0⟩,
    ⟨"_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt", ".LLinuxHashmapRandomKeys_46", 0⟩,
    ⟨"_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed", ".LLinuxHashmapRandomKeys_41", 2⟩,
    ⟨"_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt", ".LStdioEprint_15", 0⟩]

/-- The machine at the stop entry of the site `s`, called from it. -/
def AtEnvSite [Kraken.Labels] (st : MachineState) (s : EnvSite) : Prop :=
  st.pc = Kraken.label! s.entry ∧ retOf st.data = Kraken.label! s.ret - Int64.ofNat s.back

/-- The stop entries the checker tells apart: `raw_vec::handle_error` first, the other allocation failures'
entries (`allocFailureEntries`, which has `handle_error` too) and the listed sites' entries. -/
def envStopEntries : List Label :=
  handleErrorLabel :: allocFailureEntries.filter (· ≠ handleErrorLabel) ++ envSites.map (·.entry)

/-- The C library's functions that the ingested code reads through a GOT slot (`sym@GOTPCREL`), each
bound by the dynamic loader: the runtime's (`runtimeSyms` but `__tls_get_addr`, whose relaxed calls
read no slot; `__cxa_thread_atexit_impl` is read by the ingested prefix of
`thread_local::destructors::linux_like::register`, `cmpq $0` and `jmpq *` through its slot), then
those that the standard library's ingested functions call. -/
def proverGotSyms : List Label :=
  ["malloc", "calloc", "realloc", "posix_memalign", "free", "memcpy", "memmove", "memset", "bcmp",
    "syscall", "log10", "__cxa_thread_atexit_impl",
    "__errno_location", "close", "dlsym", "getpid", "getrandom", "pthread_attr_destroy",
    "pthread_attr_init", "pthread_attr_setstacksize", "pthread_create", "pthread_detach",
    "pthread_setspecific", "read", "sched_getaffinity", "sysconf", "write",
    "open64", "lseek64", "fstat64", "stat64", "statx", "getenv", "strlen"]

/-- The thread-local of a `…@TLSLD` operand: the operand without its suffix. -/
def tlsSymOf (ld : Label) : Label := String.ofList (ld.toList.take (ld.length - "@TLSLD".length))

/-- std's key of the thread-local destructors' guard, a word that the threads share (the pin's `.p2align 3`). -/
def dtorsKeyStatic : Label := "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS"

/-- The alignment of a static of `proverData` that the checked file must have: `8` for `dtorsKeyStatic`, which a new
worker reads and sets with one access; no proof needs another. -/
def proverDataAlign (l : Label) : Nat := if l = dtorsKeyStatic then 8 else 1

/-- The two words of `proverData` that name a symbol the ingested code does not hold: the destructor of the guard's key,
a function (`dtorsKeyStatic`'s second word, which `LazyKey::lazy_init`, not ingested, passes to `pthread_key_create`),
and the C runtime's `__dso_handle`, a hidden object in the image's writable data (no ingested instruction reads that
word: `register` passes the static's own address to `__cxa_thread_atexit_impl`). The checker compares both words with
`.symtab` (`X64StaticExtWord`): that they hold those addresses, not what the function does. -/
def proverStaticExtWords : List X64StaticExtWord := [
  { static := dtorsKeyStatic, offset := 8,
    target := "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable3run",
    symType := NativeRustc.Binary.Elf64.STT_FUNC,
    segFlags := NativeRustc.Binary.Elf64.PF_R ||| NativeRustc.Binary.Elf64.PF_X },
  { static := "_rust_extern_with_linkage_68c81ae915296b05___dso_handle", offset := 0, target := "__dso_handle",
    symType := NativeRustc.Binary.Elf64.STT_OBJECT,
    segFlags := NativeRustc.Binary.Elf64.PF_R ||| NativeRustc.Binary.Elf64.PF_W }]

/-- Binary ELF64 specification of the x86-64 prover pin. Its read-only tables are checked at the alignment the
statement gives them (`rodataAlign := tableAlign`, `Statement/Tables.lean`), and strictly (`rodataStrict`: not
executable, apart from `PT_TLS`, `PT_GNU_RELRO`, `PT_DYNAMIC` and every writable `PT_LOAD`).

What an accepted file must have beyond the defaults of `X64ElfSpec`, which the other verifiers' specs keep: every
read-only table strictly placed (`rodataStrict`) and at its alignment, and every relocated table too, off the address
`0` and not wrapping (`rodataAlign`); the first `PT_LOAD` mapping the ELF header at the address `0` (`headerAtZero`);
each static off the address `0`, at its alignment (`dataAlign`); a loader-filled, `RELRO` slot under immediate binding
for each of
`proverGotSyms` (`extGotSyms`); the stub of `_Unwind_Resume` (`pltSyms`); the thread-locals' segment and offsets
(`tlsSyms`); and each direct edge to an external label at that symbol's address (`checkExtTargets`). The slots of
`setupLoaderSyms` are not among them: `LoaderBounds` asks for them, and `got-evidence-prover-x64` checks them. -/
def proverX64ElfSpec : X64ElfSpec where
  codeFns := proverFunctions
  rodataSecs := proverRodata ++ proverRelroLocals
  gotSyms := []
  hiddenSyms := []
  allowExt := fun l ↦ proverExtern.contains l
  checkExtTargets := true
  extGotSyms := proverGotSyms
  tlsSyms := tlsIndexSyms.map tlsSymOf
  pltSyms := ["_Unwind_Resume"]
  relroSecs := proverRelro ++ proverStaticTargets
  dataSecs := proverData
  staticExtWords := proverStaticExtWords
  rodataAlign := ProverAsm.Statement.tableAlign
  rodataStrict := true
  headerAtZero := true
  dataAlign := proverDataAlign

/-- The `@DTPOFF` operand of the thread-local of a `…@TLSLD` operand: lane A's `x64DtpoffLabel` of it. -/
def dtpoffLabelOf (ld : Label) : Label := x64DtpoffLabel (tlsSymOf ld)

/-- **The linked ELF's thread-local layout**, against the same image: its TLS segment exists, with its
start aligned (`p_vaddr % p_align = 0`: lane A's check rejects a nonzero residue, for which the offset
formula differs), and each thread-local the code reaches (`tlsIndexSyms`) has its `@DTPOFF` label
RESOLVED by the host (`label?`, not `label!`'s default) at its thread-pointer offset there, modulo
`2 ^ 64`. The addends the code adds to these labels (`+8`, `+32` for `SCRATCH`) are checked site by site
by lane A against the same value. `LinkedElfTheorems` carries it, PROVED from acceptance
(`linkedTlsLayout_of_verify`, from lane A's `verifyX64Elf_tls`). -/
def LinkedTlsLayout [Kraken.Labels] (elfBytes : ByteArray) : Prop :=
  ∃ va memsz al, x64TlsSegment elfBytes = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧
    ∀ ld ∈ tlsIndexSyms, ∃ v, x64TlsSymValue elfBytes (tlsSymOf ld) = some v ∧
      Kraken.Labels.label? (dtpoffLabelOf ld) = some (Int64.ofInt (x64TlsTpoff v memsz al))

/-- **The end statements on a linked ELF, for every runtime placed beside it.** For any ELF64 byte array
`elfBytes` and layout `lay` that `verifyX64Elf` accepts against `proverX64ElfSpec`, and any further
sections `X` (the runtime's code and data: the C library, the loader's `__tls_get_addr`, std's
functions the ingested code calls) that fit beside the checked sections without redefining a checked
byte or label (`structuralOkExt`), the `Host` that `mkX64HostExt` builds puts each table of
`proverRodata` and of `proverRelro`, and each static of `proverData`, at its address in `lay`, and
`leanvm_prover_prove` and `leanvm_prover_execute` meet `ProveCorrect`'s and `ExecuteCorrect`'s
conclusions there.

`X` is quantified universally, once, for both entries. This does NOT verify the actual runtime of the
linked process: quantifying over `X`, or exhibiting some witness `X`, says nothing of the real C library,
loader or kernel. The real process is an instance only through `LinkedRuntimeInstance` (each external
label bound against the same ELF and layout by lane A's executable checks) and the runtime's contracts as
the trusted assumption about that runtime (`TCB-runtime.md`). With `X = []` the runtime's labels are
unresolved; that the premises can be met on the linked host is NOT ESTABLISHED (F1 may refute them).

Three conjuncts are about the stops, and only about those that an ingested function defines (`proverFunctions`):
`X` may put any other label at any address where it fits, so for those the claim would be false. (S)
`raw_vec::handle_error`'s address is no other ingested stop entry's; (S*) no ingested function's entry other
than a stop entry is at an ingested stop entry's address; (R) each environmental site but `.LStdioEprint_15`,
the three in ingested functions, is the call directive of the placed code that pushes `label! ret − back`, one
step from it reaching the site's entry (decision 14 (c)). Of the other stop entries (`abort`, `_Unwind_Resume`
and most panic entries) this theorem says NOTHING: that no other callable, and no directive of another section,
is at their addresses is a condition on the runtime, `StopsApart` in `LinkedRuntimeInstance`. The site in
`std::io::stdio::_eprint` (`.LStdioEprint_15`) has neither: that function is not ingested, and nothing here
claims that its return address is recognized.

Its proof uses only the structural part of acceptance, but for three facts: the thread-locals' layout
(`verifyX64Elf_tls`); in (R), that a `ud2` takes two bytes (`verifyX64Elf_ud2SizeExt`); and, for
`LinkedPlaces`, the relocated tables' place and range and the statics' addresses (`x64RelroPlaceCheck`,
`x64Low31Check`, `x64DataAlignCheck`). That the bytes of
`elfBytes` decode to these programs at these addresses, and the checks of the tables' bytes, are executable
checks of `verifyX64ElfBytes` (`check-linked-elf-prover-x64`) that no other part of it uses. -/
def LinkedElfTheorems (S Sw frames : Nat) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (_hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt proverX64ElfSpec X = true),
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    (∀ j (hj : j < proverRodata.length),
      Kraken.label! proverRodata[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverRelro.length),
      Kraken.label! proverRelro[j].1 = Int64.ofNat (lay.relroAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverData.length),
      Kraken.label! proverData[j].1 = Int64.ofNat (lay.dataAddrs.getD j 0)) ∧
    (∀ l ∈ envStopEntries.tail, l ∈ proverFunctions.map (·.1) →
      Kraken.label! handleErrorLabel ≠ Kraken.label! l) ∧
    (∀ s ∈ ProverAsm.Runtime.stopEntries ++ envStopEntries, s ∈ proverFunctions.map (·.1) →
      ∀ f ∈ proverFunctions, f.1 ∉ ProverAsm.Runtime.stopEntries ++ envStopEntries →
        Kraken.label! f.1 ≠ Kraken.label! s) ∧
    (∀ s ∈ envSites, s.ret ≠ ".LStdioEprint_15" → ∃ k,
      Host.prog[k]? = some (.instr (.regular .W64 .W64
        (.call (.rel (.sub (.label s.entry) .after_current_instruction))))) ∧
      Host.addrOf (k + 1) = Kraken.label! s.ret - Int64.ofNat s.back ∧
      ∀ st : MachineState, st.pc = Host.addrOf k →
        8 ≤ (rspOf st.data).toNat → Mapped st.data.dmem (rspOf st.data - 8#64) 8 →
        step1 Host.exe st (fun st' ↦ AtEnvSite st' s)) ∧
    LinkedTlsLayout elfBytes ∧
    ProveCorrectOn S Sw (S + frames) ∧ ExecuteCorrectOn S Sw (S + frames)

/-- The labels a linked prover's host must resolve outside the checked sections: those the ingested
code and the relocated tables name outside them (`proverExtern`), the runtime's functions the contracts
name (`runtimeSyms`), and the stop entries, including labels that appear only in premises
(`stopEntries`, `envStopEntries`). The `tls_index` and `@DTPOFF` labels are not among them: on the linked
ELF the accesses are relaxed, and their phantom windows (`lay`, decision 20 piece 5) are model-only, not
targets of the process. -/
def proverLinkedExtLabels : List Label :=
  proverExtern ++ ProverAsm.Runtime.runtimeSyms ++ ProverAsm.Runtime.stopEntries ++ envStopEntries ++
    ["_Unwind_Resume@PLT", "_Unwind_Resume@GOTPCREL"]

/-- The stop entries: the panic and abort entries and the environmental stops. -/
def proverStops : List Label := ProverAsm.Runtime.stopEntries ++ envStopEntries

/-- The CHECKED labels: those the checked sections define (the ingested code, the tables, the GOT slots of
`lay`, the statics), at the addresses the accepted ELF gives. -/
def proverCheckedLabels (lay : X64ElfLayout) : List Label := progLabels (lay.flatProg proverX64ElfSpec)

/-- The EXTENSION labels: those the further sections `X` define. -/
def extensionLabels (X : List (FlatSec Instr ConstExpr)) : List Label := progLabels (X.flatMap (·.prog))

/-- The MODEL-ONLY labels of a runtime: the unrelaxed thread-local access's `__tls_get_addr`, its
procedure linkage table stub and its GOT slot. The linked process runs the relaxed form (`mov %fs:0,%rax`)
and never reaches them; their agreement with it is trusted evidence (the `LoaderTls` row), not a binding. -/
def proverModelOnlyLabels : List Label :=
  ["__tls_get_addr", "__tls_get_addr@PLT", gotLabel "__tls_get_addr"]

/-- The stop entries the linked ELF imports (undefined in its `.symtab`): the loader binds them. -/
def proverImportedStops : List Label := ["abort", "_Unwind_Resume"]

/-- The C library's functions in `proverGotSyms` that are not the runtime's (`runtimeSyms`): the
standard library's callees (`__errno_location`, `close`, `dlsym`, `getpid`, `getrandom`, the six
`pthread_*`, `read`, `sched_getaffinity`, `sysconf`, `write`, and the file and environment reads' `open64`, `lseek64`,
`fstat64`, `stat64`, `statx`, `getenv`, `strlen`). Their slots are checked against the loader's
(`extGotSyms`), but no contract states what they do: their behaviour is UNVERIFIED (ledger: F1 "ALSO
FREE"). The other twelve are the runtime's, whose contracts `RuntimeOk` takes as trusted. -/
def proverGotStdSyms : List Label := proverGotSyms.filter fun l ↦ !ProverAsm.Runtime.runtimeSyms.contains l

/-- The C library's functions that the setups of the first call and a new worker's start call through a GOT slot
(`setupSlotSyms`, `setupWeakSyms`) and that are not in `proverGotSyms`, since this line's ingested code does not hold
their callers. The checked file must have a loader slot for each (`LoaderBounds`). -/
def setupLoaderSyms : List Label :=
  ["pthread_self", "pthread_setname_np", "pthread_key_create", "pthread_key_delete"]

/-- The symbols the dynamic loader binds that the linked process reaches: the C library's functions that
the ingested code reads through a GOT slot (`proverGotSyms`), those that the setups call besides (`setupLoaderSyms`)
and the stop entries the ELF imports
(`proverImportedStops`: `abort`, whose GLOB_DAT slot no checked instruction reads, and `_Unwind_Resume`,
reached through its procedure linkage table entry). -/
def proverLoaderSyms : List Label := proverGotSyms ++ setupLoaderSyms ++ proverImportedStops

/-- The MODEL address of the LOADED address `a` in a process loaded at the bias `bias`. The statement's
addresses are the ELF's link-time ones; the loaded image is the model translated by `bias`, modulo `2 ^ 64`
(explicit: with `a < 2 ^ 64` and `bias < 2 ^ 64`, nothing else wraps or truncates). -/
def modelAddr (bias a : Nat) : Nat := (a + 2 ^ 64 - bias) % 2 ^ 64

/-- The weak symbols of `proverLoaderSyms` (`.weak` in the pinned assembly): the process loads without a definition of
one of them, and then its slot holds `0`, which the code tests before it calls. Every other symbol must resolve. The
pin's other `.weak` names are in `rodata-contracts.json`'s `weak`, each with its reason; `placement.py` checks that no
name is in neither list. -/
def proverWeakSyms : List Label := ["__cxa_thread_atexit_impl", "getrandom", "statx"]

/-- The MODEL word of a slot whose symbol the loader binds as `r`: the model address of the function at the loaded
address `a` (`some a`), or `0` for a symbol that no object defines (`none`). The loader adds no bias to that `0`. -/
def boundWord (bias : Nat) : Option Nat → Nat
  | some a => modelAddr bias a
  | none => 0

/-- **ASSUMPTION: the symbols resolve.** The loader binds every symbol of `proverLoaderSyms` to a definition; only a weak
one (`proverWeakSyms`) may have none (`none`). A condition on the run, not a consequence of `BIND_NOW` or of any check
of the file, and not proved for any loader. -/
def SymbolsResolve (loaded : Label → Option Nat) : Prop :=
  ∀ l ∈ proverLoaderSyms, loaded l = none → l ∈ proverWeakSyms

/-- **ASSUMPTION: loaded objects do not overlap**, at the one byte where it matters. If the image itself has the
link-time address `0` (`x64InImage`), so occupies the byte at `bias`, no weak symbol that is defined is there: the
function is another object's, since the file does not define it (`File.loaderSlotCheck`). The file's check requires
the image's byte (`headerAtZero`: the ELF header, `verifyX64Elf_inImage_zero`). So a function that is present has a
model address other than `0` (`label_ne_zero_of_present`). That is a condition, not a consequence of `BIND_NOW`, and
not proved for any loader. -/
def ObjectsApart (elfBytes : ByteArray) (bias : Nat) (loaded : Label → Option Nat) : Prop :=
  x64InImage elfBytes 0 → ∀ l ∈ proverWeakSyms, loaded l ≠ some bias

/-- The bounds of a load of `elfBytes` at the bias `bias` with the loader-bound symbols at the loaded
addresses `loaded` (`none`: no object defines the symbol): the symbols resolve (`SymbolsResolve`) and the objects do
not overlap (`ObjectsApart`), the two assumptions on the loader; the bias and every loaded address below `2 ^ 64`; and
EVERY loader-bound symbol, `abort` included, has its loader slot in the image (`x64LoaderSlot` succeeds: a missing
slot fails, never passes vacuously), loaded without wrapping. -/
def LoaderBounds (elfBytes : ByteArray) (bias : Nat) (loaded : Label → Option Nat) : Prop :=
  SymbolsResolve loaded ∧ ObjectsApart elfBytes bias loaded ∧ bias < 2 ^ 64 ∧ ∀ l ∈ proverLoaderSyms,
    (∀ a, loaded l = some a → a < 2 ^ 64) ∧
    ∃ s, x64LoaderSlot elfBytes l = some s ∧ s + bias + 8 ≤ 2 ^ 64

/-- **The loaded image's slots** in a model state `m`: the slot that the loader fills for each
loader-bound symbol in the same image (`x64LoaderSlot elfBytes l`, link-time, the slot the code reads)
holds the model address of the symbol's loaded address, or `0` for a weak symbol that no object defines
(`boundWord`), which is `label! l`.

**TRUST ASSUMPTION (the dynamic loader binds as stated)**, about the actual process; nothing in Lean
discharges it: the process that runs `elfBytes` is loaded at ONE bias `bias` (every link-time address `v` of
the image at `v + bias`), the loader binds each of `proverLoaderSyms` to an address `loaded l`, or leaves a weak
one unbound (`none`) with the word `0`, and writes the word in the loaded slot `x64LoaderSlot elfBytes l + bias`
before EITHER entry runs (`BIND_NOW`, which the check
requires), and the slot keeps it to every use (`PT_GNU_RELRO`, which the check requires, read-only after
relocation). So the entry state of `leanvm_prover_prove` and that of `leanvm_prover_execute`, translated
by `−bias`, both satisfy `LoaderImage elfBytes bias loaded` with `LoaderBounds`. It does NOT verify the C
library, the loader or the kernel (which address each symbol resolves to, over `DT_NEEDED` and
interposition, is the loader's), and it is NOT complete coverage of the process: only the symbols the
checked code reaches through a slot and the imported stops. -/
def LoaderImage [Kraken.Labels] (elfBytes : ByteArray) (bias : Nat) (loaded : Label → Option Nat)
    (m : MachineData) : Prop :=
  ∀ l ∈ proverLoaderSyms, ∃ s, x64LoaderSlot elfBytes l = some s ∧
    ProverAsm.Runtime.WordAt m.dmem (BitVec.ofNat 64 s) 8 (boundWord bias (loaded l)) ∧
    (Kraken.label! l).toBitVec.toNat = boundWord bias (loaded l)

/-- The procedure linkage table's labels the linked process uses: `_Unwind_Resume@PLT`, the stub the 293
landing pads call, and `_Unwind_Resume`'s GOT slot, which the stub reads. Neither is a section of `lay`
(the stub is lane A's check `x64PltStub`, the slot is not one the ingested code reads): `X` places both. -/
def proverPltLabels : List Label := ["_Unwind_Resume@PLT", gotLabel "_Unwind_Resume"]

/-- `jmpq *l@GOTPCREL(%rip)` as Kraken's parser reads it (the shape of the ingested
`callq *memcpy@GOTPCREL(%rip)`; the decoder's form of `FF 25 disp32` matches it, `targetMatches`). -/
def pltStubInstr (l : Label) : Instr :=
  .regular .W64 .W64 (.jmp (.mem
    { base := some .rip, idx := none, disp := .sub (.label (gotLabel l)) .after_current_instruction }))

/-- The procedure linkage table stub of `l` at `vaddr`: its label `l@PLT` and `pltStubInstr l`, 6 bytes
(`FF 25 disp32`). -/
def pltStubSec (l : Label) (vaddr : Nat) : FlatSec Instr ConstExpr :=
  x64CodeFlatSec vaddr [.label (l ++ "@PLT"), .instr (pltStubInstr l)] [6]

/-- The CALLABLE labels: those a call or jump may target as a function: the ingested functions' entries and
the external labels (the runtime's symbols and the external callees included). Assembler-local labels inside
a function are not callable. -/
def proverCallables : List Label := proverFunctions.map (·.1) ++ proverLinkedExtLabels

/-- Directive `k` of `flattenProg _ secs` lies in the original section `t` of `secs` (the inter-section
fillers lie in none). -/
def InFlatSec (secs : List (FlatSec Instr ConstExpr)) (t k : Nat) : Prop :=
  ∃ sec, secs[t]? = some sec ∧ flatOffsetOf secs t ≤ k ∧ k < flatOffsetOf secs t + sec.prog.length

/-- **The stop entries are apart** in the host built from the sorted sections `secs`:
- no CALLABLE label other than a stop entry is at a stop entry's address, whatever its section (so no
  function, runtime symbol or external callee is a spurious stop, a same-section alias included);
- every directive at a stop entry's address, other than a stop entry's label, lies in that entry's own
  original section (so no other section's code or label is there, a trailing stop label followed by the
  next section included; the entry's own local labels are allowed).
`raw_vec::handle_error` stays apart from the other stops, which `AtAllocFailure`'s RDI guard needs: from the
ingested ones by `LinkedElfTheorems`' (S), from the others by the second clause, whose own section `handle_error`'s
is not (`stops_of_instance`, `ProverAsm/LinkedX64.lean`). Declarative; its efficient evidence
(`ProverAsm.Linked.stopsApartB`, untrusted) and that evidence's soundness lemma live outside the statement. -/
def StopsApart [Host] (secs : List (FlatSec Instr ConstExpr)) : Prop :=
  (∀ l ∈ proverCallables, l ∉ proverStops → ∀ s ∈ proverStops, Kraken.label! l ≠ Kraken.label! s) ∧
  ∀ s ∈ proverStops, ∀ j, Host.prog[j]? = some (.label s) → ∀ k, Host.addrOf k = Host.addrOf j →
    (∀ l, Host.prog[k]? = some (.label l) → l ∉ proverStops) →
    ∀ t, InFlatSec secs t k → InFlatSec secs t j

/-- **The concrete instantiation obligation**: `X` is an instance of the actual linked process of `elfBytes`
at the accepted layout `lay`, judged against that same ELF and layout. Each of `proverLinkedExtLabels`
(every external reference, the stop entries and the labels that appear only in premises included) is
either CHECKED (defined by `lay`'s sections, at the ELF's address) or an EXTENSION label of `X`, bound by
its class:
- the ELF defines it (`x64ExtTargets elfBytes l`, lane A: its one `.symtab` address, link-time coordinates, so
  the one load bias of the PIE moves it with the checked sections): `X` puts it exactly there, below `2^63` (no
  truncation by `Int64.ofNat`), and the checked edges to it are verified (`x64ExtEdgesOk`: call, jump and
  conditional-jump targets; RIP-relative data operands remain an unverified class);
- the ELF does not define it: a loader-bound symbol (`proverLoaderSyms`), the GOT slot label of one of
  `proverGotSyms`, a runtime symbol, or a model-only label. A loader-bound symbol is at the MODEL address of
  its LOADED address under the one bias, or at `0` where it is missing (`boundWord bias (loaded l)`), by the TRUST
  ASSUMPTION stated at
  `LoaderImage` (the loader binds as stated); each slot label `gotLabel l` of `proverGotSyms` is at the
  slot the loader fills in the same image (`x64LoaderSlot elfBytes l`), which is the layout's slot that the
  code reads (`lay.lookupGot l`, as `x64GotEvidenceOk` checks). Each of `setupLoaderSyms` is at its loader slot
  too; the layout has no slot for it until the code that reads it is ingested.
- `_Unwind_Resume`: the CALL target of the 293 landing pads' `callq _Unwind_Resume@PLT` is the checked
  procedure linkage table stub (`x64PltStub elfBytes "_Unwind_Resume"`, lane A's PLT check: the one
  `jmpq *disp32(%rip)` in executable bytes whose slot is exactly `x64LoaderSlot elfBytes "_Unwind_Resume"`;
  the decoder checks each of the 293 call targets against it, `pltSyms`). The stub is a check, not a
  section of `lay`: `X` places EXACTLY that stub there (`pltStubSec`: the decoded `jmpq *disp(%rip)`, 6
  bytes, its displacement resolved to `gotLabel "_Unwind_Resume"`, which `X` puts at the SAME checked slot
  `x64LoaderSlot elfBytes "_Unwind_Resume"`), at a PC distinct from the stop's; the STOP target
  is the resolved function, `label! "_Unwind_Resume"`, the loader's binding; one step through that exact
  slot joins them, not a blanket `allowExt`: the direct step from the stub, and with it
  `PltJmp "_Unwind_Resume"`, is DERIVED in untrusted proof (OWED: `pltJmp_of_instance`), not assumed.
The GOT symbols (34, `proverGotSyms`): the twelve of `runtimeSyms` (contracts trusted, `RuntimeOk`;
`__cxa_thread_atexit_impl`'s slot read by the `Register` cut, `cmpq $0` and `jmpq *`) and `proverGotStdSyms`
(twenty-two, behaviour UNVERIFIED). Two counts, kept apart: the INGESTED GOT reads, through the slots of
`proverGotSyms` (checked by `extGotSyms`, their content the loader row): on the F2 line, with 27 of them, 2975
GOT-indirect instructions in DecoderExt3's census of the 653 functions, plus the `Register` cut's two; the census on the 654-function
layout is OWED; versus the loader slots the CONTRACTS need, those of `GotSlots` over the 13 `runtimeSyms`
(twelve in `proverGotSyms`, and `__tls_get_addr`, model-only). The other instructions of the ingested code that name an `allowExt` label
(2455 on the link c6576248…) are all `lea` address constants: the 83 of named functions (function pointers,
`externFunction`) are VERIFIED with their exact effective addresses against `.symtab` (lane A's held check,
d25dd7a379); the 2372 of assembler locals (2265 `externPanic`, 107 `externUnstated`) stay OPEN and
UNVERIFIED, classified by use, one use each: 1892 traced to a panic entry's argument register, 68 to a stack
store, and 412 that live past the straight line (at a jump 247, a label 153, a conditional jump 11, an
indirect call 1) are NOT traced. No load, store, immediate or jump table names one. PRESERVED to the point of use: in the real process by the trust assumption;
in the model, that no store of either run writes a loader slot is OWED with the proof of consumption.
The stop entries are apart (`StopsApart` over the union's sorted sections: no non-stop callable at a stop
address, and every other directive there in the stop's own section). The statement does not take it as a premise: it is what a
non-vacuity witness and the correspondence claim must meet. MISSING: its proof of consumption (that an `X`
meeting it, with an entry state satisfying `LoaderImage` at either entry, satisfies `LinkedElfTheorems`'
premises there). `LoaderImage` alone does NOT give `GotSlots` (over the 13 `runtimeSyms`): it gives the
twelve slots' words of `runtimeSyms ∩ proverGotSyms` (with `gotAddr l = x64LoaderSlot` from this instance and
`lay`) and their `NoWrap` (from `LoaderBounds`). The REMAINING premises, by name: the slots' pairwise
apartness (OWED from the checked layout, 8-aligned distinct starts in `lay`'s GOT sections, or an explicit
range separation; NOT from unique relocation starts); the word of `__tls_get_addr`'s slot (model-only: `ProverAsm.Runtime.LoaderTls`); `GotSlots`' runtime non-ownership of every slot byte
(`¬ σ.own`, from the runtime's invariant `rt.Inv` / `RuntimeOk`'s state at entry); its live-block separation
(`∀ b ∈ σ.live, GotApart b.1 b.2`, with `LiveApart`); and `RtPre`'s `GotOffStack` (the entry stack off the
slots: `StackOk` with the image's apartness). and the coverage lemma that every label the ingested code references
is checked or in `proverExtern` (from `x64ExtEdgesOk` and the decoder's `allowExt` rule). `x64PltStub` is
lane A's held PLT check (DecoderExt3, 84da29c413). -/
def LinkedRuntimeInstance (elfBytes : ByteArray) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) (bias : Nat)
    (loaded : Label → Option Nat) : Prop :=
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  x64ExtEdgesOk proverX64ElfSpec elfBytes lay = true ∧
  x64GotEvidenceOk proverX64ElfSpec elfBytes lay = true ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ proverCheckedLabels lay ∨ l ∈ extensionLabels X) ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ extensionLabels X → ∀ a,
    x64ExtTargets elfBytes l = some a →
      a < 2 ^ 63 ∧ Kraken.Labels.label? l = some (Int64.ofNat a)) ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ extensionLabels X →
    x64ExtTargets elfBytes l = none →
      l ∈ proverLoaderSyms ∨ l ∈ proverPltLabels ∨ l ∈ ProverAsm.Runtime.runtimeSyms ∨
        l ∈ proverModelOnlyLabels) ∧
  LoaderBounds elfBytes bias loaded ∧
  (∀ l ∈ proverLoaderSyms, Kraken.Labels.label? l = some (Int64.ofNat (boundWord bias (loaded l)))) ∧
  (∀ l ∈ proverGotSyms, ∃ s, x64LoaderSlot elfBytes l = some s ∧ lay.lookupGot l = some s ∧
    Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s)) ∧
  (∀ l ∈ setupLoaderSyms, ∃ s, x64LoaderSlot elfBytes l = some s ∧
    Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s)) ∧
  (∃ p s, x64PltStub elfBytes "_Unwind_Resume" = some p ∧
    x64LoaderSlot elfBytes "_Unwind_Resume" = some s ∧
    pltStubSec "_Unwind_Resume" p ∈ X ∧
    Kraken.Labels.label? (gotLabel "_Unwind_Resume") = some (Int64.ofNat s) ∧
    Int64.ofNat p ≠ Kraken.label! "_Unwind_Resume") ∧
  StopsApart (lay.sortedSectionsExt proverX64ElfSpec X)

/-! ## The thread-local layout of the linked ELF (decision 20 piece 5; F2 (b), HELD)

The pinned assembly reaches its thread-locals local-dynamically (`leaq S@TLSLD(%rip), %rdi; callq
__tls_get_addr@PLT`, then `S@DTPOFF(%rax)`); the linker of an executable relaxes each access to the
local-exec form (`mov %fs:0, %rax` and padding, then the thread-pointer offset in the displacement). On
the linked host the `@DTPOFF` labels are therefore the thread-locals' THREAD-POINTER offsets, which are
negative: `LinkedTlsLayout` ties each to the ELF's own TLS segment and symbol (lane A's
`x64TlsSegment` / `x64TlsSymValue`, held on `a-tlsdtpoff-held`, which also checks every relaxed site's
displacement against the same value). Every comparison is in `Int`; only the final `Int64.ofInt` takes
it modulo `2 ^ 64`.

LOADER TRUST (stated, not verified): the loader of the executable sets the thread pointer `TP` (the
`%fs` base) of every thread so that `%fs:0` holds `TP` itself (the thread control block's self pointer)
and the thread's TLS block ends at `TP` (x86-64 variant II): the thread-local whose module-relative
value is `v` is at `TP + x64TlsTpoff v p_memsz p_align`. No claim is made for a shared object or for any
other TLS layout (lane A's check rejects a segment it does not support: a `p_align` that is not a power
of two, a size that overflows).

SIMULATION OBLIGATION (OPEN): equal addresses do not make the relaxed pair equivalent to the modelled
one. The model runs `leaq …@TLSLD; callq __tls_get_addr@PLT`: the call pushes a return address below
RSP, the callee may clobber the caller-saved registers and the flags, and returns RAX = the block's
base; the process runs `mov %fs:0, %rax` and padding: nothing pushed, nothing else clobbered, RAX = `TP`.
`TlsAccessSpec` states only what both satisfy (RAX plus every `@DTPOFF` operand is the thread-local's
address, RSP and the direction flag kept, memory changed only on the scratch stack and the runtime's,
the hole kept), so the end statement needs either (a) a simulation lemma, the relaxed pair at each site
meeting `TlsAccessSpec` on the linked host with `TP` for the block's base (`relaxedTls_meets_spec`,
owed: lane A's decoded relaxed pair and the `%fs` read's semantics), together with the fact that the
compiled code treats the caller-saved registers, the flags and the slot below RSP as dead after the
call, or (b) an explicit trusted row (`RelaxedTlsEquivalence` in `TCB-runtime.md`). Until one of them
lands, the linked claim for the thread-local accesses is NOT ESTABLISHED. -/

/-- `SCRATCH`'s offset from the block's base `tb` on the linked host (`tb` the thread pointer): its
thread-pointer offset modulo `2 ^ 64`, the `Nat` that `scratchCell tb off = tb + BitVec.ofNat 64 off`
adds. The end composition takes `RuntimeOk`'s `off` and the X64 fields' `scratchOff` to be this value
(the OFF TIE, owed); every use of `off` in the statements adds it modulo `2 ^ 64` (`scratchCell`). The
`SCRATCH` names are lane A's, ONE definition: `ProverAsm.Runtime.scratchLabel`, `scratchTlsIndexLabel`,
`scratchDtpoffLabel` (`Statement/Runtime/Pool.lean`, on a-nttlin; this line type-checks after that merge).
The assembly side's lookup stays the abstract total `label!` (`unresolvedLabel` for an unresolved name);
the linked side's resolution is PROVED from `LinkedTlsLayout` (`scratch_label_of_layout`). -/
def linkedScratchOff (elfBytes : ByteArray) : Option Nat := do
  let (_, memsz, al) ← x64TlsSegment elfBytes
  let v ← x64TlsSymValue elfBytes ProverAsm.Runtime.scratchLabel
  pure ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat


end ProverAsm.Statement.X64

end
