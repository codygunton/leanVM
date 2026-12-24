module

public import Bridge.ProverAsm.StatementX64.Prove
public import Bridge.ProverAsm.StatementX64.Rodata
public import Bridge.Elf.X64.BinaryBridge

/-!
# Linked-ELF statement for the x86-64 prover pin

`proverX64ElfSpec`: the pinned prover's ingested functions (`proverFunctions`), the read-only tables
the contracts state (`proverRodata`), the relocated read-only tables, the contracts' vtables and the
ingested functions' jump tables among them (`proverRelro`), the writable statics the ingested code
names (`proverData`), no GOT slot checked against a symbol (the runtime's slots are `RuntimeOk`'s
hypotheses), the labels the ingested code, the relocated tables and the statics name outside them
unresolved
(`proverExtern`), each direct call, jump and conditional jump of the ingested code to one of these
labels checked to reach the address of the symbol of that name that the ELF's `.symtab` defines
(`checkExtTargets`), the GOT slots the ingested code reads each the one the loader fills with its
symbol (`extGotSyms`), and each call of `_Unwind_Resume@PLT` checked to reach the stub that jumps
through `_Unwind_Resume`'s loader-filled slot (`pltSyms`). `LinkedElfTheorems`: for every raw ELF64
file that `verifyX64Elf` accepts against it, the `Host` that `mkX64Host` builds puts each table's
label at its address in the layout, and the
end statements hold there with their placement hypothesis discharged.
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement

/-- The C library's functions that the ingested code reads through a GOT slot (`sym@GOTPCREL`), each
bound by the dynamic loader: the runtime's (`runtimeSyms` but `__cxa_thread_atexit_impl`, which no
ingested instruction reads, and `__tls_get_addr`, whose relaxed calls read no slot), then those that
the standard library's ingested functions call. -/
def proverGotSyms : List Label :=
  ["malloc", "calloc", "realloc", "posix_memalign", "free", "memcpy", "memmove", "memset", "bcmp",
    "syscall", "log10",
    "__errno_location", "close", "dlsym", "getpid", "getrandom", "pthread_attr_destroy",
    "pthread_attr_init", "pthread_attr_setstacksize", "pthread_create", "pthread_detach",
    "pthread_setspecific", "read", "sched_getaffinity", "sysconf", "write"]

/-- Binary ELF64 specification of the x86-64 prover pin. -/
def proverX64ElfSpec : X64ElfSpec where
  codeFns := proverFunctions
  rodataSecs := proverRodata
  gotSyms := []
  hiddenSyms := []
  allowExt := fun l ↦ proverExtern.contains l
  checkExtTargets := true
  extGotSyms := proverGotSyms
  pltSyms := ["_Unwind_Resume"]
  relroSecs := proverRelro
  dataSecs := proverData

/-- **The end statements on a linked ELF.** For any ELF64 byte array `elfBytes` and layout `lay` that
`verifyX64Elf` accepts against `proverX64ElfSpec`, the `Host` that `mkX64Host` builds from the
ingested functions and `lay` puts each table of `proverRodata` and of `proverRelro`, and each static
of `proverData`, at its address in `lay`, and `leanvm_prover_prove` and `leanvm_prover_execute` meet `ProveCorrect`'s and
`ExecuteCorrect`'s conclusions there.

Its proof uses only the structural part of acceptance (`verifyX64Elf_layout`), as
`VmAsm.Statement.BinaryX64.LinkedElfVerifyConfined`'s does: that the bytes of `elfBytes` decode to
these programs at these addresses, and the checks of the tables' bytes, are executable checks of
`verifyX64ElfBytes` (`check-linked-elf-prover-x64`) that no theorem uses. -/
def LinkedElfTheorems (stackSize : Nat) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ()),
    letI : Host := mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    (∀ j (hj : j < proverRodata.length),
      Kraken.label! proverRodata[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverRelro.length),
      Kraken.label! proverRelro[j].1 = Int64.ofNat (lay.relroAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverData.length),
      Kraken.label! proverData[j].1 = Int64.ofNat (lay.dataAddrs.getD j 0)) ∧
    ProveCorrectOn stackSize ∧ ExecuteCorrectOn stackSize

end ProverAsm.Statement.X64

end
