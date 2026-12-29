module

public import ProverAsm.Runtime.X64.Hrk.Contract
public import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public import Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.X64.BinaryBridge
public import Elf.X64.Linear
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall

/-!
# A host for `hashmap_random_keys`' return

`host`: the pinned function and its five callees, and five functions in the place of the C library's that do not fail:
each puts its result in RAX and returns. `getrandom`, `syscall` and `read` return the count asked, `open64` returns `3`,
`__errno_location` the address `errW`. They write no byte, so the "random" words are the buffer's zeros: the witness is of
the contract's shape, and no supplier of a premise.
-/

namespace ProverAsm.Runtime.Hrk.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

@[expose] public section

/-- `errno`'s address. -/
def errW : Nat := 0x9000

/-- A function that puts `src` in RAX and returns. -/
def libFn (l : Label) (src : Operand .W64) : Program :=
  [.label l, .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) src)), .instr (.regular .W64 .W64 .ret)]

def errnoFn : Program := libFn "__errno_location" (.imm (.int64 (Int64.ofNat errW)))
def getrandomFn : Program := libFn "getrandom" (.regOrMem (.reg (.low .rsi .W64)))
def syscallFn : Program := libFn "syscall" (.regOrMem (.reg (.low .rdx .W64)))
def readFn : Program := libFn "read" (.regOrMem (.reg (.low .rdx .W64)))
def openFn : Program := libFn "open64" (.imm (.int64 3))

/-- The runtime's other functions: labels only, as no run here calls them. -/
def restSyms : List Label := runtimeSyms.filter (· ≠ "syscall")

/-- The functions and the sections' labels. -/
def spec : X64ElfSpec where
  codeFns := [("__errno_location", errnoFn), ("getrandom", getrandomFn), ("syscall", syscallFn), ("read", readFn),
    ("open64", openFn), (hashmapRandomKeysLabel, ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code),
    ("once_lock", ProverX64V3Clmul.Isa.ErrorError.code), (hrkDeviceClosure, ProverX64V3Clmul.Runtime.DeviceInit.code),
    ("open_c", ProverX64V3Clmul.Runtime.FileOpenC.code), (hrkIsInterrupted, ProverX64V3Clmul.Runtime.IsInterrupted.code),
    ("once_call", ProverX64V3Clmul.Isa.OnceCall.code)]
  rodataSecs := [(hrkDevice, []), (hrkAvail, []), (hrkInsecure, []), (hrkOsFunctions, []), (hrkPathError, []),
    (hrkOsTable, []), (hrkDeviceVtable, []), (".LJTI1119_0", []), (".LJTI1119_1", []), (".LCPI1124_0", [])] ++
      restSyms.map (·, [])
  gotSyms := []
  hiddenSyms := []

/-- The symbols with a GOT slot. -/
def slotSyms : List Label := runtimeSyms ++ ["__errno_location", "read", "getrandom", "open64"]

/-- The addresses: every instruction 4 bytes, the functions at multiples of `0x100000`. -/
def lay : X64ElfLayout where
  codeAddrs := (List.range 11).map fun i ↦ 0x100000 * (i + 1)
  instrSizes := spec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := [0x8000, 0x8010, 0x8018, 0x8020, 0x8030, 0x8040, 0x8080, 0x8100, 0x8200, 0x8300] ++
    (List.range 12).map fun i ↦ 0x7000 + 0x10 * i
  gotAddrs := slotSyms.zipIdx.map fun (l, j) ↦ (l, 0xA000 + 8 * j)

end

public section

theorem lay_structuralOk : lay.structuralOk spec = true := by
  apply structuralOk_of_linear <;> decide +kernel

/-- **The host.** -/
@[expose, instance_reducible] def host : Host := mkX64Host spec lay lay_structuralOk

end

end ProverAsm.Runtime.Hrk.Witness
