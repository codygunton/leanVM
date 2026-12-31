module

public import ProverX64V3Clmul.Runtime.RealRun.Mem
public import Elf.X64.HostExt
public import Bridge.Elf.X64.Spec.Mem
public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore

/-!
# A record of the pinned prover's run: its stops as Kraken's states, its layout as the host

The record's format is `scripts/realrun/FORMAT.md` (lane B's recorder). Here, its contents as Lean values, without the JSON
(`Load.lean` reads them):

- `Thread`, `Stop`, `Image`, `Rec`.
- `Stop.data`, `Stop.state`: the arriving thread's state as Kraken's `MachineData` and `MachineState`; its data memory is
  `toMem` of the stop's regions that can be read and are not executable (`Stop.dataRegions`).
- `Rec.spec`, `Rec.layout`: the pinned functions (`proverFunctions ++ proverFunctionsMore`) at the record's addresses
  (`base + vaddr`), with the directive sizes of `image.json`, the tables and the GOT slots. `Rec.host`: `mkX64HostExt` of
  them, when `structuralOkExt` passes. That the process runs this host's program is what the record says, not a proof.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

@[expose] public section

/-- A thread at a stop. `gpr` by name (`rax` … `r15`), `zmm` the 32 registers of 512 bits. -/
structure Thread where
  tid : Nat
  fsBase : Nat
  rip : Nat
  gpr : List (String × Nat)
  rflags : Nat
  zmm : Array Nat
  stackLo : Nat := 0
  stackHi : Nat := 0
  deriving Inhabited

/-- A recorded region with its permissions, before the data memory is chosen. -/
structure RegionInfo where
  start : Nat
  stop : Nat
  perms : String
  name : String
  deriving Inhabited

/-- **A stop**: where (`sym`, `off`, `directive`, the `nth` arrival, or the return of the call of the stop before), the
arriving thread `tid` at `pc`, all threads, the regions (with their bytes where they can be read), the live blocks if
traced. -/
structure Stop where
  sym : Option String := none
  off : Option Nat := none
  directive : Option Nat := none
  nth : Nat := 1
  ret : Bool := false
  tid : Nat
  pc : Nat
  threads : List Thread
  regions : List Region
  live : Option (List (Nat × Nat)) := none
  deriving Inhabited

/-- `image.json`: the pinned functions (in the order of `proverFunctions ++ proverFunctionsMore`) with their file
addresses and the sizes of their directives; the tables; the GOT slots; the other labels; the `@DTPOFF` operands. -/
structure Image where
  functions : List (String × Nat × List Nat)
  tables : List (String × Nat × List UInt8)
  objects : List (Nat × Nat × List (String × Nat)) := []
  got : List (String × Nat) := []
  labels : List (String × Nat) := []
  dtpoff : List (String × Nat) := []
  deriving Inhabited

/-- **A record**: one run's load address, imports (`sym`, the slot, `dlsym`'s address), and stops. -/
structure Rec where
  trace : String := ""
  base : Nat
  madeUp : Bool
  image : Image
  imports : List (String × Nat × Option Nat) := []
  stops : Array Stop
  missed : List String := []
  deriving Inhabited

/-- The pinned functions. -/
def pinned : List (String × Program) := proverFunctions ++ proverFunctionsMore

/-! ## A stop as Kraken's state -/

/-- A region is data memory: it can be read and is not executable. -/
def dataPerms (p : String) : Bool := p.startsWith "r" && !(p.drop 2).startsWith "x"

/-- The regions of the model's data memory. -/
def Stop.dataRegions (s : Stop) : List Region := s.regions.filter fun g ↦ dataPerms g.perms

/-- A register by name, `0` when absent. -/
def Thread.r (t : Thread) (n : String) : UInt64 := UInt64.ofNat ((t.gpr.lookup n).getD 0)

/-- The general registers. -/
def Thread.regs (t : Thread) : Reg64s where
  rax := t.r "rax"
  rbx := t.r "rbx"
  rcx := t.r "rcx"
  rdx := t.r "rdx"
  rsi := t.r "rsi"
  rdi := t.r "rdi"
  rsp := t.r "rsp"
  rbp := t.r "rbp"
  r8 := t.r "r8"
  r9 := t.r "r9"
  r10 := t.r "r10"
  r11 := t.r "r11"
  r12 := t.r "r12"
  r13 := t.r "r13"
  r14 := t.r "r14"
  r15 := t.r "r15"

/-- The 32 vector registers. -/
def Thread.zmms (t : Thread) : RegZmms :=
  let z := fun i ↦ BitVec.ofNat 512 (t.zmm.getD i 0)
  { zmm0 := z 0, zmm1 := z 1, zmm2 := z 2, zmm3 := z 3, zmm4 := z 4, zmm5 := z 5, zmm6 := z 6, zmm7 := z 7,
    zmm8 := z 8, zmm9 := z 9, zmm10 := z 10, zmm11 := z 11, zmm12 := z 12, zmm13 := z 13, zmm14 := z 14,
    zmm15 := z 15, zmm16 := z 16, zmm17 := z 17, zmm18 := z 18, zmm19 := z 19, zmm20 := z 20, zmm21 := z 21,
    zmm22 := z 22, zmm23 := z 23, zmm24 := z 24, zmm25 := z 25, zmm26 := z 26, zmm27 := z 27, zmm28 := z 28,
    zmm29 := z 29, zmm30 := z 30, zmm31 := z 31 }

/-- The arithmetic flags of RFLAGS. -/
def Thread.status (t : Thread) : StatusFlags :=
  .mk (t.rflags.testBit 0) (t.rflags.testBit 2) (t.rflags.testBit 4) (t.rflags.testBit 6) (t.rflags.testBit 7)
    (t.rflags.testBit 11)

/-- The thread's state over the data memory `rs`. -/
noncomputable def Thread.data (t : Thread) (rs : List Region) : MachineData where
  regs := t.regs
  zmms := t.zmms
  status := t.status
  df := t.rflags.testBit 10
  dmem := toMem rs

/-- The arriving thread. -/
def Stop.thread (s : Stop) : Thread := (s.threads.find? (·.tid == s.tid)).getD default

/-- **The model's data at the stop**: the arriving thread over the data memory. -/
noncomputable def Stop.data (s : Stop) : MachineData := s.thread.data s.dataRegions

/-- **The model's state at the stop.** -/
noncomputable def Stop.state (s : Stop) : MachineState := ⟨s.data, Int64.ofNat s.pc⟩

/-- A register of the arriving thread, without the memory: what the checks read. -/
def Stop.reg (s : Stop) (r : Reg64) : BitVec 64 := s.thread.regs.get64 r

/-- The direction flag of the arriving thread. -/
def Stop.df (s : Stop) : Bool := s.thread.rflags.testBit 10

end

public section

theorem Stop.reg_data (s : Stop) (r : Reg64) : NativeRustcX64.reg s.data r = s.reg r := rfl

theorem Stop.rsp_data (s : Stop) : rspOf s.data = s.reg .rsp := rfl

theorem Stop.df_data (s : Stop) : s.data.df = s.df := rfl

theorem Stop.dmem_data (s : Stop) : s.data.dmem = toMem s.dataRegions := rfl

end

@[expose] public section

/-! ## The layout as the host -/

/-- The functions of `image.json` that are pinned, by symbol, with their code, file address and sizes. -/
def Rec.fns (R : Rec) : List ((String × Program) × Nat × List Nat) :=
  R.image.functions.filterMap fun (sym, va, szs) ↦ (pinned.lookup sym).map fun F ↦ ((sym, F), va, szs)

/-- The specification: the pinned functions of the image, the tables' bytes as the image has them, no GOT symbol
checked. -/
def Rec.spec (R : Rec) : X64ElfSpec where
  codeFns := R.fns.map (·.1)
  rodataSecs := R.image.tables.map fun (l, _, bs) ↦ (l, bs)
  gotSyms := []
  hiddenSyms := []

/-- **The layout at the record's addresses.** -/
def Rec.layout (R : Rec) : X64ElfLayout where
  codeAddrs := R.fns.map fun (_, va, _) ↦ R.base + va
  instrSizes := R.fns.map fun (_, _, szs) ↦ szs
  rodataAddrs := R.image.tables.map fun (_, va, _) ↦ R.base + va
  gotAddrs := R.image.got.map fun (sym, va) ↦ (sym, R.base + va)

/-- The image's functions that are not pinned (they get no section). -/
def Rec.unknownFns (R : Rec) : List String :=
  (R.image.functions.filter fun (sym, _, _) ↦ (pinned.lookup sym).isNone).map (·.1)

/-- **The host of the record**, with no further section, when the layout passes `structuralOkExt`. -/
def Rec.host (R : Rec) : Option Host :=
  if h : R.layout.structuralOkExt R.spec [] = true then some (mkX64HostExt R.spec R.layout [] h) else none

end

end ProverX64V3Clmul.Runtime.RealRun
