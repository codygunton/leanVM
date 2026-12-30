module

public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The callees of `hashmap_random_keys`: the walks

- `Init`: `OnceLock<File>::initialize` for `getrandom::DEVICE`, from the word `3`. Regions: `0` the frame (64 bytes
  below the entry's RSP and the return address), `1` `DEVICE`.
- `Dev`: the closure `Once::call` runs. Regions: `0` the frame (464 bytes and the return address), `1` the 32 bytes of
  the initializer's frame it reads and writes (its two captures, the reference to them, the error's slot), `2` the
  descriptor in `DEVICE`, `3` the `OnceState`'s word, `4` (read only) the constant of its `vpshufb`. The executor has no
  rule for `vpmovzxbw` (directive `26`) and `vpacksswb` (`34`): the walks stop there and start again after.
- `Open`: `File::open_c` with the options the closure passes (read only, mode `438`). Regions: `0` the frame (80 bytes
  and the return address), `1` the result, `2` `OS_FUNCTIONS`; read only, `3` the options, `4` and `5` the GOT slots of
  `open64` and `__errno_location`, `6` the OS-error table, `7` the thread's `errno`.
- `Intr`: `is_interrupted`, `errno = EINTR`.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

namespace Init

open ProverX64V3Clmul.Isa.ErrorError

@[expose] public section

/-- The entry, `DEVICE`'s word `3`. -/
def entryS : SState := (init [72, 8] [(.rsp, .ptr 0 64)] [(hrkDevice, 1)]).withKnownBytes 1 0 4 (.lit 3)

/-- After `Once::call`. -/
def backS : SState := init [72] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)]

sym_walk wEntry := run code jumpTargets [] 0 entryS
sym_walk wBack := run code jumpTargets [] 26 backS

end

end Init

namespace Dev

open ProverX64V3Clmul.Runtime.DeviceInit

@[expose] public section

/-- The entry: RDI the reference to the captures, RSI the `OnceState`. -/
def entryS : SState :=
  { init [472, 32, 4, 4, 16] [(.rsp, .ptr 0 464), (.rdi, .ptr 1 16), (.rsi, .ptr 3 0)] [(".LCPI1124_0", 4)] with
    known := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 1 24⟩, ⟨1, 16, 8, .ptr 1 0⟩], roRegions := [4] }

/-- Vector register `r` as the machine has it. -/
def vatom (r : RegMm) : RegMm × List Sym := (r, (List.range 8).map (.vreg r))

/-- The body: RBX the `OnceState`, R14 the error's slot (null), R15 the descriptor's address, `vs` the lanes of the
vector registers. -/
def bodyS (vs : List (RegMm × List Sym)) : SState :=
  { init [472, 32, 4, 4, 16]
      [(.rsp, .ptr 0 8), (.rbp, .ptr 0 456), (.rbx, .ptr 3 0), (.r14, .ptr 1 24), (.r15, .ptr 2 0)]
      [(".LCPI1124_0", 4)] with
    known := [⟨1, 24, 8, .lit 0⟩], roRegions := [4], vregs := vs }

/-- A word of all ones. -/
def ones : Nat := 18446744073709551615

/-- A word of 16-bit parts `0x00ff`, the bytes of `ones` widened; of parts `0x8000`, their low bits shifted up; and of
bytes `0x80`, those parts packed. -/
def ffs : Nat := 0x00ff00ff00ff00ff
def tops : Nat := 0x8000800080008000
def signs : Nat := 0x8080808080808080

/-- Register `r` with the words `a` and `b`. -/
def vlit (r : RegMm) (a b : Nat) : RegMm × List Sym := (r, [.lit a, .lit b])

/-- The words of `.LCPI1124_0`. -/
def maskW : List Write := [⟨4, 0, 8, .lit 0⟩, ⟨4, 8, 8, .lit 0x0003000200010000⟩]

/-- What `vpcmpeqb` gives for the path's second word: its first four bytes are not zero, the others can be anything. -/
def masks : List Nat := (List.range 16).map fun n ↦
  (List.range 4).foldl (fun a i ↦ if n.testBit i then a + 255 * 2 ^ (32 + 8 * i) else a) 0

/-- After that comparison. -/
def maskS (v : Nat) : SState :=
  { bodyS [vlit .mm0 0 ones, vlit .mm1 v ones, vlit .mm2 ones ones, vlit .mm3 ffs ffs] with
    known := maskW ++ (bodyS []).known }

/-- From there the test's word is `tops`, the body's registers and the memory kept. -/
def maskOk (v : Nat) : Bool := match run code jumpTargets [] 29 (maskS v) with
  | some [lf] => decide (lf.stop = .stuck 34) && decide (lf.S.mem = []) &&
      decide (lf.S.vreg .mm0 = some [.lit tops, .lit tops]) &&
      [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15].all fun r ↦ decide (lf.S.reg r = (maskS v).reg r)
  | _ => false

/-- After `open_c`, its result's tag `t` (`416` in the frame). -/
def openS (t : Nat) : SState := (bodyS []).withKnownBytes 0 416 4 (.lit t)

sym_walk wEntry := run code jumpTargets [] 0 entryS
sym_walk w27 := run code jumpTargets [29] 27 (bodyS [vlit .mm0 0 ones, vlit .mm1 0 0, vlit .mm2 ones ones, vlit .mm3 ffs ffs])
sym_walk w29 := run code jumpTargets [] 29 (bodyS [vlit .mm0 0 ones, vatom .mm1, vlit .mm2 ones ones, vlit .mm3 ffs ffs])
sym_walk w35 := run code jumpTargets [] 35 (bodyS [vatom .mm0])
sym_walk w45a := run code jumpTargets [] 45 (openS 0)
sym_walk w45b := run code jumpTargets [] 45 (openS 1)

theorem maskOk_all : ∀ v ∈ masks, maskOk v = true := by decide +kernel

end

end Dev

namespace Open

open ProverX64V3Clmul.Runtime.FileOpenC

@[expose] public section

def labs : List (Label × Nat) :=
  [(hrkOsFunctions, 2), (gotLabel "open64", 4), (gotLabel "__errno_location", 5), (hrkOsTable, 6)]

/-- The options and the read-only words. -/
def words : List Write :=
  [⟨3, 0, 4, .lit 0⟩, ⟨3, 4, 4, .lit 438⟩, ⟨3, 8, 1, .lit 1⟩, ⟨3, 9, 1, .lit 0⟩, ⟨3, 10, 1, .lit 0⟩, ⟨3, 11, 1, .lit 0⟩,
    ⟨3, 12, 1, .lit 0⟩, ⟨3, 13, 1, .lit 0⟩, ⟨4, 0, 8, .label "open64"⟩, ⟨5, 0, 8, .label "__errno_location"⟩,
    ⟨6, 16, 8, .label hrkIsInterrupted⟩]

/-- A cut's state: `n` regions for `errno`. -/
def cut (n : Nat) (regs : List (Reg64 × Sym)) (kn : List Write) : SState :=
  { init ([88, 16, 8, 16, 8, 8, 24] ++ List.replicate n 4) regs labs with
    known := kn ++ words, roRegions := List.range' 3 (4 + n) }

/-- The loop's registers: RBX `open64`, R12 the mode, R14 the OS-error table, R15 the flags. -/
def body : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .label "open64"), (.r12, .lit 438), (.r14, .ptr 6 0),
    (.r15, .lit 524288)]

/-- The frame's words the loop reads: the path and the result's address. -/
def frame : List Write := [⟨0, 24, 8, .ptr 1 0⟩]

sym_walk wEntry := run code jumpTargets [89] 0 (cut 0 [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0), (.rdx, .ptr 3 0)] [])
sym_walk w89 := run code jumpTargets [] 89 (cut 0 body frame)
sym_walk w95 := run code jumpTargets [] 95 (cut 0 body frame)
sym_walk w98 := run code jumpTargets [102] 98 (cut 1 (body ++ [(.rax, .ptr 7 0)]) frame)
sym_walk w102 := run code jumpTargets [] 102 (cut 0 body (⟨2, 0, 8, .ptr 6 0⟩ :: frame))
sym_walk w106 := run code jumpTargets [89] 106 (cut 0 body frame)

end

end Open

namespace Intr

open ProverX64V3Clmul.Runtime.IsInterrupted

@[expose] public section

sym_walk wEntry := run code jumpTargets [] 0 (init [8] [(.rsp, .ptr 0 0)])

end

end Intr

end ProverAsm.Runtime.Hrk
