module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Runtime.SlotJob
public import ProverAsm.Runtime.ClaimTls

/-!
# `round_msg_lsb`'s claim closure: its cuts (x86-64)

The frame has `400` bytes below the return address: six pushed registers, `344` bytes, and the word that a call pushes. The regions: `0` the frame; `1` the
job's environment, `2` the slots' view, `3` the run's word, `4` the closure, `5` the word with the length; `6` the thread's number; `7` the worker's slot.

The cuts: `entry`; `c14` `__tls_get_addr` returned; `c46`, `c80` the first task, the slot full or empty; `c69`, `c101`, `c151` `adjacent_dots` returned; `c126` a
later task; `c167` the claim's end.

Ghosts: below `50` the claim's own: `20` to `24`, `26` the bases of `2` to `7`; `27`, `28` the addresses of `f` and `b`, `30` that of the slots, `32` the
workers, `33` the length, `36` the thread's block, `38` the worker. `51` to `57` a later task's offsets; `60` to `71` the sums, `72` the slot's first word, `80` to `91` a
task's sums.
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- The frame below the return address, with the word that a call pushes. -/
abbrev fsz : Nat := 400

def rsJ : List (Nat × Nat) := [(17, 408), (5, 16), (20, 24), (21, 8), (22, 40), (23, 8), (24, 8), (26, 104)]
def roJ : List Nat := [1, 2, 3, 4, 5, 6]

def savedW : List Write :=
  [⟨0, 400, 8, .var 16⟩, ⟨0, 392, 8, .var 7⟩, ⟨0, 384, 8, .var 15⟩, ⟨0, 376, 8, .var 14⟩, ⟨0, 368, 8, .var 13⟩, ⟨0, 360, 8, .var 12⟩, ⟨0, 352, 8, .var 1⟩]

/-- The words that the claim reads. -/
def chainW : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨2, 0, 8, .var 30⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .var 32⟩, ⟨3, 0, 8, .ptr 4 0⟩, ⟨4, 0, 8, .ptr 5 0⟩,
    ⟨4, 8, 8, .var 27⟩, ⟨4, 16, 8, .var 33⟩, ⟨4, 24, 8, .var 28⟩, ⟨4, 32, 8, .var 33⟩, ⟨5, 0, 8, .var 33⟩, ⟨6, 0, 8, .var 38⟩]

/-- The slot's words at the claim's entry. -/
def slotW : List Write := ⟨7, 0, 8, .var 72⟩ :: (List.range 12).map fun i ↦ ⟨7, 8 + 8 * i, 8, .var (60 + i)⟩

/-- The frame. -/
def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 400)]
/-- The frame and the slot. -/
def dirtyS : List (Nat × Nat × Nat) := [(0, 0, 400), (7, 0, 104)]

/-- The worker's slot's offset. -/
def slotO : Sym := .bin .shl .W64 (.var 38) (.lit 7)
def slotA : Sym := .bin .add .W64 (.var 30) slotO

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry fsz rsJ.tail [] (chainW ++ slotW) 14 roJ with born := [7] }

/-- **`__tls_get_addr` returned**: RAX the thread's block. -/
def c14 : Cut2 :=
  { i := 14, rs := rsJ, ro := roJ, labels := [], dirty := dirtyF, born := [7]
    aliases := [(.bin .add .W64 (.var 36) (.label workerIdDtpoffLabel), 6, 0), (slotA, 7, 0)]
    regs := [(.rsp, .ptr 0 8), (.rax, .var 36), (.rbx, .ptr 2 0), (.r13, .var 3), (.r14, .ptr 1 0), (.r15, .var 4)]
    words := savedW ++ (chainW ++ slotW) }

/-- A cut past the slot's words. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  { i, rs := rsJ, ro := roJ, labels := [], dirty := dirtyF, born := [7], ret := i
    regs := (.rsp, .ptr 0 8) :: regs, words := ⟨0, 24, 8, .var 33⟩ :: ⟨0, 16, 8, .var 33⟩ :: savedW ++ chainW }

def sumsV : List (RegMm × List Sym) :=
  [(.mm0, [.var 60, .var 61, .var 62, .var 63]), (.mm1, [.var 64, .var 65, .var 66, .var 67]), (.mm2, [.var 68, .var 69, .var 70, .var 71])]

def first : List (Reg64 × Sym) :=
  [(.rax, .ptr 5 0), (.rbx, .var 30), (.rbp, .var 27), (.rdi, .bin .shl .W64 (.var 4) (.lit 11)), (.r12, slotO), (.r13, .var 28), (.r14, .var 3), (.r15, .var 4)]

/-- **The first task, the slot full**: the sums in the vectors. -/
def c46 : Cut2 := { mk 46 first with vregs := sumsV, ret := 69 }

/-- **The first task, the slot empty.** -/
def c80 : Cut2 := { mk 80 first with ret := 101 }

def after : List (Reg64 × Sym) := [(.rbx, .var 30), (.rbp, .var 27), (.r12, slotO), (.r13, .var 28), (.r14, .var 3), (.r15, .var 4)]

/-- The sums kept over a call. -/
def keptW : List Write :=
  [⟨0, 120, 8, .var 60⟩, ⟨0, 128, 8, .var 61⟩, ⟨0, 136, 8, .var 62⟩, ⟨0, 144, 8, .var 63⟩, ⟨0, 88, 8, .var 64⟩, ⟨0, 96, 8, .var 65⟩, ⟨0, 104, 8, .var 66⟩,
    ⟨0, 112, 8, .var 67⟩, ⟨0, 56, 8, .var 68⟩, ⟨0, 64, 8, .var 69⟩, ⟨0, 72, 8, .var 70⟩, ⟨0, 80, 8, .var 71⟩]

/-- A task's sums at the offset `o` of the frame. -/
def outW (o : Nat) : List Write := (List.range 12).map fun i ↦ ⟨0, o + 8 * i, 8, .var (80 + i)⟩

def addW (c : Cut2) (ws : List Write) : Cut2 := { c with words := ws ++ c.words }

def c69 : Cut2 := addW (mk 69 after) (⟨0, 32, 8, .var 33⟩ :: keptW ++ outW 160)
def c101 : Cut2 := addW (mk 101 after) (⟨0, 32, 8, .var 33⟩ :: outW 256)

/-- The words that the loop over the later tasks keeps. -/
def loopW : List Write := [⟨0, 32, 8, .var 33⟩, ⟨0, 40, 8, .var 30⟩, ⟨0, 48, 8, slotO⟩]

/-- **A later task.** -/
def c126 : Cut2 :=
  { addW (mk 126 [(.rdi, .var 52), (.r14, .var 51), (.rbx, .var 53), (.r13, .var 54), (.rbp, .var 55), (.r15, .var 56)]) loopW with vregs := sumsV, ret := 151 }

def c151 : Cut2 :=
  addW (mk 151 [(.r12, .var 57), (.r14, .var 51), (.rbx, .var 53), (.r13, .var 54), (.rbp, .var 55), (.r15, .var 56)]) (loopW ++ (keptW ++ outW 160))

/-- **The claim's end.** -/
def c167 : Cut2 := { mk 167 [(.rbx, .var 30), (.r12, slotO), (.rsi, .lit 1)] with vregs := sumsV, aliases := [(.bin .add .W64 slotO (.var 30), 7, 0)] }

def cuts : List Nat := [14, 46, 69, 80, 101, 126, 151, 167, 182, 187, 192]

end

end ProverX64V3Clmul.Whir.RoundMsg
