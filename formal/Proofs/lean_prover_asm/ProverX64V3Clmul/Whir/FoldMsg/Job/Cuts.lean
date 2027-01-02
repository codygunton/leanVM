module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Div
public import ProverAsm.Runtime.SlotJob
public import ProverAsm.Runtime.ClaimTls

/-!
# `fold_and_msg_lsb`'s claim closure: its cuts (x86-64)

The frame has `256` bytes below the return address: six pushed registers, `200` bytes, and the word that a call pushes. The regions: `0` the frame; `1` the job's environment, `2` the
slots' view, `3` the closure, `4` its pair, `5` the word with the environment of the chunks' closure, `6` the two outputs with their chunks' length; `7` the thread's number; `8` the
worker's slot.

The cuts: `entry`; `c14` `__tls_get_addr` returned; `c77` the head of a task; `cD`, `cQ` before and after the two divisions, on 64 bits or on 32; `c61` the chunks' closure returned; `c146` the
claim's end.

Ghosts: below `50` the claim's own: `20` to `24`, `26`, `27` the bases of the regions; `25` the chunks' environment, `30` the slots, `32` the workers, `33` the outputs' length, `34`, `35` the
outputs, `36` the thread's block, `38` the worker. `50` the task, `51` its elements, `52` its first output, `53` the next task; `60` to `71` the sums, `72` the slot's first word at the entry, `73`
later; `80` to `91` a task's sums; `95`, `96` a quotient and a remainder.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- The frame below the return address, with the word that a call pushes. -/
abbrev fsz : Nat := 256

def rsJ : List (Nat × Nat) := [(17, 264), (5, 16), (20, 24), (21, 24), (22, 16), (23, 8), (27, 48), (24, 8), (26, 104)]
def roJ : List Nat := [1, 2, 3, 4, 5, 6, 7]

/-- The regions that the claim reads, and its slot. -/
def rosJ : List (Nat × Nat) := [(5, 16), (20, 24), (21, 24), (22, 16), (23, 8), (27, 48), (24, 8)]
def wosJ : List (Nat × Nat) := [(26, 104)]

def savedW : List Write :=
  [⟨0, 256, 8, .var 16⟩, ⟨0, 248, 8, .var 7⟩, ⟨0, 240, 8, .var 15⟩, ⟨0, 232, 8, .var 14⟩, ⟨0, 224, 8, .var 13⟩, ⟨0, 216, 8, .var 12⟩, ⟨0, 208, 8, .var 1⟩]

/-- The words that the claim reads. -/
def chainW : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨2, 0, 8, .var 30⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .var 32⟩, ⟨3, 16, 8, .ptr 4 0⟩, ⟨4, 0, 8, .ptr 5 0⟩, ⟨4, 8, 8, .ptr 6 0⟩, ⟨5, 0, 8, .var 25⟩,
    ⟨6, 0, 8, .var 34⟩, ⟨6, 8, 8, .lit 2048⟩, ⟨6, 16, 8, .var 33⟩, ⟨6, 24, 8, .var 35⟩, ⟨6, 32, 8, .lit 2048⟩, ⟨6, 40, 8, .var 33⟩, ⟨7, 0, 8, .var 38⟩]

/-- The slot's words, the first `w`. -/
def slotW (w : Nat) : List Write := ⟨8, 0, 8, .var w⟩ :: (List.range 12).map fun i ↦ ⟨8, 8 + 8 * i, 8, .var (60 + i)⟩

/-- The frame. -/
def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 256)]
/-- The frame and the slot. -/
def dirtyS : List (Nat × Nat × Nat) := [(0, 0, 256), (8, 0, 104)]

/-- The worker's slot. -/
def slotA : Sym := .bin .add .W64 (.var 30) (.bin .shl .W64 (.var 38) (.lit 7))

/-- The frame's vector that the code stores by an aligned move. -/
def bdJ : List (Sym × Nat) := [alignFactAt 0 24 16]

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry fsz rsJ.tail [] (chainW ++ slotW 72) 14 roJ with born := [8] }

/-- **`__tls_get_addr` returned**: RAX the thread's block. -/
def c14 : Cut2 :=
  { i := 14, rs := rsJ, ro := roJ, labels := [], dirty := dirtyF, born := [8], bounds := bdJ
    aliases := [(.bin .add .W64 (.var 36) (.label workerIdDtpoffLabel), 7, 0), (slotA, 8, 0)]
    regs := [(.rsp, .ptr 0 8), (.rax, .var 36), (.rbx, .var 3), (.r12, .ptr 2 0), (.r14, .ptr 1 0), (.r15, .var 4)]
    words := savedW ++ (chainW ++ slotW 72) }

/-- A cut of the loop, with the registers `regs` and the words `ws`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 :=
  { i, rs := rsJ, ro := roJ, labels := [], dirty := dirtyS, born := [8], ret := 61, aliases := [(slotA, 8, 0)], bounds := bdJ
    regs := (.rsp, .ptr 0 8) :: regs, words := ws ++ (savedW ++ chainW) }

/-- The registers that the loop keeps. -/
def loopR : List (Reg64 × Sym) := [(.rbx, .var 3), (.r12, slotA), (.r13, .ptr 4 0), (.r15, .var 50), (.rbp, .var 71)]

def sumsV : List (RegMm × List Sym) :=
  [(.mm0, [.var 61, .var 62, .var 63, .var 64]), (.mm1, [.var 65, .var 66, .var 67, .var 68]), (.mm2, [.var 69, .var 70])]

/-- The slot's words that the loop reads. -/
def headW : List Write := [⟨8, 0, 8, .var 73⟩, ⟨8, 8, 8, .var 60⟩]

/-- **The head of task `var 50`.** -/
def c77 : Cut2 := { mk 77 loopR headW with vregs := sumsV }

/-- The registers of the first division, and of the second. -/
def divR (s : Bool) : List (Reg64 × Sym) :=
  (.r10, .ptr 6 0) :: (.rsi, .ptr 5 0) :: (if s then [(.r9, .lit 2048), (.rdi, .var 33), (.rcx, .var 52), (.r8, .var 51)] else [(.rcx, .lit 2048), (.r8, .var 33)]) ++ loopR

/-- The dividend, on 64 bits or on 32. -/
def divd (b : Bool) : Sym := if b then .un .trunc .W32 (.var 33) else .var 33

/-- **Before a division**: `s` the second one, `b` on 32 bits. -/
def cD (s b : Bool) : Cut2 :=
  { mk (if s then if b then 134 else 128 else if b then 109 else 90) ((.rax, divd b) :: (.rdx, .lit 0) :: divR s) headW with vregs := sumsV }

/-- **After it.** -/
def cQ (s b : Bool) : Cut2 :=
  { mk (if s then if b then 135 else 129 else if b then 110 else 91) ((.rax, .var 95) :: (.rdx, .var 96) :: divR s) headW with vregs := sumsV }

/-- The sums kept over the call, and the task's sums. -/
def keptW : List Write :=
  (List.range 4).map (fun i ↦ ⟨0, 72 + 8 * i, 8, .var (61 + i)⟩) ++ (List.range 4).map (fun i ↦ ⟨0, 40 + 8 * i, 8, .var (65 + i)⟩) ++ [⟨0, 24, 8, .var 69⟩, ⟨0, 32, 8, .var 70⟩]
def outW : List Write := (List.range 12).map fun i ↦ ⟨0, 112 + 8 * i, 8, .var (80 + i)⟩

/-- **The chunks' closure returned.** -/
def c61 : Cut2 := mk 61 [(.rbx, .var 3), (.r12, slotA), (.r13, .ptr 4 0), (.r14, .var 53), (.rbp, .var 71)] (headW ++ (keptW ++ outW))

/-- **The claim's end.** -/
def c146 : Cut2 := mk 146 [] (slotW 73)

def cuts : List Nat := [14, 61, 77, 90, 109, 128, 134, 146, 156, 160]

end

end ProverX64V3Clmul.Whir.FoldMsg.Job
