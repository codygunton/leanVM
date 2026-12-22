module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec

/-!
# The outputs' drop (x86-64): the cuts and walks

`drop_glue::<Vec<Option<Out>>>` (`ExecuteRunVec`, 35 instructions): for each output `i` of the
`Vec` at RDI whose first word is not `-1` (`Some`), `drop_glue::<Out>` (`ExecuteRunVec2`) of it;
then, if the `Vec`'s capacity is not `0`, a tail call of `free` on its buffer, else `ret`.

Region 0 is the frame (four pushes, a slot and the drop's return slot, 48 bytes below the entry's
RSP, and the return address),
region 1 the `Vec`'s 24 bytes (RDI), region 2 `free`'s GOT slot. The loop's cut (`loop`, directive
18) reads output `i`'s first word through a window (region 3, ghost 33, 8 bytes); the cut after
the drop's call (`after`, 23) has none. Ghosts: 31 the buffer, 32 the outputs left, 33 output `i`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Outs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteRunVec

@[expose] public section

/-- The frame below the entry's RSP: four pushes, a slot, and the return slot of the drop's call. -/
abbrev frameSize : Nat := 48

/-- The entry: the frame, the `Vec` (RDI), `free`'s GOT slot; all but the frame read-only. -/
def entry : Cut2 := Cut2.entryGot frameSize [(Reg64.rdi.idx, 24)] ["free"] 0

/-- The pushed callee-saved registers and the return address. -/
def frameWords : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var Reg64.r15.idx⟩, ⟨0, 32, 8, .var Reg64.r14.idx⟩,
    ⟨0, 24, 8, .var Reg64.r12.idx⟩, ⟨0, 16, 8, .var Reg64.rbx.idx⟩]

/-- The words every cut knows: the frame's, `free`'s slot. -/
def words : List Write := frameWords ++ gotWords 1 ["free"]

/-- The regions past the frame: the `Vec`, `free`'s slot. -/
def baseRs : List (Nat × Nat) := [(17, frameSize + 8), (Reg64.rdi.idx, 24), (18, 8)]

/-- The registers in the loop: the `Vec` (R14), the buffer (RBX, ghost 31), the outputs left
(R12, ghost 32), output `i` (R15, ghost 33), and the caller's RBP and R13. -/
def regs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .var 31), (.r12, .var 32), (.r15, .var 33),
    (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)]

/-- `.LBB500_2`: output `i`'s first word through a window (region 3). -/
def loop : Cut2 where
  i := 18
  rs := baseRs ++ [(33, 8)]
  regs := regs
  words := words
  aliases := [(.var 33, 3, 0)]
  labels := [(gotLabel "free", 2)]
  ro := [1, 2, 3]
  dirty := [(0, 0, frameSize)]
  ret := 23

/-- After `drop_glue::<Out>`'s call. -/
def after : Cut2 where
  i := 23
  rs := baseRs
  regs := regs
  words := words
  labels := [(gotLabel "free", 2)]
  ro := [1, 2]
  dirty := [(0, 0, frameSize)]

/-- The cuts. -/
def cuts : List Nat := [18, 23]

end

end ProverX64V3Clmul.Execute.SegRun.Outs
