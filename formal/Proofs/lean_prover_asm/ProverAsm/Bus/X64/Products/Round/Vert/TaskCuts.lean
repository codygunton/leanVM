module

public import ProverAsm.Bus.X64.Products.Round.Vert.Cuts

/-!
# The vertical fold: the list of the tasks, its code

| template | directive | from there |
|---|---|---|
| `first` | 7429 | room for the first tasks is asked for |
| `firstGot` | 7500 | `__rust_alloc` returned; the first task is written |
| `turn u` | 7526 | the last task written is one of the tree `u` |
| `push` | 7559 | the next task: it is written, or the list grows first |
| `grown` | 7597 | `__rust_realloc` returned |
| `noGrow` | 9319 | it refused |
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The start.** Ghosts: 20 to 22 the numbers of the groups, 23 to 25 the buffers' addresses. -/
def first : Cut2 where
  i := 7429
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20), (.r13, .var 21), (.rbx, .var 22), (.r12, .var 23), (.rcx, .var 24), (.rax, .var 25), (.rsi, .lit 9223372036854775808)]
  words := []
  ret := 7500

/-- **The size of the first list** (7487). Ghosts: 21 its capacity, 22 the tasks left of the tree `0`, 23 its bytes, 24 the tasks of that tree. -/
def firstRoom : Cut2 where
  i := 7487
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 1152921504606846975), (.rdx, .var 24), (.r14, .var 21), (.r15, .var 23), (.rsi, .lit 9223372036854775808), (.rbx, .var 22), (.r13, .lit 0), (.r12, .lit 1)]
  words := []
  ret := 7500

/-- **The first list is allocated.** Ghosts: 20 the answer, 21 the capacity, 22 the tasks left of the tree `0`. Region 1 is the list's first task. -/
def firstGot : Cut2 where
  i := 7500
  rs := [(17, frameSize), (20, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r13, .lit 0), (.r12, .lit 1), (.rbx, .var 22), (.r14, .var 21)]
  words := []
  aliases := [(.var 20, 1, 0)]
  ret := 8897

/-- **Or it is not.** -/
def firstNil : Cut2 where
  i := 7500
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := [fw 128 (.lit 8)]
  ret := 8897

/-- The registers of the list. Ghosts: 20 its address, 21 its capacity, 22 its length, 23 where the next task goes, 24 the tasks that are left of the last task's tree, 25 the first group of its next one. -/
def listR : List (Reg64 × Sym) := [(.rax, .var 20), (.rdi, .var 20), (.r14, .var 21), (.r8, .var 22), (.r9, .var 23), (.rbx, .var 24), (.rdx, .var 25)]

/-- **The head of the loop**, where the last task is of the tree `u`. Ghosts: 26 to 28 the numbers of the groups, 29 and 30 the first tree's runs. -/
def turn (u : Nat) : Cut2 where
  i := 7526
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: (.r13, .lit u) :: (.r12, .lit (u + 1)) :: listR
  words := [fw 1416 (.var 26), fw 1424 (.var 27), fw 1432 (.var 28), fw 1240 (.var 29), fw 1248 (.var 30)]

/-- **The next task is known**: of the tree 26, the one after it 27. -/
def push : Cut2 where
  i := 7559
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: (.r13, .var 26) :: (.r12, .var 27) :: listR
  words := [fw 160 (.lit 1152921504606846975), fw 224 (.lit 9223372036854775800)]
  ret := 7597

/-- **The size of the grown list** (7580). Ghosts: 28 the capacity that is wanted, 29 the new one. -/
def ask : Cut2 where
  i := 7580
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 28), (.rbx, .var 29), (.rdi, .var 20), (.r14, .var 21), (.r8, .var 22), (.r9, .var 23), (.rdx, .var 25), (.rcx, .var 30)]
  words := [fw 160 (.lit 1152921504606846975), fw 224 (.lit 9223372036854775800), fw 40 (.var 24), fw 48 (.var 26), fw 96 (.var 27)]
  ret := 7597

/-- **The list has room.** Region 1 is the next task's place. -/
def store : Cut2 where
  i := 7520
  rs := [(17, frameSize), (28, 16)]
  regs := (.rsp, .ptr 0 8) :: (.r13, .var 26) :: (.r12, .var 27) :: listR
  words := []
  aliases := [(.bin .add .W64 (.var 20) (.var 23), 1, 8)]

/-- **The list has grown.** Ghosts: 20 the answer, 21 the new capacity. -/
def grown : Cut2 where
  i := 7597
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23)]
  words := [fw 40 (.var 24), fw 56 (.var 25), fw 48 (.var 26), fw 96 (.var 27)]

/-- **Or it has not.** -/
def noGrow : Cut2 where
  i := 9319
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 8907

/-! ## What the walks give -/

/-- The ranges of the frame that the work on the list writes, in its loop and in all. -/
def wrK : List (Nat × Nat) := [(40, 64), (96, 104), (128, 136), (160, 168), (224, 232), (648, 680)]
@[inherit_doc wrK] def wrC : List (Nat × Nat) := [(40, 64), (96, 104), (128, 136), (160, 168), (224, 232), (648, 680), (2312, 2336)]

/-- `(n + 31) / 32` of a number `n` that is not `0`, as the code computes it, with `m` for its low word. -/
def tasksUp (n m : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 n (.lit 5)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W32 m (.lit 31)) (.lit 1)) (.lit 1) (.lit 0))

def less1 (a : Sym) : Sym := .bin .sub .W64 a (.lit 1)

/-- `a + 1`, or the largest word if that is `0`. -/
def plus1 (a : Sym) : Sym := .ite (.cmp .eq .W64 (.bin .add .W64 a (.lit 1)) (.lit 0)) (.lit 18446744073709551615) (.bin .add .W64 a (.lit 1))

/-- `a` is over `b`, with the two tests that the code has. -/
def above (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- One of two tests holds: `a` is over `b`, or `c` over `d`. `x` and `y` are what the bytes are written into. -/
def eitherC (x a b y c d : Sym) : SBool := .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite (above a b) (.lit 1) (.lit 0))) (.bin .merge .W8 y (.ite (above c d) (.lit 1) (.lit 0)))) (.lit 0))

/-- The tasks of the first tree, and the capacity of the first list. -/
def cntS : Sym := plus1 (less1 (tasksUp (.var 20) (.var 20)))
@[inherit_doc cntS] def capS : Sym := .ite (.not (.cmp .ult .W64 cntS (.lit 5))) cntS (.lit 4)

def wFirst : List Want :=
  [{ dead := true, conds := [(zero (.var 20), true)] },
    { stop := some (.at 7487), conds := [(zero (.var 20), false)], wr := [(160, 168), (672, 680), (2312, 2336)], words := [(160, .lit 1152921504606846975), (2312, .var 23), (2320, .var 24), (2328, .var 25)]
      regs := [(.rbp, .reg .rbp), (.rax, .lit 1152921504606846975), (.rdx, cntS), (.r14, capS), (.r15, .bin .shl .W64 capS (.lit 4)), (.rsi, .lit 9223372036854775808), (.rbx, less1 (tasksUp (.var 20) (.var 20))), (.r13, .lit 0), (.r12, .lit 1)] }]

def firstC : SBool := eitherC (.lit 9223372036854775800) (.var 23) (.lit 9223372036854775800) (.lit 1152921504606846975) (.var 24) (.lit 1152921504606846975)

def wFirstRoom : List Want :=
  [{ dead := true, conds := [(firstC, true)] },
    { call := true, stop := some (.call "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc" 7500), conds := [(firstC, false)], wr := [(128, 136), (224, 232)], words := [(128, .lit 8), (224, .lit 9223372036854775800)]
      regs := [(.rbp, .reg .rbp), (.rdi, .var 23), (.rsi, .lit 8), (.r14, .var 21), (.rbx, .var 22), (.r13, .lit 0), (.r12, .lit 1)] }]

def wFirstGot : List Want :=
  [{ dead := true, conds := [(zero (.var 20), true)] },
    { stop := some (.at 7526), conds := [(zero (.var 20), false)], wrR := [(1, 0, 16)], wordsR := [(1, 0, .lit 0), (1, 8, .lit 0)]
      regs := [(.rbp, .reg .rbp), (.rax, .var 20), (.rdi, .var 20), (.r14, .var 21), (.r8, .lit 1), (.r9, .lit 24), (.rbx, .var 22), (.rdx, .lit 32), (.r13, .lit 0), (.r12, .lit 1)] }]

def errW (ret : Nat) : List Want := [{ call := true, stop := some (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" ret), regs := [(.rdi, .lit 8), (.rbp, .reg .rbp)], wr := [(0, 3072)] }]

/-- The registers that the loop's steps leave. -/
def restR : List (Reg64 × Sym) := [(.rbp, .reg .rbp), (.rax, .var 20), (.rdi, .var 20), (.r14, .var 21), (.r8, .var 22), (.r9, .var 23)]

/-- The number of the groups of the tree after `u`. -/
def nextS (u : Nat) : Sym := tasksUp (.var (27 + u)) (.un .trunc .W32 (.var (27 + u)))

def wTurn (u : Nat) : List Want :=
  { stop := some (.at 7559), conds := [(.not (zero (.var 24)), true)], regs := restR ++ [(.rbx, .var 24), (.rdx, .var 25), (.r13, .lit u), (.r12, .lit (u + 1))] } ::
    if u = 2 then [{ stop := some (.at 7613), conds := [(.not (zero (.var 24)), false)], regs := [(.rbp, .reg .rbp)], wr := [(160, 168), (224, 232), (648, 672)], words := [(648, .var 21), (656, .var 20), (664, .var 22), (160, .var 29), (224, .var 30)] }]
    else [{ dead := true, conds := [(zero (.var (27 + u)), true)] },
      { stop := some (.at 7559), conds := [(.not (zero (.var 24)), false)], regs := restR ++ [(.rbx, nextS u), (.rdx, .lit 0), (.r13, .lit (u + 1)), (.r12, .lit (u + 2))] }]

/-- The capacity that is wanted: for the tasks of the tree that are left, and twice the one that is. -/
def moreS : Sym := .bin .add .W64 (.var 21) (plus1 (less1 (.var 24)))
@[inherit_doc moreS] def wantS : Sym := .ite (above moreS (.bin .add .W64 (.var 21) (.var 21))) moreS (.bin .add .W64 (.var 21) (.var 21))

def wPush : List Want :=
  let fullC : SBool × Bool := (.not (.cmp .eq .W64 (.var 22) (.var 21)), false)
  let smallC : SBool := .not (.cmp .ult .W64 wantS (.lit 5))
  [{ stop := some (.at 7520), conds := [(.not (.cmp .eq .W64 (.var 22) (.var 21)), true)], regs := restR ++ [(.rbx, less1 (.var 24)), (.rdx, .var 25), (.r13, .var 26), (.r12, .var 27)] },
    { dead := true, conds := [(.cmp .addC .W64 (.var 21) (plus1 (less1 (.var 24))), true)] },
    { stop := some (.at 7580), conds := [(smallC, true), fullC], regs := [(.rbp, .reg .rbp), (.rax, wantS), (.rbx, wantS), (.rdi, .var 20), (.r14, .var 21), (.r8, .var 22), (.r9, .var 23), (.rdx, .var 25)], wr := [(40, 56), (96, 104), (128, 136)]
      words := [(40, less1 (.var 24)), (48, .var 26), (96, .var 27)] },
    { dead := true, conds := [(smallC, false)] }]

def askC : SBool := eitherC (.var 30) (.bin .shl .W64 (.var 29) (.lit 4)) (.lit 9223372036854775800) (.var 28) (.var 28) (.lit 1152921504606846975)

def wAsk : List Want :=
  [{ dead := true, conds := [(askC, true)] },
    { call := true, stop := some (.call "_RNvCs5fGHjzWXRav_7___rustc14___rust_realloc" 7597), conds := [(askC, false)], wr := [(56, 64)], words := [(56, .var 25)]
      regs := [(.rbp, .reg .rbp), (.rdi, .var 20), (.rsi, .bin .shl .W64 (.var 21) (.lit 4)), (.rdx, .lit 8), (.rcx, .bin .shl .W64 (.var 29) (.lit 4)), (.rbx, .var 29), (.r12, .var 22), (.r13, .var 23)] }]

def wGrown : List Want :=
  [{ stop := some (.at 9319), conds := [(.not (zero (.var 20)), false)], regs := [(.rbp, .reg .rbp)] },
    { stop := some (.at 7520), conds := [(.not (zero (.var 20)), true)], regs := restR ++ [(.rbx, .var 24), (.rdx, .var 25), (.r13, .var 26), (.r12, .var 27)] }]

def wStore : List Want :=
  [{ stop := some (.at 7526), wrR := [(1, 0, 16)], wordsR := [(1, 0, .var 26), (1, 8, .var 25)]
     regs := [(.rbp, .reg .rbp), (.rax, .var 20), (.rdi, .var 20), (.r14, .var 21), (.r8, .bin .add .W64 (.var 22) (.lit 1)), (.r9, .bin .add .W64 (.lit 16) (.var 23)), (.rbx, .var 24), (.rdx, .bin .add .W64 (.lit 32) (.var 25)), (.r13, .var 26), (.r12, .var 27)] }]

end

public section

theorem first_ok : walkOk code jumpTargets [7446, 7487] first wFirst = true ∧ staysB wrV wFirst = true := by decide +kernel
theorem firstRoom_ok : walkOk code jumpTargets [8891] firstRoom wFirstRoom = true ∧ staysB wrV wFirstRoom = true := by decide +kernel
theorem firstGot_ok : walkOk code jumpTargets [8893, 7526] firstGot wFirstGot = true ∧ staysB wrV wFirstGot = true := by decide +kernel
theorem firstNil_ok : walkOk code jumpTargets [] firstNil (errW 8897) = true ∧ staysB [(0, 3072)] (errW 8897) = true := by decide +kernel
theorem turn_ok : ∀ u < 3, walkOk code jumpTargets [7545, 7559, 7613] (turn u) (wTurn u) = true ∧ staysB wrV (wTurn u) = true := by decide +kernel
theorem push_ok : walkOk code jumpTargets [7520, 7580, 9316] push wPush = true ∧ staysB wrV wPush = true := by decide +kernel
theorem ask_ok : walkOk code jumpTargets [8898] ask wAsk = true ∧ staysB wrV wAsk = true := by decide +kernel
theorem grown_ok : walkOk code jumpTargets [7520, 9319] grown wGrown = true ∧ staysB wrV wGrown = true := by decide +kernel
theorem store_ok : walkOk code jumpTargets [7526] store wStore = true ∧ staysB wrV wStore = true := by decide +kernel
theorem noGrow_ok : walkOk code jumpTargets [] noGrow (errW 8907) = true ∧ staysB [(0, 3072)] (errW 8907) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Vert
