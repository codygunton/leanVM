module

public import ProverAsm.Bus.X64.Products.Kit.Want
public import ProverAsm.Bus.X64.Products.Build.Hold
public import Elf.X64.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The vertical fold: the inputs and the buffers for the folded groups, their code

| template | directive | from there |
|---|---|---|
| `head` | 6251 | the three trees' inputs are at 1216, the numbers of the folded groups in registers |
| `room t` | 6325, 7241, 7298 | the spare buffer of the tree `t`: it is large enough, or it is freed and a new one allocated |
| `freed t` | 6335, 7249, 7307 | the old spare buffer is freed |
| `given t` | 6352, 7267, 7325 | `posix_memalign` returned |
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The words at the start: the first tree's rows, and the six words of each tree. -/
def headW : List (Nat × Sym) :=
  [(1904, .var 38), (1816, .var 20), (1824, .var 21), (1840, .var 22), (1848, .var 23), (1888, .var 24), (1896, .var 25), (1920, .var 26), (1928, .var 27), (1944, .var 28), (1952, .var 29), (1992, .var 30), (2000, .var 31), (2024, .var 32), (2032, .var 33), (2048, .var 34), (2056, .var 35), (2096, .var 36), (2104, .var 37)]

/-- **The start.** Ghosts: for the tree `t`, from `20 + 6 t`: the address and the number of its scalars, those of its groups, those of its runs of ones; 38 the rows of the first tree. -/
def head : Cut2 where
  i := 6251
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := headW.map fun x ↦ fw x.1 x.2

/-- Ghosts of the tree `t` at the start: the word `i` of its six. -/
def hg (t i : Nat) : Sym := .var (20 + 6 * t + i)

/-- The code's test for `0`. -/
def zero (a : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)

/-- `(e + 1) / 2`, as the code computes it. -/
def halfUp (e : Sym) : Sym := .bin .add .W64 (.bin .shr .W64 e (.lit 1)) (.bin .and .W32 e (.lit 1))

/-- `(n + 63) / 64`, as the code computes it. -/
def groupsUp (n : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 n (.lit 6)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W32 n (.lit 63)) (.lit 1)) (.lit 1) (.lit 0))

/-- The number of the folded groups of the tree `t`, if it has no groups (`z`) or has some. -/
def outS (t : Nat) (z : Bool) : Sym := halfUp (if z then groupsUp (hg t 1) else hg t 3)

/-- The words of the input of the tree `t`. -/
def inW (t : Nat) : List (Nat × Sym) :=
  [(1216 + 40 * t, .bin .merge .W8 (.lit 0) (.ite (.not (zero (hg t 3))) (.lit 1) (.lit 0))), (1224 + 40 * t, .ite (.not (zero (hg t 3))) (hg t 2) (hg t 0)),
    (1232 + 40 * t, if t = 0 then .ite (zero (hg t 3)) (hg t 1) (hg t 3) else .ite (.not (zero (hg t 3))) (hg t 3) (hg t 1)), (1240 + 40 * t, hg t 4), (1248 + 40 * t, hg t 5)]

/-- A test as the walk writes it after a test that found no group (`z'`), or after one that found some. -/
def testC (z' : Bool) (t : Nat) (z : Bool) : SBool × Bool := if z' then (.not (zero (hg t 3)), !z) else (zero (hg t 3), z)

/-- The leaf where the trees `0`, `1` and `2` have no groups (`z0`, `z1`, `z2`), or have some. -/
def leafH (z0 z1 z2 : Bool) : Want where
  stop := some (.at 6325)
  conds := [testC z1 2 z2, testC z0 1 z1, testC false 0 z0]
  regs := [(.rbp, .reg .rbp), (.rsi, .lit 9223372036854775808), (.r14, outS 0 z0), (.r13, outS 1 z1), (.rbx, outS 2 z2)]
  wr := [(160, 168), (224, 232), (1216, 1336)]
  words := [(160, hg 0 4), (224, hg 0 5)] ++ (inW 0 ++ inW 1 ++ inW 2)

def wHead : List Want :=
  [{ dead := true, conds := [(.or (.cmp .ult .W64 (.var 38) (.lit 1023)) (.cmp .eq .W64 (.var 38) (.lit 1023)), true)] }, leafH true false false, leafH true false true, leafH true true false, leafH true true true,
    leafH false true false, leafH false true true, leafH false false true, leafH false false false]

/-- The register that has the address of the new buffer of the tree `u` at the start of each tree after it. -/
def dstReg : Nat → Reg64
  | 0 => .r12
  | 1 => .rcx
  | _ => .rax

/-- The addresses of the new buffers of the trees before `t`, the ghosts from 23 on. -/
def dstR (t : Nat) : List (Reg64 × Sym) := (List.range t).map fun u ↦ (dstReg u, .var (23 + u))

/-- The numbers of the folded groups are the ghosts 20 to 22. -/
def numR : List (Reg64 × Sym) := [(.r14, .var 20), (.r13, .var 21), (.rbx, .var 22)]

/-- Where these addresses are once the old buffer of the tree `t` is freed, as the register and the tree. -/
def savR (t : Nat) : List (Reg64 × Nat) := if t = 0 then [] else [(.r12, 0)]

@[inherit_doc savR] def savW (t : Nat) : List (Nat × Nat) := if t = 2 then [(48, 1)] else []

/-- The words that have them after `posix_memalign`. -/
def savA (t : Nat) : List (Nat × Nat) := (if t = 0 then [] else [(96, 0)]) ++ savW t

def roomI (t : Nat) : Nat := [6325, 7241, 7298, 7429].getD t 0
def freedI (t : Nat) : Nat := [6335, 7249, 7307].getD t 0
def givenI (t : Nat) : Nat := [6352, 7267, 7325].getD t 0

/-- **The spare buffer of the tree `t`**: ghosts 26 its capacity and 27 its address; region 1 is the GOT slot of `free`. -/
def room (t : Nat) : Cut2 where
  i := roomI t
  rs := [(17, frameSize), (18, 8)]
  regs := (.rsp, .ptr 0 8) :: ((.rsi, .lit 9223372036854775808) :: numR ++ dstR t)
  words := [fw (1808 + 104 * t + 48) (.var 26), fw (1808 + 104 * t + 56) (.var 27), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := freedI t

/-- **The old buffer is freed**, or there was none. Region 1 is the GOT slot of `posix_memalign`. -/
def freed (t : Nat) : Cut2 where
  i := freedI t
  rs := [(17, frameSize), (18, 8)]
  regs := (.rsp, .ptr 0 8) :: (numR ++ (savR t).map fun p ↦ (p.1, .var (23 + p.2)))
  words := ((savW t).map fun p ↦ fw p.1 (.var (23 + p.2))) ++ [⟨1, 0, 8, .label "posix_memalign"⟩]
  labels := [(gotLabel "posix_memalign", 1)]
  ro := [1]
  ret := givenI t

/-- **`posix_memalign` returned**: ghost 28 is RAX, 29 the word at 672. -/
def given (t : Nat) : Cut2 where
  i := givenI t
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 28) :: numR
  words := fw 672 (.var 29) :: fw (1808 + 104 * t + 48) (.lit 0) :: (savA t).map fun p ↦ fw p.1 (.var (23 + p.2))
  ret := 8897

/-! ## What the walks give -/

/-- The ranges of the frame that the work on the buffer of the tree `t` writes, after its start and in all. -/
def wrF (t : Nat) : List (Nat × Nat) := [(48, 56), (96, 104), (128, 136), (672, 680), (1808 + 104 * t + 48, 1808 + 104 * t + 72)]
@[inherit_doc wrF] def wrB (t : Nat) : List (Nat × Nat) := (if t = 0 then [(1416, 1440)] else []) ++ wrF t

/-- The ranges that it writes where the buffer is large enough. -/
def wrL (t : Nat) : List (Nat × Nat) := (if t = 0 then [(1416, 1440)] else []) ++ [(1808 + 104 * t + 64, 1808 + 104 * t + 72)]

/-- The ranges of the frame that the code from 6251 to 8474 writes. -/
def wrV : List (Nat × Nat) :=
  [(32, 64), (80, 112), (128, 144), (160, 168), (216, 232), (272, 312), (328, 336), (352, 360), (368, 392), (408, 464), (512, 520), (528, 584), (608, 616), (648, 960), (992, 1064), (1088, 1096), (1120, 1128), (1152, 1160),
    (1216, 1336), (1344, 1400), (1416, 1440), (1472, 1664), (1680, 1696), (1808, 2120), (2128, 2184), (2208, 2216), (2312, 2336), (2448, 2472), (2496, 2504), (2528, 2536)]

/-- The registers that stay: RBP, and the numbers. -/
def keepB : List (Reg64 × Sym) := (.rbp, .reg .rbp) :: numR

/-- The numbers of the groups at 1416, which the first tree's work writes. -/
def numW (t : Nat) : List (Nat × Sym) := if t = 0 then [(1416, .var 20), (1424, .var 21), (1432, .var 22)] else []

/-- The bytes of the tree's folded groups. -/
def sizeS (t : Nat) : Sym := .bin .add .W64 (.bin .shl .W64 (.var (20 + t)) (.lit 9)) (.bin .mul .W64 (.bin .shl .W64 (.var (20 + t)) (.lit 9)) (.lit 2))

def lessC (t : Nat) : SBool := .not (.cmp .ult .W64 (.var 26) (.var (20 + t)))
def overC (t : Nat) : SBool := .and (.not (.cmp .ult .W64 (.var (20 + t)) (.lit 6004799503160661))) (.not (.cmp .eq .W64 (.var (20 + t)) (.lit 6004799503160661)))
def errC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.var 28) (.var 28)) (.lit 0))

def wRoom (t : Nat) : List Want :=
  let w : Want := { wr := wrB t, regs := keepB ++ (savR t).map fun p ↦ (p.1, .var (23 + p.2)), words := numW t ++ (savW t).map fun p ↦ (p.1, .var (23 + p.2)) }
  [{ stop := some (.at (roomI (t + 1))), conds := [(lessC t, true)], regs := (.rsi, .lit 9223372036854775808) :: (dstReg t, .var 27) :: (keepB ++ dstR t), wr := wrL t, words := (1808 + 104 * t + 64, .var (20 + t)) :: numW t },
    { w with stop := some (.at (freedI t)), conds := [(zero (.var 26), true), (lessC t, false)] },
    { w with call := true, stop := some (.call "free" (freedI t)), conds := [(zero (.var 26), false), (lessC t, false)], regs := (.rdi, .var 27) :: w.regs }]

def wFreed (t : Nat) : List Want :=
  [{ dead := true, conds := [(overC t, true)] }, { dead := true, conds := [(zero (sizeS t), true)] },
    { call := true, stop := some (.call "posix_memalign" (givenI t)), conds := [(zero (sizeS t), false), (overC t, false)], regs := [(.rdi, .ptr 0 ((672 + 8 : Nat) : Int)), (.rsi, .lit 64), (.rdx, sizeS t)] ++ keepB, wr := wrF t
      words := (672, .lit 0) :: (1808 + 104 * t + 48, .lit 0) :: (savA t).map fun p ↦ (p.1, .var (23 + p.2)) }]

def wGiven (t : Nat) : List Want :=
  let e (c : SBool) : Want := { call := true, stop := some (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 8897), conds := [(c, true)], regs := [(.rdi, .lit 64), (.rbp, .reg .rbp)], wr := wrF t }
  [e errC, e (zero (.var 29)),
    { stop := some (.at (roomI (t + 1))), conds := [(zero (.var 29), false), (errC, false)], regs := (.rsi, .lit 9223372036854775808) :: (dstReg t, .var 29) :: (keepB ++ dstR t), wr := wrF t
      words := [(1808 + 104 * t + 48, .var (20 + t)), (1808 + 104 * t + 56, .var 29), (1808 + 104 * t + 64, .var (20 + t))] }]

end

public section

theorem head_ok : walkOk code jumpTargets [6356, 6325] head wHead = true ∧ staysB [(160, 168), (216, 232), (1216, 1336)] wHead = true := by decide +kernel

theorem room_ok : ∀ t < 3, walkOk code jumpTargets [roomI (t + 1), freedI t] (room t) (wRoom t) = true ∧ staysB wrV (wRoom t) = true := by decide +kernel

theorem freed_ok : ∀ t < 3, walkOk code jumpTargets [8825, roomI (t + 1)] (freed t) (wFreed t) = true ∧ staysB wrV (wFreed t) = true := by decide +kernel

theorem given_ok : ∀ t < 3, walkOk code jumpTargets [roomI (t + 1)] (given t) (wGiven t) = true ∧ staysB wrV (wGiven t) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Vert
