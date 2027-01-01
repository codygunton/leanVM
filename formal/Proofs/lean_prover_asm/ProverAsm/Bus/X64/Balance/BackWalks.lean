module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# The return of `leaf::prove_balance`: the walks (x86-64)

The check before the last scalar (directive 5907), and from the return of the last `send` (directive 5925) to the function's. The code frees the share's two tables, moves the claims, the point and the forms to the result, frees the count side's weights, `w`, the three
layouts' offsets and the bytecode's columns, and restores the caller's registers. Each `free` is through its GOT slot, two of them by RBX.
-/

namespace ProverAsm.Bus.X64.Balance.BackWalks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- A template of this stretch, at directive `i`: region 1 is the GOT slot of `free`, at ghost 18. -/
def tmpl (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := (17, 2536) :: (18, 8) :: rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := ⟨1, 0, 8, .label "free"⟩ :: words
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret

/-- **The check that a slot is left**: RBP is the slots' number. -/
def atT : Cut2 := tmpl 5907 [(.rbp, .var 19), (.r13, .var 20), (.r14, .var 21)] []

/-- **The weights' buffer**, its capacity at `32`. -/
def atW : Cut2 := tmpl 5925 [(.r13, .var 19), (.r14, .var 20)] [fw 32 (.var 21)] [] 5929

/-- **The slots' buffer**, at `56`, its capacity in R14. -/
def atS : Cut2 := tmpl 5929 [(.r14, .var 19)] [fw 56 (.var 20)] [] 5934

/-- **The moves to the result**, region 2, then the count side's weights, at `240`. -/
def atM : Cut2 := tmpl 5934 [] (fw 1288 (.ptr 2 0) :: fw 240 (.var 20) :: fw 248 (.var 21) :: fw 256 (.var 22) :: fw 264 (.var 23) :: fw 1392 (.var 24) :: fw 1400 (.var 25) :: fw 1408 (.var 26) ::
  (List.range 9).map fun i ↦ fw (1888 + 8 * i) (.var (27 + i))) [(19, 120)] 5954

/-- **`w`**, at `592`. -/
def atF : Cut2 := tmpl 5954 [(.rbx, .label "free")] [fw 592 (.var 19)] [] 5956

/-- **The offsets of a side's layout**: the capacity at `1296 + 32 l`, then the address. -/
def atL (i l ret : Nat) : Cut2 := tmpl i [] [fw (1296 + 32 * l) (.var 19), fw (1304 + 32 * l) (.var 20)] [] ret

/-- **The bytecode's columns**, at `600`. -/
def atC : Cut2 := tmpl 5970 [] [fw 600 (.var 19)] [] 5973

/-- **The return**: the registers to restore, ghosts 19 to 24, and the return address, 25. -/
def atR : Cut2 := tmpl 5973 [] [fw 2408 (.var 19), fw 2416 (.var 20), fw 2424 (.var 21), fw 2432 (.var 22), fw 2440 (.var 23), fw 2448 (.var 24), fw 2456 (.var 25)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(5908, 6003), (5926, 5929), (5931, 5934), (5957, 5960), (5962, 5965), (5967, 5970)]

def cuts : List Nat := [5909, 6003, 5929, 5934, 5954, 5956, 5960, 5965, 5970, 5973]

sym_walk wT := run code jt cuts atT.i atT.S
sym_walk wW := run code jt cuts atW.i atW.S
sym_walk wS := run code jt cuts atS.i atS.S
sym_walk wM := run code jt cuts atM.i atM.S
sym_walk wF := run code jt cuts atF.i atF.S
sym_walk wL2 := run code jt cuts (atL 5956 2 5960).i (atL 5956 2 5960).S
sym_walk wL1 := run code jt cuts (atL 5960 1 5965).i (atL 5960 1 5965).S
sym_walk wL0 := run code jt cuts (atL 5965 0 5970).i (atL 5965 0 5970).S
sym_walk wC := run code jt cuts atC.i atC.S
sym_walk wR := run code jt cuts atR.i atR.S

end

end ProverAsm.Bus.X64.Balance.BackWalks
