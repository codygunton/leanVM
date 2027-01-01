module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The rounds of a level: the walks (x86-64)
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jt : List (Nat × Nat) := [(2253, 7527), (2255, 2266), (2262, 7529), (2265, 2269), (2281, 2431), (2286, 2303), (2302, 2431), (2329, 2373), (2336, 2379), (2365, 2368), (2372, 2413), (2378, 2337), (2405, 2409),
  (2416, 2420), (2426, 2287), (2430, 2287), (2437, 2441), (2452, 2456)]

def cuts : List Nat := [7529, 2303, 2368, 2409, 2420, 2431, 2441, 2456]

/-- A level starts (directive 2246): R15 the folded polynomial's size, R9 the level; the folds' words in region 1, this level's `4`. -/
def atS : Cut2 where
  i := 2246
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 19), (.r9, .var 20), (.r13, .ptr 0 3144)]
  words := [fw 2080 (.var 21), fw 536 (.lit 384307168202282325), ⟨1, 0, 8, .lit 4⟩]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 20) (.lit 8)), 1, 0)]
  ret := 2261

/-- `__rust_alloc` returned (directive 2261). -/
def atA : Cut2 where
  i := 2261
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rbx, .lit 96), (.r12, .lit 8), (.r14, .var 19), (.r15, .lit 4)]
  words := [fw 504 (.var 20), fw 512 (.var 21), fw 464 (.var 22)]
  ret := 2279

/-- The allocation was refused (directive 7529). -/
def atR : Cut2 where
  i := 7529
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r12, .lit 8)]
  words := []
  ret := 7535

/-- `round_msg_lsb` returned (directive 2279). -/
def atM : Cut2 where
  i := 2279
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r15, .lit 4)]
  words := []

/-- A round starts (directive 2303), R12 the rounds begun, this one among them. -/
def atL : Cut2 where
  i := 2303
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 3192), (.r13, .ptr 0 3144)]
  words := [fw 1168 (.var 18), fw 1176 (.var 19), fw 1184 (.var 20), fw 1192 (.var 21), fw 1200 (.var 22), fw 1208 (.var 23), fw 7824 (.var 24)]
  bounds := [alignFactAt 0 3144 16]
  ret := 2324

/-- The first scalar is sent (directive 2324). -/
def atT : Cut2 where
  i := 2324
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.rbp, .ptr 0 3192)]
  words := []
  ret := 2327

/-- Both scalars are sent (directive 2327): the `ProverState` in region 1, no ground challenge waiting. -/
def atU : Cut2 where
  i := 2327
  rs := [(17, 7832), (18, 288)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
  words := [⟨1, 0, 8, .lit 0⟩]
  ret := 2377

/-- The challenge is drawn (directive 2377), `c` rounds begun. -/
def atD (c : Nat) : Cut2 where
  i := 2377
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r12, .lit c), (.r15, .lit 4), (.r13, .ptr 0 3144), (.r14, .var 18)]
  words := [fw 504 (.var 19), fw 512 (.var 20), fw 464 (.var 21), fw 752 (.var 22), fw 760 (.var 23), fw 768 (.var 24)]
  bounds := [alignFactAt 0 1512 16, alignFactAt 0 760 16, alignFactAt 0 3144 16]
  ret := if c < 4 then 2392 else 2348

/-- `fold_and_msg_lsb` returned (directive 2392). -/
def atF : Cut2 where
  i := 2392
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 19)]
  words := [fw 3136 (.var 20), fw 3144 (.var 21), fw 3152 (.var 22), fw 3160 (.var 23), fw 3168 (.var 24), fw 3176 (.var 25), fw 3184 (.var 26), fw 3192 (.var 27), fw 3200 (.var 28), fw 3208 (.var 29),
    fw 3216 (.var 30), fw 3224 (.var 31), fw 496 (.var 32), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ro := [1]
  bounds := [alignFactAt 0 1512 16]
  ret := 2409

/-- The old polynomial is free (directive 2409). -/
def atP : Cut2 where
  i := 2409
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1504 (.var 20), fw 1512 (.var 21), fw 1520 (.var 22), fw 184 (.var 23), fw 464 (.var 24), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ro := [1]
  bounds := [alignFactAt 0 504 16, alignFactAt 0 1512 16]
  ret := 2420

/-- The old weight is free (directive 2420), `j` challenges held: region 1 is the challenges' buffer. -/
def atW (j : Nat) : Cut2 where
  i := 2420
  rs := [(17, 7832), (18, 96)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 19), (.r13, .var 20), (.r12, .lit (j + 1))]
  words := [fw 152 (.lit j), fw 136 (.lit 4), fw 144 (.ptr 1 0), fw 752 (.var 21), fw 760 (.var 22), fw 768 (.var 23), fw 16 (.lit (2 ^ 64 - 4))]
  bounds := [alignFactAt 0 760 16]

/-- The first `fold_lsb` of the last round returned (directive 2348). -/
def atX : Cut2 where
  i := 2348
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 0 3144), (.r14, .var 18)]
  words := [fw 752 (.var 19), fw 760 (.var 20), fw 768 (.var 21), fw 464 (.var 22)]
  bounds := [alignFactAt 0 760 16, alignFactAt 0 3144 16]
  ret := 2357

/-- The second one returned (directive 2357). -/
def atY : Cut2 where
  i := 2357
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 19)]
  words := [fw 1504 (.var 20), fw 1512 (.var 21), fw 1520 (.var 22), fw 288 (.var 23), fw 296 (.var 24), fw 304 (.var 25), fw 496 (.var 26), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ro := [1]
  bounds := [alignFactAt 0 408 16]
  ret := 2368

/-- The old polynomial is free in the last round (directive 2368). -/
def atZ : Cut2 where
  i := 2368
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 400 (.var 20), fw 408 (.var 21), fw 416 (.var 22), fw 184 (.var 23), fw 464 (.var 24), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ro := [1]
  bounds := [alignFactAt 0 504 16, alignFactAt 0 408 16]
  ret := 2420

/-- The rounds are done (directive 2431). -/
def atE : Cut2 where
  i := 2431
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 136 (.var 20), fw 144 (.var 21), fw 152 (.var 22), fw 688 (.var 23), fw 696 (.var 24), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ro := [1]
  bounds := [alignFactAt 0 3144 16]
  ret := 2441

/-- The old challenges are free (directive 2441). -/
def atG : Cut2 where
  i := 2441
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 18)]
  words := [fw 3136 (.var 19), fw 3144 (.var 20), fw 3152 (.var 21), fw 728 (.var 22), fw 2056 (.var 23), fw 2048 (.var 24), fw 48 (.var 25)]
  bounds := [alignFactAt 0 3144 16, alignFactAt 0 696 16]

sym_walk wS := run code jt cuts atS.i atS.S
sym_walk wA := run code jt cuts atA.i atA.S
sym_walk wR := run code jt cuts atR.i atR.S
sym_walk wM := run code jt cuts atM.i atM.S
sym_walk wL := run code jt cuts atL.i atL.S
sym_walk wT := run code jt cuts atT.i atT.S
sym_walk wU := run code jt cuts atU.i atU.S
sym_walk wD1 := run code jt cuts (atD 1).i (atD 1).S
sym_walk wD2 := run code jt cuts (atD 2).i (atD 2).S
sym_walk wD3 := run code jt cuts (atD 3).i (atD 3).S
sym_walk wD4 := run code jt cuts (atD 4).i (atD 4).S
sym_walk wF := run code jt cuts atF.i atF.S
sym_walk wP := run code jt cuts atP.i atP.S
sym_walk wW0 := run code jt cuts (atW 0).i (atW 0).S
sym_walk wW1 := run code jt cuts (atW 1).i (atW 1).S
sym_walk wW2 := run code jt cuts (atW 2).i (atW 2).S
sym_walk wW3 := run code jt cuts (atW 3).i (atW 3).S
sym_walk wX := run code jt cuts atX.i atX.S
sym_walk wY := run code jt cuts atY.i atY.S
sym_walk wZ := run code jt cuts atZ.i atZ.S
sym_walk wE := run code jt cuts atE.i atE.S
sym_walk wG := run code jt cuts atG.i atG.S

/-! ## What the leaves are -/

/-- The value of a register at a leaf. -/
def rg (S : SState) (r : Reg64) (v : Sym) : Bool := S.reg r == some v

/-- The word `o` of the frame at a leaf. -/
def fwd (A : Cut2) (S : SState) (o : Nat) (v : Sym) : Bool := hasWord A S 0 (o + 8) v

/-- A pointer into the frame. -/
abbrev fp (o : Nat) : Sym := .ptr 0 ((o + 8 : Nat) : Int)

theorem wS_ok : writesWithin wS.S0 [(0, 0, 8)] = true ∧ [rg wS.S0 .rsp (.ptr 0 (0 : Nat)), rg wS.S0 .rdi (.lit 96), rg wS.S0 .rsi (.lit 8), rg wS.S0 .rbx (.lit 96), rg wS.S0 .r12 (.lit 8),
    rg wS.S0 .r14 (.var 19), rg wS.S0 .r15 (.lit 4), rg wS.S0 .r13 (fp 3136)].all id = true := by decide +kernel

theorem wR_ok : rg wR.S0 .rdi (.lit 8) = true := by decide +kernel

def limA : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 144, 168)]

theorem wA_ok : ([(wA.S0, 8)].all fun x ↦ writesWithin x.1 [(0, 0, 8)] && rg x.1 .rsp (.ptr 0 (x.2 : Nat)) && rg x.1 .r12 (.reg .r12)) = true ∧ writesWithin wA.S1 limA = true ∧ [rg wA.S1 .rsp (.ptr 0 (0 : Nat)), rg wA.S1 .rdi (fp 1168), rg wA.S1 .rsi (.var 20), rg wA.S1 .rdx (.var 21), rg wA.S1 .rcx (.var 22),
    rg wA.S1 .r8 (.var 19), rg wA.S1 .r15 (.lit 4), rg wA.S1 .r14 (.var 19), rg wA.S1 .r13 (.reg .r13), fwd atA wA.S1 136 (.lit 4), fwd atA wA.S1 144 (.var 18),
    fwd atA wA.S1 152 (.lit 0)].all id = true := by decide +kernel

theorem wM_ok : writesWithin wM.S0 [(0, 24, 32)] = true ∧ [rg wM.S0 .rsp (.ptr 0 (8 : Nat)), rg wM.S0 .rbp (fp 3184), rg wM.S0 .r12 (.lit 1), rg wM.S0 .r15 (.lit 4), rg wM.S0 .r13 (.reg .r13),
    rg wM.S0 .r14 (.reg .r14), fwd atM wM.S0 16 (.lit (2 ^ 64 - 4))].all id = true := by decide +kernel

def limL : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 968, 976), (0, 1000, 1008), (0, 3144, 3216)]

theorem wL_ok : writesWithin wL.S0 limL = true ∧ [rg wL.S0 .rsp (.ptr 0 (0 : Nat)), rg wL.S0 .rdi (.var 24), rg wL.S0 .rsi (fp 3136), rg wL.S0 .rbx (.var 24), rg wL.S0 .rbp (fp 3184),
    rg wL.S0 .r12 (.reg .r12), rg wL.S0 .r13 (fp 3136), rg wL.S0 .r14 (.reg .r14), rg wL.S0 .r15 (.reg .r15), fwd atL wL.S0 3136 (.var 18), fwd atL wL.S0 3144 (.var 19), fwd atL wL.S0 3152 (.var 20),
    fwd atL wL.S0 3184 (.var 21), fwd atL wL.S0 3192 (.var 22), fwd atL wL.S0 3200 (.var 23)].all id = true := by decide +kernel

theorem wT_ok : writesWithin wT.S0 [(0, 0, 8)] = true ∧ [rg wT.S0 .rsp (.ptr 0 (0 : Nat)), rg wT.S0 .rdi (.var 18), rg wT.S0 .rsi (fp 3184), rg wT.S0 .rbx (.var 18), rg wT.S0 .r12 (.reg .r12),
    rg wT.S0 .r13 (.reg .r13), rg wT.S0 .r14 (.reg .r14), rg wT.S0 .r15 (.reg .r15)].all id = true := by decide +kernel

theorem wU_ok : writesWithin wU.S0 [(0, 0, 8), (1, 0, 8)] = true ∧ [rg wU.S0 .rsp (.ptr 0 (0 : Nat)), rg wU.S0 .rdi (fp 752), rg wU.S0 .rsi (.ptr 1 0), rg wU.S0 .r12 (.reg .r12),
    rg wU.S0 .r13 (.reg .r13), rg wU.S0 .r14 (.reg .r14), rg wU.S0 .r15 (.reg .r15), hasWord atU wU.S0 1 0 (.lit 0)].all id = true := by decide +kernel

/-- The leaf of `atD c`: the call of `fold_and_msg_lsb`, or after the last round that of `fold_lsb`. -/
def wD (c : Nat) : SState := match c with | 1 => wD1.S0 | 2 => wD2.S0 | 3 => wD3.S0 | _ => wD4.S0

def limD : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1512, 1536)]

theorem wD_ok : ([1, 2, 3].all fun c ↦ writesWithin (wD c) limD && [rg (wD c) .rsp (.ptr 0 (0 : Nat)), rg (wD c) .rdi (fp 3136), rg (wD c) .rsi (.var 19), rg (wD c) .rdx (.var 20),
    rg (wD c) .rcx (.var 21), rg (wD c) .r8 (.var 18), rg (wD c) .r9 (fp 1504), rg (wD c) .rbx (.var 19), rg (wD c) .r12 (.lit c), rg (wD c) .r15 (.lit 4), fwd (atD c) (wD c) 1504 (.var 22),
    fwd (atD c) (wD c) 1512 (.var 23), fwd (atD c) (wD c) 1520 (.var 24)].all id) = true := by decide +kernel

theorem wD4_ok : writesWithin wD4.S0 [(0, 0, 8), (0, 3144, 3168)] = true ∧ [rg wD4.S0 .rsp (.ptr 0 (0 : Nat)), rg wD4.S0 .rdi (fp 1504), rg wD4.S0 .rsi (.var 19), rg wD4.S0 .rdx (.var 20),
    rg wD4.S0 .rcx (fp 3136), rg wD4.S0 .rbx (.var 19), rg wD4.S0 .r12 (.lit 4), rg wD4.S0 .r15 (.lit 4), rg wD4.S0 .r13 (fp 3136), rg wD4.S0 .r14 (.var 18), fwd (atD 4) wD4.S0 3136 (.var 22),
    fwd (atD 4) wD4.S0 3144 (.var 23), fwd (atD 4) wD4.S0 3152 (.var 24)].all id = true := by decide +kernel

def limF : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1176, 1224), (0, 1512, 1536)]

theorem wF_ok : writesWithin wF.S1 limF = true ∧ [rg wF.S1 .rsp (.ptr 0 (0 : Nat)), rg wF.S1 .rdi (.var 19), rg wF.S1 .r12 (.reg .r12), rg wF.S1 .r15 (.reg .r15), rg wF.S1 .r13 (.var 23),
    rg wF.S1 .rbp (.var 24), rg wF.S1 .r14 (.var 25), fwd atF wF.S1 1504 (.var 20), fwd atF wF.S1 1512 (.var 21), fwd atF wF.S1 1520 (.var 22), fwd atF wF.S1 1168 (.var 26), fwd atF wF.S1 1176 (.var 27),
    fwd atF wF.S1 1184 (.var 28), fwd atF wF.S1 1192 (.var 29), fwd atF wF.S1 1200 (.var 30), fwd atF wF.S1 1208 (.var 31)].all id = true := by decide +kernel

theorem wP_ok : writesWithin wP.S1 [(0, 0, 8), (0, 504, 528)] = true ∧ [rg wP.S1 .rsp (.ptr 0 (0 : Nat)), rg wP.S1 .rdi (.var 24), rg wP.S1 .r12 (.reg .r12), rg wP.S1 .r15 (.reg .r15), rg wP.S1 .r13 (.reg .r13),
    rg wP.S1 .rbp (.reg .rbp), rg wP.S1 .r14 (.reg .r14), fwd atP wP.S1 496 (.var 20), fwd atP wP.S1 504 (.var 21), fwd atP wP.S1 512 (.var 22)].all id = true := by decide +kernel

/-- The leaf of `atW j`. -/
def wW (j : Nat) : SState := match j with | 0 => wW0.S0 | 1 => wW1.S0 | 2 => wW2.S0 | _ => wW3.S0

def limW (j : Nat) : List (Nat × Nat × Nat) := [(0, 160, 168), (0, 192, 200), (0, 472, 480), (1, 24 * j, 24 * j + 24)]

theorem wW_ok : ([0, 1, 2, 3].all fun j ↦ writesWithin (wW j) (limW j) && [rg (wW j) .rsp (.ptr 0 (8 : Nat)), rg (wW j) .r12 (.lit (j + 2)), rg (wW j) .r13 (fp 3136), rg (wW j) .rbp (fp 3184),
    rg (wW j) .r14 (.reg .r14), rg (wW j) .r15 (.reg .r15), fwd (atW j) (wW j) 464 (.var 19), fwd (atW j) (wW j) 184 (.var 20), fwd (atW j) (wW j) 152 (.lit (j + 1)), hasWord (atW j) (wW j) 1 (24 * j) (.var 21),
    hasWord (atW j) (wW j) 1 (24 * j + 8) (.var 22), hasWord (atW j) (wW j) 1 (24 * j + 16) (.var 23)].all id) = true := by decide +kernel

theorem wX_ok : writesWithin wX.S0 [(0, 0, 8), (0, 3144, 3168)] = true ∧ [rg wX.S0 .rsp (.ptr 0 (0 : Nat)), rg wX.S0 .rdi (fp 288), rg wX.S0 .rsi (.var 22), rg wX.S0 .rdx (.var 18),
    rg wX.S0 .rcx (fp 3136), rg wX.S0 .rbx (.reg .rbx), rg wX.S0 .r12 (.reg .r12), rg wX.S0 .r15 (.reg .r15), fwd atX wX.S0 3136 (.var 19), fwd atX wX.S0 3144 (.var 20), fwd atX wX.S0 3152 (.var 21)].all id = true := by
  decide +kernel

theorem wY_ok : writesWithin wY.S1 [(0, 0, 8), (0, 408, 432)] = true ∧ [rg wY.S1 .rsp (.ptr 0 (0 : Nat)), rg wY.S1 .rdi (.var 19), rg wY.S1 .r12 (.reg .r12), rg wY.S1 .r15 (.reg .r15), rg wY.S1 .r13 (.var 23),
    rg wY.S1 .rbp (.var 24), rg wY.S1 .r14 (.var 25), fwd atY wY.S1 400 (.var 20), fwd atY wY.S1 408 (.var 21), fwd atY wY.S1 416 (.var 22)].all id = true := by decide +kernel

theorem wZ_ok : writesWithin wZ.S1 [(0, 0, 8), (0, 504, 528)] = true ∧ [rg wZ.S1 .rsp (.ptr 0 (0 : Nat)), rg wZ.S1 .rdi (.var 24), rg wZ.S1 .r12 (.reg .r12), rg wZ.S1 .r15 (.reg .r15), rg wZ.S1 .r13 (.reg .r13),
    rg wZ.S1 .rbp (.reg .rbp), rg wZ.S1 .r14 (.reg .r14), fwd atZ wZ.S1 496 (.var 20), fwd atZ wZ.S1 504 (.var 21), fwd atZ wZ.S1 512 (.var 22)].all id = true := by decide +kernel

def limE : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 3144, 3168)]

theorem wE_ok : ([(wE.S0, 8), (wE.S1, 0)].all fun x ↦ writesWithin x.1 limE && [rg x.1 .rsp (.ptr 0 (x.2 : Nat)), rg x.1 .r14 (.reg .r14), fwd atE x.1 3136 (.var 20), fwd atE x.1 3144 (.var 21),
    fwd atE x.1 3152 (.var 22)].all id) = true ∧ rg wE.S1 .rdi (.var 24) = true := by decide +kernel

theorem wG_ok : writesWithin wG.S0 [(0, 696, 720)] = true ∧ [rg wG.S0 .rsp (.ptr 0 (8 : Nat)), rg wG.S0 .r15 (.var 18), rg wG.S0 .r12 (.var 22), rg wG.S0 .rdx (.var 23), rg wG.S0 .rcx (.var 24), rg wG.S0 .r13 (.lit 1),
    rg wG.S0 .r9 (.var 25), fwd atG wG.S0 688 (.var 19), fwd atG wG.S0 696 (.var 20), fwd atG wG.S0 704 (.var 21)].all id = true := by decide +kernel

end

end ProverAsm.Whir.Rec.Rounds
