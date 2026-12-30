module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
public meta import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert

/-!
# `Index::insert`'s cuts and walks (x86-64)

`Index::insert(self, x, k)`, ingested as `ProverX64V3Clmul.Execute.IndexInsert`. Its frame is
`insertFrame = 80` bytes below the entry's RSP (six pushes, 24 bytes of locals and the return slot of
its calls): region 0, `(17, 88)`, the return address at `80`, the saved RBX, R12, R13, R14, R15, RBP
at `32` to `72`, the old slots' capacity at `16` and `k` at `28`. Region 1 is the `Index` (56
bytes) at RDI; regions 2 to 4 the GOT slots of `malloc`, `calloc` and `free`.

The cuts, by directive:

- `0` (`entryC`): the growth check `n < 2 (len + 1)` (`n` the slot count, ghost 21); no growth
  goes to the probe (`115`), growth to `malloc(32 n)`, then `28`;
- `28` (`mC`): the new slots' block (ghost 29), zeroed by the unrolled loop (`40`, `l13C`, eight
  slots at a time, a 128-byte window) and the remainder loop (`61`, `l14C`, one slot at a time, a
  32-byte window: the slot and the next), then the header's slots, `calloc(2 n, 1)`, then `78`;
- `78` (`cC`): the new tags' block (ghost 33), `free` of the old tags, then `86` (`fC`): the tags'
  header, the length `0`, then the re-insertion loop (`100`, `rC`, the old slot at offset ghost 35,
  region 5), each nonzero key by `insert` itself (back at `106`, `jC`), then `free` of the old
  slots and `112` (`gC`), the slot count and `k` reloaded;
- `115` (`tC`): the home slot `h` (`homeS`), the tag bit set (region 2, its byte), the probe from
  `h` (region 3, slot `h`), then `140` (`pC`, the next slot, region 2) or the store and the return.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

@[expose] public section

/-- The slot count (ghost 21), `x` (the entry's RSI). -/
def nS : Sym := .var 21
def xS : Sym := .var Reg64.rsi.idx

/-- `n - 1`, the slot mask. -/
def maskS : Sym := .bin .add .W64 nS (.lit 18446744073709551615)

/-- The home slot, as the code computes it: the mix's 32 bits and the mask's low 32. -/
def mixS : Sym := .bin .shr .W64 (.bin .mul .W64 (.lit 11400714819323198485) xS) (.lit 32)
def homeS : Sym := .bin .and .W32 (.un .trunc .W32 maskS) mixS

/-- The tag bit the code computes, from the slot count's `ctz` and the mix. -/
def tagS : Sym :=
  let cz : Sym := .un .ctz .W64 nS
  let c : Sym := .bin .shr .W64 mixS cz
  .bin .merge .W8 (.bin .merge .W8 cz (.lit 1))
    (.bin .shl .W8 (.bin .merge .W8 cz (.lit 1)) (.bin .merge .W8 c (.bin .and .W8 c (.lit 7))))

/-- The tag byte's store. -/
def tagW : Write := ⟨2, 0, 1, .bin .or .W8 (.load 2 0 1) tagS⟩

/-- The length's increment. -/
def lenW : Write := ⟨1, 48, 8, .bin .add .W64 (.load 1 48 8) (.lit 1)⟩

/-- The frame's words: the return address and the saved registers. -/
def frameWords : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 32, 8, .var Reg64.rbx.idx⟩, ⟨0, 40, 8, .var Reg64.r12.idx⟩,
    ⟨0, 48, 8, .var Reg64.r13.idx⟩, ⟨0, 56, 8, .var Reg64.r14.idx⟩,
    ⟨0, 64, 8, .var Reg64.r15.idx⟩, ⟨0, 72, 8, .var Reg64.rbp.idx⟩]

/-- `k`'s 32 bits at the frame's `28`. -/
def kW : Write := ⟨0, 28, 4, .un .trunc .W32 (.var Reg64.rdx.idx)⟩

/-- The GOT slots the code calls through. -/
def syms : List Label := ["malloc", "calloc", "free"]
def gotRs : List (Nat × Nat) := [(18, 8), (19, 8), (20, 8)]
def gotW : List Write := gotWords 1 syms
def labs : List (Label × Nat) :=
  [(gotLabel "malloc", 2), (gotLabel "calloc", 3), (gotLabel "free", 4)]

/-- The regions of the growth's cuts: the frame, the `Index`, the GOT slots. -/
def base5 : List (Nat × Nat) := [(17, 88), (Reg64.rdi.idx, 56)] ++ gotRs

/-- The frame and the `Index` are dirty. -/
def dirty2 : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 0, 56)]

def entryC : Cut2 := Cut2.entryGot 80 [(Reg64.rdi.idx, 56)] syms 28

/-- `2 n`, `2 n - 1`, `(2 n - 1) mod 8` and `16 n`, as the code computes them. -/
def n2S : Sym := .bin .add .W64 nS nS
def n2m1S : Sym := .bin .add .W64 n2S (.lit 18446744073709551615)
def remS : Sym := .bin .and .W32 (.un .trunc .W32 n2m1S) (.lit 7)
def n16S : Sym := .bin .shl .W64 nS (.lit 4)

/-- After `malloc(32 n)`: the block in RAX (ghost 29). -/
def mC : Cut2 where
  i := 28
  rs := base5
  regs := [(.rsp, .ptr 0 8), (.rax, .var 29), (.rbx, nS), (.r12, n2S),
    (.r13, .bin .shl .W64 nS (.lit 5)), (.r14, .ptr 1 0), (.r15, xS)]
  words := frameWords ++ [kW] ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]

/-- The unrolled loop: the 128-byte window at RDX (ghost 30), RSI the slots left to it (ghost 38). -/
def l13C : Cut2 where
  i := 40
  rs := base5 ++ [(30, 128)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 29), (.rbx, nS), (.r12, n2S), (.r14, .ptr 1 0),
    (.r15, xS), (.rdx, .ptr 5 0), (.rsi, .var 38), (.rcx, remS)]
  words := frameWords ++ [kW] ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]
  born := [5]

/-- The remainder loop: the slot at RDX and the next (ghost 31), RCX the slots left (ghost 40). -/
def l14C : Cut2 where
  i := 61
  rs := base5 ++ [(31, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 29), (.rbx, nS), (.r12, n2S), (.r14, .ptr 1 0),
    (.r15, xS), (.rdx, .ptr 5 0), (.rcx, .var 40)]
  words := frameWords ++ [kW] ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]
  born := [5]
  ret := 78

/-- The `Index`'s new slots' header. -/
def slotsW : List Write := [⟨1, 0, 8, n2S⟩, ⟨1, 8, 8, .var 29⟩, ⟨1, 16, 8, n2S⟩]

/-- After `calloc(2 n, 1)`: the block in RAX (ghost 33), the old slots in R13 (ghost 34), their
capacity at the frame's `16` (ghost 37). -/
def cC : Cut2 where
  i := 78
  rs := base5
  regs := [(.rsp, .ptr 0 8), (.rax, .var 33), (.rbx, nS), (.r12, n2S), (.r13, .var 34),
    (.r14, .ptr 1 0), (.r15, xS)]
  words := frameWords ++ [kW, ⟨0, 16, 8, .var 37⟩] ++ slotsW ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]
  ret := 86

/-- After the old tags' `free`: the new tags in RBP. -/
def fC : Cut2 where
  i := 86
  rs := base5
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 33), (.rbx, nS), (.r12, n2S), (.r13, .var 34),
    (.r14, .ptr 1 0), (.r15, xS)]
  words := frameWords ++ [kW, ⟨0, 16, 8, .var 37⟩] ++ slotsW ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]

/-- The re-insertion loop, at the old slot at offset R12 (ghost 35), region 5 (ghost 36). -/
def rC : Cut2 where
  i := 100
  rs := base5 ++ [(36, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, n16S), (.r12, .var 35), (.r13, .var 34), (.r14, .ptr 1 0),
    (.r15, xS)]
  words := frameWords ++ [kW, ⟨0, 16, 8, .var 37⟩] ++ gotW
  aliases := [(.bin .add .W64 (.var 34) (.var 35), 5, 0), (.bin .add .W64 (.var 35) (.var 34), 5, 0)]
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4, 5]
  born := [5]
  ret := 106

/-- After a re-insertion. -/
def jC : Cut2 where
  i := 106
  rs := base5
  regs := [(.rsp, .ptr 0 8), (.rbx, n16S), (.r12, .var 35), (.r13, .var 34), (.r14, .ptr 1 0),
    (.r15, xS)]
  words := frameWords ++ [kW, ⟨0, 16, 8, .var 37⟩] ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]

/-- The loop's end: the old slots' `free`, their capacity at the frame's `16`. -/
def kC : Cut2 where
  i := 107
  rs := base5
  regs := [(.rsp, .ptr 0 8), (.r13, .var 34), (.r14, .ptr 1 0), (.r15, xS)]
  words := frameWords ++ [kW, ⟨0, 16, 8, .var 37⟩] ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]
  ret := 112

/-- After the old slots' `free`. -/
def gC : Cut2 where
  i := 112
  rs := base5
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, xS)]
  words := frameWords ++ [kW] ++ gotW
  dirty := dirty2
  labels := labs
  ro := [2, 3, 4]

/-- The probe's start: the tag byte at `tags + h` (region 2, ghost 23) and slot `h` (region 3,
ghost 24); `k` in RDX (ghost 22). -/
def tC : Cut2 where
  i := 115
  rs := [(17, 88), (Reg64.rdi.idx, 56), (23, 1), (24, 16)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, nS), (.r15, xS), (.rdx, .var 22)]
  words := frameWords
  aliases := [(.bin .add .W64 (.load 1 32 8) homeS, 2, 0),
    (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 homeS (.lit 4)), 3, 0),
    (.bin .add .W64 (.bin .shl .W64 homeS (.lit 4)) (.load 1 8 8), 3, 0)]
  dirty := dirty2
  born := [2, 3]

/-- The next slot of the probe: `(i + 1) & (n - 1)`, `i` in RDI (ghost 26). -/
def nextS : Sym := .bin .and .W64 (.bin .add .W64 (.var 26) (.lit 1)) maskS

/-- The probe's loop: slot `i` full, the next slot (region 2, ghost 25), the slots in RCX (ghost
28). -/
def pC : Cut2 where
  i := 140
  rs := [(17, 88), (Reg64.rdi.idx, 56), (25, 16)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, nS), (.r15, xS), (.rdx, .var 22),
    (.rdi, .var 26), (.rcx, .var 28), (.rax, maskS)]
  words := frameWords
  aliases := [(.bin .add .W64 (.var 28) (.bin .shl .W64 nextS (.lit 4)), 2, 0),
    (.bin .add .W64 (.bin .shl .W64 nextS (.lit 4)) (.var 28), 2, 0)]
  dirty := dirty2
  born := [2]

/-- The cuts. -/
def cuts : List Nat := [18, 28, 40, 61, 78, 86, 100, 106, 107, 112, 115, 140, 160, 170, 173, 177, 181]

/-- A path to a stop: RSP above the return slot of the call. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

end

sym_walk wE := run code (jumpTable code) cuts entryC.i entryC.S
sym_walk wM := run code (jumpTable code) cuts mC.i mC.S
sym_walk w13 := run code (jumpTable code) cuts l13C.i l13C.S
sym_walk w14 := run code (jumpTable code) cuts l14C.i l14C.S
sym_walk wC := run code (jumpTable code) cuts cC.i cC.S
sym_walk wF := run code (jumpTable code) cuts fC.i fC.S
sym_walk wR := run code (jumpTable code) cuts rC.i rC.S
sym_walk wJ := run code (jumpTable code) cuts jC.i jC.S
sym_walk wK := run code (jumpTable code) cuts kC.i kC.S
sym_walk wG := run code (jumpTable code) cuts gC.i gC.S
sym_walk wT := run code (jumpTable code) cuts tC.i tC.S
sym_walk wP := run code (jumpTable code) cuts pC.i pC.S
sym_walk s18 := run code (jumpTable code) [] 18 stopS
sym_walk s177 := run code (jumpTable code) [] 177 stopS
sym_walk s181 := run code (jumpTable code) [] 181 stopS

/-- `handle_error` gets a layout's alignment in RDI. -/
public theorem s177_rdi : ∃ v, s177.S0.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0 := ⟨_, rfl, by decide⟩
public theorem s181_rdi : ∃ v, s181.S0.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0 := ⟨_, rfl, by decide⟩


@[expose] public section

/-- The home slot with the slot count `n`. -/
def homeOf (n : Sym) : Sym :=
  .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 n (.lit 18446744073709551615))) mixS

/-- The tag byte's and slot `i`'s addresses, from the `Index`'s words. -/
def tagAt (i : Sym) : Sym := .bin .add .W64 (.load 1 32 8) i
def slotAt (i : Sym) : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 i (.lit 4))

/-- The slot after `i`. -/
def nextOf (i : Sym) : Sym := .bin .and .W64 (.bin .add .W64 i (.lit 1)) maskS

/-- The probe's start: from the entry (no growth) or after the growth, `k` in RDX. -/
def σT (k : Sym) : List (Nat × Sym) :=
  [(21, .load 1 16 8), (22, k), (23, tagAt (homeOf (.load 1 16 8))),
    (24, slotAt (homeOf (.load 1 16 8)))]

def σTP : List (Nat × Sym) := [(25, slotAt (nextOf homeS)), (26, homeS), (28, .load 1 8 8)]
def σPP : List (Nat × Sym) :=
  [(25, .bin .add .W64 (.var 28) (.bin .shl .W64 (nextOf nextS) (.lit 4))), (26, nextS)]

def lim0 : List (Nat × Nat × Nat) := [(0, 0, 80)]
def limT : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 0, 56), (2, 0, 1), (3, 0, 16)]
def limP : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 0, 56), (2, 0, 16)]
def lim2 : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 0, 56)]

end

/-! ## The walks' leaves at the next cut -/

public section

theorem ok_wE_T : edgeOkF 18 (σT (.var Reg64.rdx.idx)) entryC tC 2 wE.S0 lim0 = true ∧
    (entryC.dirty ++ lim0).all (covered (σT (.var Reg64.rdx.idx)) [] entryC tC) = true := by
  decide +kernel

theorem ok_wT_P : edgeOkF 18 σTP tC pC 2 wT.S3 [(2, 0, 1)] = true ∧
    tC.dirty.all (covered σTP [] tC pC) = true := by decide +kernel

theorem ok_wT_ret : exitOk 80 tC.toCut wT.S2 (.var 16) limT = true := by decide +kernel

theorem ok_wP_P : edgeOkF 18 σPP pC pC 2 wP.S0 [] = true ∧
    pC.dirty.all (covered σPP [] pC pC) = true := by decide +kernel

theorem ok_wP_ret : exitOk 80 pC.toCut wP.S1 (.var 16) limP = true := by decide +kernel

end

/-! ## The growth's edges -/

@[expose] public section

def σM : List (Nat × Sym) := [(21, .load 1 16 8)]
def σ14 : List (Nat × Sym) := [(31, .var 29), (40, remS)]
def σ13 : List (Nat × Sym) := [(30, .var 29), (38, .bin .and .W64 n2m1S (.lit 18446744073709551608))]
def σ13s : List (Nat × Sym) := [(30, .ptr 5 128), (38, .bin .add .W64 (.lit 18446744073709551608) (.var 38))]
def σ13e : List (Nat × Sym) := [(31, .ptr 5 128), (40, remS)]
def σ14s : List (Nat × Sym) := [(31, .ptr 5 16), (40, .bin .sub .W64 (.var 40) (.lit 1))]
def σC : List (Nat × Sym) := [(34, .load 1 8 8), (37, .load 1 0 8)]
def σR0 : List (Nat × Sym) := [(35, .lit 0), (36, .var 34)]
def r16S : Sym := .bin .add .W64 (.lit 16) (.var 35)
def σRs : List (Nat × Sym) := [(35, r16S), (36, .bin .add .W64 (.var 34) r16S)]
def limCal : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 0, 24), (5, 0, 32)]
def lim13 : List (Nat × Nat × Nat) := [(5, 0, 128)]
def lim14 : List (Nat × Nat × Nat) := [(5, 0, 16)]
def limF : List (Nat × Nat × Nat) := [(1, 24, 56)]
def climI : List (Nat × Nat × Nat) := [(1, 0, 56)]

end

public section

theorem ok_wE_M : callOk2 σM [(.rax, 29)] [] entryC mC 5 wE.S2 lim0 [] [] = true := by decide +kernel
theorem ok_wM_14 : edgeOkF 18 σ14 mC l14C 5 wM.S1 [] = true := by decide +kernel
theorem ok_wM_13 : edgeOkF 18 σ13 mC l13C 5 wM.S2 [] = true := by decide +kernel
theorem ok_w13_13 : edgeOkF 18 σ13s l13C l13C 5 w13.S0 lim13 = true := by decide +kernel
theorem ok_w13_14 : edgeOkF 18 σ13e l13C l14C 5 w13.S0 lim13 = true := by decide +kernel
theorem ok_w14_14 : edgeOkF 18 σ14s l14C l14C 5 w14.S0 lim14 = true := by decide +kernel
theorem ok_w14_C : callOk2 σC [(.rax, 33)] [] l14C cC 5 w14.S1 limCal [] [] = true := by
  decide +kernel
theorem ok_wC_F : callOk2 [] [] [] cC fC 5 wC.S2 lim0 [] [] = true := by decide +kernel
theorem ok_wF_R : edgeOkF 18 σR0 fC rC 5 wF.S0 limF = true := by decide +kernel
theorem ok_wR_R : edgeOkF 18 σRs rC rC 5 wR.S0 [] = true := by decide +kernel
theorem ok_wR_K : edgeOkF 18 [] rC kC 5 wR.S0 [] = true := by decide +kernel
theorem ok_wR_J : callOk2 [] [] [] rC jC 5 wR.S1 lim0 climI [] = true := by decide +kernel
theorem ok_wJ_R : edgeOkF 18 σRs jC rC 5 wJ.S0 [] = true := by decide +kernel
theorem ok_wJ_K : edgeOkF 18 [] jC kC 5 wJ.S0 [] = true := by decide +kernel
theorem ok_wK_G : callOk2 [] [] [] kC gC 5 wK.S1 lim0 [] [] = true := by decide +kernel
theorem ok_wG_T : edgeOkF 18 (σT (.un .trunc .W32 (.var Reg64.rdx.idx))) gC tC 2 wG.S0 [] = true := by
  decide +kernel

/-- The frame's growth at each edge: the source's dirty ranges and the leaf's writes in the frame
and the `Index` are the target's dirty ranges. -/
theorem cov_M : (entryC.dirty ++ lim0).all (covered σM [29] entryC mC) = true := by decide +kernel
theorem cov_M14 : dirty2.all (covered σ14 [] mC l14C) = true := by decide +kernel
theorem cov_M13 : dirty2.all (covered σ13 [] mC l13C) = true := by decide +kernel
theorem cov_13 : dirty2.all (covered σ13s [] l13C l13C) = true := by decide +kernel
theorem cov_1314 : dirty2.all (covered σ13e [] l13C l14C) = true := by decide +kernel
theorem cov_14 : dirty2.all (covered σ14s [] l14C l14C) = true := by decide +kernel
theorem cov_14C : (dirty2 ++ [(0, 0, 80), (1, 0, 24)]).all (covered σC [33] l14C cC) = true := by
  decide +kernel
theorem cov_CF : (dirty2 ++ lim0).all (covered [] [] cC fC) = true := by decide +kernel
theorem cov_FR : (dirty2 ++ limF).all (covered σR0 [] fC rC) = true := by decide +kernel
theorem cov_RR : dirty2.all (covered σRs [] rC rC) = true := by decide +kernel
theorem cov_RK : dirty2.all (covered [] [] rC kC) = true := by decide +kernel
theorem cov_RJ : (dirty2 ++ lim0 ++ climI).all (covered [] [] rC jC) = true := by decide +kernel
theorem cov_JR : dirty2.all (covered σRs [] jC rC) = true := by decide +kernel
theorem cov_JK : dirty2.all (covered [] [] jC kC) = true := by decide +kernel
theorem cov_KG : (dirty2 ++ lim0).all (covered [] [] kC gC) = true := by decide +kernel
theorem cov_GT : dirty2.all (covered (σT (.un .trunc .W32 (.var Reg64.rdx.idx))) [] gC tC) = true := by
  decide +kernel

/-- The calls' leaves: RSP at the return slot, the writes in the frame and the `Index`. -/
theorem wE_S2_rsp : wE.S2.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wE_S2_rdi : wE.S2.reg .rdi = some (.bin .shl .W64 (.load 1 16 8) (.lit 5)) := by
  decide +kernel
theorem w14_S1_rsp : w14.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wC_S2_rsp : wC.S2.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wR_S1_rsp : wR.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wK_S1_rsp : wK.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wE_S2_writes : writesWithin wE.S2 lim0 = true := by decide +kernel
theorem w14_S1_writes : writesWithin w14.S1 limCal = true := by decide +kernel
theorem wC_S2_writes : writesWithin wC.S2 lim0 = true := by decide +kernel
theorem wR_S1_writes : writesWithin wR.S1 lim0 = true := by decide +kernel
theorem wK_S1_writes : writesWithin wK.S1 lim0 = true := by decide +kernel

/-- The zeroing loops' stores: zero keys and exponents. -/
@[expose] def ZW (S : SState) (r ns : Nat) : Bool :=
  (List.range ns).all fun s ↦ (List.range 8).all (fun i ↦ findWrite r (16 * s + i) S.mem == some (.lit 0, i)) &&
    (List.range 4).all fun i ↦ findWrite r (16 * s + 8 + i) S.mem == some (.lit 0, i)

theorem w13_S0_zero : ZW w13.S0 5 8 = true := by decide +kernel
theorem w14_S0_zero : ZW w14.S0 5 1 = true := by decide +kernel
theorem w14_S1_zero : ZW w14.S1 5 2 = true := by decide +kernel
theorem w13_S0_writes : writesWithin w13.S0 lim13 = true := by decide +kernel
theorem w14_S0_writes : writesWithin w14.S0 lim14 = true := by decide +kernel
theorem wM_writes : wM.S1.mem = [] ∧ wM.S2.mem = [] := by decide +kernel
theorem wM_S1_writes : writesWithin wM.S1 [] = true := by decide +kernel
theorem wM_S2_writes : writesWithin wM.S2 [] = true := by decide +kernel

/-- `calloc`'s arguments. -/
theorem w14_S1_args : w14.S1.reg .rdi = some n2S ∧ w14.S1.reg .rsi = some (.lit 1) := by decide +kernel
theorem w14_S1_hdr : (∀ i < 8, findWrite 1 (0 + i) w14.S1.mem = some (n2S, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) w14.S1.mem = some (.var 29, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) w14.S1.mem = some (n2S, i)) := by decide +kernel

/-- The old tags' `free`, the old slots' `free`. -/
theorem wC_S2_rdi : wC.S2.reg .rdi = some (.load 1 32 8) := by decide +kernel
theorem wK_S1_rdi : wK.S1.reg .rdi = some (.var 34) := by decide +kernel

/-- The tags' new header and the length `0`. -/
theorem wF_S0_hdr : (∀ i < 8, findWrite 1 (24 + i) wF.S0.mem = some (n2S, i)) ∧
    (∀ i < 8, findWrite 1 (32 + i) wF.S0.mem = some (.var 33, i)) ∧
    (∀ i < 8, findWrite 1 (40 + i) wF.S0.mem = some (n2S, i)) ∧
    (∀ i < 8, findWrite 1 (48 + i) wF.S0.mem = some (.lit 0, i)) := by decide +kernel
theorem wF_S0_writes : writesWithin wF.S0 limF = true := by decide +kernel

/-- The re-insertion loop: no stores but the call's; the call's arguments, the old slot. -/
theorem wR_S0_mem : wR.S0.mem = [] := by decide +kernel
theorem wJ_S0_mem : wJ.S0.mem = [] := by decide +kernel
theorem wG_S0_mem : wG.S0.mem = [] := by decide +kernel
theorem wR_S1_args : wR.S1.reg .rdi = some (.ptr 1 0) ∧ wR.S1.reg .rsi = some (.load 5 0 8) ∧
    wR.S1.reg .rdx = some (.load 5 8 4) := by decide +kernel

/-- RSP at the growth's stop leaves. -/
theorem wM_S0_rsp : wM.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wC_S0_rsp : wC.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The probe's stores, by leaf. -/
theorem wT_S2_mem : wT.S2.mem =
    [lenW, ⟨3, 8, 4, .un .trunc .W32 (.var 22)⟩, ⟨3, 0, 8, .var Reg64.rsi.idx⟩, tagW] := by
  decide +kernel
theorem wT_S3_mem : wT.S3.mem = [tagW] := by decide +kernel

/-- RSP at the stop leaves: above the return slot of the call. -/
theorem wE_S3_rsp : wE.S3.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The entry walk's writes into the frame. -/
theorem wE_S0_writes : writesWithin wE.S0 lim0 = true := by decide +kernel
theorem wP_S0_mem : wP.S0.mem = [] := by decide +kernel
theorem wP_S1_mem : wP.S1.mem =
    [lenW, ⟨2, 8, 4, .un .trunc .W32 (.var 22)⟩, ⟨2, 0, 8, .var Reg64.rsi.idx⟩] := by
  decide +kernel

end

end ProverX64V3Clmul.Hints.Insert
