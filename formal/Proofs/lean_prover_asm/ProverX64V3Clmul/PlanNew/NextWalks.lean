module

public import Elf.X64.Sym.Walk
public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext

/-!
# The hints' iterator, run by the symbolic executor (x86-64)

`Plan::new`'s hints' iterator (`ExecutePlanNext.code`, 308 directives) from cut to cut. Region `0`
is the frame after the prologue: 144 bytes from RSP (88 of locals, the six saved registers, the
return address). The cuts (directive indices):

- `0`: the entry; `16` (`L2`): the front hints' iterator; `22` (`L3`): the lists' iterator, `27` its
  list's read; `50` (`L10`): a hint;
- `89` (`L17`): two bytes of the name's hash, `105` (`L19`): its last byte, `113` (`L21`): the hash
  done;
- `125` (`L22`): a group of the index's probe, `146`: a matching byte's bucket, `157`: `bcmp`'s
  return, `162` (`L26`): the next matching byte;
- `184` (`L39`): the hit, `190` (`L41`): the name's count;
- `204` (`L29`): the miss, `281`: `reserve_rehash`'s return, `297`: `grow_one`'s return, `211`
  (`L33`): the name pushed, `263` (`L35`): a group of the insert slot's search, `231`: the slot's
  control byte, `306`: the fix-up's, `234` (`L38`): the slot written.
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecutePlanNext

@[expose] public section

/-- The walks' cuts. -/
def nCuts : List Nat := [16, 22, 27, 50, 89, 105, 113, 125, 146, 157, 162, 184, 190, 204, 211, 231, 237,
  244, 256, 263, 266, 281, 297, 302, 306]

/-- The frame, from 8 below RSP (where a call pushes its return address): RSP at its offset `8`, the
locals' 16-aligned spills at offsets `56` and `72`. -/
def frR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8)]

def frB : List (Sym × Nat) := [alignFactAt 0 56 16, alignFactAt 0 72 16]

/-- The frame's bytes: 8 below RSP, 88 of locals, the six saved registers, the return address. -/
def frN : Nat := 152

/-- At the entry: region 0 the frame (RSP at its offset `144`, the return address), region 1 the
iterator (RDI, 72 bytes). -/
def entS : SState := init [frN, 72] [(.rsp, .ptr 0 144), (.rdi, .ptr 1 0)]

/-- The frame and the iterator (RDI). -/
def itS : SState := init [frN, 72] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

/-- At a list's read: the frame, the iterator, region 2 the list's slice (RSI, 16 bytes). -/
def listS : SState := initRo [2] [frN, 72, 16] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]

/-- At a hint: the frame, the iterator, region 2 the hint (RCX, 40 bytes, read only), region 3 the
printing flag (the iterator's word at `16`). -/
def hintS : SState :=
  initRo [2] [frN, 72, 40, 1] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rcx, .ptr 2 0)] [] []
    [(.load 1 16 8, 3, 0)]

/-- At two bytes of the name's hash: the frame, region 1 the two bytes (RSI). -/
def b2S : SState := initRo [1] [frN, 2] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]

/-- At the name's last byte: the frame, region 1 the byte (RSI). -/
def b1S : SState := initRo [1] [frN, 1] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]

/-- At the hash done: the frame, region 1 the index's header (R10). -/
def hashS : SState := init [frN, 32] [(.rsp, .ptr 0 8), (.r10, .ptr 1 0)]

/-- XMM1's to XMM3's lanes, as they are. -/
def x1L : List Sym := mkLanes 8 (Sym.vreg .mm1)

def x2L : List Sym := mkLanes 8 (Sym.vreg .mm2)

def x3L : List Sym := mkLanes 8 (Sym.vreg .mm3)

/-- `S` with XMM1 to XMM3 their atoms. -/
def withX (S : SState) : SState := ((S.setVReg .mm1 x1L).setVReg .mm2 x2L).setVReg .mm3 x3L

/-- At a group of the probe: the frame, region 1 the group's 16 control bytes at `R15 + (RBP & RDX)`. -/
def grpS : SState :=
  withX (initRo [1] [frN, 16] frR [] frB
    [(mkAdd64 (.reg .r15) (mkBin .and .W64 (.reg .rbp) (.reg .rdx)), 1, 0)])

/-- At a matching byte's bucket: the frame, region 1 the bucket's 24 bytes, 24 below `R15 + 8 RAX`,
region 2 `bcmp`'s GOT slot. -/
def bktS : SState :=
  withX (initRo [1, 2] [frN, 24, 8] frR [(gotLabel "bcmp", 2)] frB
    [(mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .rax) (.lit 8)), 1, 24)])

/-- The frame alone (with the vector registers). -/
def frS : SState := withX (init [frN] frR [] frB)

/-- At the hit: the frame, the iterator, region 2 the names' header (the iterator's word at `8`),
region 3 the bucket's 24 bytes, below RBX. -/
def hitS : SState :=
  initRo [3] [frN, 72, 24, 24] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rbx, .ptr 3 24)] [] []
    [(.load 1 8 8, 2, 0)]

/-- `3 · r`, as `lea (%r, %r, 2)` computes it. -/
def tri3 (r : Reg64) : Sym := .bin .add .W64 (.reg r) (.bin .mul .W64 (.reg r) (.lit 2))

/-- At the name's count: the frame, region 1 the names' header (R12), region 2 the name's entry
`RDX` (24 bytes). -/
def cntS : SState :=
  init [frN, 24, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)] [] []
    [(mkAdd64 (.load 1 8 8) (mkBin .mul .W64 (tri3 .rdx) (.lit 8)), 2, 0)]

/-- At the miss: the frame, the iterator, region 2 the index's header (R10), region 3 the names'
header (the iterator's word at `8`). -/
def missS : SState :=
  withX (init [frN, 72, 32, 24] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.r10, .ptr 2 0)] [] frB
    [(.load 1 8 8, 3, 0)])

/-- After `reserve_rehash`: the frame, the iterator (RBX), region 2 the names' header. -/
def rhS : SState :=
  withX (init [frN, 72, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] frB [(.load 1 8 8, 2, 0)])

/-- At the name's push: the frame, region 1 the index's header (R10), region 2 the names' header
(R12), region 3 the new name's entry (`R14`), region 4 the insert's first group. -/
def pushS : SState :=
  init [frN, 32, 24, 24, 16] [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .ptr 2 0)] [] []
    [(mkAdd64 (.load 2 8 8) (mkBin .mul .W64 (tri3 .r14) (.lit 8)), 3, 0),
     (mkAdd64 (.load 1 0 8) (mkBin .and .W64 (.reg .r9) (.load 1 8 8)), 4, 0)]

/-- At a group of the insert slot's search: the frame, region 1 the group at `RAX + R9`. -/
def slotGrpS : SState :=
  initRo [1] [frN, 16] frR [] [] [(mkAdd64 (.reg .rax) (.reg .r9), 1, 0)]

/-- At the slot's control byte: the frame, region 1 the byte at `RAX + RDX`. -/
def slotS : SState :=
  initRo [1] [frN, 1] frR [] [] [(mkAdd64 (.reg .rax) (.reg .rdx), 1, 0)]

/-- At the fix-up: the frame, region 1 the first group (RAX, 16-aligned). -/
def fixS : SState := initRo [1] [frN, 16] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)] [] [alignFact 1 16]

/-- At the slot's control bytes' writes: the frame, region 1 the slot's control byte (`RAX + RDX`),
region 2 its mirror (`RAX + RDI + 16`). -/
def ctrlS : SState :=
  init [frN, 1, 1] frR [] []
    [(mkAdd64 (.reg .rax) (.reg .rdx), 1, 0), (mkAdd64 (.reg .rax) (.reg .rdi), 2, -16)]

/-- At the bucket's write: the frame, region 1 the index's header (R10), region 2 the names' header
(R12), region 3 the bucket (24 below `RAX + 8 RCX`, and RBX), region 4 the constant `.LCPI557_0`. -/
def bktWS : SState :=
  initRo [4] [frN, 32, 24, 24, 16] [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.r12, .ptr 2 0), (.rbx, .ptr 3 24)]
    [(".LCPI557_0", 4)] [alignFact 4 16]
    [(mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .rcx) (.lit 8)), 3, 24)]

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) nCuts 0 entS
sym_walk wL2 := run code (jumpTable code) nCuts 16 itS
sym_walk wL3 := run code (jumpTable code) nCuts 22 itS
sym_walk wList := run code (jumpTable code) nCuts 27 listS
sym_walk wHint := run code (jumpTable code) nCuts 50 hintS
sym_walk wB2 := run code (jumpTable code) nCuts 89 b2S
sym_walk wB1 := run code (jumpTable code) nCuts 105 b1S
sym_walk wHash := run code (jumpTable code) nCuts 113 hashS
sym_walk wGrp := run code (jumpTable code) nCuts 125 grpS
sym_walk wBkt := run code (jumpTable code) nCuts 146 bktS
sym_walk wCmp := run code (jumpTable code) nCuts 157 frS
sym_walk wNext := run code (jumpTable code) nCuts 162 frS
sym_walk wHit := run code (jumpTable code) nCuts 184 hitS
sym_walk wCnt := run code (jumpTable code) nCuts 190 cntS
sym_walk wMiss := run code (jumpTable code) nCuts 204 missS
sym_walk wRh := run code (jumpTable code) nCuts 281 rhS
sym_walk wGo := run code (jumpTable code) nCuts 297 frS
sym_walk wPush := run code (jumpTable code) nCuts 211 pushS
sym_walk wSlotNx := run code (jumpTable code) nCuts 263 frS
sym_walk wSlotGrp := run code (jumpTable code) nCuts 266 slotGrpS
sym_walk wSlot := run code (jumpTable code) nCuts 231 slotS
sym_walk wFix0 := run code (jumpTable code) nCuts 302 fixS
sym_walk wFix := run code (jumpTable code) nCuts 306 slotS
sym_walk wSet := run code (jumpTable code) nCuts 234 frS
sym_walk wCtrl := run code (jumpTable code) nCuts 237 ctrlS
sym_walk wBktW := run code (jumpTable code) nCuts 244 bktWS
sym_walk wPanic := run code (jumpTable code) nCuts 256 frS

end ProverX64V3Clmul.PlanNew
