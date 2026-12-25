module

public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Frame
public import ProverAsm.Commit.X64.RunLayers.Driver.Radix

/-!
# `GatheredPass::run`'s closure: the inlined `run_layers`, by radix

The first staged block's `run_layers` is inlined (`src` and `live` absent): layer by layer, a sweep of radix `2^r`
(`r` of `1` to `3`) calls its closure once a block. The head picks the radix (`radS`) and lays out the closure's
captures in the frame (`slotS`); the loop calls the closure on block RBX (`callOk`); after a call the code takes the
next block, or the next layer, or leaves (`retOk`).

The walks run from one state (`rlS`): the frame from the return address's slot, 8 bytes below RSP (region `0`); an
offset above RSP is `8` more in the region.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Commit.X64.RunLayers.Driver (radSym)

@[expose] public section

/-- The bytes of the frame the inlined `run_layers` uses, from the return address's slot. -/
abbrev rlN : Nat := 464

/-- The state of the walks. -/
def rlS : SState := init [rlN] [(.rsp, .ptr 0 8)]

/-- The loop over the blocks of a sweep of radix `2^r`. -/
def rlHead (r : Nat) : Nat := if r = 1 then 1150 else if r = 2 then 1116 else 1083
/-- After its closure's call. -/
def rlRet (r : Nat) : Nat := if r = 1 then 1155 else if r = 2 then 1121 else 1088
/-- Its closure. -/
def rlLbl (r : Nat) : Label :=
  if r = 1 then
    "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss2_0B8_"
  else if r = 2 then
    "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss1_0B8_"
  else "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss0_0B8_"

/-- The layers left. -/
def leftR : Sym := .bin .sub .W64 (.reg .r14) (.reg .rax)
/-- The radix's logarithm. -/
def radS : Sym := radSym leftR
/-- The blocks of the layer. -/
def nbR : Sym := .bin .shl .W64 (.lit 1) (.bin .sub .W32 (.un .trunc .W32 (.reg .rax)) (.reg .rbp))

/-- The closure's nine captures, in its order. -/
def capS (r : Nat) : List Sym :=
  let self := .reg .r12; let layer := .ptr 0 144; let global := .ptr 0 360; let be := .ptr 0 264
  let buf := .load 0 56 8; let len := .load 0 80 8; let src := .ptr 0 344; let slab := .ptr 0 208; let n := .ptr 0 232
  if r = 1 then [self, layer, global, be, src, buf, len, slab, n]
  else if r = 2 then [global, self, layer, be, buf, len, src, slab, n]
  else [self, layer, global, be, buf, len, src, slab, n]

/-- The offsets above RSP the head writes: the blocks, `block_elems`, `global`, the slab's rows, the captures. -/
def slotR : List Nat := [448, 256, 352, 360, 200, 264, 272, 280, 288, 296, 304, 312, 320, 328]

/-- The words the head writes, in `slotR`'s order. -/
def slotS (r : Nat) : List Sym :=
  [nbR, .bin .shl .W64 (.load 0 232 8) leftR, .ptr 0 448, .ptr 0 456,
    .bin .shr .W64 (.bin .shl .W64 (.lit 1) leftR) (.lit r)] ++ capS r

/-- A state holds the word `v` at the offset `o` above RSP. -/
def putAt (S : SState) (o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun u ↦ findWrite 0 (o + 8 + u) S.mem == some (v, u)

/-- The registers kept through the sweeps: the table, the layers' end, the first layer, the pass. -/
def rlKeep : List Reg64 := [.r12, .r14, .rbp, .r15]

/-- The head's tests, for the radix `2^r`. -/
def radC (r : Nat) : List (SBool × Bool) :=
  if r = 2 then [(.cmp .eq .W64 radS (.lit 2), true)]
  else [(.not (.cmp .eq .W64 radS (.lit 3)), r == 1), (.cmp .eq .W64 radS (.lit 2), false)]

/-- **A layer's head**, to the loop over the blocks of its sweep. -/
def layerOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ [1, 2, 3].any fun r ↦ lf.stop == .at (rlHead r) && lf.conds == radC r &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rbx == some (.lit 0) && lf.S.reg .r13 == some nbR &&
    rlKeep.all (fun q ↦ lf.S.reg q == some (.reg q)) &&
    (slotR.zip (slotS r)).all (fun p ↦ putAt lf.S p.1 p.2) &&
    writesWithin lf.S (slotR.map fun o ↦ (0, o + 8, o + 16))

/-- **A block's call.** -/
def blkOk (r : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.stop == .call (rlLbl r) (rlRet r) && lf.S.reg .rdi == some (.ptr 0 272) &&
    lf.S.reg .rsi == some (.reg .rbx) && lf.S.reg .rsp == some (.ptr 0 0) &&
    ([Reg64.rbx, .r13] ++ rlKeep).all (fun q ↦ lf.S.reg q == some (.reg q)) && writesWithin lf.S [(0, 0, 8)]

/-- The next block. -/
def nextB : Sym := .bin .add .W64 (.reg .rbx) (.lit 1)
/-- One more block. -/
def moreB : SBool := .not (.cmp .eq .W64 (.reg .r13) nextB)
/-- The next layer. -/
def nextL (r : Nat) : Sym :=
  if r = 1 then .bin .add .W64 (.load 0 144 8) (.lit 1) else .bin .add .W64 (.lit r) (.load 0 144 8)
/-- No layer left. -/
def endL (r : Nat) : SBool := .not (.cmp .ult .W64 (nextL r) (.reg .r14))

/-- **After a call**: the next block; or the next layer, its source cleared, to its head or the end. -/
def backOk (r : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.S.reg .rsp == some (.ptr 0 8) && rlKeep.all (fun q ↦ lf.S.reg q == some (.reg q)) &&
    ((lf.conds == [(moreB, true)] && lf.stop == .at (rlHead r) && lf.S.mem == [] && lf.S.reg .rbx == some nextB &&
        lf.S.reg .r13 == some (.reg .r13)) ||
      [true, false].any fun b ↦ lf.conds == [(endL r, b), (moreB, false)] &&
        lf.stop == .at (if b then 1203 else 1029) && lf.S.reg .rax == some (nextL r) &&
        putAt lf.S 136 (nextL r) && putAt lf.S 336 (.lit 0) && writesWithin lf.S [(0, 144, 152), (0, 344, 352)])

/-- **The walks** in `code`, with their checks. -/
structure RlCode (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) : Prop where
  layer : ∃ lv, run code jt cuts 1029 rlS = some lv ∧ layerOk lv = true
  blk : ∀ r ∈ [1, 2, 3], ∃ lv, run code jt cuts (rlHead r) rlS = some lv ∧ blkOk r lv = true
  back : ∀ r ∈ [1, 2, 3], ∃ lv, run code jt cuts (rlRet r) rlS = some lv ∧ backOk r lv = true

end

end ProverX64V3Clmul.Ntt.Gathered
