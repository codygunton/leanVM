module

public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the walks' states

A copy's walks run in the environment of the machine at each walk's start (`LoopEnv.env`): region
`0` the frame from `R - 8` (a frame offset `o` is its byte `o + 8`), `1` the segment, `2` the shared
`GPow` (read-only); then the walk's own (`ex`, from `3`, read-only). Each state knows the
segment's address at `0(%rsp)`, the cache's at `496(%rsp)` and the `GPow`'s at the segment's
`184`; XMM0 to XMM2 are their atoms (the cache probe's vector registers).

- `sNone`: no region of its own;
- `sTag t i`: the tag byte at `t + i`;
- `sSlot p i`: the index's slot at `p + 16 i`;
- `sGrp`: the cache's group of 16 control bytes at `RDX + (RCX & RSI)` (`grpAt c m`);
- `sBkt r`: the cache's bucket, 16 below `r` (`-16(%r9)`).

`Quiet S ks`: a leaf without stores, RSP `R`, the registers `ks` kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The fixed regions' sizes: the frame, the segment, the `GPow`. -/
def gSizes : List Nat := [2808, 272, 648]

/-- The words every walk knows: the segment at `0(%rsp)`, the cache at `496(%rsp)`, the `GPow`
at the segment's `184`. -/
def gWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 504, 8, .ptr 1 192⟩, ⟨1, 184, 8, .ptr 2 0⟩]

/-- XMM0 to XMM2 their atoms. -/
def withX (S : SState) : SState :=
  ((S.setVReg .mm0 (mkLanes 8 (Sym.vreg .mm0))).setVReg .mm1 (mkLanes 8 (Sym.vreg .mm1))).setVReg
    .mm2 (mkLanes 8 (Sym.vreg .mm2))

/-- The read-only regions of a walk with `n` regions of its own: the `GPow` and those. -/
def gRo (n : Nat) : List Nat := 2 :: (List.range n).map (3 + ·)

/-- A walk's state: the fixed regions and `ex` (read-only), the registers `regs`, the aliases
`al`. -/
def gS (ex : List Nat) (regs : List (Reg64 × Sym) := []) (al : List (Sym × Nat × Int) := []) :
    SState :=
  withX (LoopEnv.state gSizes gWords ex (gRo ex.length) regs [] al)

/-- RAX the `GPow`. -/
def raxG : List (Reg64 × Sym) := [(.rax, .ptr 2 0)]

/-- No region of its own, the registers `regs`. -/
def sNone (regs : List (Reg64 × Sym) := raxG) : SState := gS [] regs

/-- The tag byte at `t + i`. -/
def tagAt (t i : Reg64) : Sym := .bin .add .W64 (.reg t) (.reg i)

def sTag (t i : Reg64) : SState := gS [1] raxG [(tagAt t i, 3, 0)]

/-- The slot at `p + 16 i`. -/
def slotAt (p i : Reg64) : Sym := .bin .add .W64 (.reg p) (.bin .shl .W64 (.reg i) (.lit 4))

def sSlot (p i : Reg64) : SState := gS [16] raxG [(slotAt p i, 3, 0)]

/-- The group at `c + (RCX & RSI)`. -/
def grpAt (c : Reg64) : Sym := mkAdd64 (.reg c) (mkBin .and .W64 (.reg .rcx) (.reg .rsi))

def sGrp (c : Reg64) : SState := gS [16] raxG [(grpAt c, 3, 0)]

/-- The bucket, 16 below `r`. -/
def sBkt (r : Reg64) : SState := gS [16] raxG [(.reg r, 3, 16)]

/-- **A quiet leaf**: no store, RSP `R`, the registers `ks` kept. -/
def Quiet (S : SState) (ks : List Reg64) : Prop :=
  S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ ks, S.reg r = some (.reg r)

instance (S : SState) (ks : List Reg64) : Decidable (Quiet S ks) := by
  unfold Quiet; infer_instance

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
