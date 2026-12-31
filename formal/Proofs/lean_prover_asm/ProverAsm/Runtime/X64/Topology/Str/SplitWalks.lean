module

public import ProverAsm.Runtime.X64.Topology.Str.Kit
public meta import ProverAsm.Runtime.X64.Topology.Str.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.SplitNextBack
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.SplitNextBack
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `core::str::iter::SplitInternal::<char>::next_back`: the walks

The entry saves the registers and loads the split's fields (to `51`). From `51` to `119` or `165` the code only reads:
it looks for the separator from the back, first at most 15 bytes (`74`), then 16 at a time (`92`), then the rest
(`112`). At `119` it has found one, and asks `bcmp` whether the character is there (`138` is its return); at `165` there
is none.

Regions of the entry's, the call's and the returns' walks: `0` the frame, 128 bytes below the entry's RSP (six pushes,
72 bytes, a callee's return slot) and the return address; `1` the split; read only, `2` the constant and `3` the GOT
slot of `bcmp`. The search's: `0` the frame from RSP on, `1` the split, `2` the constant, `3` the bytes read next, all
read only.

The split's flag "a last empty part counts" is `1`, so the recursive call is dead.
-/

namespace ProverAsm.Runtime.Topo.SplitBack

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.Runtime.SplitNextBack

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [51, 69, 74, 85, 92, 106, 112, 119, 165]

/-! ## The entry, the call, the returns -/

/-- What is known of memory: `bcmp`'s slot and the split's two constant bytes. -/
def base : List Write := [⟨3, 0, 8, .label "bcmp"⟩, ⟨1, 56, 1, .lit 1⟩, ⟨1, 64, 1, .lit 1⟩]

/-- The frame's slots from the entry on, besides `base`: the separator's address and its size. -/
def slots : List Write := [⟨0, 48, 8, .ptr 1 48⟩, ⟨0, 72, 8, .lit 1⟩]

/-- Those and the split's address, saved over the call. -/
def slots2 : List Write := slots ++ [⟨0, 32, 8, .ptr 1 0⟩]

/-- A state with the known registers `regs`. -/
abbrev cut (kn : List Write) (regs : List (Reg64 × Sym)) : SState :=
  wst [136, 72, 16, 8] [2, 3] regs [(splitPool, 2), (gotLabel "bcmp", 3)] kn [] [alignFact 2 16]

/-- The entry's registers. -/
def regs0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]

/-- The body's registers. -/
def regs1 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 120), (.rdi, .ptr 1 0), (.r15, .lit 0)]

/-- The registers after the call. -/
def regs2 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 120)]

/-! ## The search -/

/-- A state of the search, with the `w` bytes that the alias places. -/
def look (w : Nat) (al : List (Sym × Nat × Int)) : SState :=
  roCut ([128, 72, 16] ++ if w = 0 then [] else [w])
    [(.rsp, .ptr 0 0), (.rbp, .ptr 0 112), (.rdi, .ptr 1 0), (.r15, .lit 0)] [] [] al
    [(.mm0, mkLanes 8 (Sym.vreg .mm0)), (.mm3, mkLanes 8 (Sym.vreg .mm3))]

/-- The separator's address, from its slot. -/
def alSep : Sym × Nat × Int := (.load 0 40 8, 1, 48)

/-- The next byte of the first loop, of the 16-byte loop, of the last loop. -/
def al74 : Sym × Nat × Int := (.reg .r12, 3, 0)

@[inherit_doc al74]
def al92 : Sym × Nat × Int := (.bin .add .W64 (.reg .rbx) (.reg .r8), 3, 23)

@[inherit_doc al74]
def al112 : Sym × Nat × Int := (.bin .add .W64 (.reg .rbx) (.reg .rsi), 3, 8)

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts 0 (cut (base ++ []) regs0)
sym_walk wDone := run code jumpTargets cuts 0 (wst [136, 72] [] regs0 [] [⟨1, 65, 1, .lit 1⟩])
sym_walk w119 := run code jumpTargets cuts 119 (cut (base ++ slots) regs1)
sym_walk w165 := run code jumpTargets cuts 165 (cut (base ++ slots) regs1)
sym_walk w138 := run code jumpTargets cuts 138 (cut (base ++ slots2) regs2)
sym_walk w51 := run code jumpTargets cuts 51 (look 0 [alSep])
sym_walk w69 := run code jumpTargets cuts 69 (look 0 [])
sym_walk w74e := run code jumpTargets cuts 74 (look 0 [])
sym_walk w74 := run code jumpTargets cuts 74 (look 1 [al74])
sym_walk w85 := run code jumpTargets cuts 85 (look 0 [])
sym_walk w92e := run code jumpTargets cuts 92 (look 0 [])
sym_walk w92 := run code jumpTargets cuts 92 (look 16 [al92])
sym_walk w106 := run code jumpTargets cuts 106 (look 0 [])
sym_walk w112e := run code jumpTargets cuts 112 (look 0 [])
sym_walk w112 := run code jumpTargets cuts 112 (look 1 [al112])

end ProverAsm.Runtime.Topo.SplitBack
