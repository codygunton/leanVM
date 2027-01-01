module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Main.Facts

/-!
# `driftsort_main`: the facts its cuts carry

Over the slice `xs` of `n` entries at `v` (the entry's RDI), the scratch's entries `rN n` (ghost
20). The runtime goes from the entry's `σ0` to a state whose live blocks are the entry's and, above
128 entries, the scratch's block (`RtAt`, `NewBlk`).

- `PMa`, `PPm`: the call of `malloc` of `32 rN n` bytes and its result (ghost 23);
- `PDs`: the call of `drift::sort` on `xs` with the scratch (`Scr`: the frame's 128 entries at its
  offset 32, or the block of `rN n` entries);
- `PRd`: after it, `v` a permutation of `xs`; `PX`: after the block's `free`, the live blocks the
  entry's.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Main

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

@[expose] public section

/-- At the call of `malloc`: `rN n` above 128, `max(rN n, 48)` (ghost 21) is it, its bytes (ghost
22); `v` holds `xs`; the runtime as at the entry. -/
def PMa [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧ 128 < rN xs.length ∧ (g 21).toNat = rN xs.length ∧
    (g 22).toNat = 32 * rN xs.length ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) xs ∧ RtAt rt σ0 m0 σ0 d ∧
    HoleKept m0 d

/-- After `malloc`: RAX (ghost 23) null with the live blocks as they were, or a block of `32 rN n`
bytes handed out, now live. -/
def PPm [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧ 128 < rN xs.length ∧ (g 21).toNat = rN xs.length ∧
    ElemsAt EntAt 32 d.dmem (reg m0 .rdi) xs ∧ HoleKept m0 d ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧
      ((g 23 = 0 ∧ σ.live = σ0.live ∧ Host.refuses) ∨
        (g 23 ≠ 0 ∧ σ.live = (g 23, 32 * rN xs.length) :: σ0.live ∧
          NewBlk σ0 m0 σ d (g 23) (32 * rN xs.length)))

/-- The scratch at ghost 23 of `k` (ghost 21) entries: up to 128 entries the frame's at its offset
32, the live blocks the entry's; above, the block of `rN n` entries, live with the entry's. -/
def Scr (σ0 : RtState) (m0 : MachineData) (n : Nat) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  (rN n ≤ 128 ∧ g 23 = g 17 + BitVec.ofNat 64 32 ∧ (g 21).toNat = 128 ∧ σ.live = σ0.live) ∨
    (128 < rN n ∧ (g 21).toNat = rN n ∧ g 23 ≠ 0 ∧ σ.live = (g 23, 32 * rN n) :: σ0.live ∧
      NewBlk σ0 m0 σ d (g 23) (32 * rN n))

/-- At the call of `drift::sort`: `v` holds `xs`, the scratch. -/
def PDs [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) xs ∧
    HoleKept m0 d ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧ Scr σ0 m0 xs.length σ g d

/-- After `drift::sort`: `v` holds a permutation of `xs`, the scratch. -/
def PRd [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧
    (∃ ys : List Ent, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys) ∧
    HoleKept m0 d ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧ Scr σ0 m0 xs.length σ g d

/-- At the return: `v` holds a permutation of `xs`, the live blocks the entry's. -/
def PX [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Ent)
    (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∃ ys : List Ent, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys) ∧
    HoleKept m0 d ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧ σ.live = σ0.live

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Main
