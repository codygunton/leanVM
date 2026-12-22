module

public import ProverAsm.Bus.X64.Products.E.Facts
public import ProverAsm.Bus.X64.Products.RL.Cuts

/-!
# `gkr::prove_products_with`: what `RL`'s cuts carry

- `VecLive`: a `Vec`'s block, none when its capacity is `0`, else a live block the runtime handed out
  during the call, `sz` bytes an element;
- `TreesLive`: the three trees' states' blocks (their values and their runs, on ghosts
  `1700 + 10 t + i`, `i` the index of the word's offset in `stOffs`; the groups' `Vec` on `i = 7, 8`)
  live;
- `PR`: what every cut of a round's message carries: `Base`, the `Leaves`' ghosts, `D` at ghost 26,
  `IN_TASK`'s address and byte as at `bl` (`PBl.inTask`), the runtime at some `σ` that keeps the
  entry's live blocks, the pool ready, the trees' states live;
- `SplitEqLive`: the `SplitEq`'s three tables (`wSE`'s ghosts) live, from part a's `eqA` to part f's
  frees.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **A `Vec`'s block** of capacity `cap` at `ptr`, `sz` bytes an element: none when the capacity is
`0` (the pointer dangling), else live at `σ`, a block the runtime handed out during the call. -/
def VecLive (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (sz : Nat)
    (cap ptr : BitVec 64) : Prop :=
  cap = 0 ∨ ((ptr, sz * cap.toNat) ∈ σ.live ∧ NewBlk σ0 m0 σ d ptr (sz * cap.toNat))

/-- Tree `t`'s state's ghost `i`: the word at `tb t + stOffs[i]` (`i < 7`), the groups' capacity
(`i = 7`, at `tb t + 48`) and pointer (`i = 8`, at `tb t + 56`). -/
def stG (g : Nat → BitVec 64) (t i : Nat) : BitVec 64 := g (1700 + 10 * t + i)

/-- **The trees' states live**: each tree's values (24 bytes a value), runs (16 bytes a run) and
groups (1536 bytes a group). -/
def TreesLive (σ0 : RtState) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∀ t : Fin 3,
    VecLive σ0 m0 σ d 24 (stG g t 0) (stG g t 1) ∧ VecLive σ0 m0 σ d 16 (stG g t 3) (stG g t 4) ∧
      VecLive σ0 m0 σ d 1536 (stG g t 7) (stG g t 8)

/-- **The `SplitEq`'s tables live** (`wSE`): `lo` (capacity 1012, pointer 1002) and `hi` (1009,
1010), 24 bytes a value, and `lo` by groups (capacity `loQ`, `len / 8` of ghost 1000; pointer 1004),
192 bytes a group. -/
def SplitEqLive (σ0 : RtState) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  VecLive σ0 m0 σ d 24 (g 1012) (g 1002) ∧ VecLive σ0 m0 σ d 24 (g 1009) (g 1010) ∧
    VecLive σ0 m0 σ d 192 (g 1000 >>> 3) (g 1004)

/-- **At a cut of a round's message**: `Base`, the `Leaves`' ghosts, `D`, `IN_TASK`'s address (ghost
40 plus its `@DTPOFF`) the dispatcher's and its byte clear, the runtime at some `σ` that keeps the
entry's live blocks, the pool ready, the trees' states live and `X` (a part's own facts at `σ`). -/
structure PR [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  inTask : g 40 + (Kraken.Labels.label! E.dtp).toBitVec = sc.tbs 0 + dtpoff ∧
    WordAt d.dmem (sc.tbs 0 + dtpoff) 1 0
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ (∀ b ∈ σ0.live, b ∈ σ.live) ∧ PoolReady σ T pool wp cell sc d.dmem ∧
    TreesLive σ0 m0 σ g d ∧ X σ g d

end

end ProverAsm.Bus.X64.Products.RL
