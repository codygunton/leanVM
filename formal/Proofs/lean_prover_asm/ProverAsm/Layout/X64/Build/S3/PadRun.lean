module

public import ProverAsm.Layout.X64.Build.S3.WinsRun
public import ProverAsm.Layout.X64.Build.S3.Wins
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.S3.Cuts
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S3.PadCuts
public import ProverAsm.Commit.X64.Keep.PlanArith
public import ProverAsm.Layout.X64.Build.T.Tables
public import ProverAsm.Layout.X64.Build.S3.Rows

/-!
# S3's end (x86-64): the facts at D3's start (1856)

- `RowsAt`: the rows' numbers. `PadAt`: the padding block's lanes. `PD`: the facts at D3's start.
- `winsAt_of_eq`: the windows are in memory where their bytes are kept. `blocks_len`: the count of the steps' lanes.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- **The rows' numbers**: `2 ^ L` rounded rows, `L` the model's log; the states' length is theirs. -/
structure RowsAt (a : BuildArgs) (L : Nat) (g : Nat → BitVec 64) : Prop where
  log : nStepsLog a.blocks.size = L
  nine : 9 ≤ L
  small : L ≤ 57
  le : a.blocks.size ≤ 2 ^ L
  steps : stepsOf a = 2 ^ L
  n : g 29 = BitVec.ofNat 64 a.blocks.size
  exec : g 205 = g 29
  rows : g 212 = BitVec.ofNat 64 (2 ^ L)
  blks : g 213 = BitVec.ofNat 64 (2 ^ L / 512)
  lg : g 214 = BitVec.ofNat 64 L
  size : a.blocks.size = a.trace.keccak.size

/-- A task of D3 past the inputs. -/
def Past3 (a : BuildArgs) (L : Nat) : Prop := (a.blocks.size + 511) / 512 < 2 ^ L / 512

/-- **The padding block's lanes**: the `Vec` of `block_lanes_into`, its capacity ghost 206, its buffer 207: live, no
worker's line, of bytes that the runtime could give, apart from the build's blocks. -/
structure PadAt [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64)
    (σ : RtState) (ba : BufAddrs) (b : Bufs)
    (d : MachineData) : Prop where
  live : (g 207, 8 * (g 206).toNat) ∈ σ.live
  cap : blockLanesWords 12 ≤ (g 206).toNat ∧ (g 206).toNat < 2 ^ 63
  len : g 208 = BitVec.ofNat 64 (blockLanesWords 12)
  line : ∀ i < T, (g 207, 8 * (g 206).toNat) ≠ lineBlock (sc.lines i)
  loose : ∀ q, InRange (g 207) (8 * (g 206).toNat) q → LooseF σ0 T sc [] m0 q
  apart : ∀ x ∈ blocksE g ba b, BlockApart x (g 207, 8 * (g 206).toNat)
  words : ∀ i < blockLanesWords 12, WordAt d.dmem (g 207 + BitVec.ofNat 64 (8 * i)) 8
    ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto 12 #[] none ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col i).toNat

/-- **The facts at D3's start**: `build`'s windows, the rows' numbers, the padding `Vec`: none (its capacity's word
`-1`), or `PadAt` with its pointer for D3 (ghost 209) and in R13 (ghost 211). -/
def PD [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L, RowsAt a L g ∧ (g 206 = BitVec.allOnes 64 ∧ ¬ Past3 a L ∧ PV cold rt S σ0 T pool wp cell sc a cd tb m0 noX g d ∨
    (g 209 = g 207 ∧ g 211 = g 207) ∧ Past3 a L ∧ PV cold rt S σ0 T pool wp cell sc a cd tb m0 (PadAt σ0 T sc m0 g) g d)

end

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {g g' : Nat → BitVec 64} {st st1 : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData →
      Prop} {L : Nat}
  {X X' : RtState → BufAddrs → Bufs → MachineData → Prop}

omit [Host] in
/-- The windows in memories that agree on them. -/
theorem winsAt_of_eq {d d' : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (h : WinsAt d wa ba wins)
    (he : ∀ q, InRange wa (16 * nCols) q → d'.get? q = d.get? q) : WinsAt d' wa ba wins := by
  refine ⟨h.1, fun c hc ↦ ?_⟩
  have hcn : c < nCols := by rw [← h.1]; exact hc
  have hu : ∀ {o v : Nat}, o + 8 ≤ 16 → UsizeAt d (off wa (16 * c + o)) v → UsizeAt d' (off wa (16 * c + o)) v :=
    fun {o v} ho hv ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi ↦
        he _ (by rw [off, add_ofNat_add]; exact inR _ (by omega))
  obtain ⟨w1, w2⟩ := h.2 c hc
  exact ⟨hu (by decide) w1, fun hl ↦ hu (o := 0) (by decide) (w2 hl)⟩

/-- **The `Blocks`' length** (ghost 29). -/
theorem blocks_len (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {d : MachineData}
    (hB : PB cd it m0 g d) :
    g 29 = BitVec.ofNat 64 a.blocks.size ∧ a.blocks.size ≤ 2 ^ 57 := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  obtain ⟨-, -, ⟨-, c3, hs, -⟩, -⟩ := h.args
  refine ⟨?_, hs⟩
  rw [hσ 29 (by omega) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 29 = .load 2 16 8 from rfl]
  exact ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c3)

end

end

end ProverAsm.Layout.X64.Build.S3
