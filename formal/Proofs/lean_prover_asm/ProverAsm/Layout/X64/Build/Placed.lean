module

public import ProverAsm.Layout.X64.Build.Spec
public import ProverAsm.Witness.X64.BlockLanes.Spec
public import ProverAsm.Witness.X64.Lanes.Spec
public import ProverAsm.Witness.X64.Linear.Spec
public import ProverAsm.Heavy

/-!
# The build fragment's witness callees, from their placements

`BuildSpec` takes three contracts of the Keccak GKR witness's code as hypotheses: `run`'s `lanes`
closure's (`LanesSpec`), `positions::linear`'s (`LinearSpec`) and `block_lanes_into`'s
(`BlockLanesIntoSpec`). Each is proved from its code's placement:

- `witnessCallees_placed`: the three contracts from the four placements (`block_lanes_into`, its
  `lanes` closure, `run`'s `lanes` closure, `linear`) and the runtime's contracts (`Contracts`) at
  the jobs' stack `Sj`: `memcpy` for `run`'s closure (`lanes_spec`, `Sj + 1328` bytes), `malloc`,
  `calloc` and `free` for `block_lanes_into` (`blockLanesInto_spec`, `Sj + 1400` bytes), with
  `linear`'s stack in `Sj`;
- `build_spec_placed_two`: `build_spec_two` with those three hypotheses discharged, at `Sl = Sj + 1328` and
  `Sb = Sj + 1400`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Statement.Keccak (LinearSpec linearStack)

@[expose] public section

section
variable [Host]

/-- **The witness's callees of the build** meet their contracts, from their placements and the
runtime's contracts at `Sj` bytes, `linear`'s stack among them. -/
theorem witnessCallees_placed {kB kBL kL kLin : Nat}
    (hpB : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kB)
    (hpBL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kBL)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    {rt : Runtime} {Sj : Nat} {tb cell : BitVec 64} {off : Nat} (hC : Contracts rt Sj tb cell off)
    (hl : linearStack ≤ Sj) :
    ProverAsm.Witness.X64.Lanes.LanesSpec (Sj + 1328) ∧ LinearSpec ∧ BlockLanesIntoSpec rt (Sj + 1400) := by
  obtain ⟨hcpy, -, -, -, hms, hcs, -, -, hfs, -⟩ := hC
  have hlin := ProverAsm.Witness.X64.Linear.linear_spec hpLin
  have hc : 744 ≤ Sj := Nat.le_trans (by decide) hl
  exact ⟨ProverAsm.Witness.X64.Lanes.lanes_spec hpL hcpy, hlin,
    ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_spec hpB hpBL hms hcs hfs hlin le_rfl hl hc⟩

/-- **The build's contract for two threads or more** at `prove_execution`'s placement, the witness's callees placed: as
`BuildSpecAt` at `Sl = Sj + 1328` and `Sb = Sj + 1400`, with no hypothesis on `LanesSpec`,
`LinearSpec` or `BlockLanesIntoSpec`, and `linear`'s stack within `Sj`. -/
theorem build_spec_placed_two {T : Nat} [Fact (2 ≤ T)] {k kB kBL kL kLin : Nat} (hp : Placed code k)
    (hpB : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kB)
    (hpBL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kBL)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    {rt : Runtime} {S Sj Sp Sf Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    (hearly : ∀ σs pool wp (sc : Scratches) a m0, sc.off = off →
      BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 → Early k rt S σs T pool wp cell tb sc a m0)
    (hrest : ∀ σs pool wp sc a m0 M, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 → Link4 a M →
      Rest k rt S σs T pool wp cell tb sc a m0 (RunD rt σs T pool wp cell sc m0 (tkB a)) M)
    (hl : linearStack ≤ Sj) (hSb : Sj + 1400 + 8 ≤ S) (hSj : Sj + drainFrame + 8 ≤ S) (hSp : Sp + 8 ≤ S)
    (hSf : Sf + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hC : Contracts rt Sj tb cell off)
    (hg : GPowersJobSpec rt Sj off cell) (hpt : PadTailJobSpec rt Sj off cell)
    (hmi : MemoryImageJobSpec rt Sj off cell) (hbc : BytecodeCountersJobSpec rt Sj off cell)
    (hnc : NCommittedSpec) (hpad : PaddingSpec rt Sp) (hTF : TableFillSpec rt Sf cell tb off)
    (hsort : ProverAsm.Contract.Sort.IpnsortSpec rt Ss) :
    ∀ σ pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a)
        (BuildPost rt S σ T pool wp cell tb sc proveBuildLoc a) := by
  obtain ⟨hL, hLin, hB⟩ := witnessCallees_placed hpB hpBL hpL hpLin hC hl
  exact build_spec_two (Sl := Sj + 1328) (Sb := Sj + 1400) hp hearly hrest hSb hSj hSp hSf hSs hC hg hpt hmi hbc
    hL hLin hB hnc hpad hTF hsort

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.witnessCallees_placed
#guard_axioms ProverAsm.Layout.X64.Build.build_spec_placed_two
