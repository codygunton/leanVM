module

public import ProverAsm.Layout.X64.Build.Placed
public import ProverAsm.Layout.X64.Build.EarlyS2

/-!
# The build fragment's contract with `Early` from its segments

`build_spec_early_two`: `build_spec_placed_two` with `Early` from `early_of`: S1, D1, S2's allocations and the placements'
scan proved, from the runtime's contracts at the jobs' stack `Sj` (`Contracts`), `g_powers`' trampoline's
(`GPowersJobSpec`) and `do_reserve_and_handle`'s for the placements' pairs (`ReserveSpecFor`). What is left of
`Early` are the segments not yet proved: S2 past the scan (`SegS2b`), D2 (`SegD2`) and D3 (`SegD3`); S3 is
`s3_runW`, with `block_lanes_into`'s contract at `Sj + 1400` (`witnessCallees_placed`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Statement.Keccak (LinearSpec linearStack)

@[expose] public section

section
variable [Host]

/-- **The build's contract for two threads or more** at `prove_execution`'s placement, the witness's callees placed
and `Early` from its segments: as `build_spec_placed_two`, with S2 past the scan, D2 and D3 (at the runtime D1's dispatch leaves)
and `do_reserve_and_handle`'s contract at `Sj` in place of `Early`. -/
theorem build_spec_early_two {T : Nat} [Fact (2 ≤ T)] {k kB kBL kL kLin : Nat} (hp : Placed code k)
    (hpB : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kB)
    (hpBL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kBL)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    {rt : Runtime} {S Sj Sp Sf Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    (hS2b : ∀ σs pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      SegS2b k S σs T pool wp tb sc a m0 (RunD rt σs T pool wp cell sc m0 []))
    (hD2 : ∀ σs pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      SegD2 k S σs T pool wp tb sc a m0 (RunD rt σs T pool wp cell sc m0 []))
    (hD3 : ∀ σs pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      SegD3 k S σs T pool wp tb sc a m0 (RunD rt σs T pool wp cell sc m0 []))
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sj)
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
        (BuildPost rt S σ T pool wp cell tb sc proveBuildLoc a) :=
  build_spec_placed_two hp hpB hpBL hpL hpLin
    (fun σs pool wp sc a m0 hoff h => early_of hp h hoff hC hSj hg hres (hS2b σs pool wp sc a m0 h)
      (hD2 σs pool wp sc a m0 h) (hD3 σs pool wp sc a m0 h) hSb
      (witnessCallees_placed hpB hpBL hpL hpLin hC hl).2.2)
    hrest hl hSb hSj hSp hSf hSs hC hg hpt hmi hbc hnc hpad hTF hsort

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.build_spec_early_two
