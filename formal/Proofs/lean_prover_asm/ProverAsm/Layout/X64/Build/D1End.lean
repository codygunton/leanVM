module

public import ProverAsm.Layout.X64.Build.D1Site
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverX64V3Clmul.Mle.FillTab.PoolLock
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FillTab.Exec
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Runtime.PoolCarry
public import ProverX64V3Clmul.Pool.GPowers.Trampoline
public import ProverAsm.Runtime.ClaimIn
public import ProverX64V3Clmul.Runtime.HoleDispatch

/-!
# `g_powers`' dispatch (D1): what it leaves at the end of the locks' release (339) (x86-64)

`AtDone`, stated from the opening's state: `DispatchRt` with no block freed, the hole left alone (`HoleKept`), memory
as it was but for `DispatchMem` and the buffer, which holds the `n` powers; and from the fragment's start `CallSince`,
the live blocks and the buffer's block, which the next dispatch needs. The workers' lines are the start's (`lines`: the
claims write no `SCRATCH` cell), and `away` says which bytes the dispatch leaves.
-/

namespace ProverAsm.Layout.X64.Build.D1

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)
open ProverX64V3Clmul.Runtime

@[expose] public section

/-- **The end of the dispatch** (339): the machine at `st`, the opening's at `o`, the fragment's start at `m0`; the
runtime was at `σ` at the start,
at `σ'` at the opening, and is at `σ1` with the workers' lines `lines1`. -/
structure AtDone [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (σ' : RtState) (base : BitVec 64) (n : Nat) (o st : MachineState) (σ1 : RtState) (lines1 : Nat →
        BitVec 64 × Nat) :
    Prop where
  pc : st.pc = Host.addrOf (k + 339)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  r13 : reg st.data .r13 = base
  r15 : reg st.data .r15 = base
  r14 : reg st.data .r14 = BitVec.ofNat 64 (wordOf o.data.dmem (rspOf m0 + BitVec.ofNat 64 192) 8)
  rbp : reg st.data .rbp = BitVec.ofNat 64 2305843009213693951
  rt : DispatchRt rt σ' σ1 pool wp cell T sc [] lines1 o.data st.data
  hole : HoleKept o.data st.data
  kept : KeptOff (RtMem σ' T sc.lines o.data.dmem) o.data.dmem st.data.dmem
  mem : SameOutside o.data.dmem st.data.dmem fun q ↦ DispatchMem S σ' pool wp T sc o.data q ∨ InRange base (8 * n) q
  words : ∀ j < n, WordAt st.data.dmem (base + BitVec.ofNat 64 (8 * j)) 8 (gWord j).toNat
  buf : n = 0 ∨ FreshK σ σ1 m0 (base, 8 * n) st.data
  since : CallSince T pool wp a.taken σ sc.lines m0.dmem σ1 lines1 st.data.dmem
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ1.live
  lines : ∀ i < T, lines1 i = sc.lines i
  away : ∀ q, (m0.dmem.get? q).isSome → ¬ Loose σ T sc.lines a.taken m0.dmem q →
      ¬ PoolBytes σ T pool wp cell sc.tbs m0.dmem q →
    ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) S q → st.data.dmem.get? q = o.data.dmem.get? q

end

public section

section
variable [Host] {k kt : Nat} {rt rt₀ : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {σ' : RtState} {base : BitVec 64} {n : Nat} {o st : MachineState}

end

end

end ProverAsm.Layout.X64.Build.D1
