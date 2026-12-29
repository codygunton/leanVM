module

public import ProverAsm.Layout.X64.Build.Entry
public import ProverAsm.Layout.X64.Build.D1Open
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverX64V3Clmul.Pool.GPowers.Trampoline
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverAsm.Runtime.QuietKit
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import ProverX64V3Clmul.Trace.Append.Body.XLock
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Trace.Append.States
public import ProverX64V3Clmul.Runtime.WakeLoop
public import ProverX64V3Clmul.Mle.FillTab.Claims

/-!
# `g_powers`' dispatch (D1) at its opening (x86-64)

`AtOpen`: the machine at the store that opens the dispatch (directive 259): the pool in R13, the buffer in R15; the way
from the fragment's start (`CallSince`, the live blocks, the words that the pool reads); the published job; its
environment in the frame; the dispatch lock held, its address at `120(%rsp)`, the result mutex free; the buffer, a block
handed out along the fragment, or empty.

- `Out`: what the wait's end gives of the dispatch.
- `const_facts`: what `BuildPre` says of the trampoline's constant `.LCPI766_0`.
-/

namespace ProverAsm.Layout.X64.Build.D1

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Pool.GPowers (GPowersR gWord)
open ProverX64V3Clmul.Trace.Append.Body (stack_since slotsOk_since)

@[expose] public section

/-- The job's environment, its pair and its chunk view in the frame at RSP `F`. -/
abbrev envA (F : BitVec 64) : BitVec 64 := F + BitVec.ofNat 64 320
abbrev pairA (F : BitVec 64) : BitVec 64 := F + BitVec.ofNat 64 2192
abbrev viewA (F : BitVec 64) : BitVec 64 := F + BitVec.ofNat 64 1344

/-- `g_powers`' job of `n` words. -/
abbrev d1Job [Kraken.Labels] (F : BitVec 64) (n : Nat) : Job := gPowersJob (envA F) (addrOf gPowersVtableLabel) n

/-- **At the store that opens the dispatch** (directive 259), the fragment entered at `m0` with the runtime at `σ`,
the runtime now at `σ'`:
the buffer of `n` words at `base`. -/
structure AtOpen [Host] (k : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs)
    (m0 : MachineData) (σ' : RtState) (base : BitVec 64) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 259)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  r13 : reg st.data .r13 = pool
  r15 : reg st.data .r15 = base
  rt : RtAt rt σ' st.data.dmem
  tls : TlsScratch σ' T sc.tbs sc.off sc.lines st.data.dmem
  since : CallSince T pool wp a.taken σ sc.lines m0.dmem σ' sc.lines st.data.dmem
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ'.live
  fixed : ∀ q, DispatchStatics cell q ∨ ThreadRo q ∨ InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q ∨
    InRange (addrOf gPowersConst) 16 q → st.data.dmem.get? q = m0.dmem.get? q
  workers : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T
  shut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8 v
  data : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolJob) 8 (envA (rspOf m0)).toNat
  vtable : WordAt st.data.dmem (pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf gPowersVtableLabel).toNat
  tasks : WordAt st.data.dmem (pool + BitVec.ofNat 64 (poolJob + 16)) 8 ((n + 4096 - 1) / 4096)
  counter : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolExited) 8 0
  env : WordAt st.data.dmem (envA (rspOf m0)) 8 (pairA (rspOf m0)).toNat
  pair : WordAt st.data.dmem (pairA (rspOf m0) + 8#64) 8 (viewA (rspOf m0)).toNat
  view : WordAt st.data.dmem (viewA (rspOf m0)) 8 base.toNat ∧ WordAt st.data.dmem (viewA (rspOf m0) + 8#64) 8 4096 ∧
    WordAt st.data.dmem (viewA (rspOf m0) + 16#64) 8 n
  lock : WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 1
  poison : WordAt st.data.dmem (pool + BitVec.ofNat 64 540) 1 0
  mutex : WordAt st.data.dmem (pool + BitVec.ofNat 64 544) 5 0
  payload : WordAt st.data.dmem (pool + BitVec.ofNat 64 552) 8 0
  guard : WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 120) 8 (pool + BitVec.ofNat 64 536).toNat
  panic : ∀ q, InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q = m0.dmem.get? q
  buf : n = 0 ∨ FreshK σ σ' m0 (base, 8 * n) st.data

end

public section

section
variable {F q : BitVec 64}

end

section
variable [Host] {k kt : Nat} {rt rt₀ : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {σ' : RtState} {base : BitVec 64} {n : Nat} {o : MachineState}

/-- What the wait's end gives of the dispatch, from the opening's memory `d` with the view `m` of `drain`'s call: the
view's place, and
what the dispatch leaves from there. -/
@[expose] def Out (k : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (F : BitVec 64) (Sd : Nat) (base : BitVec 64)
    (n : Nat) (d : DataMem) (m : MachineData) (st : MachineState) : Prop :=
  (rspOf m = F - 8#64 ∧ reg m .rdi = pool ∧ (∀ q, (m.dmem.get? q).isSome = (d.get? q).isSome) ∧
    SameOutside d m.dmem fun q ↦ InRange (F - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q) ∧
  st.pc = Host.addrOf (k + 292) ∧ rspOf st.data = F ∧ reg st.data .r13 = pool ∧ reg st.data .r15 = base ∧
      st.data.df = false ∧
    reg st.data .r14 = BitVec.ofNat 64 (wordOf m.dmem (F + BitVec.ofNat 64 192) 8) ∧ (∃ j, Waited pool j st.data.dmem) ∧
    (∃ σ1 lines1, DrainEnd Sd T (d1Job F n) 0 (gPowersEff gWord base n)
        (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off sc.lines m
      { m with dmem := st.data.dmem } σ1 lines1) ∧ Woken T wp σ.thr m.dmem st.data.dmem

/-! The pool's facts at a dispatch say nothing of the runtime's invariant. -/

/-- What `BuildPre` says of the trampoline's constant: its bytes are data memory and none of the runtime's; its value;
its alignment. -/
theorem const_facts (hpre : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) :
    (∀ q, InRange (addrOf gPowersConst) 16 q → (m0.dmem.get? q).isSome) ∧ (∀ q, InRange (addrOf gPowersConst) 16 q →
        ¬ σ.own q) ∧
      WordAt m0.dmem (addrOf gPowersConst) 16 gPowersConstWord ∧ (addrOf gPowersConst).toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, hal, -, -, -, -, -, -, -, -, hro, -⟩ := hpre
  have hrs := hro (addrOf gPowersConst, 16) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨fun q hq ↦ BarFix.mapped hrs.1 hq, fun q hq ↦ ?_, hw, hal⟩
  have := (hrs.2 _ hq).1
  rwa [BarFix.at_off] at this

end

end

end ProverAsm.Layout.X64.Build.D1
