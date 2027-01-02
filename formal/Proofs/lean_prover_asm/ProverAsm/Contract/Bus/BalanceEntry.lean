module

public import ProverAsm.Contract.Bus.Balance

/-!
# `leaf::prove_balance`: what its cut proofs take from the entry

`BalanceEntry` is the part of the entry state that the cuts' frame and the transcript's calls use. It asks more than
`BalancePre`, whose list of regions leaves out the eight stack arguments and the round constants: `BalanceEntry` places
both off the stack, apart from the result and the `ProverState`, and none of them the runtime's.

`BalanceInputs` is what the code up to the samples takes besides, and `BalancePool` the pool: the cuts up to 776 change
none of its bytes, so they do not mention it.

Open premises. Writer: the call of `prove_balance`, whose contract must then say them.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.Balance

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus.X64
open LeanVM.Protocol.Verifier (busBits)

/-- The regions the entry names: the 64 bytes of the stack arguments, the result, the `ProverState`'s. -/
def preRs (m0 : MachineData) (a : BalanceArgs) : List (BitVec 64 × Nat) :=
  (off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))

/-- **The runtime `rt` at a state that counts more bytes as the runtime's**: the invariant holds of a state with the same threads that owns no byte but those of `σ`. So an entry in the middle of a run may count the blocks that
are held by then as the runtime's, as if they came from it later. -/
def looseRt (rt : Runtime) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := ∃ σ', rt.Inv σ' d ∧ (∀ p, σ'.own p → σ.own p) ∧ σ'.tls = σ.tls ∧ σ'.thr = σ.thr ∧ σ'.arg = σ.arg
  inv_frame _ d d' h hd := let ⟨σ', h1, h2, h3⟩ := h; ⟨σ', rt.inv_frame σ' d d' h1 fun p hp ↦ hd p (h2 p hp), h2, h3⟩
  inv_rec σ d h i hi ht := by
    obtain ⟨σ', h1, h2, h3, h4, h5⟩ := h
    have h := rt.inv_rec σ' d h1 i hi (by rw [h3]; exact ht)
    unfold ThreadRec at h ⊢
    rw [h3, h4, h5] at h
    exact ⟨fun q hq ↦ h2 q (h.1 q hq), h.2.imp fun _ hv ↦ ⟨hv.1, hv.2.1, fun h0 ↦ ⟨fun q hq ↦ h2 q ((hv.2.2 h0).1 q hq), (hv.2.2 h0).2⟩⟩⟩
  inv_tls σ1 σ2 d h h' i ht ht' := by
    obtain ⟨σ1', h1, -, h3, h4, -⟩ := h
    obtain ⟨σ2', g1, -, g3, g4, -⟩ := h'
    rw [← h3, ← h4, ← g3, ← g4]
    exact rt.inv_tls σ1' σ2' d h1 g1 i (by rw [h3]; exact ht) (by rw [g3]; exact ht')

/-- The runtime's precondition, for the loose runtime. -/
theorem loose_pre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} (h : RtPre rt S σ m) : RtPre (looseRt rt) S σ m :=
  ⟨h.1, ⟨σ, h.2.1, fun _ h ↦ h, rfl, rfl, rfl⟩, h.2.2⟩

/-- **The entry of `prove_balance` as its cuts use it**, with `S` bytes of stack, the runtime at `σ`: the direction flag
clear and RSP `8` modulo `16`; the runtime's precondition (`looseRt`); the result and the stack arguments data memory; the
`ProverState` at the eighth stack word and the round constants in place (`PsPre`); all these regions pairwise apart, off
the stack, none of the runtime's and apart from the GOT slots. -/
structure BalanceEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BalanceArgs) (m : MachineData) :
    Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  rt : RtPre (looseRt rt) S σ m
  result : Mapped m.dmem (reg m .rdi) 120
  top : (rspOf m).toNat + 72 ≤ 2 ^ 64
  args : Mapped m.dmem (off (rspOf m) 8) 64
  ps : PsPre σ (BitVec.ofNat 64 (stackArg m 8)) a.ps m.dmem
  regions : Regions σ m S (preRs m a ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)])

/-- **What the code before the samples (0 to 437) also takes from the entry**, with nothing of the pool: the inputs in
memory, in the bytes `inputs` that nothing else holds; the layout's sizes in bounds (`LayoutBounded`), its table blocks
the verifier's (`LayoutBuilt`); the constants in place, off the stack, none of the runtime's and apart from the regions
(`RegionsRo`); `stack_offsets`' pools pairwise apart; the six spans and the three owners' `Vec`s do not wrap.

Open premise. Writer: the call of `prove_balance`. The new `BalancePre` (held) has each clause but `spansWrap` and
`ownersWrap`, which it gets with the port of the code that reads the spans and the owners. -/
structure BalanceInputs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BalanceArgs) (m : MachineData) :
    Prop extends BalanceEntry rt S σ a m where
  inputsAt : a.InputsAt m m.dmem
  stable : ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.InputsAt m d
  bounded : LayoutBounded a.L
  len : a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits
  columns : 5 ≤ a.cols.length
  built : LayoutBuilt a.L a.cols.length
  tables : ProverAsm.Statement.TablesAt m S ProverAsm.Statement.Bus.balanceRodata
  regionsRo : RegionsRo σ m S (preRs m a ++ balanceBlocks m a)
    (ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata)
  pools : balancePools.Pairwise fun s t ↦ Apart (addrOf s.1) s.2.length (addrOf t.1) t.2.length
  spansWrap : NoWrap (BitVec.ofNat 64 (stackArg m 7)) 96
  ownersWrap : NoWrap (BitVec.ofNat 64 (stackArg m 6)) 72
  apart : ∀ p, a.inputs p → ¬InRegions (preRs m a) p ∧ ¬σ.own p ∧ ¬scratchRet m S p ∧ (m.dmem.get? p).isSome

/-- **The pool at `prove_balance`'s entry**: ready with the workers' scratches `sc`, and its memory and the statics a
dispatch reads apart from the result, the `ProverState`'s regions and the stack arguments (`SharedApart`); no byte of a
scratch on the stack.

Open premise. Writer: the call of `prove_balance`. The new `BalancePre` (held) has each clause. -/
structure BalancePool [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BalanceArgs) (m : MachineData) : Prop where
  ready : PoolReady σ T pool wp cell sc m.dmem
  shared : SharedApart σ S pool wp T cell sc (preRs m a) m []  -- ro = []: the result, the stack arguments and the `ProverState`, all written
  scratch : ScratchPre T sc (preRs m a)
  offStack : ∀ p, InRegions (sc.regions T) p → ¬scratchRet m S p

end ProverAsm.Contract.Bus.Balance

end
