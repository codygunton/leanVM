module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Give
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowStd

/-!
# The standard library's `RawVecInner::finish_grow`: its contract for elements aligned to 8 bytes at most

`FinPre`, `FinPost`, `FinSpec`. The layout asked for is right (`n + al ≤ 2 ^ 63`), so the only error is a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.Open.GrowStd

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Statement.Commit.X64 (Regions InRegions OffStack)
open ProverAsm.Statement.TranscriptTier (LiveSwap)

@[expose] public section

/-- What a call is about: the alignment, the new block's bytes, the old block's bytes and address, and the old block, if there is one. -/
structure Cx where
  al : Nat
  n : Nat
  n0 : Nat
  p : BitVec 64
  old : List (BitVec 64 × Nat)

/-- **The entry of `finish_grow(out, cap, p, newCap, al, size)`** (RDI, RSI, RDX, RCX, R8, R9): the result's 24 bytes at RDI; a capacity `0` in RSI and no block, or the live block of `n0` bytes at
RDX. Conditions not shown together: no example state meets the whole entry. -/
structure FinPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : Cx) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  r8 : reg m .r8 = BitVec.ofNat 64 v.al
  al : 0 < v.al ∧ v.al ≤ 8
  size : ∃ a b, a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ reg m .r9 = BitVec.ofNat 64 a ∧ reg m .rcx = BitVec.ofNat 64 b ∧ a * b = v.n
  n : v.al ≤ v.n ∧ v.n + v.al ≤ 2 ^ 63 ∧ v.n0 ≤ v.n
  out : Mapped m.dmem (reg m .rdi) 24
  reg_ : Regions σ m S [(reg m .rdi, 24)]
  old : (reg m .rsi = 0 ∧ v.old = [] ∧ v.n0 = 0) ∨ (reg m .rsi ≠ 0 ∧ reg m .rdx = v.p ∧ v.old = [(v.p, v.n0)])
  live : ∀ c ∈ v.old, c ∈ σ.live
  off : ∀ q, InRegions v.old q → ¬ scratchRet m S q ∧ ¬ InRange (reg m .rdi) 24 q

/-- **The return of `finish_grow`**: the error `1` with the alignment, and the old block as it was; or `0` and the new block, which holds the old one's bytes and replaces it among the live blocks. -/
def FinPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : Cx) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ((WordAt m'.dmem (reg m .rdi) 8 1 ∧ WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 8) 8 v.al ∧
      ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧ LiveSwap σ σ' [] []) ∨
    ∃ q : BitVec 64, WordAt m'.dmem (reg m .rdi) 8 0 ∧ WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 8) 8 q.toNat ∧ q ≠ 0 ∧ MallocAligned v.n q ∧
      Swapped rt S σ (InRange (reg m .rdi) 24) v.old (q, v.n) m m' ∧ ∀ i < v.n0, m'.dmem.get? (q + BitVec.ofNat 64 i) = m.dmem.get? (v.p + BitVec.ofNat 64 i))

/-- **The contract.** -/
def FinSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ v, Spec (Kraken.label! Runtime.FinishGrowStd.entryLabel) (FinPre rt S σ v) (FinPost rt S σ v)

end

end ProverX64V3Clmul.Whir.Open.GrowStd
