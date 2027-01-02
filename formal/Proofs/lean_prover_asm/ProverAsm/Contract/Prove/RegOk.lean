module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.Fragment

/-!
# What holds of a region of the loaded image at a call

- `RegOk`: one region. Its giver for the image's fixed bytes is `fixed_ok`.
- `ImageOk`: each region of a list of read-only data, off the thread's `IN_TASK` too, which a dispatch writes.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- What a dispatch reads and what the pool's threads use. -/
abbrev Shared [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem)
    (q : BitVec 64) : Prop :=
  DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q

/-- **A region that a call's facts may speak of**: data memory that is none of the runtime's, off the stack, off what a dispatch or the pool's threads use, and in no scratch. -/
structure RegOk [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m : MachineData) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  noWrap : NoWrap r.1 r.2
  got : GotApart r.1 r.2
  some : ∀ q, InRange r.1 r.2 q → (m.dmem.get? q).isSome
  own : ∀ q, InRange r.1 r.2 q → ¬ σ.own q
  stack : ∀ q, InRange r.1 r.2 q → ¬ scratchRet m S q
  shared : ∀ q, InRange r.1 r.2 q → ¬ Shared σ T pool wp cell sc m.dmem q
  scratch : ∀ q, InRange r.1 r.2 q → ¬ InRegions (sc.regions T) q

/-- **The read-only data `ro` at a call**, the thread's block of thread-local storage at `tb`. -/
def ImageOk [Kraken.Labels] (ro : List (BitVec 64 × Nat)) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (m : MachineData) : Prop :=
  (∀ r ∈ ro, RegOk S σ T pool wp cell sc m r) ∧ ∀ r ∈ ro, ¬ InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel)

section
variable [Kraken.Labels] {S T : Nat} {σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches} {m : MachineData} {r r' : BitVec 64 × Nat}

theorem RegOk.offStack (h : RegOk S σ T pool wp cell sc m r) (hstk : StackOk m S) : OffStack m S r.1 r.2 := by
  refine ⟨h.noWrap, Fragment.apart_of_disjoint h.pos (Nat.succ_pos _) h.noWrap ?_ h.stack⟩
  have h0 := hstk.1
  have h1 := hstk.2.1
  unfold NoWrap
  rw [Fragment.sub_toNat h0]
  omega

theorem RegOk.apart (h : RegOk S σ T pool wp cell sc m r) (h' : RegOk S σ T pool wp cell sc m r')
    (hd : ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q) : Apart r.1 r.2 r'.1 r'.2 :=
  Fragment.apart_of_disjoint h.pos h'.pos h.noWrap h'.noWrap hd

end

end

end ProverAsm.Contract.Prove.EntryImage
