module

public import ProverAsm.Contract.Prove.ColdPool
public import ProverAsm.Contract.Prove.ImageCommit
import ProverAsm.Runtime.BarFix
import ProverAsm.Heavy

/-!
# Where the memory that a call keeps comes from (x86-64)

The memory `M'` of the ready state at the end of a piece of a call has only bytes of the memory `M` before it and bytes that the heap could give: the runtime's, unmapped
ones, or those of a block that was live (`SrcByte`). The last kind is there because a stage frees blocks, and the next line of a thread's scratch may lie in one. This clause
is enough to keep `M'` off the objects that an image fixes; no `LeftCore` is needed.

- **`retained_off`**: `M'` is off mapped regions that the runtime, the heap and the call's objects do not have, if `M` is. `ObjectsAt.held` says this of an image's objects;
- `retained_trans`: the clause for two pieces, one after the other;
- `setUpMem_src`: the clause for the pool's setup (`SetUp.warm`);
- `freed_src`: the clause in the form in which `ReadyOff.dispatch` and `ready_commit` say it of a warm pool.

**Open**: the clause for the pieces of a call that have no such statement yet.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)

public section

variable {M M' M1 M2 R Z : BitVec 64 → Prop} {W : Prop} {σ σ' σ1 : RtState} {tb buf : BitVec 64} {off n unit cap : Nat}
  {m m1 : MachineData}

/-- **The memory that a call keeps stays off the regions `rs`**, if each byte that it adds was the runtime's, unmapped or in a live block at `m`. `hr`: the regions are data
memory at `m`, off the runtime, the heap and the call's objects. -/
theorem retained_off {rs : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q)
    (hs : ∀ q, M' q → M q ∨ SrcByte σ m q) (hM : ∀ q, M q → ¬ InRegions rs q) : ∀ q, M' q → ¬ InRegions rs q := fun q hq ⟨r, hx, hin⟩ ↦ by
  obtain ⟨hm, ho⟩ := hr r hx
  rcases hs q hq with h | h | h | ⟨b, hb, h⟩
  · exact hM q h ⟨r, hx, hin⟩
  · exact (ho q hin).1 h
  · have hs := BarFix.mapped hm hin
    rw [Option.isNone_iff_eq_none.1 h] at hs
    cases hs
  · exact (ho q hin).2.1 b hb h

/-- **Two pieces of a run**, one after the other. -/
theorem retained_trans (h : HeapSeg Z σ m σ1 m1) (h1 : ∀ q, M1 q → M q ∨ SrcByte σ m q) (h2 : ∀ q, M2 q → M1 q ∨ SrcByte σ1 m1 q) :
    ∀ q, M2 q → M q ∨ SrcByte σ m q := fun q hq ↦ (h2 q hq).elim (h1 q) fun hs ↦ .inr (h.src hs)

/-- **The pool's setup**: its memory is the dispatcher's thread-locals and line, which `M` has, and bytes that were the runtime's or unmapped. -/
theorem setUpMem_src [Kraken.Labels] {line : BitVec 64 × Nat} (ho : ∀ q, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q → M q)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → M q) : ∀ q, SetUpMem σ σ' tb off line m q → M q ∨ SrcByte σ m q := by
  rintro q (h | h | ⟨h | h, -⟩)
  · exact .inl (ho q h)
  · exact .inl (hl q h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- **A stage that frees blocks** which were live. -/
theorem freed_src {freed : List (BitVec 64 × Nat)} {q : BitVec 64} (hf : ∀ b ∈ freed, b ∈ σ.live)
    (h : W ∨ σ.own q ∨ (m.dmem.get? q).isNone ∨ ProverAsm.Statement.Commit.X64.InRegions freed q) : W ∨ SrcByte σ m q :=
  h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, hf b hb, hin⟩

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.retained_off
#guard_axioms ProverAsm.Contract.Prove.EntryImage.retained_trans
#guard_axioms ProverAsm.Contract.Prove.EntryImage.setUpMem_src
#guard_axioms ProverAsm.Contract.Prove.EntryImage.freed_src
