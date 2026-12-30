module

public import ProverAsm.Contract.Prove.WarmEnd
public import ProverAsm.Contract.Prove.LateLink
public import ProverAsm.Commit.X64.Keep.ImageSource
import ProverAsm.Heavy

/-! # From the build's end to the commitment

`EndAt.at2656`: the end of the build (`EndAt`, `TraceEnd`), from a start with a pool or with none, is the state that
`commit_chain` starts from (`Built2656`), with the image's part (`ImageSource`). The start is the build's own: it gives
that the image's bytes are held, and nothing of its pool is used. So the pool at the end may be another one. -/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Commit.X64.Keep (ImageSource)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

variable [Host] {cold : Option Nat} {rt rt₀ : Runtime} {S T T₀ off : Nat} {σ σ' : RtState}
  {tb p wp p₀ wp₀ w : BitVec 64} {sc sc₀ : Scratches} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ}
  {steps : Array Step} {a : BuildArgs} {W : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64}
  {iv pi : LeanVM.Protocol.Digest256} {hold : List (BitVec 64 × Nat)} {m m' : MachineData}

/-- **The state at 2656 is the commitment's start.** `hc`, `hw`: facts of the linked file. -/
theorem EndAt.at2656 (F : WarmStartAt cold rt₀ S σ tb off prog img steps a T₀ p₀ wp₀ sc₀ m)
    (E : EndAt rt S σ σ' T p wp tb off sc a W Q iv pi w hold (traceBlocks m'.dmem (frameAt m' 536)) m m')
    (D : TraceEnd S σ' T p wp (tb + addrOf workerIdDtpoffLabel) sc a W.q.toList
      (traceBlocks m'.dmem (frameAt m' 536)) m m')
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hc : CommitLink)
    (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    Built2656 rt S σ' T p wp (tb + addrOf workerIdDtpoffLabel) sc W.q.toList iv pi
        (vecBlock m'.dmem (frameAt m' 1968) 24).1 a.layout.placements.length w m' ∧
      ImageSource S σ' T (tb + addrOf workerIdDtpoffLabel) sc m' :=
  ⟨{ commit := E.state.commitPre F.callImage hc hw
     start := E.state.oodStart F.callImage htb
     trace := ⟨_, _, _, D.at_⟩
     regions := D.regions
     lend := D.lend
     late := E.lateIn
     msgNe := by rw [E.msg]; exact E.msgNe
     sizes := E.state.sizes
     tables := E.tablesApart }, imageSource_of_held F.callImage E.state.image htb hoff rfl⟩

end

#guard_axioms EndAt.at2656

end ProverAsm.Contract.Prove.EntryImage
