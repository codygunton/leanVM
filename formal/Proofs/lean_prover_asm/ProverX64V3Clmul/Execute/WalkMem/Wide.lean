module

public import ProverX64V3Clmul.Execute.PopFail.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec
public import ProverX64V3Clmul.Execute.WalkMem.CalleesBare
import ProverAsm.Heavy

/-!
# Which stops an error's text may have in `walk::<Mem>` (x86-64)

The text of an error may name a function of the program or a stream of witnesses. Only a long name gives a capacity overflow in it (`NoLongName`, `NameFew`). All these names are among the reads that the kit shares, so it is enough that these have no long one (`NoLong K.reads`).

- `MemSpreadShortSpec`, `KeccakFaultShortSpec`, `ShuntNextShortSpec`, `PopFailFewSpec`: the callees that make such a text, as `MemSpreadSpec`, `KeccakFaultSpec`, `ShuntNextSpec` and `PopFailHoleOk`, where only a long name in the call's own memory may give a
  capacity overflow; `TextCalls`: these contracts together with those of `ExecError::new` and `Mem::conflict`;
- **`Wide K rt S`**: a call may stop at a capacity overflow: the kit `K` has a long read, or the callees meet only the wide contracts. The handlers' contracts allow the stop where the model fails and `Wide` holds, so for a kit without a long read
  and callees that meet `TextCalls` each stop is a failed allocation;
- `SpecOrAlloc.part`, `SpecOrFail.part`: the wide contract of a callee, and the narrow one where `N` holds, in one contract.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Fault Stream)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Runtime (FailStop SpecOrFail)
open ProverX64V3Clmul.Execute.SegWalk

@[expose] public section

/-- **`Mem::spread`** (`MemSpreadSpec`): only a long name of the `Mem`'s program may stop it at a capacity overflow. -/
def MemSpreadShortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : LeanVM.Parameters.E), SpecOrFail (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m ↦ (∃ e, x.spread (u32Arg m .rdx) v = .error e) ∧ ¬ ProgramIs NoLongName m.dmem (reg m .rsi))
    (fun m m' ↦ let out := reg m .rdi
      match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) []
          (fun _ m' ↦ WordAt m'.dmem out 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) eb
          (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb ∧
            WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
            ∀ b ∈ eb, b ∉ hm'.blocks x') m m')

/-- **`walk::<Mem>::{closure#20}`** (`KeccakFaultSpec`): only a long name of the program at RSI may stop it at a capacity overflow. -/
def KeccakFaultShortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (cell : Nat), SpecOrFail (Kraken.label! keccakFaultLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      OutOk σ m S (reg m .rdi) errBytes ∧ (reg m .r8).toNat ≤ 16 ∧
      WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4 cell ∧
      NoWrap (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4 ∧
      Apart (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4
        (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
      SitesOffStack m S (reg m .rsi) ∧ SitesOff σ m S (reg m .rsi) ∧ ErrConstsAt σ m S)
    (fun m ↦ ¬ NoLongName m.dmem (reg m .rsi))
    (fun m m' ↦ m'.df = false ∧ ∃ σ' eb f, RtPost rt S σ σ' (InRange (reg m .rdi) errBytes) m m' ∧
      NotOwned σ' [(reg m .rdi, errBytes)] ∧ NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb ∧
      (∀ i < 8, f i = keccakFaultBytes cell i) ∧ LiveSwap σ σ' [] eb ∧ HandedAll S σ σ' m m' eb ∧
      HoleKept m m')

/-- **`KECCAK`'s iterator's `next`** (`ShuntNextSpec`): only a long name of the program at `prog` may stop it at a capacity overflow. -/
def ShuntNextShortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (env bp res prog : BitVec 64) (pc base j n : Nat),
    SpecOrFail (Kraken.label! Callee.shuntNextLabel) (Callee.ShuntNextPre rt S σ env bp res prog pc base j n)
      (fun m ↦ (j < n ∧ 2 ^ 28 ≤ base + j) ∧ ¬ NoLongName m.dmem prog) (Callee.ShuntNextPost rt S σ res pc base j n)

/-- **`Stream::pop`'s failure** (`PopFailHoleOk`): only a long name of the stream at RSI may stop it at a capacity overflow. -/
def PopFailFewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (st : Stream) e len rd (f : Fault), st.pop len = .error f →
    SpecOrFail (Kraken.label! popLabel) (PopFailPre rt S σ st e len rd) (fun m ↦ ¬ NameFew m.dmem (reg m .rsi)) (PopFailHolePost rt S σ f)

/-- **The callees of `walk::<Mem>` that make an error's text**: each stops at a capacity overflow only for a long name in the call's own memory. -/
structure TextCalls [Host] (rt : Runtime) (S : Nat) : Prop where
  errNew : ExecErrorNewSpecOf NoLongName rt S
  conflict : MemConflictSpecOf NoLongName rt S
  spread : MemSpreadShortSpec rt S
  keccakFault : KeccakFaultShortSpec rt S
  shuntNext : ShuntNextShortSpec rt S
  popFail : PopFailFewSpec rt S

/-- **A call may stop at a capacity overflow in an error's text**: the kit has a long read, or the callees meet only the wide contracts. -/
def Wide [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop := TextCalls rt S → ¬ NoLong K.reads

end

public section

variable {F G N : Prop}

/-- **A stop that allows a capacity overflow where `G` holds**, in a run where `F` holds. -/
theorem _root_.ProverX64V3Clmul.Runtime.FailStop.with [Kraken.Labels] {st : MachineState} (h : FailStop G st) (hF : F) : FailStop (F ∧ G) st := h.imp fun hG ↦ ⟨hF, hG⟩

section
variable [Host] {entry : Int64} {P F G : MachineData → Prop} {Q : MachineData → MachineData → Prop}

/-- **The wide contract of a callee, and the narrow one where `N` holds.** -/
theorem _root_.ProverX64V3Clmul.Shim.SpecOrAlloc.part (h : Shim.SpecOrAlloc entry P Q) (h' : N → SpecOrFail entry P G Q) : SpecOrFail entry P (fun m ↦ N → G m) Q := fun m hm ↦ by
  by_cases hN : N
  · exact (h' hN m hm).mono fun _ h ↦ h.imp_right (·.imp fun h _ ↦ h)
  · exact (h m hm).mono fun _ h ↦ h.imp_right (.of_alloc fun n ↦ absurd n hN)

/-- **`SpecOrAlloc.part`** for a contract that allows the stop only where `F` holds. -/
theorem _root_.ProverX64V3Clmul.Runtime.SpecOrFail.part (h : SpecOrFail entry P F Q) (h' : N → SpecOrFail entry P (fun m ↦ F m ∧ G m) Q) : SpecOrFail entry P (fun m ↦ F m ∧ (N → G m)) Q := fun m hm ↦ by
  by_cases hN : N
  · exact (h' hN m hm).mono fun _ h ↦ h.imp_right (·.imp (And.imp_right fun h _ ↦ h))
  · exact (h m hm).mono fun _ h ↦ h.imp_right (·.imp fun hF ↦ ⟨hF, fun n ↦ absurd n hN⟩)

end

/-- **`ExecError::new`'s two contracts in one.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec.part [Host] {rt : Runtime} {S : Nat} (h : ExecErrorNewAllocSpec rt S) (σ : RtState) :
    SpecOrFail (Kraken.label! execErrorNewLabel) (ErrNewPre rt S σ) (fun m ↦ TextCalls rt S → ¬ NoLongName m.dmem (reg m .rsi))
      (fun m m' ↦ ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m') :=
  Shim.SpecOrAlloc.part (h σ) fun n ↦ n.errNew σ

/-- `Wide` from a callee's stop for a program with a long name, where the program is one of the kit's plans. -/
theorem Wide.of_shared [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} {d : DataMem} {pl : BitVec 64} {plan prog} {ph} (hsh : K.Shared d pl plan prog ph)
    (h : TextCalls rt S → ¬ NoLongName d ph.program) : Wide K rt S := fun hN hn ↦ h hN (hn.mono (K.shared_sitesReads _ _ _ _ _ hsh))

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.Wide.of_shared
