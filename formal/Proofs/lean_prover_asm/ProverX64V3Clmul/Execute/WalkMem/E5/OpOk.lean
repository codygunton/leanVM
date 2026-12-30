module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.Run
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.InputWalks
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverAsm.Statement.RawVec
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `OpOk 5` around the inlined `keccak_f`

The handler (`.LBB484_586`, 3497, entry `5` of `.LJTI484_2`) computes the 17 read cells, reads them
(`Machine::read`), calls `keccak_input`, pushes the lanes on `keccak_steps`, runs the inlined
`keccak_f` (directives 4237 to 4718, `Rounds.rounds_run`) and writes the output cells and the row.

`KeccakCallees`: the contracts of the functions the handler calls, with `S` bytes of stack.
`AroundOk`: the handler's obligation with the inlined `keccak_f` given by its contract, from its
callees: from the entry in `OpPre`, the machine reaches `OpPost`, or directive 4237 in `RoundsPre`
with the lanes `a`, from where every state at 4718 in `RoundsPost` reaches `OpPost`.
`opOk_keccak`: with `rounds_run`, it makes `OpOk 5`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open ProverX64V3Clmul.Runtime (ReserveAlloc)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open Rounds (RoundsPre RoundsPost rounds_run)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec KeccakInputSpec KeccakFaultSpec
  PlaceValueSpec)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)

@[expose] public section

variable [Host]

/-- **The `KECCAK` handler's callees' contracts**, with `S` bytes of stack below a call from the
loop: `ExecError::new`, `Mem::grow`, `Mem::conflict`, `Mem::spread`, `malloc`, `free`,
`keccak_input`, `{closure#20}` (its fault), `place_value`, the placed write's iterator's `next`,
`grow_one` for the `Vec<Lanes>` (200-byte elements), the placed cells' `Vec<u32>`
(`do_reserve_and_handle`, 4-byte elements), the `Krow` table's chunks' `Vec` and the unwritten
reads' `Vec<u32>` (`Machine::read`'s `grow_one`). -/
structure KeccakCallees (rt : Runtime) (S : Nat) : Prop where
  execErrorNew : ExecErrorNewAllocSpec rt S
  memGrow : MemGrowSpec rt S
  memConflict : MemConflictSpec rt S
  memSpread : MemSpreadSpec rt S
  malloc : MallocSpec rt S
  free : FreeSpec rt S
  keccakInput : KeccakInputSpec rt S
  keccakFault : KeccakFaultSpec rt S
  placeValue : PlaceValueSpec rt S
  shuntNext : Callee.ShuntNextSpec rt S
  lanesGrowOne : ProverX64V3Clmul.Runtime.GrowOneAbortFor Pre.lanesGrowOneSym 200 8 rt S
  u32Reserve : ReserveAlloc coreReserveSym 4 4 rt S
  drowVecGrowOne : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S
  readsGrowOne : ReadsGrowOneSpec rt S

/-- **The `KECCAK` handler but its inlined `keccak_f`**, from its callees' contracts: from the
entry (3497) in `OpPre`, the machine reaches `OpPost` (an error exit or a stop on the way), or
directive 4237 with the lanes `a` in the frame's slots (`RoundsPre`), from where each state at 4718
after the rounds (`RoundsPost`) reaches `OpPost`. -/
def AroundOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  KeccakCallees rt S →
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s L op m, c.K = K → c.rt = rt → c.S = S →
    opTag op = 5 → OpPre c s L op m →
    Eventually (step1 Host.exe) (fun st ↦ OpPost c k s L op m st ∨
      (st.pc = Host.addrOf (k + 4237) ∧ ∃ a : KeccakState, RoundsPre st.data a ∧
        ∀ st' : MachineState, st'.pc = Host.addrOf (k + 4718) → RoundsPost st.data a st' →
          Eventually (step1 Host.exe) (OpPost c k s L op m) st'))
      ⟨m, Host.addrOf (k + 3497)⟩

/-- **`KECCAK`'s handler meets `OpOk 5`**, from the handler around its inlined `keccak_f` and its
callees. -/
theorem opOk_keccak {K : MemWalkKit} {rt : Runtime} {S : Nat} (h : AroundOk K rt S)
    (C : KeccakCallees rt S) : OpOk K rt S 5 := by
  intro k hp c s L op m hK hrt hS ht hpre
  subst hK hrt hS
  refine (h C k hp c s L op m rfl rfl rfl ht hpre).bind ?_
  rintro ⟨d, pc⟩ (hpost | ⟨hpc, a, hR, hcont⟩)
  · exact .done _ hpost
  · dsimp only at hpc
    subst hpc
    exact (rounds_run hp hR).bind fun st' ⟨h1, h2⟩ ↦ hcont st' h1 h2

end

#guard_axioms opOk_keccak

end ProverX64V3Clmul.Execute.WalkMem.E5
