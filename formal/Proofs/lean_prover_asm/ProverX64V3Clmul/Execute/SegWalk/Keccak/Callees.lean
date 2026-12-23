module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNext.Spec
public import ProverX64V3Clmul.Shim.Callees.PushGrow
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Runtime.Alloc
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): its callees

`SegKeccakCallees`: the contracts of the functions the handler calls, with `S` bytes of stack.
Each is stated once and named here, none copied:

| callee | contract | where it is stated |
|---|---|---|
| `ExecError::new` | `ExecErrorNewSpec` | `SegWalk/Callees.lean` (proved: `ErrNew.execErrorNew_spec`) |
| `over`, `grow_one` of `(u8, u32)`, `Fixup` and `Vec<Drow>`, `malloc` | `Arith.Row.Callees` | `Arith/Row/Contract.lean` |
| `spread` | `SpreadSpec` | `SegWalk/Callees.lean` |
| `grow_one<Event>` | `GrowOneSpecFor eventGrowOneSym 32 8` | `Statement/RawVec.lean` |
| `free` (`*%r15`, `.LBB520_1679`'s) | `FreeSpec` | `Statement/Runtime/Alloc.lean` |
| `keccak_input` | `KeccakInputSpec` | `SegWalk/Callees.lean`, shared with `walk::<Mem>` |
| `walk::<Mem>::{closure#20}` | `KeccakFaultSpec` | `SegWalk/Callees.lean`, shared |
| `place_value` | `PlaceValueSpec` | `SegWalk/Callees.lean`, shared |
| `GenericShunt<…{closure#22}…>::next` | `ShuntNextSpec` | `WalkMem/Callee/ShuntNextSpec.lean`, shared (the `walk::<Mem>` instance); proved: `ShuntNext.shuntNext_spec`, its code placed and `ExecError::new` `224` bytes below (`SegKeccakCallees.shuntNext`) |
| `grow_one<Lanes>` | `GrowOneSpecFor lanesGrowOneSym 200 8` | `SegWalk/Callees.lean`'s label, shared |
| `do_reserve_and_handle` (the placed cells' `Vec<u32>`) | `ReserveSpecFor coreReserveSym 4 4 true` | `Statement/RawVec.lean`, shared |
| `grow_one<Krow>` | `GrowOneSpecFor krowGrowOneSym 176 8` | here (the label) |
| `Vec<Vec<Krow>>::push_mut` | `KrowPushMutSpec` | `Shim/Callees/PushGrow.lean` |

`Vec<Vec<Krow>>::push_mut` grows the chunks' `Vec` itself, through `grow_one<Vec<Drow>>`
(`RowKit.drowChunksSym`, folded, `Arith.Row.Callees.chunks`): `KECCAK`'s row calls no
`chunks` directly.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOneSpecFor ReserveSpecFor coreReserveSym eventGrowOneSym)
open ProverX64V3Clmul.Shim.Callees.PushGrow (KrowPushMutSpec)

@[expose] public section

/-- `RawVec<Krow>::grow_one`, `lean_vm_core`'s (`Krow` 176 bytes aligned to `8`): a `Krow` chunk
full (directive 8230). -/
def krowGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4KrowE8grow_oneBS_"

/-- **The `KECCAK` handler's callees' contracts**, with `S` bytes of stack below a call from the
loop. -/
structure SegKeccakCallees [Host] (rt : Runtime) (S : Nat) : Prop where
  errNew : ExecErrorNewSpec rt S
  row : Arith.Row.Callees rt S
  spread : SpreadSpec rt S
  event : GrowOneSpecFor eventGrowOneSym 32 8 rt S
  free : FreeSpec rt S
  keccakInput : KeccakInputSpec rt S
  keccakFault : KeccakFaultSpec rt S
  placeValue : PlaceValueSpec rt S
  shuntNextCode : ∃ k, Placed ExecuteWalkNext.code k
  shuntNextStack : 224 ≤ S
  shuntNextErrNew : ExecErrorNewSpec rt (S - 224)
  lanesGrowOne : GrowOneSpecFor lanesGrowOneSym 200 8 rt S
  u32Reserve : ReserveSpecFor coreReserveSym 4 4 true rt S
  krowGrowOne : GrowOneSpecFor krowGrowOneSym 176 8 rt S
  krowPushMut : KrowPushMutSpec rt S

/-- `GenericShunt<…{closure#22}…>::next`'s contract, from its proof (`ShuntNext.shuntNext_spec`):
its code placed, `ExecError::new` below its `224` bytes. -/
theorem SegKeccakCallees.shuntNext [Host] {rt : Runtime} {S : Nat} (C : SegKeccakCallees rt S) :
    WalkMem.Callee.ShuntNextSpec rt S := by
  obtain ⟨k, hp⟩ := C.shuntNextCode
  have := WalkMem.ShuntNext.shuntNext_spec hp C.shuntNextErrNew
  rwa [Nat.sub_add_cancel C.shuntNextStack] at this

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.SegKeccakCallees.shuntNext

end ProverX64V3Clmul.Execute.SegWalk.Keccak
