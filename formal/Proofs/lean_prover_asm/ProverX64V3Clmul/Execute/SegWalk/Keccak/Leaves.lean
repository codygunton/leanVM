module

public import ProverX64V3Clmul.Execute.KeccakInput.Spec
public import ProverX64V3Clmul.Execute.PlaceValue.Run
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Closure20
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNext.Spec
public import ProverX64V3Clmul.Shim.Start.Callees.PushMutKrow
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): its own callees, from their code

`keccakLeaves`: `keccak_input`, `{closure#20}`, `place_value`, `GenericShunt::next` and `Vec<Vec<Krow>>::push_mut` meet their contracts under a run `E` that loses
no byte (a claim's), with every stack from `S + 424` on, given `ExecError::new`'s contract and the chunks' `grow_one`'s with every stack from `S` on.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **The code of the handler's own callees is placed.** -/
structure LeafCode [Host] : Prop where
  input : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakKeccakInput.code k
  fault : ∃ k, Placed ProverX64V3Clmul.Execute.MemClosure20.code k
  place : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k
  next : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteWalkNext.code k
  push : ∃ k, Placed ProverX64V3Clmul.Execute.TraceKrowPushMut.code k

/-- **The handler's own callees' contracts** under the run `E`, with `T` bytes of stack. -/
structure Leaves [Host] (E : RunCfg) (T : Nat) : Prop where
  input : KeccakInputE E E.rt T
  fault : KeccakFaultE E E.rt T
  place : PlaceValueE E E.rt T
  next : ShuntNextE E E.rt T
  push : KrowPushMutE E E.rt T

/-- **The handler's own callees meet their contracts** under the run, with `.LCPI195_0` aligned to 32 bytes (`PlaceValue.placeValue_E`). -/
theorem keccakLeaves [Host] {E : RunCfg} {S : Nat} (hE : E.Ok) (hF : E.Full) (C : LeafCode) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0)
    (hb : E.rt.budget ≤ S) (errNew : ∀ T, S ≤ T → ExecErrorNewE E E.rt T) (chunks : ∀ T, S ≤ T → GrowOneE E RowKit.drowChunksSym 24 8 E.rt T) :
    ∀ T, S + 424 ≤ T → Leaves E T := by
  intro T hT
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩⟩ := C
  exact {
    input := KeccakInput.keccakInput_E hE.walks h1 (by omega)
    fault := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 80 := ⟨T - 80, by omega⟩
      exact WalkMem.Closure20.keccakFault_E hE.walks h2 (errNew U (by omega))
    place := PlaceValue.placeValue_E hal hE h3 (by omega)
    next := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 224 := ⟨T - 224, by omega⟩
      exact WalkMem.ShuntNext.shuntNext_E hE.walks h4 (errNew U (by omega))
    push := Shim.Start.PushMut.krowPushMut_E hE hF h5 (chunks (T - 32) (by omega)) (by omega) }

end

#guard_axioms keccakLeaves

end ProverX64V3Clmul.Execute.SegWalk.Keccak
