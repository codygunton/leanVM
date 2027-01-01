module

public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Main
public import ProverAsm.Runtime.X64.FinishGrowPrim
public import ProverAsm.Transcript.X64Tier.Duplex
public import ProverAsm.Transcript.X64Tier.AddScalar
public import ProverX64V3Clmul.Runtime.AllocAbortOf
import all ProverAsm.Runtime.X64.GrowOneCopies
public meta import ProverAsm.Runtime.X64.GrowOne
import ProverAsm.Heavy

/-!
# `bind` with its callees' contracts proved

- `add_scalar_abort`: `add_scalar`'s one end is a failed allocation, for a proof below `2 ^ 61` bytes;
- `f192_grow_abort`: the same of `RawVec<F192>::grow_one`, for a buffer whose growth does not overflow;
- **`bind_of_placed`**: `BindSpec`, with the placed code of `bind` and its callees and the allocator's contracts as its only premises.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor grow_one_abort)
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)

public section

variable [Host] {rt : Runtime} {S Sr : Nat}

/-- **`add_scalar` ends at its return or at a failed allocation.** -/
theorem add_scalar_abort {k kr kf : Nat} (hp : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hD : DuplexSpec) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) : AddScalarAbort rt S :=
  fun σ sponge proof openings h x hl m hm ↦
    (ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_allocIf (q := True) hp hD (ReserveFs.reserve_grow_spec hr hf hmal hre hS True) σ sponge proof openings h x
      (fun _ ↦ hl) m hm).mono fun _ hs ↦ hs.imp_right fun hs ↦ .of_stop (hs.2 trivial)

/-- **`RawVec<F192>::grow_one` ends at its return or at a failed allocation.** -/
theorem f192_grow_abort {k kf : Nat} (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.code k)
    (hf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code kf) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 96 ≤ S) :
    GrowOneAbortFor f192GrowOneSym f192Bytes 8 rt S :=
  grow_one_abort hp rfl (GrowOneCopies.f192WE.trans (rfl : _ = some [callLeaf GrowOneCopies.primFgSym 8 (some 24) 16])) (GrowOneCopies.f192WP.trans rfl)
    (FinishGrowPrim.fg_spec (S := Sr + 48) hf hmal hre (Nat.le_refl _)) (by omega) (by decide) (by decide) (by decide) (by decide)

/-- **`bind` from its code**: the placed code of `bind` and of the functions it calls, and the allocator's contracts, give `BindSpec`. -/
theorem bind_of_placed {k ka kd kr kf kg kp : Nat} (hp : Placed ProverX64V3Clmul.KeccakGkr.ProverBind.code k)
    (ha : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code ka) (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hg : Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.code kg) (hq : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code kp)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) : BindSpec rt S := by
  have hD : DuplexSpec := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hd
  exact bind_correct hp rt S (add_scalar_abort ha hr hf hD hmal hre hS) hD
    (f192_grow_abort hg hq hmal hre (by show Sr + 96 ≤ 56 + 8 + max duplexStack S; omega))

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind

#guard_axioms ProverX64V3Clmul.KeccakGkr.Layer.Bind.bind_of_placed
