module

public import ProverAsm.Whir.X64.Ring.LoopWeight

/-!
# The ring switch at its stop: the frame's slots

`dirtyL_eq`: the loops' dirty ranges; `frame_slot`: a frame byte in one of `openRingLoc`'s slots.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Bus.X64.LayoutTables (known_usize)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open Statement.TranscriptTier (duplexStack DuplexSpec)

set_option Elab.async false

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

omit [Host] in
theorem dirtyL_eq : dirtyL = [(0, 0, 8), (0, 32, 48), (0, 64, 80), (0, 104, 112), (0, 160, 184), (0, 200, 208),
    (0, 240, 264), (0, 648, 672), (8, 32, 416), (8, 424, 1960), (4, 0, 240)] := by
  decide

omit [Host] in
/-- A frame byte in one of `openRingLoc`'s slots `(s, n)`. -/
theorem frame_slot (hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) {s n : Nat}
    (hs : (s, n) ∈ [(24, 16), (56, 16), (96, 8), (152, 24), (192, 8), (640, 24), (9888, 384), (10280, 1536)])
    (hsn : s + n ≤ 18008) {a : BitVec 64} (h1 : (rspOf m0).toNat + s ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0).toNat + s + n) : InRegions (openRingLoc.frame m0) a := by
  have ho : (frameAt m0 s).toNat = (rspOf m0).toNat + s := toNat_add_ofNat _ _ (by omega)
  exact ⟨(frameAt m0 s, n), List.mem_map.mpr ⟨(s, n), hs, rfl⟩,
    (inRange_iff (by rw [ho]; omega)).mpr ⟨by rw [ho]; omega, by rw [ho]; omega⟩⟩

end

end ProverAsm.Whir.X64.Ring
