module

public import ProverAsm.Contract.Commit.RoomRealloc
public import ProverX64V3Clmul.Mle.PackedEq.Contract

/-!
# The multilinears' callees with room in the heap (x86-64)

`FillTabIn` and `PackedEqIn` are the contracts of `fill_eq_table` and `packed_eq` for one list of coordinates, whose
runs stop only as `Stp` says. `PackedEqIn` takes the runtime from `rt` to `rt'`.
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Commit.Room

public section

theorem Frame.weak [Kraken.Labels] {rt rt' : Runtime} (hw : Weaker rt rt') {σ σ' : RtState}
    {W G : BitVec 64 → Prop} {m m' : MachineData} (h : Frame rt σ σ' W G m m') : Frame rt' σ σ' W G m m' :=
  ⟨h.1, hw _ _ h.2.1, h.2.2⟩

end

end ProverX64V3Clmul.KeccakGkr

namespace ProverX64V3Clmul.Mle

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Mle.FillTab (Disp FillTabPre FillTabPost FillTabSpecAlloc)

@[expose] public section

/-- **`fill_eq_table`'s contract for the coordinates `r`**, whose run stops only as `Stp` says. -/
def FillTab.FillTabIn [Host] (Stp : MachineState → Prop) (rt : Runtime) (Sc : Nat) (X : Disp) (r : List E) : Prop :=
  ∀ S σ lines, SpecOrStopIn Stp (Kraken.label! Field.MultilinearFillEqTable.entryLabel)
    (FillTabPre rt S Sc σ X lines r) (FillTabPost rt S σ X lines r)

/-- **`packed_eq`'s contract for the coordinates `r`, from the runtime `rt` to `rt'`**, whose run stops only as `Stp`
says. -/
def PackedEq.PackedEqIn [Host] (Stp : MachineState → Prop) (rt rt' : Runtime) (Sc : Nat) (X : Disp) (r : List E) :
    Prop :=
  ∀ S σ lines D, SpecOrStopIn Stp (Kraken.label! Field.MultilinearPackedEq.entryLabel)
    (PackedEq.PackedEqPre rt S Sc σ X lines D r) (PackedEq.PackedEqPost rt' S σ X lines D r)

end

public section

variable [Host] {rt rt' : Runtime} {Sc : Nat} {X : Disp}

theorem FillTab.FillTabSpecAlloc.toIn (h : FillTabSpecAlloc rt Sc X) (r : List E) :
    FillTab.FillTabIn (AllocStopIf (FewThreads X.T)) rt Sc X r :=
  fun S σ lines m hm ↦ (h S σ lines r m hm).mono fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, h⟩

theorem PackedEq.PackedEqSpecAlloc.toIn (h : PackedEq.PackedEqSpecAlloc rt Sc X) (r : List E) :
    PackedEq.PackedEqIn (AllocStopIf (FewThreads X.T)) rt rt Sc X r :=
  fun S σ lines D m hm ↦ (h S σ lines D r m hm).mono fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, h⟩

theorem FillTab.FillTabIn.mono {Stp Stp' : MachineState → Prop} {r : List E} (h : FillTab.FillTabIn Stp rt Sc X r)
    (hS : ∀ st, Stp st → Stp' st) : FillTab.FillTabIn Stp' rt Sc X r :=
  fun S σ lines m hm ↦ (h S σ lines m hm).mono fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, hS _ h.2⟩

theorem PackedEq.PackedEqIn.mono {Stp Stp' : MachineState → Prop} {r : List E}
    (h : PackedEq.PackedEqIn Stp rt rt' Sc X r) (hS : ∀ st, Stp st → Stp' st) :
    PackedEq.PackedEqIn Stp' rt rt' Sc X r :=
  fun S σ lines D m hm ↦ (h S σ lines D m hm).mono fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, hS _ h.2⟩

omit [Host] in
theorem EqTab.EqTabPre.weak [Kraken.Labels] (hw : Weaker rt rt') {S : Nat} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop} {r : List E} {m : MachineData}
    (h : EqTab.EqTabPre rt S Sc σ X lines D r m) : EqTab.EqTabPre rt' S Sc σ X lines D r m :=
  { h with rt := RtPre.weak hw h.rt }

end

end ProverX64V3Clmul.Mle
