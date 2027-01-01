module

public import ProverAsm.Witness.X64.BlockLanes.StepsRun
public import ProverAsm.Witness.X64.BlockLanes.RoundSpec
public import ProverAsm.Witness.X64.BlockLanes.Slice
public import ProverAsm.Witness.X64.BlockLanes.LanesSpec
public import ProverAsm.Witness.X64.Linear.Spec
public import ProverAsm.Heavy

/-!
# `block_lanes_into` meets its contract

`blockLanes_spec`: `witness::block_lanes_into`, its code placed at `k` and its `lanes` closure's at `kL`,
meets `BlockLanesSpec` (either slot) with `S` bytes of stack, given the runtime's `malloc`, `calloc`, `free` and
`memcpy` and `positions::linear` (`LinearSpec`), each callee with `S'` bytes, `1400` fewer. The body's cut proof
is `bl_run`; its pieces are `bl_slice_spec`, the rounds (`blRound_spec`, `slotRound_spec`) and the closure's
`blLanes_spec`. `blockLanesInto_spec` is the contract without a slot (`BlockLanesIntoSpec`), which needs no
`memcpy`; `blockLanesInto_alloc` says that its only stop is a failed allocation.

`blRound_spec_placed` and `blockLanesInto_spec_placed`: the round (it calls `linear`) and the function
with `linear`'s proof (`linear_spec`) in place of its contract, from its placed code; `blockLanes_spec_placed` the same
with either slot.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout (BlockLanesIntoPre BlockLanesIntoPost BlockLanesIntoSpec)
open ProverAsm.Contract.KeccakGkr (BlockLanesPre BlockLanesPost BlockLanesSpec)
open ProverAsm.Statement.Keccak (LinearSpec linearStack)

@[expose] public section

/-- **The body from a precondition**, with either slot; `memcpy` only for a slot. It stops only at a failed allocation.
-/
theorem blockLanes_run [Host] {k kL : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hlin : LinearSpec)
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') {slot : Option (BitVec 64)}
    (hcpy : slot.isSome = true → MemcpySpec rt S') (σ : RtState) (depth : Nat) :
    ∀ m, BlockLanesPre rt S σ depth slot m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧ BlockLanesPost rt S σ depth slot m st.data) ∨ FailStop st)
      ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩ := by
  intro m hpre
  have hx := ok_of_pre hpre hS hl hc
  have hentry : Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel = Host.addrOf (k + 0) :=
    hp.label (j := 0) rfl
  rw [hentry, Nat.add_zero]
  exact bl_run hp hx hms hcs hfs (ProverAsm.Witness.X64.BlockLanes.blLanes_spec hpL hc) hlin hcpy
    (bl_slice_spec hp)

/-- **`block_lanes_into`'s contract**, with either slot, from its placement and its callees'. -/
theorem blockLanes_spec [Host] {k kL : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hcpy : MemcpySpec rt S')
    (hlin : LinearSpec) (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') :
    BlockLanesSpec rt S := fun σ depth _ m hpre ↦
  (blockLanes_run hp hpL hms hcs hfs hlin hS hl hc (fun _ ↦ hcpy) σ depth m hpre).mono fun _ h ↦
    h.imp_right (·.atStop)

/-- Without a slot the entry states are the same. -/
theorem blockLanesPre_none [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {depth : Nat}
    {m : MachineData} (h : BlockLanesIntoPre rt S σ depth m) : BlockLanesPre rt S σ depth none m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun r hr i hi ↦
    ⟨h13 r hr i hi, fun ⟨_, hq, _⟩ ↦ by cases hq⟩⟩

/-- Without a slot the return is `BlockLanesIntoPost` and more. -/
theorem blockLanesIntoPost_of [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {depth : Nat}
    {m m' : MachineData} (h : BlockLanesPost rt S σ depth none m m') :
    BlockLanesIntoPost rt S σ depth m m' := by
  obtain ⟨σ', ptr, cap, hrt, hng, hhole, hlive, hdf, hv, hcap, hfr, hcol, -⟩ := h
  have e : (fun p ↦ InRange (reg m .rdi) 24 p ∨ ProverAsm.Statement.Commit.X64.InRegions
      (ProverAsm.Contract.KeccakGkr.slotRegions none) p) = InRange (reg m .rdi) 24 :=
    funext fun p ↦ propext ⟨fun h ↦ h.elim id (fun ⟨_, hq, _⟩ ↦ by cases hq), .inl⟩
  rw [e] at hrt
  exact ⟨σ', ptr, cap, hrt, hng, hhole, hlive, hdf, hv, hcap, hfr, hcol⟩

/-- **`block_lanes_into` without a slot returns or stops at a failed allocation**, from its placement and its callees'.
-/
theorem blockLanesInto_alloc [Host] {k kL : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hlin : LinearSpec)
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') (σ : RtState) (depth : Nat) :
    ∀ m, BlockLanesIntoPre rt S σ depth m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧ BlockLanesIntoPost rt S σ depth m st.data) ∨ FailStop st)
      ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩ := fun m hpre ↦
  (blockLanes_run hp hpL hms hcs hfs hlin hS hl hc (slot := none) (fun h ↦ by cases h) σ depth m
    (blockLanesPre_none hpre)).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, blockLanesIntoPost_of h3⟩

/-- **`block_lanes_into` returns or stops after its `malloc` or a `calloc` answered `0`** (`BlFail`), with either slot, from its placement and its
callees'. Only a slot needs `memcpy`. -/
theorem blockLanes_named [Host] {k kL : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hlin : LinearSpec)
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') {slot : Option (BitVec 64)}
    (hcpy : slot.isSome → MemcpySpec rt S') (σ : RtState) (depth : Nat) :
    ∀ m, BlockLanesPre rt S σ depth slot m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧ BlockLanesPost rt S σ depth slot m st.data) ∨
        BlFail ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩ st)
      ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩ := by
  intro m hpre
  have hx := ok_of_pre hpre hS hl hc
  have hentry : Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel = Host.addrOf (k + 0) :=
    hp.label (j := 0) rfl
  rw [hentry, Nat.add_zero]
  exact bl_runN hp hx hms hcs hfs (ProverAsm.Witness.X64.BlockLanes.blLanes_spec hpL hc) hlin hcpy (bl_slice_spec hp)

/-- **`block_lanes_into` without a slot returns or stops after its `malloc` or a `calloc` answered `0`**
(`BlFail`), from its placement and its callees'. -/
theorem blockLanesInto_named [Host] {k kL : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hlin : LinearSpec)
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') (σ : RtState) (depth : Nat) :
    ∀ m, BlockLanesIntoPre rt S σ depth m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧ BlockLanesIntoPost rt S σ depth m st.data) ∨
        BlFail ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩ st)
      ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩ := fun m hpre ↦
  (blockLanes_named hp hpL hms hcs hfs hlin hS hl hc (slot := none) (fun h ↦ by cases h) σ depth m (blockLanesPre_none hpre)).mono
    fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, blockLanesIntoPost_of h3⟩

/-- **`block_lanes_into`'s contract without a slot**, from its placement and its callees'. -/
theorem blockLanesInto_spec [Host] {k kL : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hlin : LinearSpec)
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') :
    BlockLanesIntoSpec rt S := fun σ depth m hpre ↦
  (blockLanesInto_alloc hp hpL hms hcs hfs hlin hS hl hc σ depth m hpre).mono fun _ h ↦ h.imp_right (·.atStop)

/-- **A round, its call of `linear` included**, from the placed code of the two functions alone. -/
theorem blRound_spec_placed [Host] {k kLin : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) : BlRoundSpec k :=
  blRound_spec hp (Linear.linear_spec hpLin)

/-- **`block_lanes_into`'s contract**, from the placed code of the function, its `lanes` closure and
`linear`, and the runtime's `malloc`, `calloc` and `free`. -/
theorem blockLanesInto_spec_placed [Host] {k kL kLin : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S')
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') :
    BlockLanesIntoSpec rt S :=
  blockLanesInto_spec hp hpL hms hcs hfs (Linear.linear_spec hpLin) hS hl hc

/-- **`block_lanes_into`'s contract**, with either slot, from the placed code of the function, its `lanes` closure
and `linear`, and the runtime's `malloc`, `calloc`, `free` and `memcpy`. -/
theorem blockLanes_spec_placed [Host] {k kL kLin : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hcpy : MemcpySpec rt S')
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') :
    BlockLanesSpec rt S :=
  blockLanes_spec hp hpL hms hcs hfs hcpy (Linear.linear_spec hpLin) hS hl hc

/-- **The stack hypotheses are satisfiable**: the callees' stack `linear`'s or `744`, whichever is
more, and `1400` more for the function. -/
theorem blockLanesInto_stack_sat :
    ∃ S S', S' + 1400 ≤ S ∧ linearStack ≤ S' ∧ 744 ≤ S' :=
  ⟨max linearStack 744 + 1400, max linearStack 744, le_rfl, Nat.le_max_left _ _,
    Nat.le_max_right _ _⟩

end

end ProverAsm.Witness.X64.BlockLanes.Into

#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanes_named
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanes_spec
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanes_spec_placed
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_alloc
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_spec
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blRound_spec_placed
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_spec_placed
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_stack_sat
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.bl_slice_spec
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blRound_spec
#guard_axioms ProverAsm.Witness.X64.BlockLanes.blLanes_spec
