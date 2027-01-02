module

public import ProverAsm.Runtime.X64.GrowOneAlloc
public import ProverAsm.Runtime.X64.GrowOneCopies
import all ProverAsm.Runtime.X64.GrowOneCopies
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGrowOne
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockGrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne6
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne6
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaOpGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaOpGrowOne
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintGrowOne
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne3
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne3
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingGrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne
import ProverAsm.Heavy

/-!
# The prover's copies of `grow_one` in a claim

The pinned assembly has 27 copies of `RawVec<T>::grow_one` with one code up to labels and the layout's two immediates, for elements of `size` bytes aligned to
`align`, and four copies of their `finish_grow` with one code up to labels (`lean_vm_core`, `leanvm_prover_pin`, the verifier, `isa`, whose copy no
`grow_one` calls). `GrowFn sym size align` is `GrowOneAlloc`'s contract for the copy `sym`; each copy has it from its two walks (`<copy>WE`, `<copy>WP`):

- the copies of `lean_vm_core`, `leanvm_prover_pin` and the verifier from the code alone, with 128 bytes of stack above the allocator's;
- those of `pcs` and `primitives`, whose `finish_grow` has another code, from its contract in the same form (`FgFn`).

The verifier's copy for `usize` is not ingested. `keccak_gkr`'s two copies pass no alignment: `grow_one_alloc_gen` serves them, given their
`finish_grow`'s contract.
-/

namespace ProverAsm.Runtime.X64.GrowOneCopies

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul

set_option Elab.async false

@[expose] public section

/-- **A copy of `finish_grow` in a claim**, for elements of `size` bytes. -/
def FgFn [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (stop : MachineState → Prop) (sym : Label) (size : Nat) : Prop :=
  AllocFn rt S tb stop 1 (Kraken.label! sym) (FgIn size S) fun m ↦ FgOut size (reg m .r8).toNat m

/-- **A copy of `grow_one` in a claim**, for elements of `size` bytes aligned to `align`. -/
def GrowFn [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (stop : MachineState → Prop) (sym : Label) (size align : Nat) : Prop :=
  ∀ h, AllocFn rt S tb stop 1 (Kraken.label! sym) (GrowIn size S h) (GrowOut size align h)

/-- `raw_vec::handle_error` is a stop. -/
def StopsAtError [Host] (stop : MachineState → Prop) : Prop :=
  ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → stop st

end

sym_walk columnClaimWE := run Bus.LeafColumnClaimGrowOne.code (jumpTable Bus.LeafColumnClaimGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk columnClaimWP := run Bus.LeafColumnClaimGrowOne.code (jumpTable Bus.LeafColumnClaimGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk termWE := run Bus.LeafSourceGrowOne.code (jumpTable Bus.LeafSourceGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk termWP := run Bus.LeafSourceGrowOne.code (jumpTable Bus.LeafSourceGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk leafBlockWE := run Bus.LeafLeafBlockGrowOne.code (jumpTable Bus.LeafLeafBlockGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk leafBlockWP := run Bus.LeafLeafBlockGrowOne.code (jumpTable Bus.LeafLeafBlockGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk pairWE := run Std.RawVecGrowOne6.code (jumpTable Std.RawVecGrowOne6.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk pairWP := run Std.RawVecGrowOne6.code (jumpTable Std.RawVecGrowOne6.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk u32WE := run Std.RawVecGrowOne7.code (jumpTable Std.RawVecGrowOne7.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk u32WP := run Std.RawVecGrowOne7.code (jumpTable Std.RawVecGrowOne7.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk byteU32WE := run Std.RawVecGrowOne4.code (jumpTable Std.RawVecGrowOne4.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk byteU32WP := run Std.RawVecGrowOne4.code (jumpTable Std.RawVecGrowOne4.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk opWE := run Isa.IsaOpGrowOne.code (jumpTable Isa.IsaOpGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk opWP := run Isa.IsaOpGrowOne.code (jumpTable Isa.IsaOpGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk rhintWE := run Isa.IsaRHintGrowOne.code (jumpTable Isa.IsaRHintGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk rhintWP := run Isa.IsaRHintGrowOne.code (jumpTable Isa.IsaRHintGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk strWE := run Isa.RawVecGrowOne.code (jumpTable Isa.RawVecGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk strWP := run Isa.RawVecGrowOne.code (jumpTable Isa.RawVecGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk formWE := run Verifier.LayoutFormGrowOne.code (jumpTable Verifier.LayoutFormGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk formWP := run Verifier.LayoutFormGrowOne.code (jumpTable Verifier.LayoutFormGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk u16WE := run Isa.RawVecGrowOne2.code (jumpTable Isa.RawVecGrowOne2.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk u16WP := run Isa.RawVecGrowOne2.code (jumpTable Isa.RawVecGrowOne2.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk rangeWE := run Std.RawVecGrowOne3.code (jumpTable Std.RawVecGrowOne3.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk rangeWP := run Std.RawVecGrowOne3.code (jumpTable Std.RawVecGrowOne3.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk ringWE := run Whir.BasisRingGrowOne.code (jumpTable Whir.BasisRingGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk ringWP := run Whir.BasisRingGrowOne.code (jumpTable Whir.BasisRingGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

sym_walk hashesWE := run Std.RawVecGrowOne.code (jumpTable Std.RawVecGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk hashesWP := run Std.RawVecGrowOne.code (jumpTable Std.RawVecGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S Sf : Nat} {tb : BitVec 64} {stop : MachineState → Prop}

/-- **`finish_grow` of `leanvm_prover_pin` in a claim.** -/
theorem fg_alloc_pin (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code k) {size : Nat} (hS : rt.budget + 80 ≤ S) :
    FgFn rt S tb stop pinFgSym size := by
  rw [← pin_copy.2]
  exact fg_alloc_relabel _ (pin_copy.1 ▸ hp) hS

/-- `RawVec<leaf::ColumnClaim>::grow_one` of `lean_vm_core`. -/
theorem columnClaim_alloc (hp : NativeRustcX64.Placed Bus.LeafColumnClaimGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Bus.LeafColumnClaimGrowOne.entryLabel 56 8 :=
  grow_one_alloc hp rfl (columnClaimWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 56) 16])) (columnClaimWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<(leaf::Source, F192)>::grow_one` of `lean_vm_core`. -/
theorem term_alloc (hp : NativeRustcX64.Placed Bus.LeafSourceGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Bus.LeafSourceGrowOne.entryLabel 48 8 :=
  grow_one_alloc hp rfl (termWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 48) 16])) (termWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<leaf::LeafBlock>::grow_one` of `lean_vm_core`. -/
theorem leafBlock_alloc (hp : NativeRustcX64.Placed Bus.LeafLeafBlockGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Bus.LeafLeafBlockGrowOne.entryLabel 88 8 :=
  grow_one_alloc hp rfl (leafBlockWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 88) 16])) (leafBlockWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<(usize, usize)>::grow_one` of `lean_vm_core`. -/
theorem pair_alloc (hp : NativeRustcX64.Placed Std.RawVecGrowOne6.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Std.RawVecGrowOne6.entryLabel 16 8 :=
  grow_one_alloc hp rfl (pairWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 16) 16])) (pairWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<leaf::Block>::grow_one` of `lean_vm_core`. -/
theorem block_alloc (hp : NativeRustcX64.Placed Bus.LeafBlockGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Bus.LeafBlockGrowOne.entryLabel 40 8 :=
  grow_one_alloc hp rfl (blockWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 40) 16])) (blockWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<Box<[Cell; PAGE]>>::grow_one` of `lean_vm_core`. -/
theorem cell_alloc (hp : NativeRustcX64.Placed Execute.ExecuteCellGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Execute.ExecuteCellGrowOne.entryLabel 8 8 :=
  grow_one_alloc hp rfl (cellWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 8) 16])) (cellWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<u32>::grow_one` of `lean_vm_core`. -/
theorem u32_alloc (hp : NativeRustcX64.Placed Std.RawVecGrowOne7.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Std.RawVecGrowOne7.entryLabel 4 4 :=
  grow_one_alloc hp rfl (u32WE.trans (rfl : _ = some [callLeaf fgSym 4 (some 4) 16])) (u32WP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<segments::Event>::grow_one` of `lean_vm_core`. -/
theorem event_alloc (hp : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Execute.SegmentsEventGrowOne.entryLabel 32 8 :=
  grow_one_alloc hp rfl (eventWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 32) 16])) (eventWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<(u8, u32)>::grow_one` of `lean_vm_core`. -/
theorem byteU32_alloc (hp : NativeRustcX64.Placed Std.RawVecGrowOne4.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Std.RawVecGrowOne4.entryLabel 8 4 :=
  grow_one_alloc hp rfl (byteU32WE.trans (rfl : _ = some [callLeaf fgSym 4 (some 8) 16])) (byteU32WP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<segments::Fixup>::grow_one` of `lean_vm_core`. -/
theorem fixup_alloc (hp : NativeRustcX64.Placed Execute.SegmentsFixupGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Execute.SegmentsFixupGrowOne.entryLabel 12 4 :=
  grow_one_alloc hp rfl (fixupWE.trans (rfl : _ = some [callLeaf fgSym 4 (some 12) 16])) (fixupWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<trace::Srow>::grow_one` of `lean_vm_core`. -/
theorem srow_alloc (hp : NativeRustcX64.Placed Execute.TraceSrowGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Execute.TraceSrowGrowOne.entryLabel 16 4 :=
  grow_one_alloc hp rfl (srowWE.trans (rfl : _ = some [callLeaf fgSym 4 (some 16) 16])) (srowWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<Vec<trace::Drow>>::grow_one` of `lean_vm_core`. `hstp`: for a new size in bounds the stop has an alignment in RDI. -/
theorem drowVec_alloc (hp : NativeRustcX64.Placed Execute.TraceDrowGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (h : VecHdr) (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" →
      (24 * max (2 * h.cap.toNat) 4 + 8 ≤ 2 ^ 63 → reg st.data .rdi ≠ 0 ∧ Host.refuses) → stop st) :
    AllocFn rt S tb stop 1 (Kraken.label! Execute.TraceDrowGrowOne.entryLabel) (GrowIn 24 S h) (GrowOut 24 8 h) :=
  grow_one_alloc_fit h hp rfl (drowVecWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 24) 16])) (drowVecWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<trace::Drow>::grow_one` of `lean_vm_core`. -/
theorem drow_alloc (hp : NativeRustcX64.Placed Execute.TraceDrowGrowOne2.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Execute.TraceDrowGrowOne2.entryLabel 24 4 :=
  grow_one_alloc hp rfl (drowWE.trans (rfl : _ = some [callLeaf fgSym 4 (some 24) 16])) (drowWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<[u64; 25]>::grow_one` of `lean_vm_core`. -/
theorem lanes_alloc (hp : NativeRustcX64.Placed Std.RawVecGrowOne2.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Std.RawVecGrowOne2.entryLabel 200 8 :=
  grow_one_alloc hp rfl (lanesWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 200) 16])) (lanesWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<trace::Krow>::grow_one` of `lean_vm_core`. -/
theorem krow_alloc (hp : NativeRustcX64.Placed Execute.TraceKrowGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Execute.TraceKrowGrowOne.entryLabel 176 8 :=
  grow_one_alloc hp rfl (krowWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 176) 16])) (krowWP.trans rfl)
    (fg_alloc hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<Vec<F192>>::grow_one` of `leanvm_prover_pin`. -/
theorem f192Vec_alloc (hp : NativeRustcX64.Placed Field.Gf264x3F192GrowOne2.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Field.Gf264x3F192GrowOne2.entryLabel 24 8 :=
  grow_one_alloc hp rfl (f192VecWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 24) 16])) (f192VecWP.trans rfl)
    (fg_alloc_pin hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<isa::Op>::grow_one` of `leanvm_prover_pin`. -/
theorem op_alloc (hp : NativeRustcX64.Placed Isa.IsaOpGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Isa.IsaOpGrowOne.entryLabel 48 8 :=
  grow_one_alloc hp rfl (opWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 48) 16])) (opWP.trans rfl)
    (fg_alloc_pin hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<isa::RHint>::grow_one` of `leanvm_prover_pin`. -/
theorem rhint_alloc (hp : NativeRustcX64.Placed Isa.IsaRHintGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Isa.IsaRHintGrowOne.entryLabel 40 8 :=
  grow_one_alloc hp rfl (rhintWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 40) 16])) (rhintWP.trans rfl)
    (fg_alloc_pin hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<&str>::grow_one` of `leanvm_prover_pin`. -/
theorem str_alloc (hp : NativeRustcX64.Placed Isa.RawVecGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Isa.RawVecGrowOne.entryLabel 16 8 :=
  grow_one_alloc hp rfl (strWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 16) 16])) (strWP.trans rfl)
    (fg_alloc_pin hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<Vec<layout::Form>>::grow_one` of the verifier. -/
theorem form_alloc (hp : NativeRustcX64.Placed Verifier.LayoutFormGrowOne.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Verifier.LayoutFormGrowOne.entryLabel 24 8 :=
  grow_one_alloc hp rfl (formWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 24) 16])) (formWP.trans rfl)
    (fg_alloc_verifier hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<u16>::grow_one` of the verifier. -/
theorem u16_alloc (hp : NativeRustcX64.Placed Isa.RawVecGrowOne2.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hS : rt.budget + 128 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Isa.RawVecGrowOne2.entryLabel 2 2 :=
  grow_one_alloc hp rfl (u16WE.trans (rfl : _ = some [callLeaf verifierFgSym 2 (some 2) 16])) (u16WP.trans rfl)
    (fg_alloc_verifier hpf (Nat.le_refl _)) hstp (by omega) (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<F64>::grow_one` of `pcs`, given its `finish_grow`'s contract. -/
theorem f64_alloc (hp : NativeRustcX64.Placed Field.Gf264F64GrowOne.code k) (hfg : FgFn rt Sf tb stop pcsFgSym 8)
    (hS : Sf + 48 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Field.Gf264F64GrowOne.entryLabel 8 8 :=
  grow_one_alloc hp rfl (f64WE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 8) 16])) (f64WP.trans rfl)
    hfg hstp hS (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<Range<usize>>::grow_one` of `pcs`, given its `finish_grow`'s contract. -/
theorem range_alloc (hp : NativeRustcX64.Placed Std.RawVecGrowOne3.code k) (hfg : FgFn rt Sf tb stop pcsFgSym 16)
    (hS : Sf + 48 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Std.RawVecGrowOne3.entryLabel 16 8 :=
  grow_one_alloc hp rfl (rangeWE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 16) 16])) (rangeWP.trans rfl)
    hfg hstp hS (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<stack_open::basis::Ring>::grow_one` of `pcs`, given its `finish_grow`'s contract. -/
theorem ring_alloc (hp : NativeRustcX64.Placed Whir.BasisRingGrowOne.code k) (hfg : FgFn rt Sf tb stop pcsFgSym 120)
    (hS : Sf + 48 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Whir.BasisRingGrowOne.entryLabel 120 8 :=
  grow_one_alloc hp rfl (ringWE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 120) 16])) (ringWP.trans rfl)
    hfg hstp hS (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<[[u8; 32]; 2]>::grow_one` of `primitives`, given its `finish_grow`'s contract. -/
theorem hashes_alloc (hp : NativeRustcX64.Placed Std.RawVecGrowOne.code k) (hfg : FgFn rt Sf tb stop primFgSym 64)
    (hS : Sf + 48 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Std.RawVecGrowOne.entryLabel 64 1 :=
  grow_one_alloc hp rfl (hashesWE.trans (rfl : _ = some [callLeaf primFgSym 1 (some 64) 16])) (hashesWP.trans rfl)
    hfg hstp hS (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<F192>::grow_one` of `primitives`, given its `finish_grow`'s contract. -/
theorem f192_alloc (hp : NativeRustcX64.Placed Field.Gf264x3F192GrowOne3.code k) (hfg : FgFn rt Sf tb stop primFgSym 24)
    (hS : Sf + 48 ≤ S) (hstp : StopsAtError stop) : GrowFn rt S tb stop Field.Gf264x3F192GrowOne3.entryLabel 24 8 :=
  grow_one_alloc hp rfl (f192WE.trans (rfl : _ = some [callLeaf primFgSym 8 (some 24) 16])) (f192WP.trans rfl)
    hfg hstp hS (by decide) (by decide) (by decide) (by decide)

end

#guard_axioms columnClaim_alloc
#guard_axioms term_alloc
#guard_axioms leafBlock_alloc
#guard_axioms pair_alloc
#guard_axioms block_alloc
#guard_axioms cell_alloc
#guard_axioms u32_alloc
#guard_axioms event_alloc
#guard_axioms byteU32_alloc
#guard_axioms fixup_alloc
#guard_axioms srow_alloc
#guard_axioms drowVec_alloc
#guard_axioms drow_alloc
#guard_axioms lanes_alloc
#guard_axioms krow_alloc
#guard_axioms f192Vec_alloc
#guard_axioms op_alloc
#guard_axioms rhint_alloc
#guard_axioms str_alloc
#guard_axioms form_alloc
#guard_axioms u16_alloc
#guard_axioms f64_alloc
#guard_axioms range_alloc
#guard_axioms ring_alloc
#guard_axioms hashes_alloc
#guard_axioms f192_alloc

end ProverAsm.Runtime.X64.GrowOneCopies
