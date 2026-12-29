module

public import ProverAsm.Layout.X64.Build.PoolStart
public import ProverAsm.Runtime.LocalJob
public import ProverAsm.Contract.Prove.HoldAlloc
public import ProverAsm.Contract.Prove.Execution
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Shim.CpuProve
public import ProverX64V3Clmul.Shim.CpuProveCuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Shim.Main
public import Elf.X64.Sym.Cfg.EdgeFast
public import ProverX64V3Clmul.Shim.Cuts
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Shim.Heap
public import ProverX64V3Clmul.Shim.Start
public import ProverAsm.Contract.Prove.Hold
public import ProverAsm.Contract.Prove.CallImage
public import ProverAsm.Contract.Prove.ImageLists
public import ProverAsm.Contract.Prove.LoadedImage
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.GPowersSite
public import Bridge.ProverAsm.Statement.Commit.X64
public import Mathlib.Data.List.Dedup
public import ProverAsm.Commit.X64.Keep.Run
public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Keep.SegXadd
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Heavy

/-!
# `g_pow`'s `TABLES` across code that leaves it alone

`gPowTables_carry`: `TABLES` and its two buffers are at a later state as before, if the code between leaves their
bytes alone.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim (EntryHyp frameSize staticRegions)

@[expose] public section

section
variable {cold : Option Nat}
variable [Kraken.Labels] {σ σ' : RtState} {tb cell pool wp : BitVec 64} {off n unit T : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m : MachineData} {sc : Scratches} {d d' : DataMem} {q : BitVec 64}

/-! ## The pool and `TABLES` at a later state -/

/-- **`TABLES` survives** a change of memory and of the runtime's state that keeps its 56 bytes and its buffers, the
buffers live. -/
theorem gPowTables_carry (h : GPowTablesAt σ d) (hown : ∀ i < 56, ¬ σ'.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (ha : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hlive : ∀ b ∈ gPowBlocks d, b ∈ σ.live → b ∈ σ'.live)
    (hb : ∀ b ∈ gPowBlocks d, b ∈ σ.live → ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) : GPowTablesAt σ' d' := by
  obtain ⟨-, hmap, hnw, hal, hst⟩ := h
  have hw : ∀ k, ∀ i < 8, k + 8 ≤ 56 → d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun k i hi hk ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ha _ (by omega)
  have h48 : ∀ v, ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 v →
      ProverAsm.Runtime.WordAt d' (addrOf gPowTablesLabel + 48#64) 4 v := fun _ hv ↦
    hv.of_agree fun i hi ↦ hw 48 i (by omega) (by omega)
  refine ⟨hown, fun i hi ↦ (ha i hi).symm ▸ hmap i hi, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hv⟩
  · exact .inl (h48 3 h3)
  refine .inr ⟨h48 0 h0, fun k hk2 ↦ ?_⟩
  obtain ⟨bf, cp, hc, hp, hl, hle, hlv, hks⟩ := hv k hk2
  have hbuf : ((bf, 8 * cp) : BitVec 64 × Nat) ∈ gPowBlocks d := by
    have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    rw [gPowBlocks_built h0.2]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk2, Prod.ext ?_ ?_⟩
    · exact (congrArg (BitVec.ofNat 64) e1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    · exact congrArg (8 * ·) e2
  refine ⟨bf, cp, ProverAsm.Bus.X64.UsizeAt.of_eq hc fun i hi ↦ hw (24 * k) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hp fun i hi ↦ hw (24 * k + 8) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hl fun i hi ↦ hw (24 * k + 16) i hi (by omega),
    hle, hlive _ hbuf hlv, hks.1, fun i hi ↦ (hb _ hbuf hlv _ (inRange_offset ?_)).trans (hks.2 i hi)⟩
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_map, List.length_range] at hi
  show i < 8 * cp
  omega

/-! ## `start`'s static data are the image's -/

end

/-! ## A warm state -/

section
variable {cold : Option Nat}
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop}
  {tb cell pool wp : BitVec 64} {off T : Nat} {sc : Scratches}

end

end

end ProverAsm.Contract.Prove.EntryImage
