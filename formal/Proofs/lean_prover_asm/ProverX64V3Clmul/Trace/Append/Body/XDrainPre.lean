module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainFacts

/-!
# `DrainPre` at `drain`'s entry in the `XOR` table's publication (x86-64)

`XDrainFacts.drainPre`: `DrainPre` for the `XOR` table's job (`xorJob C`), by the generic `drainPre_of` and `jobAt_of`, so no
concrete label or table term is unfolded.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- The `XOR` table's job: the environment `F + 96`, the vtable `Tbl.vt .xor`, its tasks. -/
abbrev xorJob [Kraken.Labels] (C : CallG) : Job :=
  appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) ((C.Q .xor).idx (C.Q .xor).P 0)

/-! ## Generic forms -/

/-- `JobAt` of an `append` job from its words and its vtable's `call` slot. -/
theorem jobAt_of [Kraken.Labels] {k : RowKind} {data vt p : BitVec 64} {n : Nat} {d : DataMem} (h0 : data ≠ 0)
    (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat) (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n)
    (hs : WordAt d (vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! k.trampoline).toBitVec.toNat)
    (hnw : NoWrap vt (vtableCall + 8)) : JobAt p (appendJob k data vt n) d :=
  ⟨h0, hd, hv, hn, hs, hnw⟩

/-- `DrainPre` from its parts, the pool `p` in RDI. -/
theorem drainPre_of [Kraken.Labels] {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat} {m : MachineData} {p : BitVec 64}
    (hp : reg m .rdi = p) (hst : StackOk m (S + drainFrame)) (hal : (rspOf m).toNat % 16 = 8) (htopo : TopologyAt T m.dmem)
    (hnw : NoWrap p poolBytes) (hctr : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 c) (hjob : JobAt p job m.dmem)
    (hcell : WordAt m.dmem cell 8 w0) (hw : w0 < T) (hdf : m.df = false) : DrainPre S T job cell c w0 m := by
  subst hp
  exact ⟨hst, hal, htopo, hnw, hctr, hjob, hcell, hw, hdf⟩

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`DrainPre` at `drain`'s entry**, for the `XOR` table's job and `WORKER_ID` `0`, and `entry`, `exited` `0` at RDI. -/
theorem XDrainFacts.drainPre {n : Nat} {md : MachineData} (f : XDrainFacts Sd C n md) :
    DrainPre Sd C.T (appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) n) C.cell 0 0 md ∧
      WordAt md.dmem (reg md .rdi + BitVec.ofNat 64 poolEntry) 8 0 ∧
      WordAt md.dmem (reg md .rdi + BitVec.ofNat 64 poolExited) 8 0 := by
  rw [f.rdi]
  exact ⟨drainPre_of f.rdi f.stack f.align f.topo f.noWrap f.counter
    (jobAt_of f.data0 f.data f.vtable f.tasks f.slot f.vtNw) f.cell (by have := f.two; omega) f.df, f.entry, f.exited⟩

end

end


#guard_axioms jobAt_of
#guard_axioms drainPre_of
#guard_axioms XDrainFacts.drainPre

end ProverX64V3Clmul.Trace.Append.Body
