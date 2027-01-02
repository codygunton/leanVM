import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Col
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.LateUse
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ToOpening
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RebuildCut
open ProverX64V3Clmul.Shim.ProveJoin.LateClaims ProverAsm.Contract.Prove
set_option maxRecDepth 20000
#eval (List.range 6).map fun t ↦ ((ProverAsm.Contract.Prove.proveImageAll.reads.filter fun r ↦ r.1 == (tabVt t).vtable), ProverAsm.Contract.Prove.proveImageAll.slots.filter fun s ↦ s.1 == (tabVt t).vtable)
#eval proveImageAll.tables.filter fun r ↦ r.1 == basesL
#eval ProverAsm.Contract.KeccakGkr.fromCommittedTables.map fun t ↦ (decide (t ∈ proveImageAll.tables), t.1, t.2.length)
#eval ProverAsm.Contract.KeccakGkr.fcAligns.map fun t ↦ decide (t ∈ proveImageAll.aligns)
#eval ProverAsm.Contract.KeccakGkr.fromCommittedVtables.map fun v ↦ (proveImageAll.reads.filter fun r ↦ r.1 == v.1, proveImageAll.slots.filter fun s ↦ s.1 == v.1)
