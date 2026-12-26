module

public import ProverX64V3Clmul.Shim.ProgramNew.Main
public import ProverX64V3Clmul.Shim.ProgramNew.Entry.Step
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Step
public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Step
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Main
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Proof
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Main
public import ProverX64V3Clmul.Shim.ProgramNew.Fin.Step
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Step
public import ProverX64V3Clmul.Shim.ProgramNew.GPow.Spec
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Main.Spec
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sorts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Step
public import ProverAsm.Runtime.X64.GrowOneU16
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
public import ProverAsm.Heavy

/-!
# `Program::new`'s contract from its callees' contracts

`program_new_spec_all`: `ProgramNewSpec` from the code's placements, the runtime's and the C
library's contracts, the contracts of `keccak_hash`, the compiled program's drop glue and `TABLES`'
initializer. `g_pow`, `clmul`, `driftsort_main`, `drift::sort`, `quicksort` and `median3_rec`
(`Drift.lazy_spec`), the B-tree insert's climb (`climb_step`), the verifier's `RawVec<u16>::grow_one`
and its `finish_grow` are proved here from their code. Each callee runs with its own stack below
`Program::new`'s frame:

* the runtime's and the other callees' contracts with `Sc` bytes, `Sc + fsz ≤ S`;
* `driftsort_main` with `Sd` bytes, `Sd + fsz ≤ S`: its frame and the sorts' (`driftsortBcFrames ≤ Sd`);
  `malloc`, `free` and `memcpy` run with `Sm` bytes, `memcpy` below all of them but the last, the small
  sort's 144, which calls none (`Sm + 9920 ≤ Sd`);
* `g_pow` with `Sc` bytes: its own frame, then `clmul` and `TABLES`' initializer with `Sg` bytes;
* `grow_one` with `Sc` bytes: its frame, then `finish_grow` with `Sf` bytes, then `malloc` and
  `realloc` with `Sr` bytes.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.X64.GrowOne (GrowOneSmallFor)
open ProverAsm.Contract.Layout.GPowInit (GPowInitAllocSpec)
open ProverX64V3Clmul.Shim.ProgramNew.Enc (gInitCall_of_gPowInitSpec)
open ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins (pnGrowOneSym)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sc Sd Sg Sf Sr Sm : Nat}

/-- The verifier's `RawVec<u16>::grow_one`, `Program::new`'s callee, from its code and its
`finish_grow`'s. -/
theorem pn_grow {ku kf : Nat} (hpu : Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code ku)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSr : Sr + 80 ≤ Sf) (hSf : Sf + 48 ≤ Sc) :
    GrowOneSmallFor pnGrowOneSym 2 2 rt Sc :=
  ProverAsm.Runtime.X64.GrowOneU16.u16_small hpu
    (ProverAsm.Runtime.X64.GrowOneU16.fg_specAl_verifier hpf hmal hre hSr) hSf

/-- **`Program::new` meets its contract**, given its callees' contracts. -/
theorem program_new_spec_all {k kg kc ku kf kd km ks kq : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code k)
    (hpg : Placed ProverX64V3Clmul.Isa.ProgramGPow.code kg)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hpu : Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code ku)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hpd : Placed ProverX64V3Clmul.Isa.FieldKVec2.code kd)
    (hpm : Placed ProverX64V3Clmul.Isa.FieldKClosure02.code km)
    (hps : Placed ProverX64V3Clmul.Isa.FieldKClosure03.code ks)
    (hpq : Placed ProverX64V3Clmul.Isa.FieldKClosure04.code kq)
    (hcal : CallocSpec rt Sc) (hmal : MallocSpec rt Sc) (hra : RustAllocSpec rt Sc)
    (hfree : FreeSpec rt Sc) (hmc : MemcpySpec Sc) (hmm : MemmoveSpec Sc)
    (hmalR : MallocSpec rt Sr) (hreR : ReallocSpec rt Sr)
    (hkh : KeccakHashSpec rt Sc) (hdrop : CompiledDropSpec rt Sc)
    (hmalD : MallocSpec rt Sm) (hfreeD : FreeSpec rt Sm) (hmcD : MemcpySpec Sm)
    (hgi : GPowInitAllocSpec rt Sc) (hgi' : GPowInitAllocSpec rt Sg)
    (hS : Sc + fsz ≤ S) (hSd : Sd + fsz ≤ S) (hSg : Sg + GPow.fsz ≤ Sc) (hSg48 : 48 ≤ Sg)
    (hSf : Sf + 48 ≤ Sc) (hSr : Sr + 80 ≤ Sf) (hSm : Sm + 9920 ≤ Sd) (hSs : driftsortBcFrames ≤ Sd) :
    ProgramNewSpec rt S := by
  have hS' : fsz ≤ S := by omega
  have hF : driftsortBcFrames = 10064 := rfl
  have hsort : Drift.DriftSpec rt (Sd - 4176) false :=
    Drift.lazy_spec hps hpq hpm (hmcD.up (Nat.le_max_left Sm 144)) (Nat.le_max_right Sm 144) (by omega)
  have hdrift : DriftsortBcSpec rt Sd :=
    Drift.Main.driftsort_spec hpd hmalD hfreeD (by omega) hsort (by omega)
  have hgp : GPowSpec rt Sc :=
    GPow.gPow_spec hpg (gInitCall_of_gPowInitSpec hgi')
      (ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hpc hSg48) hSg
  exact program_new_spec hp (Entry.entry_step hcal hS)
    (Enc.enc_step hS hgp (gInitCall_of_gPowInitSpec hgi)) (Valid.valid_step hS')
    (Iv.iv_step hra hmc hkh hfree hS)
    (Chunk.Ins.chunk_step (Chunk.Ins.Climb.climb_step hS' hS hmm hmc hmal) hS' hS hmal hmm hmc
      (pn_grow hpu hpf hmalR hreR hSr hSf))
    (Coll.coll_step_all hra hfree hS hdrift hSd) (Fin.fin_step hS')
    (Err.err_step hdrop hfree hS) (Err.err87_step hdrop hfree hS)

end

end

#guard_axioms program_new_spec_all

end ProverX64V3Clmul.Shim.ProgramNew
