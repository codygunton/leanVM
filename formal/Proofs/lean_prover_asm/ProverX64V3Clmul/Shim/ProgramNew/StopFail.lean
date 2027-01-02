module

public import ProverX64V3Clmul.Shim.ProgramNew.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Stops
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Shim.ProgramNew.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import ProverAsm.Heavy

/-!
# `Program::new`'s calls of `raw_vec::handle_error` report a failed allocation

`Program::new` calls `handle_error` at two sites: at `.LBB188_348`, with R14 in RDI (`herr_fail`), and at directive 21, with RDI as the jump leaves it (`ent_fail`). A leaf
that goes there with this register not `0` ends at a failed allocation (`FailStop`), not at a capacity overflow.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.ProgramNew (label_348Offset)
open ProverAsm.Runtime.X64.StopSite

sym_walk wSite348 := run ProverX64V3Clmul.Isa.ProgramNew.code [] [] label_348Offset stopS

sym_walk wSite21 := run ProverX64V3Clmul.Isa.ProgramNew.code [] [] 21 stopS

/-- `.LBB188_348`'s label. -/
theorem label348 : ProverX64V3Clmul.Isa.ProgramNew.code[label_348Offset]? = some (.label ".LProgramNew_348") := by decide +kernel

public section

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
  {b : BitVec 64} {n : Nat} {Sy : SState}

/-- **A leaf that jumps to `.LBB188_348`** with R14 not `0`. -/
theorem herr_fail (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ProgramNew.code k) (hA : At2 k m0 fsz Out H A P g st rel)
    (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hrsp : Sy.reg .rsp = some (.ptr 0 8)) (h14 : reg st'.data .r14 ≠ 0)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.out ".LProgramNew_348")) (href : Host.refuses) : Eventually (step1 Host.exe) FailStop st' :=
  stop_call_fail hp wSite348 rfl (v := .reg .r14) (by decide +kernel) (hpc.trans (hp.label label348)) (leaf_site hA h0 hn hm hrsp) h14 href

/-- **A leaf at directive 21** with RDI not `0`. -/
theorem ent_fail (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ProgramNew.code k) (hA : At2 k m0 fsz Out H A P g st rel)
    (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hrsp : Sy.reg .rsp = some (.ptr 0 8)) (hdi : reg st'.data .rdi ≠ 0)
    (hpc : st'.pc = Host.addrOf (k + 21)) (href : Host.refuses) : Eventually (step1 Host.exe) FailStop st' :=
  stop_call_fail hp wSite21 rfl (v := .reg .rdi) (by decide +kernel) hpc (leaf_site hA h0 hn hm hrsp) hdi href

end

#guard_axioms herr_fail
#guard_axioms ent_fail

end ProverX64V3Clmul.Shim.ProgramNew
