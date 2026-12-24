module

public import ProverAsm.Whir.X64.Ring.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.AllocStop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Whir.X64.Ring.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The ring switch's calls of an allocation failure's entry

Of the calls of stop entries (`stopSites`, cuts of the main walks), the run reaches only `handle_error`'s after a
failed `malloc` (4450, 4456): the panics' calls (3866, 3872, 4427) are refuted where their leaves are reached. From
a state at one of `allocSites` whose 8 bytes below RSP are data memory, the call's own walk from `stopS`
(`entry_call`) reaches the entry (`alloc_site`); from a walk's leaf there with RSP 8 into the frame region, so
from any cut of the fragment (`alloc_leaf`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- The calls of `handle_error` after a failed `malloc`. -/
def allocSites : List Nat := [4450, 4456]

sym_walk wStop4450 := run code jt [] 4450 stopS
sym_walk wStop4456 := run code jt [] 4456 stopS

end

public section

variable [Host] {k : Nat}

/-- **An allocation failure's call**: from a state at one of `allocSites` whose 8 bytes below RSP are data
memory, the run is at an allocation failure's entry. -/
theorem alloc_site (hp : Placed code k) {d : Nat} (hd : d ∈ allocSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) ProverAsm.Statement.AtAllocFailure st := by
  simp only [allocSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact alloc_call hp wStop4450 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf
      exact ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], rfl⟩) hpc h8 hmap
  · exact alloc_call hp wStop4456 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf
      exact ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at an allocation failure's call**, RSP 8 into the frame region (a cut of the fragment entered with
`fsz = 8`, region 0 the frame of `18008` bytes): the run is at an allocation failure's entry. -/
theorem alloc_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 8 Out H A P g st)
    (hrs : A.rs[0]? = some (17, 18016)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ allocSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) ProverAsm.Statement.AtAllocFailure st' :=
  hA.entry_leaf (Fragment.region0 (size := 18008) hA hrs st.data) (by decide) hm hrsp (fun _ => alloc_site hp hd)
    hpc

end

end ProverAsm.Whir.X64.Ring
