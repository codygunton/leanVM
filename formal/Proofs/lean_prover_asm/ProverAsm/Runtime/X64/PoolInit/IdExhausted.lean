module

public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadIdExhausted
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadIdExhausted
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Runtime.Common
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Heavy

/-!
# The thread ids used up (x86-64)

`std::thread::ThreadId::new::exhausted`: a spawn that finds the counter of the thread ids at its last value panics.
`id_exhausted`: from its entry, with 8 bytes of stack below the return address and 8 for its own call, the machine stops
(`panic_fmt`, a stop entry). The function reads no memory: it passes the addresses of the message and of its place.
-/

namespace ProverAsm.Runtime.X64.PoolInit.IdExhausted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.ThreadIdExhausted

set_option Elab.async false

@[expose] public section

/-- The entry: region `0` the 16 bytes below RSP and the return address. -/
def exhaustedS : SState := init [24] [(.rsp, .ptr 0 16)]

end

sym_walk wX := run code jumpTargets [] 0 exhaustedS

public section

/-- **The thread ids used up: the machine stops.** -/
theorem id_exhausted [Host] {k : Nat} (hp : Placed code k) {st : MachineState} (hpc : st.pc = Kraken.label! entryLabel)
    (h16 : 16 ≤ (rspOf st.data).toNat) (htop : (rspOf st.data).toNat + 8 ≤ 2 ^ 64)
    (hmap : Mapped st.data.dmem (rspOf st.data - 16#64) 24) : Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(rspOf st.data - 16#64, 24)] (fun _ ↦ 0) (Host.addrOf (k + 7)).toBitVec
  have hlo : (rspOf st.data - 16#64).toNat = (rspOf st.data).toNat - 16 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := (rspOf st.data).isLt
    omega
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hmap, by unfold NoWrap; rw [hlo]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm : Match env exhaustedS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 16#64) + BitVec.ofInt 64 16
    rw [show BitVec.ofInt 64 16 = 16#64 by decide, BitVec.sub_add_cancel]
  refine walk_cases hp wX hwf (fun lf hlf ↦ ?_) (i := 0) ?_ hm fun lf hlf st' hh ↦ ?_
  · simp only [List.mem_singleton] at hlf
    subst hlf
    rfl
  · rw [hpc]
    exact hp.label (j := 0) rfl
  · simp only [List.mem_singleton] at hlf
    subst hlf
    exact .done _ ⟨_, by simp [stopEntries], hh.2.2.1⟩

end

#guard_axioms id_exhausted

end ProverAsm.Runtime.X64.PoolInit.IdExhausted
