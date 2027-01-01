module

public import ProverAsm.Runtime.LibcWitness.Pinned.EntropyCode
public meta import ProverAsm.Runtime.LibcWitness.Pinned.EntropyCode
public import ProverAsm.Runtime.LibcWitness.Bcmp
import ProverAsm.Heavy

/-!
# The witness's `open64` stops for each path but a short one

`open64_stops`: if the byte `12` of the path is data memory and not zero, the run from `open64` goes to `abort`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- The path's byte `12`, one region. -/
def sOpen : SState := init [1] [(.rdi, .ptr 0 (-12))]

set_option Elab.async false

sym_block e_op0 := exec op0 sOpen
sym_block e_op2 := exec op2 (init [])

/-- **`open64` stops for a path whose byte `12` is not zero.** -/
theorem open64_stops [Host] {k : Nat} (hp : NativeRustcX64.Placed openCode k) (m : MachineData) (b : UInt8)
    (hb : m.dmem.get? (reg m .rdi + 12#64) = some b) (hz : b ≠ 0) :
    Eventually (step1 Host.exe) AtStop ⟨m, Kraken.label! "open64"⟩ := by
  have b0 : op0.IsInfixAt Host.prog k := hp.1.append.1
  have b2 : op2.IsInfixAt Host.prog (k + 5) := hp.1.append.2.append.2
  rw [show Kraken.label! "open64" = Host.addrOf k from hp.label (j := 0) rfl]
  let env := Env.ofMachine m [(reg m .rdi + 12#64, 1)]
  have w : WordAt m.dmem (reg m .rdi + 12#64) 1 b.toNat := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
      rfl
    · have hb' : m.dmem[reg m .rdi + 12#64]? = some b := hb
      simp [wordOf, hb']
  have hwf : env.WF := Env.wf_of ⟨⟨w.1, by unfold NoWrap; exact (reg m .rdi + 12#64).isLt⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sOpen m := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    show reg m .rdi = reg m .rdi + 12#64 + BitVec.ofInt 64 (-12)
    rw [BitVec.add_assoc, show 12#64 + BitVec.ofInt 64 (-12) = 0#64 from by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at (st := ⟨m, Host.addrOf k⟩) b0 e_op0 hwf (fun _ h ↦ nomatch h) rfl hm fun st1 _ hpc1 ↦ ?_
  have hl : env.load 0 0 1 = BitVec.ofNat 64 b.toNat := by
    have h : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 0) 1 b.toNat := by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]
      exact w
    rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_eq_ofBytes]
    congr 3
    funext i
    rw [addr_add]
  have hn : b.toNat ≠ 0 := fun h ↦ hz (UInt8.toNat_inj.1 h)
  have hlt : b.toNat < 256 := b.toNat_lt
  have hpc1 := pc_cond (P := ¬ b.toNat = 0) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, hl, toNat_eq_iff, toNat_low, BitVec.toNat_ofNat, Width.bits]
    rw [← decide_not]
    congr 1
    apply propext
    omega)
  rw [ite_eq_left hn, show Kraken.label! ".Lcw_open_stop" = Host.addrOf (k + 5) from hp.label (j := 5) rfl] at hpc1
  exact exec_at b2 e_op2 (Env.wf_nil _) (fun _ h ↦ nomatch h) hpc1 (match_nil _)
    fun st _ hpc ↦ .done _ ⟨"abort", by decide +kernel, hpc⟩

end

#guard_axioms open64_stops

end ProverAsm.Runtime.LibcWitness
