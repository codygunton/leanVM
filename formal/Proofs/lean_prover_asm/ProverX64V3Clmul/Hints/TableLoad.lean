module

public import ProverX64V3Clmul.Hints.TableRun
public import ProverAsm.Runtime.AtomicLoad

/-!
# The atomic load of `TABLE`'s `Once` word as one step (x86-64)

`word_load`: the instruction `movl TABLE+656(%rip), %eax` is an atomic access to the word, and one step that reads the word's four
bytes alone, writes nothing, and leaves the word's value in EAX. The rest of `TABLE` is no premise: another thread may be building it.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- One region, the `Once` word, `656` above `TABLE`, which the code only reads. -/
def wordS : SState := { init [4] [] [] [] [(.label tableLabel, 0, -656)] with roRegions := [0] }

/-- The state after the load. -/
def wordOut : SState := (Cfg.stepAt wordLoad 0 wordS).getD wordS

end

public section

theorem word_run : Cfg.stepAt wordLoad 0 wordS = some wordOut := by decide +kernel
theorem wordOut_mem : wordOut.mem = [] := by decide +kernel
theorem wordOut_rax : wordOut.reg .rax = some (.load 0 0 4) := by decide +kernel
theorem wordOut_regs : ∀ r ∈ allRegs, r = .rax ∨ wordOut.reg r = some (.reg r) := by decide +kernel

/-- **The load of the word is an atomic access, and one step** that reads its four bytes alone. -/
theorem word_load [Host] {n : Nat} (hk : wordLoad.IsInfixAt Host.prog n) {m : MachineData} {v : Nat}
    (hw : WordAt m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 v)
    (hnw : NoWrap (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4) :
    AtomicAt Host.exe [(addrOf tableLabel + BitVec.ofNat 64 onceOff, 4)] ⟨m, Host.addrOf n⟩ ∧
      step1Acc (InRange (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4) (fun _ ↦ False) Host.exe ⟨m, Host.addrOf n⟩
        fun st ↦ WordOut n v ⟨m, Host.addrOf n⟩ st ∧ st.data.dmem = m.dmem := by
  have hp : NativeRustcX64.Placed wordLoad n := ⟨hk, fun j hj ↦ by
    obtain rfl : j = 0 := by have : j < 1 := hj; omega
    trivial⟩
  let env : Env := { Env.ofMachine m [(addrOf tableLabel + BitVec.ofNat 64 onceOff, 4)] with roRegions := [0] }
  have hwf : env.WF := Env.wf_of ⟨⟨hw.1, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env wordS m := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show addrOf tableLabel = addrOf tableLabel + BitVec.ofNat 64 onceOff + BitVec.ofInt 64 (-656)
    rw [show BitVec.ofInt 64 (-656) = 18446744073709550960#64 by decide, show onceOff = 656 from rfl]
    bv_omega
  constructor
  · obtain ⟨r, e, x, hi, hx, he⟩ : ∃ r e x, wordLoad[0]? = some (.instr (.regular .W64 .W32 (.mov (.reg r) (.regOrMem (.mem e))))) ∧
        wordS.addr e = some x ∧ x = .bin .add .W64 (.label tableLabel) (.lit 656) := ⟨_, _, _, rfl, rfl, rfl⟩
    refine atomicAt_load32 hp hi hm hx ?_
    rw [he]
    show BinOp.apply .add .W64 (addrOf tableLabel) (BitVec.ofNat 64 656) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  · have hrd : ∀ (r : Nat) (b : BitVec 64) (l : Nat), env.regions[r]? = some (b, l) → ∀ i < l,
        InRange (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 (b + BitVec.ofNat 64 i) := fun r b l hb i hi ↦ by
      match r, hb with
      | 0, hb =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact Cfg.inRange_base_add hi
      | _ + 1, hb => cases hb
    have hwr : ∀ (r : Nat) (b : BitVec 64) (l : Nat), env.regions[r]? = some (b, l) → r ∉ env.roRegions → ∀ i < l,
        (fun _ : BitVec 64 ↦ False) (b + BitVec.ofNat 64 i) :=
      fun r b l hb hr i hi ↦ by
        match r, hb with
        | 0, _ => exact hr (List.mem_singleton_self 0)
        | _ + 1, hb => cases hb
    have hs := step1In_at (Rd := InRange (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4) (Wr := fun _ ↦ False) hp hwf.toWFRo hm word_run (Env.rd_sub hrd) (Env.wr_sub hwr)
    refine step1Acc_iff.mpr (allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun s hs ↦ ?_) _ hs)
    obtain ⟨hs, hpc⟩ := hs
    refine ⟨⟨hpc, ?_, fun r hr ↦ hs.regs r _ ((wordOut_regs r (mem_allRegs r)).resolve_left hr), hs.df⟩, hs.dmem_eq hwf wordOut_mem⟩
    refine (hs.regs _ _ wordOut_rax).trans ?_
    show env.load 0 0 4 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff + BitVec.ofNat 64 0) 4) = _
    rw [BitVec.add_zero, hw.2]

end

#guard_axioms ProverX64V3Clmul.Hints.word_load

end ProverX64V3Clmul.Hints
