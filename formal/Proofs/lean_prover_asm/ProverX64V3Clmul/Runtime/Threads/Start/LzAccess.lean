module

public import ProverX64V3Clmul.Runtime.Threads.Start.Access
public import ProverX64V3Clmul.Runtime.Threads.Start.LSegs
import all ProverX64V3Clmul.Runtime.Threads.Start.LazyInit

/-!
# `LazyKey::lazy_init`'s single accesses (threads, a thread's start)

`lazy_init` loads std's `DTORS`' destructor word, at `DTORS + 8`, into RSI twice (5 and 14), before each
`pthread_key_create`. The word is an image word (`StartImage`), kept by the rely and read only (`ro_upto`). `fn_run`
is each load as a run on that word alone, one step to the next directive.
-/

namespace ProverAsm.Threads.Start.LazyInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

variable [Host] {k : Nat} (hp : Placed LazyKeyLazyInit.code k)
include hp

omit hp in
/-- The state at a load of the destructor: its word alone, `DTORS` 8 below it. -/
theorem match_fn {u : MachineData} : Match (envR (addrOf dtorsLabel + 8#64) 8 u) lFn u :=
  match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
    show (Kraken.label! dtorsLabel).toBitVec = addrOf dtorsLabel + 8#64 + BitVec.ofInt 64 (-8)
    rw [show BitVec.ofInt 64 (-8) = -8#64 by decide]
    show addrOf dtorsLabel = _
    bv_omega, trivial⟩

/-- **The destructor's loads** (5 and 14, the word at `DTORS + 8` into RSI): every other register kept, no byte
changed, the step at a directive of `lazy_init`. -/
theorem fn_run {j : Nat} (hj : j = 5 ∨ j = 14) {u : MachineState} (hpc : u.pc = Host.addrOf (k + j))
    (hf : Mapped u.data.dmem (addrOf dtorsLabel + 8#64) 8) (hnw : NoWrap (addrOf dtorsLabel + 8#64) 8) :
    Eventually (fun s P ↦ step1Acc (InRange (addrOf dtorsLabel + 8#64) 8) (fun _ ↦ False) Host.exe s P ∧
      LzPc s.pc) (fun st ↦ st.pc = Host.addrOf (k + (j + 1)) ∧
      reg st.data .rsi = BitVec.ofNat 64 (wordOf u.data.dmem (addrOf dtorsLabel + 8#64) 8) ∧
      (∀ r, r ≠ .rsi → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u := by
  have hw : ∃ S', run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [j + 1] j lFn =
      some [⟨[], S', .at (j + 1)⟩] ∧ S'.reg .rsi = some (.load 0 0 8) ∧
      ∀ r, r ≠ .rsi → S'.reg r = some (.reg r) := by
    rcases hj with rfl | rfl
    · exact ⟨_, dtors5, rfl, fun r h ↦ by cases r <;> first | rfl | exact absurd rfl h⟩
    · exact ⟨_, dtors14, rfl, fun r h ↦ by cases r <;> first | rfl | exact absurd rfl h⟩
  obtain ⟨S', hrun, hd, hrest⟩ := hw
  have h0 := load_envR hf (off := 0) (m := 8) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact (acc_oneOk hp hrun (envR_wf hf hnw) (envR_in (by unfold NoWrap at hnw; omega)) envR_ro hpc match_fn
    (lzOk hp) (by simp)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', (hs.regs .rsi _ hd).trans h0, fun r hr ↦ hs.regs r _ (hrest r hr), hs.df,
      fun q ↦ hso q id⟩

end

end ProverAsm.Threads.Start.LazyInit
