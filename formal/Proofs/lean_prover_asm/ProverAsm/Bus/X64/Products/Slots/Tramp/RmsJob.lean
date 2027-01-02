module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Job
public import ProverAsm.Bus.X64.Products.Slots.RmsCode
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Rms.Spec

/-!
# `round_message_scalar`'s job

`rms_taskSpec`: the window's contract (`RmsSpec`) on the job's windows, in the trampoline's terms
(`SlotTaskSpec`): window `i` below the job's tasks starts at most at the full pairs. `rms_jobSpec`:
the trampoline (`rmsCode`) meets `RmsJobSpec` (`slot_jobSpec`), the window placed (`rms_spec`); its
windows write nothing else (`outsOk_none`).
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Gkr LeanVM.Parameters

public section

/-- Task `i` below `⌈n / R⌉` starts at most at `n`. -/
theorem mul_le_of_lt_ceil {i n R : Nat} (hR : 0 < R) (hi : i < (n + R - 1) / R) : i * R < n := by
  have := (Nat.le_div_iff_mul_le hR).mp hi
  rw [Nat.succ_mul] at this
  omega

variable [Host]

/-- **The window's contract on the job's windows.** -/
theorem rms_taskSpec {C : WConf} {S' : Nat} (h : RmsSpecW C S') {y : SlotView} (hk : y.k = 4) {R fullPairs : Nat}
    {identity : List (Nat × Nat)} {eq : SplitEq} {values : Array E} {inputs : BitVec 64 → Prop}
    (hR0 : 0 < R) (hR : R ≤ 2 ^ 10) (hsz : 24 * values.size < 2 ^ 63) (hsort : Sorted identity)
    (hlo : eq.loBits < 64) (h8 : 8 * fullPairs ≤ values.size) (hcov : EqCovers eq fullPairs)
    {Stp : MachineState → Prop} {rt : Runtime} :
    SlotTaskSpec C Stp rt S' rmsLabel y ((fullPairs + R - 1) / R)
      (fun d ↦ RmsEnvAt inputs d y.env R fullPairs identity eq values) inputs
      (fun i ↦ List.ofFn (rmsWindow R fullPairs identity eq values i)) (fun _ ↦ []) (fun _ _ ↦ True) := by
  intro i hi
  refine SpecViaW.of_spec (h R fullPairs identity eq values i inputs) (fun m ⟨hpre, hrsi, hrdx, _⟩ ↦ ?_)
    (fun m m' _ hq ↦ ?_) fun m _ q hq ↦ by rw [hk]; exact hq
  · rw [hk] at hpre
    unfold RmsPre
    rw [hrsi]
    exact ⟨hpre, hrdx, hR0, hR, Nat.le_of_lt (mul_le_of_lt_ceil hR0 hi), hsz, hsort, hlo, h8, hcov⟩
  · unfold TaskPost at hq ⊢
    rw [hk]
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, trivial⟩

/-- **`round_message_scalar`'s job** (`RmsJobSpec`): its trampoline placed at `k`, under
`__tls_get_addr`'s contract on the dispatcher's block `tb`, `WORKER_ID` at `tb + @DTPOFF`, the
window placed at `kr` (`rms_spec`, with `S'` bytes of stack, `728 ≤ S'`), `S' + 352 ≤ S`. -/
theorem rms_jobSpec {k kr : Nat} (hp : Placed RmsCode.rmsCode.code k) {rt : Runtime} {S S' dtp : Nat}
    {cell tb : BitVec 64} (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hcell : tb + addrOf dtpoff = cell) (hcellNW : cell.toNat + 8 ≤ 2 ^ 64) (hS : S' + fr 3 ≤ S)
    (hpr : Placed ProverX64V3Clmul.Bus.RoundMessageScalarClosure1.code kr) (hSr : 728 ≤ S') :
    RmsJobSpec rt S dtp cell := by
  have hrms : RmsSpecW .seq S' := ProverAsm.Bus.X64.Rms.rms_specW hpr hSr
  intro y vt R fullPairs identity eq values inputs hst hk hsort hlo h8 hR0 hR hsz hcov
  have hcl := rms_taskSpec (Stp := fun _ ↦ False) (rt := rt) (inputs := inputs) hrms hk hR0 hR hsz hsort hlo h8 hcov
  rw [← RmsCode.rmsCode_cl] at hcl
  exact slot_jobSpec (tc := RmsCode.rmsCode) hp RmsCode.rmsCode_entry htls hplt hcell hcellNW
    (by rw [RmsCode.rmsCode_m3]; exact hS) (by rw [hst, RmsCode.rmsCode_stride])
    (by rw [hk, RmsCode.rmsCode_m3]) hcl
    (outsOk_none _ _ _ _ fun _ ↦ by rw [hk]; exact List.length_ofFn)

end

#guard_axioms rms_jobSpec

end ProverAsm.Bus.X64.Products.Tramp
