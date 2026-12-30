module

public import ProverX64V3Clmul.Execute.ExecOnce.ContractTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Mono
public import ProverAsm.Heavy

/-!
# `segments::run`'s prologue to the loop's head: `IN_TASK`'s address at `R + 64` (x86-64)

The prologue (`SegmentsRun.b0`, directives 0 to 28; `b1`, 29 to 43) of the ingested
`segments::run` (`Bridge/ProverX64V3Clmul/Code/Execute/SegmentsRun/Part0.lean`):

- `b0`: the six pushes, `subq $2392, %rsp`, the frame's words, `lea IN_TASK@TLSLD(%rip), %rdi`
  (27), `call __tls_get_addr@PLT` (28);
- `b1`: `lea IN_TASK@DTPOFF(%rax), %rax` (29), `movq %rax, 64(%rsp)` (30), the frame's other words;
  it falls through to the loop's head, `.LSegmentsRun_1` (44).

`segRun_head` (`Serial.EntryHead`) joins them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun (code b0 b1 b0Offset b1Offset b0_in_code b1_in_code)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame mem_appendRoRegions_tls
  segRunRoRegions_of_append)

@[expose] public section

/-- `IN_TASK`'s offset in its module's block (`@DTPOFF`), as `b1` names it. -/
abbrev inTaskDtpoff : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The entry's symbolic state: region 0 the frame from `R - 8` (2456 bytes, RSP at 2448),
region 1 the plan's header (48 bytes, read-only, RSI). -/
def proS : SState := initRo [1] [2456, 48] [(.rsp, .ptr 0 2448), (.rsi, .ptr 1 0)]

/-- `b0`'s symbolic state at its `call`. -/
def proS0 : SState := ((exec b0 proS).getD (proS, .fall)).1

/-- `b1`'s symbolic state at its start: region 0 the frame from `R` (2440 bytes, RSP at 0). -/
def proB1S : SState := initRo [] [2440] [(.rsp, .ptr 0 0)]

/-- `b1`'s symbolic state at its end. -/
def proS1 : SState := ((exec b1 proB1S).getD (proB1S, .fall)).1

/-- The value `b1` stores at `64(%rsp)`: RAX plus `IN_TASK@DTPOFF`. -/
def itS : Sym := .bin .add .W64 (.reg .rax) (.label inTaskDtpoff)

theorem pro_offs : b0Offset = 0 ∧ b0.length = 29 ∧ b1Offset = 29 ∧ b1.length = 15 := by
  decide +kernel

theorem pro_exec0 : exec b0 proS = some (proS0, .call "__tls_get_addr@PLT") := by
  have h : (exec b0 proS).map (·.2) = some (.call "__tls_get_addr@PLT") := by decide +kernel
  unfold proS0
  cases e : exec b0 proS with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    obtain ⟨S, x⟩ := p
    cases h
    rfl

theorem pro_s0 : proS0.reg .rsp = some (.ptr 0 0) ∧ proS0.reg .rdi = some (.label inTaskTlsld) ∧
    ∀ w ∈ proS0.mem, w.r = 0 ∧ w.off + w.n ≤ 2456 := by
  decide +kernel

theorem pro_exec1 : exec b1 proB1S = some (proS1, .fall) := by
  have h : (exec b1 proB1S).map (·.2) = some .fall := by decide +kernel
  unfold proS1
  cases e : exec b1 proB1S with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    obtain ⟨S, x⟩ := p
    cases h
    rfl

theorem pro_s1 : proS1.reg .rsp = some (.ptr 0 0) ∧
    ∀ i < 8, findWrite 0 (64 + i) proS1.mem = some (itS, i) := by
  decide +kernel

theorem pro_infixAt_trans {α : Type} {a b c : List α} {j k : Nat} (h₁ : a.IsInfixAt b j)
    (h₂ : b.IsInfixAt c k) : a.IsInfixAt c (k + j) := by
  by_cases ha : a = []
  · subst ha
    exact List.nil_prefix
  · exact h₁.trans h₂ ha

theorem pro_sub_toNat {x : BitVec 64} {k : Nat} (h : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  omega

/-- **`__tls_get_addr`'s contract at a larger budget**, from the runtime's contracts. -/
theorem tls_of_contracts [Host] {rt : Runtime} {S0 S' off : Nat} {tbk cell : BitVec 64}
    (hc : Contracts rt S0 tbk cell off) (hS : S0 ≤ S') :
    TlsGetAddrSpec rt S' tbk ∧ PltJmp "__tls_get_addr" :=
  let h := contracts_up hc hS
  ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.tls_of_contracts
