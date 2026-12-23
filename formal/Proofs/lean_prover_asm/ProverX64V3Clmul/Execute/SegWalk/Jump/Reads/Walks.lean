module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [] E.i E.S
sym_walk wR1 := run code jt [9952] R1.i R1.S
sym_walk wR2 := run code jt [9959] R2.i R2.S
sym_walk wR3 := run code jt [X.i, 10047] R3.i R3.S
sym_walk wF1 := run code jt [] 9952 (F 9952 9958).S
sym_walk wF2 := run code jt [] 9959 (F 9959 9965).S
sym_walk wF3 := run code jt [] 10047 (F 10047 10053).S
sym_walk wA1 := run code jt [10053] 9958 (A 9958).S
sym_walk wA2 := run code jt [10053] 9965 (A 9965).S

@[expose] public section

/-- A call's own write: its return slot. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- A read's call: the segment and its result at `o(%rsp)` (72 bytes). -/
def climK (o : Nat) : List (Nat × Nat × Nat) := [(1, 0, 272), (0, o + 8, o + 80)]

/-- `ExecError::new`'s call: the error's 104 bytes at `192(%rsp)`. -/
def climE : List (Nat × Nat × Nat) := [(0, 200, 304)]

/-- `c`, `d` stored from the results at `2456`, `2528(%rsp)`. -/
def σc : List (Nat × Sym) := [(43, .load 0 2472 8)]
def σd : List (Nat × Sym) := [(44, .load 0 2544 8)]

/-- The first read's result's word and count stored (`24`, `64(%rsp)`). -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 32, 40), (0, 72, 76)]

/-- The second's (`160`, `112(%rsp)`). -/
def limD : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 168, 176), (0, 120, 124)]

/-- The third's (`32`, `144(%rsp)`). -/
def limF : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 152, 156)]

end

public section

/-! ## The reads -/

theorem ok_E : callOk2 [] [] [] E R1 3 wE.S0 limR (climK 2456) [] = true ∧
    (E.dirty ++ limR ++ climK 2456).all (covered [] [] E R1) = true ∧
    wE.S0.reg .rsp = some (.ptr 0 0) ∧ wE.S0.reg .rdi = some (.ptr 0 2464) ∧
    wE.S0.reg .rsi = some (.ptr 1 0) ∧ wE.S0.reg .r8 = some (.un .trunc .W32 (.var 40)) := by
  decide +kernel

theorem ok_R1 : callOk2 σc [] [] R1 R2 3 wR1.S1 limC (climK 2528) [] = true ∧
    (R1.dirty ++ limC ++ climK 2528).all (covered σc [] R1 R2) = true ∧
    wR1.S1.reg .rsp = some (.ptr 0 0) ∧ wR1.S1.reg .rdi = some (.ptr 0 2536) ∧
    wR1.S1.reg .rsi = some (.ptr 1 0) ∧ wR1.S1.reg .r8 = some (.un .trunc .W32 (.var 41)) := by
  decide +kernel

theorem ok_R2 : callOk2 σd [] [] R2 R3 3 wR2.S1 limD (climK 2600) [] = true ∧
    (R2.dirty ++ limD ++ climK 2600).all (covered σd [] R2 R3) = true ∧
    wR2.S1.reg .rsp = some (.ptr 0 0) ∧ wR2.S1.reg .rdi = some (.ptr 0 2608) ∧
    wR2.S1.reg .rsi = some (.ptr 1 0) ∧ wR2.S1.reg .r8 = some (.un .trunc .W32 (.var 42)) := by
  decide +kernel

theorem ok_R3 : edgeOk2 [] R3 X 3 wR3.S1 limF = true ∧
    (R3.dirty ++ limF).all (covered [] [] R3 X) = true := by
  decide +kernel

/-! ## A read's fault -/

theorem ok_R1F : edgeOk2 [] R1 (F 9952 9958) 3 wR1.S0 [] = true ∧
    R1.dirty.all (covered [] [] R1 (F 9952 9958)) = true := by decide +kernel

theorem ok_R2F : edgeOk2 [] R2 (F 9959 9965) 3 wR2.S0 [] = true ∧
    R2.dirty.all (covered [] [] R2 (F 9959 9965)) = true := by decide +kernel

theorem ok_R3F : edgeOk2 [] R3 (F 10047 10053) 3 wR3.S0 [] = true ∧
    R3.dirty.all (covered [] [] R3 (F 10047 10053)) = true := by decide +kernel

theorem ok_F1 : callOk2 [] [] [] (F 9952 9958) (A 9958) 3 wF1.S0 limR climE [] = true ∧
    ((F 9952 9958).dirty ++ limR ++ climE).all (covered [] [] (F 9952 9958) (A 9958)) = true ∧
    wF1.S0.reg .rsp = some (.ptr 0 0) ∧ wF1.S0.reg .rdi = some (.ptr 0 200) ∧
    wF1.S0.reg .rcx = some (.ptr 0 2464) ∧ wF1.S0.reg .rsi = some (.var 31) := by decide +kernel

theorem ok_F2 : callOk2 [] [] [] (F 9959 9965) (A 9965) 3 wF2.S0 limR climE [] = true ∧
    ((F 9959 9965).dirty ++ limR ++ climE).all (covered [] [] (F 9959 9965) (A 9965)) = true ∧
    wF2.S0.reg .rsp = some (.ptr 0 0) ∧ wF2.S0.reg .rdi = some (.ptr 0 200) ∧
    wF2.S0.reg .rcx = some (.ptr 0 2536) ∧ wF2.S0.reg .rsi = some (.var 31) := by decide +kernel

theorem ok_F3 : callOk2 [] [] [] (F 10047 10053) (A 10053) 3 wF3.S0 limR climE [] = true ∧
    ((F 10047 10053).dirty ++ limR ++ climE).all (covered [] [] (F 10047 10053) (A 10053)) =
      true ∧
    wF3.S0.reg .rsp = some (.ptr 0 0) ∧ wF3.S0.reg .rdi = some (.ptr 0 200) ∧
    wF3.S0.reg .rcx = some (.ptr 0 2608) ∧ wF3.S0.reg .rsi = some (.var 31) := by decide +kernel

theorem ok_A1 : edgeOk2 [] (A 9958) (A 10053) 3 wA1.S0 [] = true ∧
    (A 9958).dirty.all (covered [] [] (A 9958) (A 10053)) = true := by decide +kernel

theorem ok_A2 : edgeOk2 [] (A 9965) (A 10053) 3 wA2.S0 [] = true ∧
    (A 9965).dirty.all (covered [] [] (A 9965) (A 10053)) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Reads
