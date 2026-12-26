module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public meta import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.ErrCall (afterErr exitErr)

set_option Elab.async false

sym_walk wE := run code jt [] E.i E.S
sym_walk wR1 := run code jt [9952] R1.i R1.S
sym_walk wR2 := run code jt [9959] R2.i R2.S
sym_walk wR3 := run code jt [X.i, 10047] R3.i R3.S
sym_walk wF1 := run code jt [] 9952 (ErrCall.entry 0 9952 9958).S
sym_walk wF2 := run code jt [] 9959 (ErrCall.entry 0 9959 9965).S
sym_walk wF3 := run code jt [] 10047 (ErrCall.entry 0 10047 10053).S
sym_walk wA1 := run code jt [10053] 9958 (afterErr 0 9958).S
sym_walk wA2 := run code jt [10053] 9965 (afterErr 0 9965).S

@[expose] public section

/-- A call's own write: its return slot. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- A read's call: the segment and its result at `o(%rsp)` (72 bytes). -/
def climK (o : Nat) : List (Nat × Nat × Nat) := [(1, 0, 272), (0, o + 8, o + 80)]

/-- `ExecError::new`'s call: the error's 104 bytes at `192(%rsp)`. -/
def climE : List (Nat × Nat × Nat) := [(0, 200, 304)]

/-- `c`, `d`, `f` and their counts stored from the results at `2456`, `2528`, `2600(%rsp)`. -/
def σc : List (Nat × Sym) := [(43, .load 0 2472 8), (46, .load 0 2480 4)]
def σd : List (Nat × Sym) := [(44, .load 0 2544 8), (47, .load 0 2552 4)]
def σf : List (Nat × Sym) := [(45, .load 0 2616 8), (48, .load 0 2624 4)]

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

theorem ok_R3 : edgeOk2 σf R3 X 3 wR3.S1 limF = true ∧
    (R3.dirty ++ limF).all (covered σf [] R3 X) = true := by
  decide +kernel

/-! ## A read's tag test -/

/-- The test of the result at `o(%rsp)`: not the `Ok` niche. -/
@[expose] def tagC (o : Nat) : SBool := .not (.cmp .eq .W32 (.load 0 (o + 8) 4) (.lit 18446744073709551615))

theorem ok_tag1 : run code jt [9952] R1.i R1.S = some [⟨[(tagC 2456, true)], wR1.S0, .at 9952⟩,
    ⟨[(tagC 2456, false)], wR1.S1, .call readKLabel 4850⟩] := wR1.trans rfl

theorem ok_tag2 : run code jt [9959] R2.i R2.S = some [⟨[(tagC 2528, true)], wR2.S0, .at 9959⟩,
    ⟨[(tagC 2528, false)], wR2.S1, .call readKLabel 4862⟩] := wR2.trans rfl

theorem ok_tag3 : run code jt [X.i, 10047] R3.i R3.S =
    some [⟨[(tagC 2600, true)], wR3.S0, .at 10047⟩, ⟨[(tagC 2600, false)], wR3.S1, .at X.i⟩] :=
  wR3.trans rfl

/-! ## A read's fault -/

theorem ok_R1F : edgeOk2 [] R1 (F 9952) 3 wR1.S0 [] = true ∧
    R1.dirty.all (covered [] [] R1 (F 9952)) = true := by decide +kernel
theorem ok_R2F : edgeOk2 [] R2 (F 9959) 3 wR2.S0 [] = true ∧
    R2.dirty.all (covered [] [] R2 (F 9959)) = true := by decide +kernel
theorem ok_R3F : edgeOk2 [] R3 (F 10047) 3 wR3.S0 [] = true ∧
    R3.dirty.all (covered [] [] R3 (F 10047)) = true := by decide +kernel

/-- The call of `ExecError::new` from a fault's entry `i`, the result at `o(%rsp)`. -/
theorem ok_F1 : ErrCall.CallOk 0 9952 9958 2456 wF1.S0 := by
  constructor <;> decide +kernel
theorem ok_F2 : ErrCall.CallOk 0 9959 9965 2528 wF2.S0 := by
  constructor <;> decide +kernel
theorem ok_F3 : ErrCall.CallOk 0 10047 10053 2600 wF3.S0 := by
  constructor <;> decide +kernel

theorem ok_A1 : edgeOk2 [] (afterErr 0 9958) (exitErr 0 10053) 1 wA1.S0 [] = true ∧
    (afterErr 0 9958).dirty.all (covered [] [] (afterErr 0 9958) (exitErr 0 10053)) = true ∧
    wA1.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_A2 : edgeOk2 [] (afterErr 0 9965) (exitErr 0 10053) 1 wA2.S0 [] = true ∧
    (afterErr 0 9965).dirty.all (covered [] [] (afterErr 0 9965) (exitErr 0 10053)) = true ∧
    wA2.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The fault's exits: after 9958, 9965 a walk to 10053; after 10047's call, 10053 itself. -/
theorem exit1 : ErrCall.ExitOk 0 9958 10053 := .inr ⟨_, _, _, wA1, ok_A1⟩
theorem exit2 : ErrCall.ExitOk 0 9965 10053 := .inr ⟨_, _, _, wA2, ok_A2⟩
theorem exit3 : ErrCall.ExitOk 0 10053 10053 := .inl rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Reads
