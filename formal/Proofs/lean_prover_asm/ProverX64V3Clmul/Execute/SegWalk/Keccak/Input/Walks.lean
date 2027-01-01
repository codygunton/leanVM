module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: the walks

- `wIn` (5683): `keccak_input(528(%rsp), inFlagsS, 192(%rsp))`, back at 5697;
- `wRes` (5697): the result's tag; `Err` to 10478, nothing written; `Ok`, the lanes copied
  (`okLim`), RBX `keccak_steps`' length, to 5749 (room) or 5746 (full);
- `wE` (10478): `{closure#20}(1936(%rsp), program, pc, 2240(%rsp), c)`, back at 10485;
- `wG` (5746): `RawVec<Lanes>::grow_one(la)`, back at 5749;
- `wP` (5749): the lanes from `528(%rsp)` to the new element, the length one more, to 5769.

Each leaf's facts are checked here (`decide +kernel`, standing rule 14).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

set_option Elab.async false

sym_walk wIn := run code jt [] 5683 cIn.S
-- The walk cut at its call.
sym_walk wInC := run code jt [5696] 5683 cIn.S
sym_walk wInK := run code jt [] 5696 wInC.S0
sym_walk wRes := run code jt [10478, 5746, 5749] 5697 cRes.S
sym_walk wE := run code jt [] 10478 cE.S
sym_walk wG := run code jt [] 5746 cG.S
sym_walk wP := run code jt [5769] 5749 cPush.S

public section

/-- `wIn`, its call by name. -/
theorem in_eq : run code jt [] 5683 cIn.S =
    some [⟨[], wIn.S0, .call SegWalk.keccakInputLabel 5697⟩] := wIn

/-- **`keccak_input`'s call**: the return address the only write; RDI `528(%rsp)`, RDX
`192(%rsp)`, RSI `inFlagsS`. -/
theorem in_leaf : writesWithin wIn.S0 [(0, 0, 8)] = true ∧ wIn.S0.reg .rsp = some (.ptr 0 0) ∧
    wIn.S0.reg .rdi = some (.ptr 0 536) ∧ wIn.S0.reg .rdx = some (.ptr 0 200) ∧
    wIn.S0.reg .rsi = some inFlagsS ∧ wIn.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

/-- **The walk cut at the call** (5696): nothing written, RSI the flags. -/
theorem in_cut : run code jt [5696] 5683 cIn.S = some [⟨[], wInC.S0, .at 5696⟩] ∧ run code jt [] 5696 wInC.S0 = some [⟨[], wIn.S0, .call SegWalk.keccakInputLabel 5697⟩] ∧
    writesWithin wInC.S0 [] = true ∧ wInC.S0.reg .rsi = some inFlagsS := by
  refine ⟨wInC, ?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

/-- **The result's walk**: `Err` to 10478; `Ok` to 5749 (room) or 5746 (full). -/
theorem res_eq : run code jt [10478, 5746, 5749] 5697 cRes.S =
    some [⟨[(errC, true)], wRes.S0, .at 10478⟩, ⟨[(roomL, true), (errC, false)], wRes.S1, .at 5749⟩,
      ⟨[(roomL, false), (errC, false)], wRes.S1, .at 5746⟩] :=
  wRes

/-- **The result's leaves**: `Err`'s nothing written; `Ok`'s the lanes (the result's `8 + 8 l`)
to `528 + 8 l` and `848 + 8 l`, the fill (the result's `208`) to `1792`, within `okLim`; RBX `keccak_steps`' length; RSP `R`;
`1328(%rsp)` still `keccak_steps`. -/
theorem res_leaves : (writesWithin wRes.S0 [] = true ∧ wRes.S0.reg .rsp = some (.ptr 0 8) ∧
      wRes.S0.reg .r15 = some (.reg .r15)) ∧
    (writesWithin wRes.S1 okLim = true ∧ wRes.S1.reg .rsp = some (.ptr 0 8) ∧
      wRes.S1.reg .r15 = some (.reg .r15) ∧
      wRes.S1.reg .rbx = some (.load 1 16 8) ∧
      (List.range 25).all (fun l ↦ (List.range 8).all fun t ↦
        decide (findWrite 0 (536 + 8 * l + t) wRes.S1.mem = some (.load 0 (544 + 8 * l) 8, t)) &&
        decide (findWrite 0 (856 + 8 * l + t) wRes.S1.mem = some (.load 0 (544 + 8 * l) 8, t))) =
        true ∧ ∀ t < 8, findWrite 0 (1800 + t) wRes.S1.mem = some (.load 0 744 8, t)) := by
  decide +kernel

/-- `wE`, its call by name. -/
theorem e_eq : run code jt [] 10478 cE.S =
    some [⟨[], wE.S0, .call SegWalk.keccakFaultLabel 10485⟩] := wE

/-- **`{closure#20}`'s call**: the return address the only write; RDI `1936(%rsp)`, RSI the
program (`88(%rsp)`), EDX the pc (`12(%rsp)`), RCX the cells (`2240(%rsp)`), R8 the `Err`'s index
(`536(%rsp)`). -/
theorem e_leaf : writesWithin wE.S0 [(0, 0, 8)] = true ∧ wE.S0.reg .rsp = some (.ptr 0 0) ∧
    wE.S0.reg .rdi = some (.ptr 0 1944) ∧ wE.S0.reg .rsi = some (.load 0 96 8) ∧
    wE.S0.reg .rdx = some (.load 0 20 4) ∧ wE.S0.reg .rcx = some (.ptr 0 2248) ∧
    wE.S0.reg .r8 = some (.load 0 544 8) ∧ wE.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

/-- `wG`, its call by name. -/
theorem g_eq : run code jt [] 5746 cG.S =
    some [⟨[], wG.S0, .call SegWalk.lanesGrowOneSym 5749⟩] := wG

/-- **`grow_one`'s call**: the return address the only write; RDI `keccak_steps`
(`1328(%rsp)`), RBX kept. -/
theorem g_leaf : writesWithin wG.S0 [(0, 0, 8)] = true ∧ wG.S0.reg .rsp = some (.ptr 0 0) ∧
    wG.S0.reg .rdi = some (.load 0 1336 8) ∧ wG.S0.reg .rbx = some (.reg .rbx) ∧
    wG.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

/-- `wP`, its one leaf. -/
theorem p_eq : run code jt [5769] 5749 cPush.S = some [⟨[], wP.S0, .at 5769⟩] := wP

/-- **The push**: RBX `+ 1` at the header's `16`, the lanes from `528(%rsp)` to the new
element, nothing else written; RSP `R`. -/
theorem p_leaf : writesWithin wP.S0 [(1, 16, 24), (2, 0, 200)] = true ∧
    wP.S0.reg .rsp = some (.ptr 0 8) ∧ wP.S0.reg .r15 = some (.reg .r15) ∧
    (List.range 8).all (fun t ↦
      decide (findWrite 1 (16 + t) wP.S0.mem = some (.bin .add .W64 (.reg .rbx) (.lit 1), t))) =
      true ∧
    (List.range 25).all (fun l ↦ (List.range 8).all fun t ↦
      decide (findWrite 2 (8 * l + t) wP.S0.mem = some (.load 0 (536 + 8 * l) 8, t))) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
