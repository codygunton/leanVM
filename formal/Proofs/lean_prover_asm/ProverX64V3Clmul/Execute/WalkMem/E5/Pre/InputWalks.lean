module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `keccak_input` and the lanes' push, the walks

From the reads done (`4151`) to the inlined `keccak_f` (`4237`):

- `wIn`: `keccak_input(464(%rsp), flags, 144(%rsp))` (`inFlagsS`), back at `4165`;
- `wInR`: its result's tag (`464(%rsp)`): `Err` to `7916`; `Ok`, the lanes copied to `464(%rsp)`,
  `752(%rsp)` and `1024(%rsp)`, RBX the `Vec<Lanes>`'s length, then `grow_one` (`4214`, the `Vec`
  full) or the push (`4217`);
- `wInE`: `{closure#20}(1680(%rsp), program, pc, 2336(%rsp), c)`, back at `7923`; `wInEr` the
  error's copy and the exit (`7658`);
- `wLg`: `RawVec<Lanes>::grow_one(la)`, back at `4217`; `wLp`: the lanes from `464(%rsp)` to the
  `Vec`'s element `len`, the length one more, on to `4237`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- `keccak_input`'s flags argument (RSI): the flags' word (`1416(%rsp)`), the placed write's tag
(`1344`) at bit `32`, its flag (`1348`) at `40`, its byte (`1296`) at `48`. -/
def inFlagsS : Sym :=
  .bin .or .W64 (.bin .shl .W64 (.load 0 1304 8) (.lit 48))
    (.bin .or .W64 (.bin .shl .W64 (.un (.zext .W8) .W32 (.load 0 1356 1)) (.lit 40))
      (.bin .add .W64 (.load 0 1424 8) (.bin .shl .W64 (.un (.zext .W8) .W32 (.load 0 1352 1)) (.lit 32))))

/-- The result's tag is `Err` (`cmpl $1, 464(%rsp)`). -/
def errC : SBool := .cmp .eq .W32 (.load 0 472 4) (.lit 1)

/-- The `Vec<Lanes>` has room: its length (`16`) is not its capacity (`0`). -/
def roomL : SBool := (SBool.cmp .eq .W64 (.load 4 16 8) (.load 4 0 8)).not

/-- The new lanes' element: the `Vec`'s pointer (its `8`) plus `200` RBX. -/
def laneElA : Sym := .bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.reg .rbx) (.lit 200))

/-- At the push (`4217`): region `5` the new element's 200 bytes. -/
def sLanePush : SState := handlerS [200] [] [] [] [(laneElA, 5, 0)]

/-- The `Ok` leaf's frame writes: the lanes at `464(%rsp)`, their copies at `752(%rsp)` and
`1024(%rsp)`, the fill at `2072(%rsp)`. -/
def inLim : List (Nat × Nat × Nat) :=
  [(0, 472, 672), (0, 760, 960), (0, 1032, 1232), (0, 2080, 2088)]

/-- `RawVec<Lanes>::grow_one`, `lean_vm_core`'s (200-byte elements aligned to `8`). -/
def lanesGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecAyj19_E8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- The `Err` exit's frame scratch: the error's copies at `848(%rsp)` and `1024(%rsp)`. -/
def inErrLim : List (Nat × Nat × Nat) := [(0, 856, 864), (0, 1032, 1136)]

end

set_option Elab.async false

sym_walk wIn := run code jt [] 4151 sNone
-- The walk cut at its call.
sym_walk wInC := run code jt [4164] 4151 sNone
sym_walk wInR := run code jt [7916, 4214, 4217] 4165 sNone
sym_walk wInE := run code jt [] 7916 sNone
sym_walk wInEr := run code jt [7658] 7923 sNone
sym_walk wLg := run code jt [] 4214 sNone
sym_walk wLp := run code jt [4237] 4217 sLanePush

/-- `wIn`, its call by name. -/
public theorem in_eq :
    run code jt [] 4151 sNone = some [⟨[], wIn.S0, .call SegWalk.keccakInputLabel 4165⟩] := wIn

/-- **The walk cut at the call** (4164): nothing written, RSI the flags. -/
public theorem in_cut : ∃ S, run code jt [4164] 4151 sNone = some [⟨[], S, .at 4164⟩] ∧ run code jt [] 4164 S = some [⟨[], wIn.S0, .call SegWalk.keccakInputLabel 4165⟩] ∧
    S.mem = [] ∧ S.reg .rsi = some inFlagsS := by
  refine ⟨_, wInC, ?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

/-- `wInE`, its call by name. -/
public theorem inE_eq :
    run code jt [] 7916 sNone = some [⟨[], wInE.S0, .call SegWalk.keccakFaultLabel 7923⟩] := wInE

/-- **`keccak_input`'s call** (`wIn`): the return address the only write; RDI `464(%rsp)`, RDX
`144(%rsp)`, RSI `inFlagsS`. -/
public theorem in_leaf : writesWithin wIn.S0 [(0, 0, 8)] = true ∧
    frameFree false [] [(0, 0, 8)] = true ∧ wIn.S0.reg .rsp = some (.ptr 0 0) ∧
    wIn.S0.reg .rdi = some (.ptr 0 472) ∧ wIn.S0.reg .rdx = some (.ptr 0 152) ∧
    wIn.S0.reg .rsi = some inFlagsS := by
  decide +kernel

/-- **The result's walk** (`wInR`): `Err` to `7916`, nothing written; `Ok` to `4217` (room) or
`4214` (full). -/
public theorem inR_eq : run code jt [7916, 4214, 4217] 4165 sNone =
    some [⟨[(errC, true)], wInR.S0, .at 7916⟩, ⟨[(roomL, true), (errC, false)], wInR.S1, .at 4217⟩,
      ⟨[(roomL, false), (errC, false)], wInR.S1, .at 4214⟩] :=
  wInR

/-- **The result's leaves**: `Err`'s nothing written, RSP `R`; `Ok`'s the lanes (from `472(%rsp)`)
to `464(%rsp)` and `752(%rsp)` (and to `1024(%rsp)`, within `inLim`), the fill (from `672(%rsp)`,
the result's `208`) to `2072(%rsp)`, RBX the `Vec<Lanes>`'s length, RAX its address, RSP `R`. -/
public theorem inR_leaves : (writesWithin wInR.S0 [] = true ∧ wInR.S0.reg .rsp = some (.ptr 0 8)) ∧
    (writesWithin wInR.S1 inLim = true ∧ frameFree false [] inLim = true ∧
      wInR.S1.reg .rsp = some (.ptr 0 8) ∧ wInR.S1.reg .rbx = some (.load 4 16 8) ∧
      wInR.S1.reg .rax = some (.ptr 4 0) ∧
      (List.range 25).all (fun l ↦ (List.range 8).all fun t ↦
        decide (findWrite 0 (472 + 8 * l + t) wInR.S1.mem = some (.load 0 (480 + 8 * l) 8, t)) &&
        decide (findWrite 0 (760 + 8 * l + t) wInR.S1.mem = some (.load 0 (480 + 8 * l) 8, t))) =
        true ∧
      (List.range 8).all (fun t ↦
        decide (findWrite 0 (2080 + t) wInR.S1.mem = some (.load 0 680 8, t))) = true) := by
  decide +kernel

/-- **`{closure#20}`'s call** (`wInE`): the return address the only write; RDI `1680(%rsp)`, RSI
the program (`40(%rsp)`), EDX the pc (`20(%rsp)`), RCX the cells (`2336(%rsp)`), R8 the `Err`'s
index (`472(%rsp)`). -/
public theorem inE_leaf : writesWithin wInE.S0 [(0, 0, 8)] = true ∧
    frameFree false [] [(0, 0, 8)] = true ∧ wInE.S0.reg .rsp = some (.ptr 0 0) ∧
    wInE.S0.reg .rdi = some (.ptr 0 1688) ∧ wInE.S0.reg .rsi = some (.load 0 48 8) ∧
    wInE.S0.reg .rdx = some (.load 0 28 4) ∧ wInE.S0.reg .rcx = some (.ptr 0 2344) ∧
    wInE.S0.reg .r8 = some (.load 0 480 8) := by
  decide +kernel

/-- **The `Err`'s exit** (`wInEr`, from `7923`): the error from `1680(%rsp)` to the result, the
error exit. -/
public theorem inEr_ok : ∃ lv, run code jt [7658] 7923 (handlerS [] [] [] [] [] [] []) = some lv ∧
    lv.all (exitLeafOk 1680 inErrLim) = true :=
  ⟨_, wInEr, by decide +kernel⟩

/-- `wLg`, its call by name. -/
public theorem lg_eq :
    run code jt [] 4214 sNone = some [⟨[], wLg.S0, .call lanesGrowOneSym 4217⟩] := wLg

/-- **`grow_one`'s call** (`wLg`): the return address the only write; RDI the `Vec<Lanes>`, RBX
kept. -/
public theorem lg_leaf : writesWithin wLg.S0 [(0, 0, 8)] = true ∧
    frameFree false [] [(0, 0, 8)] = true ∧ wLg.S0.reg .rsp = some (.ptr 0 0) ∧
    wLg.S0.reg .rdi = some (.ptr 4 0) ∧ wLg.S0.reg .rbx = some (.reg .rbx) := by
  decide +kernel

/-- `wLp`, its one leaf. -/
public theorem lp_eq : run code jt [4237] 4217 sLanePush = some [⟨[], wLp.S0, .at 4237⟩] := wLp

/-- **The push** (`wLp`): the length RBX `+ 1` at the header's `16`, the lanes from `472(%rsp)`
to the new element (region `5`), nothing else written; RSP `R`. -/
public theorem lp_leaf : writesWithin wLp.S0 [(4, 16, 24), (5, 0, 200)] = true ∧
    wLp.S0.reg .rsp = some (.ptr 0 8) ∧
    (List.range 8).all (fun t ↦
      decide (findWrite 4 (16 + t) wLp.S0.mem = some (.bin .add .W64 (.reg .rbx) (.lit 1), t))) =
      true ∧
    (List.range 25).all (fun l ↦ (List.range 8).all fun t ↦
      decide (findWrite 5 (8 * l + t) wLp.S0.mem = some (.load 0 (472 + 8 * l) 8, t))) = true := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
