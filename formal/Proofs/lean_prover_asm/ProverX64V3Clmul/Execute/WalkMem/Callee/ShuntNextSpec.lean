module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# `walk::<Mem>`'s `KECCAK` placed write: the contract of its iterator's `next` (x86-64)

`KECCAK`'s placed write (`execute.rs:1406`, `keccakWrite`'s `some` branch) collects the output's
cells `(0..n).map(|j| cell_at(base, j)).collect::<Result<Vec<u32>, ExecError>>()`. The handler
(`.LBB484_860`, directives 5750 to 5807) inlines the `Vec<u32>`'s growth (`malloc(16)`,
`do_reserve_and_handle`) and calls the adapter's `next`,
`GenericShunt<Map<Range<u32>, {closure#22}>, Result<Infallible, ExecError>>::next(it)`
(`shuntNextLabel`), with the iterator's 32 bytes at RDI:

| offset | field |
|---|---|
| `0` | the closure's first capture: a pointer to the program (`u64`) and the pc (`u32` at `8`) |
| `8` | its second: a pointer to `base` (`u32`) |
| `16`, `20` | the range's `start` and `end` (`u32`s) |
| `24` | the residual: a pointer to a `Result<(), ExecError>` (104 bytes, `Ok` the niche `-1`) |

`next`: `start ≥ end`, EAX `0`; else `start + 1` stored, and `base + start` below `MAX_CELLS`,
EAX `1` and EDX the cell; past it, `ExecError::new(program, pc, &OutOfMemory)` into the residual
(the fault's tag `6`), EAX `0`. A residual already an error would be dropped (`free`); the handler
calls `next` only while it is `Ok`, which the contract assumes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute (ErrConstsAt errConstRegions)
open ProverX64V3Clmul.Hints (HandedAll)
open ProverX64V3Clmul.Execute.SegWalk (u32Arg OutOk NewErrAt errBytes SitesAt SitesOff
  SitesOffStack sitesFoot)

@[expose] public section

/-- `GenericShunt<Map<Range<u32>, walk::<Mem>::{closure#22}>, Result<Infallible, ExecError>>::next`. -/
def shuntNextLabel : Label :=
  "_RNvXNtNtCskADBYZwJmSU_4core4iter8adaptersINtB2_12GenericShuntINtNtB2_3map3MapINtNtNtB6_3ops5range5RangemENCINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB1K_3MemEsk_0EINtNtB6_6result6ResultNtNtB6_7convert10InfallibleNtB1K_9ExecErrorEENtNtNtB4_6traits8iterator8Iterator4nextB1O_"

/-- **`next`'s precondition** (RDI the iterator `it`), the runtime at `σ`: the iterator's fields
(the program's pointer `env`, `base`'s pointer `bp`, `start = j`, `end = n`, the residual `res`);
the program `prog` and the pc at `env`, `base` at `bp`, the residual `Ok`; the two words `next`
writes (`start`, the residual's 104 bytes) a call's output (`OutOk`), apart; the program's sites
(`SitesOffStack`, `SitesOff`) and the strings `ExecError::new` reads (`ErrConstsAt`), as its
precondition asks; the iterator's 32 bytes, the program's pointer and the pc (12 bytes at `env`)
and `base` memory that does not wrap around, apart from the stack, the last two apart from the
iterator; `start`, which `next` writes before it calls `ExecError::new`, apart from the sites'
bytes and from the strings. -/
def ShuntNextPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (env bp res : BitVec 64)
    (prog : BitVec 64) (pc base j n : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    WordAt m.dmem (reg m .rdi) 8 env.toNat ∧ WordAt m.dmem (reg m .rdi + 8#64) 8 bp.toNat ∧
    WordAt m.dmem (reg m .rdi + 16#64) 4 j ∧ WordAt m.dmem (reg m .rdi + 20#64) 4 n ∧
    WordAt m.dmem (reg m .rdi + 24#64) 8 res.toNat ∧
    WordAt m.dmem env 8 prog.toNat ∧ WordAt m.dmem (env + 8#64) 4 pc ∧ WordAt m.dmem bp 4 base ∧
    WordAt m.dmem res 8 (2 ^ 64 - 1) ∧
    OutOk σ m S (reg m .rdi + 16#64) 4 ∧ OutOk σ m S res errBytes ∧
    Apart (reg m .rdi + 16#64) 4 res errBytes ∧
    SitesOffStack m S prog ∧ SitesOff σ m S prog ∧ ErrConstsAt σ m S ∧
    NoWrap (reg m .rdi) 32 ∧ Apart (reg m .rdi) 32 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    NoWrap env 12 ∧ Apart env 12 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    Apart (reg m .rdi) 32 env 12 ∧
    NoWrap bp 4 ∧ Apart bp 4 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ Apart (reg m .rdi) 32 bp 4 ∧
    (∀ q, sitesFoot m.dmem prog q → ¬ InRange (reg m .rdi + 16#64) 4 q) ∧
    ∀ r ∈ errConstRegions, Apart r.1 r.2 (reg m .rdi + 16#64) 4

/-- **`next`'s postcondition**: memory changed only in `start` and the residual, which the runtime
does not take; the blocks `eb` handed out and live; and either the range done (`n ≤ j`, EAX `0`,
nothing handed), or `start` one more and the cell `base + j` in range (EAX `1`, EDX the cell, the
residual `Ok`), or past `MAX_CELLS` (EAX `0`, the residual the error of the fault `OutOfMemory`,
tag `6`, at `pc`, owning `eb`). -/
def ShuntNextPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (res : BitVec 64)
    (pc base j n : Nat) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ' eb, RtPost rt S σ σ'
      (fun p ↦ InRange (reg m .rdi + 16#64) 4 p ∨ InRange res errBytes p) m m' ∧
    NotOwned σ' [(reg m .rdi + 16#64, 4), (res, errBytes)] ∧ LiveSwap σ σ' [] eb ∧
    HandedAll S σ σ' m m' eb ∧
    ((n ≤ j ∧ eb = [] ∧ u32Arg m' .rax = 0 ∧ WordAt m'.dmem (reg m .rdi + 16#64) 4 j ∧
        WordAt m'.dmem res 8 (2 ^ 64 - 1)) ∨
      (j < n ∧ base + j < 2 ^ 28 ∧ eb = [] ∧ u32Arg m' .rax = 1 ∧ u32Arg m' .rdx = base + j ∧
        WordAt m'.dmem (reg m .rdi + 16#64) 4 (j + 1) ∧ WordAt m'.dmem res 8 (2 ^ 64 - 1)) ∨
      (j < n ∧ 2 ^ 28 ≤ base + j ∧ u32Arg m' .rax = 0 ∧
        WordAt m'.dmem (reg m .rdi + 16#64) 4 (j + 1) ∧
        ∃ f, NewErrAt m'.dmem res f pc eb ∧ WordAt m'.dmem (res + 24#64) 4 6))

/-- **The contract of `next`** (`shuntNextLabel`) with `S` bytes of stack: from `ShuntNextPre`,
`ShuntNextPost`, or a stop. -/
def ShuntNextSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (env bp res prog : BitVec 64) (pc base j n : Nat),
    ProverX64V3Clmul.Runtime.SpecOrFail (Kraken.label! shuntNextLabel) (ShuntNextPre rt S σ env bp res prog pc base j n) (fun _ ↦ j < n ∧ 2 ^ 28 ≤ base + j)
      (ShuntNextPost rt S σ res pc base j n)

end

end ProverX64V3Clmul.Execute.WalkMem.Callee
