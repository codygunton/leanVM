module

public import ProverAsm.Commit.X64.RunLayers.Driver.Spec
import ProverAsm.Heavy

/-!
# C4.03: the frozen `RunLayersSpec` from `run_layers_spec_memSpecs`

`RunLayersPre` and `RunLayersSpec` below are the frozen text of `run_layers`' contract, word for word: the definitions of
`Statement/Commit/X64.lean` at `eb503720c4` (the same on fork main `3f74ff128f`), which `drafts/wave1/C4.03.md` names
the frozen text. No file of `drafts/targets/` fixes a text for C4.03. `RunLayersPost` is unchanged on this branch, so the
frozen `RunLayersSpec` names the branch's.

This branch's `RunLayersPre` (`ProverAsm.Statement.Commit.X64.RunLayersPre`) asks four things more than the frozen one:
`memcpy`'s GOT slot (`GotAt`), the stack arguments not wrapping, the stack arguments apart from the buffer, and the C library's
fixed bytes in place, off what the function writes (`DataRule`).
`run_layers_spec_frozen` derives the frozen contract from the held end `run_layers_spec_memSpecs`, with each of these four
as a named hypothesis on every entry state that meets the frozen precondition (`hGot`, `hArgsWrap`, `hArgsApart`, `hData`), and the
held end's own premises (the placed code, the C library's memory functions and the stack) as named hypotheses too. The frozen
precondition does not name the runtime, so it says nothing of the fixed bytes: `hData` holds for a runtime `rt` without them (`Runtime.loose`),
not for one with a fixed byte, because an entry state of the frozen precondition can have another value there. The branch's contract is the
one to use.
-/

namespace ProverAsm.Commit.X64.RunLayers.Frozen

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 hiding RunLayersPre RunLayersSpec

@[expose] public section

/-- `run_layers`'s entry state, with `S` bytes of stack: the table of `standard(N)` at RDI; the buffer, a slice
of `2^(N - outer)` rows of `num_ntts` words, at RSI, RDX; the source, a slice as long, at RCX, R8 (a null
address for `None`); `N` in R9; `num_ntts`, `first_layer`, `outer_log`, `sub_idx` and the live rows (a slice
of rows of the sub-block in order, repeats allowed as `finished_rows` passes them, null for `None`) on the
stack; `outer ≤ first ≤ N ≤ 63`, `sub < 2^outer`; `twiddle`'s tables (its closures call `twiddle`); the direction
flag clear (it calls `memcpy`) and RSP `8` modulo `16` (the System V ABI's entry).
The table, the buffer, the source and the live rows are apart and off the stack; the tables apart from the
buffer. -/
def RunLayersPre [Kraken.Labels] (S : Nat) (a : RunLayersArgs) (m : MachineData) : Prop :=
  let rows := 2 ^ (a.N - a.outer)
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  StackOk m S ∧ TablesAt m S runLayersTables ∧ ApartTables a.bufPtr (8 * a.buf.length) runLayersTables ∧
  (∃ ev tb, NttAt m.dmem (reg m .rdi) ev tb a.N ∧
    (∀ r ∈ nttRegions (reg m .rdi) ev tb a.N, OffStack m S r.1 r.2) ∧
    ∀ r ∈ nttRegions (reg m .rdi) ev tb a.N, Apart r.1 r.2 a.bufPtr (8 * a.buf.length)) ∧
  reg m .rsi = a.bufPtr ∧ (reg m .rdx).toNat = a.buf.length ∧ KsAt m.dmem a.bufPtr a.buf ∧
  OffStack m S a.bufPtr (8 * a.buf.length) ∧ a.buf.length = rows * a.numNtts ∧ 0 < a.numNtts ∧
  (match a.src with
    | none => reg m .rcx = 0
    | some (p, xs) => reg m .rcx = p ∧ p ≠ 0 ∧ (reg m .r8).toNat = xs.length ∧ xs.length = a.buf.length ∧
        KsAt m.dmem p xs ∧ OffStack m S p (8 * xs.length) ∧ Apart p (8 * xs.length) a.bufPtr (8 * a.buf.length)) ∧
  (reg m .r9).toNat = a.N ∧ stackArg m 1 = a.numNtts ∧ stackArg m 2 = a.first ∧ stackArg m 3 = a.outer ∧
  stackArg m 4 = a.sub ∧
  (match a.live with
    | none => stackArg m 5 = 0
    | some (p, rs) => stackArg m 5 = p.toNat ∧ p ≠ 0 ∧ stackArg m 6 = rs.length ∧
        (∀ i (h : i < rs.length), UsizeAt m.dmem (off p (8 * i)) rs[i]) ∧ rs.Pairwise (· ≤ ·) ∧
        (∀ r ∈ rs, r < rows) ∧ OffStack m S p (8 * rs.length) ∧
        Apart p (8 * rs.length) a.bufPtr (8 * a.buf.length)) ∧
  Mapped m.dmem (off (rspOf m) 8) 48 ∧
  a.outer ≤ a.first ∧ a.first ≤ a.N ∧ a.N ≤ 63 ∧ a.sub < 2 ^ a.outer

/-- **`run_layers`'s contract.** -/
def RunLayersSpec [Host] (S : Nat) : Prop :=
  ∀ a, SpecOrStop (Kraken.label! runLayersLabel) (RunLayersPre S a) (RunLayersPost S a)

end

public section

/-- **The frozen `run_layers` contract**, from the held end `run_layers_spec_memSpecs`. The four clauses that this
branch's `RunLayersPre` adds to the frozen one are named hypotheses, on every entry state that meets the frozen
precondition: `memcpy`'s GOT slot apart from the buffer and the source (`hGot`), the stack arguments not wrapping from
the return address on (`hArgsWrap`), the stack arguments apart from the buffer (`hArgsApart`), and the C library's fixed bytes in
place and off what the function writes (`hData`, for a runtime without fixed bytes). The held end's
premises are named hypotheses too: the placed code of `run_layers`, its three closures and `twiddle` (`hp`, `hpO`,
`hpQ`, `hpL`, `hpT`), the C library's memory functions with `Sm` bytes of stack (`hM`), and the stack (`hS`). -/
theorem run_layers_spec_frozen [Host] {k kO kQ kL kT S Sm : Nat} {rt : Runtime}
    (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k)
    (hpO : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO)
    (hpQ : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ)
    (hpL : Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL)
    (hpT : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT)
    (hM : MemSpecs rt Sm) (hS : Sm + 1824 ≤ S)
    (hGot : ∀ a m, RunLayersPre S a m →
      GotAt m S ((a.bufPtr, 8 * a.buf.length) :: (a.src.map fun s ↦ (s.1, 8 * s.2.length)).toList) ["memcpy"])
    (hArgsWrap : ∀ a m, RunLayersPre S a m → NoWrap (rspOf m) (8 + (runLayersArgs m).2))
    (hArgsApart : ∀ a m, RunLayersPre S a m →
      Apart (runLayersArgs m).1 (runLayersArgs m).2 a.bufPtr (8 * a.buf.length))
    (hData : ∀ a m, RunLayersPre S a m → rt.DataOk (fun p ↦ scratchRet m S p ∨ InRange a.bufPtr (8 * a.buf.length) p) m.dmem) :
    RunLayersSpec S := by
  intro a m h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21⟩ := id h
  exact ProverAsm.Commit.X64.RunLayers.Driver.run_layers_spec_memSpecs hp hpO hpQ hpL hpT hM hS a m
    ⟨.of_data (.of d2 d1) (hData a m h), d2, d3, d4, d5, hGot a m h, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20,
      hArgsWrap a m h, hArgsApart a m h, d21⟩

end

#guard_axioms run_layers_spec_frozen

end ProverAsm.Commit.X64.RunLayers.Frozen
