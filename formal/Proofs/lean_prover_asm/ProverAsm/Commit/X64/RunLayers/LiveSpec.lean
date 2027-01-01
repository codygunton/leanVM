module

public import ProverX64V3Clmul.Ntt.GatheredRun.LayersWide
public import ProverAsm.Runtime.X64.CallRule

/-!
# `run_layers` with a list of live rows: its contract

`RunLayersLive` is `RunLayersWide` for each value of `live`. With a list of live rows, only these rows are right at the
return: a sweep leaves alone each block that holds none of them. With no list, all rows are right, and the contract is
`RunLayersWide`.

- `RunLayersLivePre`: `RunLayersWidePre`, with the list as `RunLayersPre` states it. `RunLayersLivePre.of_wide`.
- `LiveRd`: the bytes that the call may read: those of `LayersRd`, and the list.
- `RunLayersLivePost`: the rows that the call must leave right (`rowsOut`).
- `RunLayersLivePre.layersGot`: a call's entry gives `RunLayersPre`'s clauses on `memcpy`'s GOT slot and the stack
  arguments (`LayersGot`), the source apart from the slot.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun (RunLayersWidePre RunLayersWidePost LayersRd layersWide LayersGot layersGot_of)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **`run_layers`' entry with a table of its own dimension `D`**, with `S` bytes of stack and any list of live rows:
`RunLayersWidePre`, with `RunLayersPre`'s clause for the list. The list is in the rows' order, its rows are in the
sub-block, and it is off the stack and apart from the buffer. -/
structure RunLayersLivePre (S D : Nat) (ev tb : BitVec 64) (a : RunLayersArgs) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  stack : StackOk m S
  tables : TablesAt m S runLayersTables
  tablesOff : ApartTables a.bufPtr (8 * a.buf.length) runLayersTables
  got : WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8
  gotOff : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ scratchRet m S q ∧ ¬ InRange a.bufPtr (8 * a.buf.length) q
  ntt : NttAt m.dmem (reg m .rdi) ev tb D
  nttOff : ∀ r ∈ nttRegions (reg m .rdi) ev tb D, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.bufPtr (8 * a.buf.length)
  rsi : reg m .rsi = a.bufPtr
  rdx : (reg m .rdx).toNat = a.buf.length
  buf : KsAt m.dmem a.bufPtr a.buf
  bufOff : OffStack m S a.bufPtr (8 * a.buf.length)
  len : a.buf.length = 2 ^ (a.N - a.outer) * a.numNtts
  pos : 0 < a.numNtts
  src : match a.src with
    | none => reg m .rcx = 0
    | some (p, xs) => reg m .rcx = p ∧ p ≠ 0 ∧ (reg m .r8).toNat = xs.length ∧ xs.length = a.buf.length ∧
        KsAt m.dmem p xs ∧ OffStack m S p (8 * xs.length) ∧ Apart p (8 * xs.length) a.bufPtr (8 * a.buf.length)
  r9 : (reg m .r9).toNat = a.N
  args : stackArg m 1 = a.numNtts ∧ stackArg m 2 = a.first ∧ stackArg m 3 = a.outer ∧ stackArg m 4 = a.sub
  live : match a.live with
    | none => stackArg m 5 = 0
    | some (p, rs) => stackArg m 5 = p.toNat ∧ p ≠ 0 ∧ stackArg m 6 = rs.length ∧
        (∀ i (h : i < rs.length), UsizeAt m.dmem (off p (8 * i)) rs[i]) ∧ rs.Pairwise (· ≤ ·) ∧
        (∀ r ∈ rs, r < 2 ^ (a.N - a.outer)) ∧ OffStack m S p (8 * rs.length) ∧
        Apart p (8 * rs.length) a.bufPtr (8 * a.buf.length)
  argsMap : Mapped m.dmem (off (rspOf m) 8) 48
  argsOff : NoWrap (rspOf m) 56 ∧ Apart (off (rspOf m) 8) 48 a.bufPtr (8 * a.buf.length)
  layers : a.outer ≤ a.first ∧ a.first ≤ a.N ∧ a.N ≤ D ∧ D ≤ 63 ∧ a.sub < 2 ^ a.outer

/-- The bytes that the call may read: those of a call with no list, and the list. -/
def LiveRd (S D : Nat) (ev tb : BitVec 64) (a : RunLayersArgs) (m : MachineData) (q : BitVec 64) : Prop :=
  LayersRd S D ev tb a m q ∨ ∃ s ∈ a.live, InRange s.1 (8 * s.2.length) q

/-- **`run_layers`' return**: the rows that it must leave right, and the bytes changed: the buffer and the stack. -/
structure RunLayersLivePost (S D : Nat) (a : RunLayersArgs) (m m' : MachineData) : Prop where
  rows : ∀ r ∈ a.rowsOut, ∀ l < a.numNtts,
    BytesAt m'.dmem (off a.bufPtr (8 * (r * a.numNtts + l))) (layersWide D a r l).toBytes
  same : SameOutside m.dmem m'.dmem fun q => InRange a.bufPtr (8 * a.buf.length) q ∨ scratch m S q
  saved : Saved m m'
  df : m'.df = false

end

/-- **`run_layers`' contract for any list of live rows**, with a table of its own dimension and `N0` bytes of stack
above the runtime's budget, within any bytes `Rd` and `Wr` that hold what it reads and writes. -/
def RunLayersLive [Host] (N0 : Nat) : Prop :=
  ∀ (D : Nat) (ev tb : BitVec 64) (a : RunLayersArgs) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (m : MachineData),
    RunLayersLivePre (rt.budget + N0) D ev tb a m → (∀ q, LiveRd (rt.budget + N0) D ev tb a m q → Rd q) →
    (∀ q, InRange a.bufPtr (8 * a.buf.length) q ∨ scratch m (rt.budget + N0) q → Wr q) →
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st => st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧ RunLayersLivePost (rt.budget + N0) D a m st.data)
      ⟨m, Kraken.label! runLayersLabel⟩

end

public section

section
variable [Kraken.Labels] {S D : Nat} {ev tb : BitVec 64} {a : RunLayersArgs} {m m' : MachineData}

/-- A call with no list. -/
theorem RunLayersLivePre.of_wide (P : RunLayersWidePre S D ev tb a m) : RunLayersLivePre S D ev tb a m := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := P.args
  refine ⟨P.df, P.align, P.stack, P.tables, P.tablesOff, P.got, P.gotOff, P.ntt, P.nttOff, P.rsi, P.rdx, P.buf,
    P.bufOff, P.len, P.pos, P.src, P.r9, ⟨a1, a2, a3, a4⟩, ?_, P.argsMap, P.argsOff, P.layers⟩
  rw [P.live]
  exact a5

/-- **A call's entry gives `LayersGot`**, the source apart from `memcpy`'s GOT slot. -/
theorem RunLayersLivePre.layersGot (P : RunLayersLivePre S D ev tb a m)
    (hgs : ∀ s ∈ a.src, ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ InRange s.1 (8 * s.2.length) q) :
    LayersGot S a m := by
  refine layersGot_of P.got P.gotOff (by rw [P.len]; exact Nat.mul_pos (Nat.two_pow_pos _) P.pos) ?_ hgs P.argsOff
  intro ⟨p, xs⟩ hs
  have h := P.src
  rw [show a.src = some (p, xs) from hs] at h
  exact h.2.2.2.1

omit [Kraken.Labels] in
/-- With no list, all rows are right. -/
theorem RunLayersLivePost.wide (h : a.live = none) (P : RunLayersLivePost S D a m m') : RunLayersWidePost S D a m m' :=
  ⟨fun r hr => P.rows r (by
    unfold RunLayersArgs.rowsOut
    rw [h]
    exact List.mem_range.mpr hr), P.same, P.saved, P.df⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Wide
