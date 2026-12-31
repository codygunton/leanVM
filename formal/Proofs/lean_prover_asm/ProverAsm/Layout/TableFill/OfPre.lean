module

public import ProverAsm.Contract.Layout.TableFill
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Layout.TableFill.Facts
public import ProverAsm.Layout.FillJob.Block.Reads
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Heavy

/-!
# `Table::fill`'s `Entry` from `TableFillPre`

`TableFillPre` (`Contract.Layout.BuildCallees`) is a weaker precondition of `Table::fill`. The fills' proofs start from `Entry`
(`Contract.Layout.TableFill`). This module says what the first lacks of the second.

- `FillGap c`: the fields of `Entry c` that `TableFillPre` does not give. Each is `Entry`'s own text.
- `entry_of_pre`: `TableFillPre` and `FillGap` give `Entry` (the call with no cold pool: `cold = none`).
- `Entry.gap`: `Entry` gives `FillGap`. So `FillGap` with `TableFillPre` is the same as `Entry` (it is not a stronger premise).
- `ctx_reads_of_det`, `wsl_reads_of_det`, `rows_reads_of_det`, `pad_reads_of_det`: the `reads` fields of `Entry` follow from `TableFillPre`'s clause `det`: the context
  holds of the memory restricted to `reads` (`restrictTo`), so every byte it speaks of is in `reads`.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Layout.FillJob.Block (restrictTo restrictTo_get? mem_of_restrictTo)
open ProverAsm.Bus.X64.LayoutTables (word_of_usizeAt)

public section

/-- A `usize` is determined by its bytes. -/
theorem usize_unique {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) : x = y := by
  have e := congrArg BitVec.toNat ((word_of_usizeAt hx).symm.trans (word_of_usizeAt hy))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at e

/-! ## The `reads` fields follow from `det` -/

section
variable {m : MachineData} {kind : TableKind} {a : FillArgs} {ctx rdx : BitVec 64}

/-- `det` for the memory restricted to `a.reads`. -/
theorem ctx_restrict
    (det : ∀ d : DataMem, (∀ p, a.reads p → d.get? p = m.dmem.get? p) → FillCtxAt d ctx kind a ∧ WindowsAt d rdx a.windows) :
    FillCtxAt (restrictTo m.dmem a.reads) ctx kind a ∧ WindowsAt (restrictTo m.dmem a.reads) rdx a.windows :=
  let h := det (restrictTo m.dmem a.reads) fun _ hp ↦ restrictTo_get? hp
  ⟨h.1, h.2⟩

/-- **The context's 96 bytes are bytes the arguments' `reads` name.** -/
theorem ctx_reads_of_det
    (det : ∀ d : DataMem, (∀ p, a.reads p → d.get? p = m.dmem.get? p) → FillCtxAt d ctx kind a ∧ WindowsAt d rdx a.windows) :
    ∀ i < 96, a.reads (off ctx i) :=
  fun i hi ↦ mem_of_restrictTo (R := a.reads) (ctx_mapped (ctx_restrict det).1 i hi)

/-- **The windows' slices' bytes are bytes the arguments' `reads` name.** -/
theorem wsl_reads_of_det (hl : a.windows.length = kind.nCommittedColumns)
    (det : ∀ d : DataMem, (∀ p, a.reads p → d.get? p = m.dmem.get? p) → FillCtxAt d ctx kind a ∧ WindowsAt d rdx a.windows) :
    ∀ i < 16 * kind.nCommittedColumns, a.reads (off rdx i) :=
  fun i hi ↦ mem_of_restrictTo (R := a.reads) (windows_mapped (ctx_restrict det).2 i (by rw [hl]; exact hi))

/-- **The trace's rows' count word is a byte the arguments' `reads` name.** -/
theorem rows_reads_of_det
    (det : ∀ d : DataMem, (∀ p, a.reads p → d.get? p = m.dmem.get? p) → FillCtxAt d ctx kind a ∧ WindowsAt d rdx a.windows) :
    ∀ ta : BitVec 64, UsizeAt m.dmem (off ctx 24) ta.toNat → ∀ i < 8, a.reads (off ta (traceRowsOff kind + 24 + i)) := by
  intro ta hta i hi
  obtain ⟨-, ⟨ta', h24, htr⟩, -⟩ := (ctx_restrict det).1
  have e : ta' = ta :=
    BitVec.eq_of_toNat_eq (usize_unique (ProverAsm.Layout.FillJob.Block.UsizeAt.of_restrictTo h24).1 hta)
  rw [e] at htr
  obtain ⟨-, _v, hv⟩ := rows_word htr kind
  have hR := (ProverAsm.Layout.FillJob.Block.UsizeAt.of_restrictTo hv).2 i hi
  have ea : off (off ta (traceRowsOff kind)) 24 + BitVec.ofNat 64 i = off ta (traceRowsOff kind + 24 + i) := by
    simp only [off, ProverAsm.Runtime.add_ofNat_add, Nat.add_assoc]
  rwa [ea] at hR

/-- **The padding row's bytes are bytes the arguments' `reads` name.** -/
theorem pad_reads_of_det
    (det : ∀ d : DataMem, (∀ p, a.reads p → d.get? p = m.dmem.get? p) → FillCtxAt d ctx kind a ∧ WindowsAt d rdx a.windows) :
    ∀ pp : BitVec 64, UsizeAt m.dmem (off ctx 8) pp.toNat → ∀ i < 8 * kind.padding.size, a.reads (off pp i) := by
  intro pp hpp i hi
  obtain ⟨⟨pp', ⟨-, -, h8, -⟩, hks⟩, -⟩ := (ctx_restrict det).1
  have e : pp' = pp :=
    BitVec.eq_of_toNat_eq (usize_unique (ProverAsm.Layout.FillJob.Block.UsizeAt.of_restrictTo h8).1 hpp)
  rw [e] at hks
  exact (ProverAsm.Layout.FillJob.Block.KsAt.of_restrictTo hks).2 i (by rw [Array.length_toList]; exact hi)

end

/-! ## What `TableFillPre` does not give -/

/-- **The fields of `Entry` that `TableFillPre` does not give**, for the call `c`. Each field is `Entry`'s own, with its own reason here:

- `rowsLe`, `keccakIn`: no statement of `TableFillPre` relates `a.height` to the trace or to the `KECCAK` inputs (`tables.rs`: `assert!(n_rows <= n)`);
- `built`: `TableFillPre` has `GPowTablesAt` only, and its docstring says `TABLES` may be unbuilt;
- `selfReads`: `det` says nothing of RDI (`Arith`'s code reads `(%rdi)`);
- `ctxNw`, `wslNw`, `tlsNw`: `FillCtxAt`, `WindowsAt` and `Mapped` do not say that the bytes do not wrap around;
- `rodNw`, `gbRod`: facts of the placed image (`TableFillPre` has the read-only data's bytes, off the stack and not the runtime's, but not apart from `TABLES`
  and its buffers);
- `scr`: `TableFillPre`'s `ScratchPre` is about the arguments' regions, not the stack;
- `src`, `wsUse`: that each byte read or written is `Usable` (mapped, none of the pool's: `PoolNet`, `OffRt`, off the stack), and that `IN_TASK` is among the written
  bytes. `TableFillPre` has the byte-wise facts (`reads`' clause, `RodataSafe`, `SharedApart`) but not for the windows, nor for `IN_TASK`;
- `wsNw`, `wsPw`: the same for `c.ws`, which has `IN_TASK`'s byte as a third region (`TableFillPre`'s `ws` has two). -/
structure FillGap [Kraken.Labels] (c : Call) : Prop where
  scr : ∀ q, InRegions (c.sc.regions c.T) q → ¬ scratchRet c.m0 c.S q
  tlsNw : NoWrap (addrOf inTaskTlsIndexLabel) 16
  rowsLe : fillRows c.kind c.a.trace ≤ c.a.height
  keccakIn : c.kind = .keccak → 25 * c.a.height ≤ c.a.inputs.size
  ctxNw : NoWrap c.ctx 96
  wslNw : NoWrap c.wsl (16 * c.n)
  selfReads : ∀ x, c.kind = .arith x → c.a.reads (reg c.m0 .rdi)
  rodNw : FillRodataPlaced
  built : TablesBuilt c.m0.dmem
  gbRod : ∀ q, InRegions (gPowBlocks c.m0.dmem) q → ¬ InRegions fillRodata q ∧ ¬ InRange (addrOf gPowTablesLabel) 56 q
  src : ∀ q, c.Src q → c.Usable q ∧ ¬ InRegions c.ws q
  wsUse : ∀ q, InRegions c.ws q → c.Usable q ∧ ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧
      (2 ≤ c.T → ¬ ThreadRo q)
  wsNw : ∀ r ∈ c.ws, 0 < r.2 → NoWrap r.1 r.2
  wsPw : (c.ws.filter (0 < ·.2)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- **`Entry` gives the gap**: the gap is no more than `Entry` says. -/
theorem Entry.gap [Kraken.Labels] {c : Call} (he : Entry c) : FillGap c :=
  ⟨he.scr, he.tlsNw, he.rowsLe, he.keccakIn, he.ctxNw, he.wslNw, he.selfReads, he.rodNw, he.built, he.gbRod, he.src, he.wsUse,
    he.wsNw, he.wsPw⟩

/-- **`Entry` from `TableFillPre` and the gap**, in a process with a pool (`cold = none`). -/
theorem entry_of_pre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {kind : TableKind} {a : FillArgs} {m : MachineData}
    (hpre : TableFillPre rt S σ T pool wp cell tb sc kind a m)
    (hg : FillGap ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩) :
    Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ := by
  obtain ⟨hdf, hal, hrt, hrdy, -, htlsw, hin, hslf, hrcx, hwl, hwh, hctx, hwin, hdet, hreads, -, -, htabs, hrc, hvts, hgi,
    hgt, -, -, -, -, hpanic, -, hsh⟩ := hpre
  exact {
    df := hdf
    align := hal
    rtPre := hrt
    ready := hrdy
    shared := ProverAsm.Runtime.SharedApart.of_sub hsh (by simp) (by simp)
    scr := hg.scr
    panicNw := by simpa only [ProverAsm.Runtime.panicCountAddr_eq] using hpanic.1.1
    tlsNw := hg.tlsNw
    tlsWord := htlsw
    inTask := hin
    self := hslf
    rcx := hrcx
    winLen := hwl
    winsH := hwh
    rowsLe := hg.rowsLe
    keccakIn := hg.keccakIn
    ctxAt := hctx
    winAt := hwin
    ctxNw := hg.ctxNw
    wslNw := hg.wslNw
    det := fun d hd ↦ (hdet d hd).1
    ctxReads := ctx_reads_of_det hdet
    wslReads := wsl_reads_of_det hwl hdet
    selfReads := hg.selfReads
    rowsReads := rows_reads_of_det hdet
    padReads := pad_reads_of_det hdet
    vts := hvts
    tables := fun t ht ↦ (htabs t ht).1
    rc := hrc
    gInitVt := hgi
    rodNw := hg.rodNw
    gTables := hgt
    built := hg.built
    readsGt := fun q hq ↦ by
      obtain ⟨-, -, -, -, -, -, -, h8, h9⟩ := hreads q hq
      exact ⟨h8, h9⟩
    gbRod := hg.gbRod
    src := hg.src
    wsUse := hg.wsUse
    wsNw := hg.wsNw
    wsPw := hg.wsPw }

end

#guard_axioms entry_of_pre
#guard_axioms Entry.gap

end ProverAsm.Layout.TableFill
