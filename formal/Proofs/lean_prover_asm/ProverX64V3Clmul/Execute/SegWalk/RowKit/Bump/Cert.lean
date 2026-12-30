module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Pend
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Own
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Entry
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Shared

/-!
# `bump(c)` under a run (x86-64): the cuts' regions

The bump's cuts are within the bytes of the run `E`: `cut0` (no region of its own: the entry, the pending count's room, the bump's end), `cut_page` (the page's slot,
read only), `cut_cell` (an own cell), `cut_over` (a bucket's cell in the overlay's block), `cut_pendS` (the pending counts' next place).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open Bump

public section

variable [Host] {E : RunCfg} {k : Nat} {r : RC} {c : Nat} {D : List (Nat × Nat × Nat)} {i : Nat} {regs : List (Reg64 × Sym)} {ws : List Write}
  {g : Nat → BitVec 64} {st : MachineState}

namespace RC

/-- **What the piece takes of the run**, from the handler's entry; `hroom`: the segment's lists have room. -/
theorem Pre.hin (P : r.Pre) (hI : HIn E r.c.toHCtx) (hr : SegMem.SameRanges r.c.s r.s) (hroom : Room E r.s 1 1) : HIn E r.ctx :=
  hI.of_segStep P.op.toPieceCore P.step hr hroom

/-- A cut without a region of its own. -/
theorem At.cut0 (hR : E.Ok) (hI : HIn E r.ctx) {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : r.At k B Q g st) (hrs : B.rs = rs0 ++ []) (h2 : 2 ∈ B.ro) :
    B.In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g := RC.cut hR hI hrs h2 hA.p.1 fun _ h ↦ nomatch h

/-- A cut with one region that the run may write. -/
theorem cut_one (hR : E.Ok) (hI : HIn E r.ctx) {B : Cut2} {j n : Nat} (hrs : B.rs = rs0 ++ [(j, n)]) (h2 : 2 ∈ B.ro) (hg : r.Gh g) {d : DataMem} (h : Has E d (g j) n) :
    B.In (E.Rd d) (E.Wr d) g := RC.cut hR hI hrs h2 hg fun q hq ↦ by rw [List.mem_singleton.1 hq]; exact h

/-- **The page's slot**, in the page table. -/
theorem At.cut_page (hR : E.Ok) (hI : HIn E r.ctx) {pidx : Sym} (hA : r.At k (pageOf D i regs ws pidx) (r.qPage c) g st) :
    (pageOf D i regs ws pidx).In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g := by
  obtain ⟨hg, -, -, -, hn, -, h21⟩ := hA.p
  refine cut_ro (more := [(21, 8)]) hR hI rfl (by show 2 ∈ [2, 3]; decide) hg fun j q hq i hi ↦ ?_
  match j with
  | 0 =>
    obtain rfl : (21, 8) = q := by simpa using hq
    refine ⟨?_, fun h ↦ absurd (by show 3 + 0 ∈ [2, 3]; decide) h⟩
    dsimp only at hi ⊢
    rw [h21, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hI.pgt _ _ (inRange_at _ (by show _ < 8 * r.c.n; omega))
  | j + 1 => simp at hq

/-- **An own cell.** -/
theorem At.cut_cell (hR : E.Ok) (hI : HIn E r.ctx) {coff : Sym} (hA : r.At k (cellOf D i regs ws coff) (r.qCell c) g st) :
    (cellOf D i regs ws coff).In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g := by
  obtain ⟨hg, -, -, hown, hn, -, -, h22⟩ := hA.p
  refine cut_one hR hI rfl (by show 2 ∈ [2]; decide) hg ?_
  rw [h22]
  exact hI.has_cell (by rw [Nat.div_lt_iff_lt_mul (by decide)] at hn; rw [Nat.mul_comm]; exact hn) hown _

/-- **The overlay's cell**, in the overlay's block. -/
theorem At.cut_over (hR : E.Ok) (hI : HIn E r.ctx) {ret : Nat} (hA : r.At k (overOf D i regs ws ret) (r.qOver c) g st) :
    (overOf D i regs ws ret).In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g := by
  obtain ⟨σc, hc, tbc, j, hS, hj, hf, -, h23⟩ := over_facts hA
  refine cut_one hR hI rfl (by show 2 ∈ [2]; decide) hA.p.1 ?_
  obtain ⟨b, hb, o, ho, he⟩ := hS.step.held.overCell_at hj hf
  rw [h23, he]
  exact (Seg.has hR hI hS hb).sub ho

/-- **The pending count's place**: the pending counts' `ptr + 8 len`. -/
theorem At.pend_slot (hA : r.At k (pendSOf D i regs ws) (r.qPendS c) g st) {ph : BitVec 64} (h39 : g 39 = ph) :
    g 24 = ph + BitVec.ofNat 64 (8 * (sC r.s c).seg.pending.size) := by
  obtain ⟨hg, -, -, -, -, h36, -⟩ := hA.p
  have hreg := regions_gh (k := k) (B := pendSOf D i regs ws) (more := [(24, 8)]) rfl hg (d := st.data)
  have hal := hA.m.aliases pendSlotS 3 0 (show List.lookup pendSlotS [(pendSlotS, 3, 0)] = some (3, 0) by simp)
  rw [Env.base_eq (by rw [hreg]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
  rw [← hal]
  show (mkAdd64 (.var 39) (mkBin .mul .W64 (.var 36) (.lit 8))).eval _ = _
  rw [eval_mkAdd64, eval_mkBin]
  show g 39 + BinOp.apply .mul .W64 (g 36) _ = _
  rw [h39, h36]
  exact congrArg _ (mul8_ofNat _)

/-- **The pending counts' next place**, in their block. -/
theorem At.cut_pendS (hR : E.Ok) (hI : HIn E r.ctx) (hA : r.At k (pendSOf D i regs ws) (r.qPendS c) g st) :
    (pendSOf D i regs ws).In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g := by
  obtain ⟨hg, -, -, -, ⟨σc, hc, tbc, hS, hlt, h39⟩, -, -⟩ := hA.p
  refine cut_one hR hI rfl (by show 2 ∈ [2]; decide) hg ?_
  rw [hA.pend_slot h39]
  exact (Seg.has hR hI hS (pend_block hlt)).sub (by dsimp only; omega)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
