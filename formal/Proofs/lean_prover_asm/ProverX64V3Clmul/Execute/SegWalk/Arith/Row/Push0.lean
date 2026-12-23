module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Run

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the drain's end

At the drain's end (`drainedCut`) the leaf clears `nbump` (`movb $0, 265(sa)`) and tests the
row's index: a multiple of `2^14` calls `malloc` for a new chunk, any other goes to the last
chunk's header (`hdrCut`). After the clear the machine is the model's `row(t)` (`sR`, `row_eq`):
the segment's memory does not hold the rows' counts (`held_rows`).

- `sR`, `sR_eq`: the machine after `row(t)`, `rowOut`'s;
- `held_rows`: the machine held is held with other rows' counts;
- `chunkC_eval`: the leaf's test, `n % 2^14 = 0`;
- `drained_seg`: the leaf's writes: the machine on its segment as `sR`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

namespace RC

variable (r : RC)

/-- **The machine after `row(t)`**: the pending counts drained, `nbump` cleared, the table's rows
raised. -/
def sR : SegMem GPow := r.sB.row r.t

/-- `sR` is `rowOut`'s. -/
theorem sR_eq : r.sR = rowOut r.isXor r.s r.ac := by
  unfold RC.sR rowOut RC.sB RC.t tableOf; rfl

/-- `sR` is the drain's end with `nbump` cleared, but for the rows. -/
theorem sR_drained : r.sR = { r.D r.P0.size with
    seg.nbump := 0
    seg.rows := ProverAsm.Model.Segments.setAt r.sB.seg.rows r.t (r.sB.seg.rows r.t + 1) } :=
  SegMem.row_eq _ _

end RC

end

public section

/-- `n · 2^50` at 64 bits is `0` exactly when `n` is a multiple of `2^14`. -/
theorem shl50_eq_zero (n : Nat) :
    (BitVec.ofNat 64 n <<< 50 = 0#64) ↔ n % 16384 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 16384 * 2 ^ 50 from rfl, Nat.mod_mul_mod,
    Nat.mul_mod_mul_right, Nat.zero_mod]
  constructor
  · intro h
    rcases Nat.mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (by decide)
  · intro h; rw [h, Nat.zero_mul]

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The machine held, with other rows' counts**: the segment's memory does not hold them. -/
theorem held_rows (H : SegHeld σ d sa h s pg pgt ga n gh tb) (x : Nat → Nat) :
    SegHeld σ d sa h { s with seg.rows := x } pg pgt ga n gh tb :=
  H.scalars (fun _ h ↦ h) (fun _ _ _ ↦ rfl) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (let F := H.full.seg; ⟨F.used, F.parLo,
      F.counts, F.abandoned, H.full.nbump⟩)

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- The drain's end's test, the row's index `n` (below `2^64`) shifted. -/
theorem chunkC_eval {E : Env} {x : Nat} (h45 : E.vars 45 = BitVec.ofNat 64 x) :
    chunkC.eval E = decide (x % 16384 = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (E.vars 45) (BitVec.ofNat 64 50))
    (BitVec.ofNat 64 0) = _
  rw [h45]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 50#64 = 50 by decide]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  by_cases hz : x % 16384 = 0
  · rw [(shl50_eq_zero x).2 hz]; simp [hz]
  · have hne : BitVec.ofNat 64 x <<< 50 ≠ 0#64 := fun e ↦ hz ((shl50_eq_zero x).1 e)
    simp [hne, hz]

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
