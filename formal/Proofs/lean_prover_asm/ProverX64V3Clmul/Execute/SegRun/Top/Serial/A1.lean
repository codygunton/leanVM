module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.W2
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksA
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksA

/-!
# `segments::run`'s serial part (x86-64): iteration 1, what the pass knows of the model

`It1`: the walks to the mark's state `y` and to iteration 1's start `t`, the mark's stream, the ghosts that hold them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState walkEmits interpMark Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk execInterp)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim leaf_of leaf_rsp)

@[expose] public section

/-- **What iteration 1 knows of the model**: the walk from `s` stopped at the mark's state `y`, whose mark
`mk` is the stream `sm` with the entries' slice `e`; the walk from there ended at `t`; the ghosts hold
`at1`'s words (61, 62) and the streams' count (64). -/
structure It1 [Kraken.Labels] (c : Ctx) (s y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat)
    (sm : Stream) (g : Nat → BitVec 64) : Prop where
  walk1 : Walk (execInterp c.plan) .first s (.ok (true, y))
  mark : interpMark c.plan y.2.1.pc = some mk
  stream : y.2.1.streams[mk]? = some sm
  entries : t.2.1.entries = y.2.1.entries
  present : sm.entries.isSome = (e.1 != 0)
  size : ∀ a, sm.entries = some a → a.size = e.2
  ghosts : MkG y mk e g
  walk2 : Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t))
  fp : (g 61).toNat / 2 ^ 32 = t.2.1.fp
  nextFree : (g 62).toNat % 2 ^ 32 = t.2.1.nextFree
  count : (g 64).toNat = t.2.1.streams.size
  pos : 0 < t.2.1.streams.size

/-- The steps at iteration 1: the two walks' emits after `es'`. -/
def it1Es [Kraken.Labels] (c : Ctx) (s y : WalkState GPow) (mk : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) : List ProverAsm.Model.Trace.Emit :=
  es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1 ++
    walkEmits c.plan c.prog (.at y.2.1.pc mk 1) y.2.2 y.1 y.2.1

end

public section

/-- The facts of the model stay where their ghosts do. -/
theorem It1.congr [Kraken.Labels] {c : Ctx} {s y t : WalkState GPow} {mk : Nat} {e : BitVec 64 × Nat}
    {sm : Stream} {g g' : Nat → BitVec 64} (h : It1 c s y t mk e sm g)
    (hg : ∀ j ∈ [47, 51, 55, 56, 58, 61, 62, 64], g' j = g j) : It1 c s y t mk e sm g' where
  walk1 := h.walk1
  mark := h.mark
  stream := h.stream
  entries := h.entries
  present := h.present
  size := h.size
  ghosts :=
    { pc := by rw [hg 47 (by decide)]; exact h.ghosts.pc
      fp := by rw [hg 47 (by decide)]; exact h.ghosts.fp
      nextFree := by rw [hg 58 (by decide)]; exact h.ghosts.nextFree
      mark := by rw [hg 51 (by decide)]; exact h.ghosts.mark
      markLt := h.ghosts.markLt
      ents := by rw [hg 55 (by decide)]; exact h.ghosts.ents
      len := by rw [hg 56 (by decide)]; exact h.ghosts.len }
  walk2 := h.walk2
  fp := by rw [hg 61 (by decide)]; exact h.fp
  nextFree := by rw [hg 62 (by decide)]; exact h.nextFree
  count := by rw [hg 64 (by decide)]; exact h.count
  pos := h.pos

/-- A contract as one whose run may stop, at no state. -/
theorem spec_orNever [Host] {e : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec e P Q) (m : MachineData) (hm : P m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ False) ⟨m, e⟩ :=
  (h m hm).mono fun _ h' ↦ .inl h'

/-- Eight times a count below `2 ^ 61`, as `leaq (,%r,8)` computes it. -/
theorem mul8_toNat {a : BitVec 64} {n : Nat} (ha : a.toNat = n) (hn : 40 * n ≤ 2 ^ 64) :
    (BinOp.apply .mul .W64 a (BitVec.ofNat 64 8)).toNat = 8 * n := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [ha]
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
