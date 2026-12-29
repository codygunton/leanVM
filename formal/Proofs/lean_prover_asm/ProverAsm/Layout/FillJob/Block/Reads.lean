module

public import ProverAsm.Layout.FillJob.Block.Base
public import ProverAsm.Layout.FillJob.Inv

/-!
# The fills' block closures: the bytes their cuts read

A block closure's cuts hold the context's structures as regions: the closure, the context, the trace's rows, a
row, its instruction, a `gpow` word, a cell. Each such byte must be apart from the frame and the stack and be no
outer memory (`OutB`). `FillBlockPre` gives that of the job's bytes (`FillJ`); this module shows the bytes the
cuts read are among them.

- `restrictTo d R`: `d` at the bytes `R` alone. `FillInv32` says the context (`FillCtxAt32`) holds of every memory
  that agrees with `d` on the bytes `a.reads`, so it holds of `restrictTo d a.reads` (`FillInv32.ctxAt_reads`).
  Every byte a fact about that memory states is a byte of `a.reads`, with `d`'s value (`BytesAt.of_restrictTo`,
  `UsizeAt.of_restrictTo`, `KsAt.of_restrictTo`, `WordAt.of_restrictTo`). The cut proofs take the context's
  facts from there, so the bytes they read come with their membership.
- `fillJ_of_reads`, `fillJ_of_env`, `fillJ_of_T56`: the bytes read, the environment's and `TABLES`' 56 are the
  job's.
- `inFrameB_cases`, `not_bytes_of_frame`, `FillInv32.isSome`: a frame byte is of the stack or the frame and is no job
  byte; a byte the claims read is mapped.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-! ## Memory restricted to some bytes -/

/-- `d` at the bytes `R` alone. -/
noncomputable def restrictTo (d : DataMem) (R : BitVec 64 → Prop) : DataMem := by
  classical
  exact d.filter fun p _ => decide (R p)

section
variable {d : DataMem} {R : BitVec 64 → Prop} {p a : BitVec 64}

theorem restrictTo_get? (h : R p) : (restrictTo d R).get? p = d.get? p := by
  classical
  simp only [restrictTo, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter', h, decide_true]
  cases d[p]? <;> rfl

theorem restrictTo_get?_not (h : ¬ R p) : (restrictTo d R).get? p = none := by
  classical
  simp [restrictTo, Std.ExtHashMap.getElem?_filter', h]

/-- **A byte of the restricted memory is a byte of `R`.** -/
theorem mem_of_restrictTo (h : ((restrictTo d R).get? p).isSome) : R p :=
  Classical.byContradiction fun hn => by
    rw [restrictTo_get?_not hn] at h
    cases h

theorem BytesAt.of_restrictTo {bs : List UInt8} (h : BytesAt (restrictTo d R) a bs) :
    BytesAt d a bs ∧ ∀ i < bs.length, R (a + BitVec.ofNat 64 i) := by
  have hR : ∀ i < bs.length, R (a + BitVec.ofNat 64 i) := fun i hi =>
    mem_of_restrictTo (by rw [h i hi]; rfl)
  exact ⟨fun i hi => (restrictTo_get? (hR i hi)).symm.trans (h i hi), hR⟩

theorem UsizeAt.of_restrictTo {n : Nat} (h : UsizeAt (restrictTo d R) a n) :
    UsizeAt d a n ∧ ∀ i < 8, R (a + BitVec.ofNat 64 i) := by
  obtain ⟨hb, hR⟩ := BytesAt.of_restrictTo h.2
  exact ⟨⟨h.1, hb⟩, fun i hi => hR i (by rw [length_wordBytes8]; exact hi)⟩

theorem KsAt.of_restrictTo {xs : List LeanVM.Parameters.K} (h : KsAt (restrictTo d R) a xs) :
    KsAt d a xs ∧ ∀ i < 8 * xs.length, R (a + BitVec.ofNat 64 i) := by
  obtain ⟨hb, hR⟩ := BytesAt.of_restrictTo h.2
  exact ⟨⟨h.1, hb⟩, fun i hi => hR i (by rw [length_ksBytes]; exact hi)⟩

theorem WordAt.of_restrictTo {n v : Nat} (h : WordAt (restrictTo d R) a n v) :
    WordAt d a n v ∧ ∀ i < n, R (a + BitVec.ofNat 64 i) := by
  have hR : ∀ i < n, R (a + BitVec.ofNat 64 i) := fun i hi => mem_of_restrictTo (h.1 i hi)
  exact ⟨wordAt_agree h fun i hi => (restrictTo_get? (hR i hi)).symm, hR⟩

end

/-! ## The job's bytes -/

section
variable [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {tb : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64}

/-- **The context holds of the memory restricted to the bytes `a.reads`.** -/
theorem FillInv32.ctxAt_reads (h : FillInv32 kind y a tb d) : FillCtxAt32 (restrictTo d a.reads) y.ctx kind a :=
  h.2.2.1 _ fun _ hp => restrictTo_get? hp

/-- What the claims read is mapped. -/
theorem FillInv32.isSome (h : FillInv32 kind y a tb d) (hp : FillReads kind y a p) : (d.get? p).isSome := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hm, -⟩ := h
  exact hm p hp

theorem fillReads_of_reads (hp : a.reads p) : FillReads kind y a p := .inr (.inl hp)

theorem fillReads_of_env {r : BitVec 64 × Nat} (hr : r ∈ fillEnvRegions kind y) (hp : InRange r.1 r.2 p) :
    FillReads kind y a p :=
  .inl ⟨r, List.mem_append_left _ hr, hp⟩

theorem fillReads_of_T56 (hp : InRange (addrOf gPowTablesLabel) 56 p) : FillReads kind y a p := .inr (.inr hp)

theorem fillJ_of_reads (hp : FillReads kind y a p) : FillJ kind y a p := .inr hp

end

/-! ## Against the frame and the outer memory -/

section
variable {S frameSize : Nat} {m0 : MachineData} {p : BitVec 64}

/-- **A frame byte** (from the callees' return slot) is a byte of the stack below RSP or of the frame. -/
theorem inFrameB_cases (hS8 : 8 ≤ S) (hstk : StackOk m0 S) (hnw : NoWrap (rspOf m0) frameSize)
    (h : InFrameB m0 frameSize p) : scratch m0 S p ∨ InRange (rspOf m0) frameSize p := by
  obtain ⟨hS0, hS1, -⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  unfold NoWrap at hnw
  unfold InFrameB at h
  unfold scratch
  rw [inRange_iff (by rw [hfb]; omega), hfb] at h
  by_cases hp : (rspOf m0).toNat ≤ p.toNat
  · exact .inr ((inRange_iff hnw).mpr ⟨hp, by omega⟩)
  · exact .inl ((inRange_iff (by rw [hsub]; omega)).mpr ⟨by rw [hsub]; omega, by rw [hsub]; omega⟩)

/-- **A frame byte is mapped.** -/
theorem frame_isSome (hS8 : 8 ≤ S) (hstk : StackOk m0 S) (hnw : NoWrap (rspOf m0) frameSize)
    (hmap : Mapped m0.dmem (rspOf m0) frameSize) (h : InFrameB m0 frameSize p) : (m0.dmem.get? p).isSome := by
  have hstk' := hstk
  obtain ⟨hS0, hS1, hmS⟩ := hstk
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  rcases inFrameB_cases hS8 hstk' hnw h with h1 | h1
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega) h1
    exact hmS i (by omega)
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw h1
    exact hmap i hi

end

section
variable [Kraken.Labels] {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {y : FillEnv} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {t : Nat} {m0 : MachineData} {p : BitVec 64}

/-- **A frame byte is none of the job's**, `TABLES`' buffers included. -/
theorem not_bytes_of_frame (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S)
    (hp : InFrameB m0 frameSize p) : ¬ FillBytes kind y a tb p := by
  obtain ⟨-, -, -, -, hstk, -, hnf, -, hnw, -⟩ := h
  exact hnf p ((inFrameB_cases hS8 hstk hnw hp).imp_left scratchRet_of_scratch)

/-- **A frame byte is none the claims read at a fixed place.** -/
theorem not_fillJ_of_frame (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S)
    (hp : InFrameB m0 frameSize p) : ¬ FillJ kind y a p := fun hJ => not_bytes_of_frame h hS8 hp (.inl hJ)

/-- **A byte the claims read is no outer memory.** -/
theorem not_outB_of_fillReads (hp : FillReads kind y a p) : ¬ OutB S frameSize kind y a tb m0 p := fun h => h.2.1 hp

/-- **A byte of a callee's stack is outer memory**: of the block's stack, off its frame region. -/
theorem scratch_outB (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) {Sc : Nat} {d1 : MachineData}
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hSc : Sc + 8 ≤ S) (hp : scratch d1 Sc p) :
    OutB S frameSize kind y a tb m0 p := by
  obtain ⟨-, -, -, -, hstk, -, hnf, -, hnw, -⟩ := h
  obtain ⟨h1, h2⟩ := scratch_below hrsp hSc hstk.1 hnw hp
  have hb := hnf p (.inl (scratchRet_of_scratch h1))
  exact ⟨h2, fun hr => hb (.inl (fillJ_of_reads hr)), fun ht => hb (.inr ht), fun hg => hg.2 h1⟩

end

end

end ProverAsm.Layout.FillJob.Block
