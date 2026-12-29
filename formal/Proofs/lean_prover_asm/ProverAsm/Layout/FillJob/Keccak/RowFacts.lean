module

public import ProverAsm.Layout.FillJob.Keccak.StepsGroups
public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import ProverAsm.Layout.FillJob.Lookups

/-!
# `KECCAK`'s rows: what a row's cuts hold

`Val`: a value of row `j` (an index of a `g_at`, its word, the flag word, a placed write's word, the read limb), and
`Job.val` its word. `Vals`: a cut's ghosts as such values, by a table. `RowIn`: what every cut of row `j` holds; the
words of the trace row and of its instruction (`statL`) are as at the start.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (Krow keccakOp runRows FillCtx)
open ProverAsm.Contract.Layout.FillJobKeccak (frameSize bufOff)
open LeanVM.Semantics LeanVM.Parameters

@[expose] public section

/-- A value of a row: `g_at`'s `i`-th index (`Job.ix`) or its word, the flag word, a placed write's word, the read
limb with no lane, an output or input word, `gpow`'s length and buffer, zero. -/
inductive Val where
  | ix (i : Nat)
  | gw (i : Nat)
  | flag
  | placed (p : Nat)
  | fill
  | out (w : Nat)
  | inp (v : Nat)
  | glen
  | gptr
  | zero
  deriving DecidableEq

namespace Job

variable (J : Job)

/-- The block's row `j` in the trace. -/
def kr (j : Nat) : Krow := J.a.trace.keccak.getD (J.st + j) default

/-- Its instruction's offsets and flags. -/
def kop (j : Nat) : List Nat × KeccakFlags := keccakOp (J.a.prog.getD (J.kr j).pc default)

/-- **The row's 43 indices**, in the code's order: `pc`, `fp`, the ten offsets, `bytecode_read`, the 30 counts. -/
def ix (j i : Nat) : Nat :=
  if i = 0 then (J.kr j).pc else if i = 1 then (J.kr j).fp else if i < 12 then (J.kop j).1.getD (i - 2) 0
  else if i = 12 then (J.kr j).bytecodeRead else (J.kr j).r.getD (i - 13) 0

/-- `g_at` of the `i`-th index. -/
def gv (j i : Nat) : K := (J.a.ctx .keccak).gAt (J.ix j i)

/-- A value's word. -/
def val (j : Nat) : Val → BitVec 64
  | .ix i => BitVec.ofNat 64 (J.ix j i)
  | .gw i => kWord (J.gv j i)
  | .flag => kWord (LeanVM.Arithmetization.keccakFlagWord (J.kop j).2)
  | .placed p => ((J.kr j).placed.getD p 0).toBitVec
  | .fill => (J.kr j).fill.toBitVec
  | .out w => ((LeanVM.Protocol.Verifier.outputWords (keccakF1600 (J.inp j))).getD w 0).toBitVec
  | .inp v => ((LeanVM.Protocol.Verifier.inputWords (J.inp j) (LeanVM.Arithmetization.keccakFlagWord (J.kop j).2).lane
      ((J.kr j).placed.getD 1 0) ((J.kr j).placed.getD 2 0)).getD v 0).toBitVec
  | .glen => BitVec.ofNat 64 J.a.gpow.size
  | .gptr => BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 40) 8)
  | .zero => 0

end Job

/-- **The words of the trace row (region 23) and of its instruction (region 24)** the rows' code reads: region, offset,
length, value. -/
def statL : List (Nat × Nat × Nat × Val) :=
  [(23, 160, 4, .ix 0), (23, 164, 4, .ix 1), (23, 168, 4, .ix 12), (23, 152, 8, .fill)] ++
    ((List.range 10).map fun i => (24, 8 + 4 * i, 4, .ix (i + 2))) ++
    ((List.range 4).map fun p => (23, 8 * p, 8, .placed p)) ++
    (List.range 30).map fun q => (23, 32 + 4 * q, 4, .ix (13 + q))

/-- The words the rows' aliases read: the chunks' buffer, the chunk's, the row's `pc`. -/
def aliL : List (Nat × Nat × Nat) := [(21, 8, 8), (22, 8, 8), (23, 160, 4)]

/-- The base ghost of region `r` of a row's cut. -/
def baseG (r : Nat) : Nat := ((baseRs ++ rowRs).getD r (0, 0)).1

section
variable [Kraken.Labels] (J : Job)

/-- The bytes a claim reads but on its stack and `TABLES`' buffers. -/
abbrev Fr (p : BitVec 64) : Prop := FillReads .keccak J.y J.a p

/-- A cut's ghosts hold the values of the table `T`. -/
def Vals (j : Nat) (T : List (Nat × Val)) (g : Nat → BitVec 64) : Prop := ∀ p ∈ T, g p.1 = J.val j p.2

/-- **What the head and every cut of row `j` hold**: the common facts, the block's words, the input lanes and the
permuted states, the buffer with the rows before `j`. -/
structure RowB (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop where
  com : Common J g m
  hst : J.st < J.nR
  post : PostW J g
  lanes : J.Lanes J.n m
  outs : J.Outs J.n m
  buf : BufB m.dmem (rspOf J.m0 + BitVec.ofNat 64 bufOff) (J.bufAt shape j)
  hj : j < J.n
  row : g 50 = BitVec.ofNat 64 j

/-- **What every cut of row `j` past the head holds**: `RowB`, the row's and its instruction's words, bytes the claims
read. -/
structure RowIn (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop extends RowB J j g m where
  stat : ∀ p ∈ statL, WordAt J.m0.dmem (g (baseG p.1) + BitVec.ofNat 64 p.2.1) p.2.2.1 (J.val j p.2.2.2).toNat ∧
    ∀ u < p.2.2.1, Fr J (g (baseG p.1) + BitVec.ofNat 64 p.2.1 + BitVec.ofNat 64 u)
  ali : ∀ p ∈ aliL, ∀ u < p.2.2, Fr J (g (baseG p.1) + BitVec.ofNat 64 p.2.1 + BitVec.ofNat 64 u)
  lt : ∀ i, J.ix j i < 2 ^ 32
  len10 : (J.kop j).1.length = 10
  len30 : (J.kr j).r.size = 30

end

/-- The ghosts an edge within a row keeps. -/
def rKeep : List Nat := 17 :: keepG ++ [1006, 1007, 1040, 1043, 1117, 107, 50, 24, 25, 26, 27]

theorem statL_base : ∀ p ∈ statL, baseG p.1 ∈ rKeep ∧ p.1 < 25 ∧ p.2.2.1 ≤ 8 ∧ 0 < p.2.2.1 := by decide

theorem aliL_base : ∀ p ∈ aliL, baseG p.1 ∈ rKeep ∧ p.1 < 25 := by decide

/-- **`RowB` with its ghosts and the frame from `3592` on the same.** -/
theorem RowB.keep [Kraken.Labels] {J : Job} {j : Nat} {g g' : Nat → BitVec 64} {m m' : MachineData}
    (h : RowB J j g m) (hC : Common J g' m') (hg : ∀ x ∈ [1006, 1007, 1040, 1043, 1117, 107], g' x = g x)
    (h50 : g' 50 = g 50)
    (hs : ∀ o, o < frameSize → 3592 ≤ o →
      m'.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = m.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o)) :
    RowB J j g' m' where
  com := hC
  hst := h.hst
  post := h.post.keep hg
  lanes := lanes_keep h.lanes fun i hi => hs _ (by simp only [frameSize]; omega) (by omega)
  outs := fun jj hj i hi => by
    have h := h.outs jj hj i hi
    have : jj < 32 := hj
    rw [lanesBytes_length] at hi
    rw [add_off] at h ⊢
    rw [hs _ (by simp only [frameSize]; omega) (by omega)]
    exact h
  buf := buf_keep h.buf fun i hi => hs _
    (by have hr : runRows = 32 := rfl; simp only [bufOff, frameSize, hr] at hi ⊢; omega) (by simp only [bufOff]; omega)
  hj := h.hj
  row := h50.trans h.row

/-- **`RowIn` with the kept ghosts and the frame from `3592` on the same.** -/
theorem RowIn.keep [Kraken.Labels] {J : Job} {j : Nat} {g g' : Nat → BitVec 64} {m m' : MachineData}
    (h : RowIn J j g m) (hC : Common J g' m') (hg : ∀ x ∈ rKeep, g' x = g x)
    (hs : ∀ o, o < frameSize → 3592 ≤ o →
      m'.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = m.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o)) :
    RowIn J j g' m' where
  toRowB := h.toRowB.keep hC (fun x hx => hg x (List.mem_append_right _ (by revert x; decide))) (hg 50 (by decide)) hs
  stat := fun p hp => by rw [hg _ (statL_base p hp).1]; exact h.stat p hp
  ali := fun p hp => by rw [hg _ (aliL_base p hp).1]; exact h.ali p hp
  lt := h.lt
  len10 := h.len10
  len30 := h.len30

/-- `j < 32`. -/
theorem RowIn.lt32 [Kraken.Labels] {J : Job} {j : Nat} {g : Nat → BitVec 64} {m : MachineData}
    (h : RowIn J j g m) : j < 32 := by
  have := h.hj
  have hr : runRows = 32 := rfl
  unfold Job.n at this
  omega

end

end ProverAsm.Layout.FillJob.Keccak
