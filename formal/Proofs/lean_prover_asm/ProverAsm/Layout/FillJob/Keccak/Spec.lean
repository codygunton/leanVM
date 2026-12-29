module

public import ProverAsm.Layout.FillJob.Keccak.Start
public import ProverAsm.Layout.FillJob.Block.Cut
public import ProverAsm.Layout.FillJob.Block.Edge
public import ProverAsm.Layout.FillJob.Block.Buf
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Heavy

/-!
# `KECCAK`'s block closure meets its contract, given its cuts' steps

The cuts (`Keccak.BlockCuts`, `Keccak.RowCuts`) as a table (`node`), in an order every edge goes down (`μ`): the
gather's and the groups' cuts (`preCuts`, one cut per row and group, so each is visited once), `keccak_f`'s loop
(`cK`, `cKr`, RBX `200` times the states left), the rows' loop (`rowCuts`, row `j` ghost 50, `rowCuts`' order within
a row), the end `cE`.

`keccakBlockIn_of`: the piece meets its contract (`Contract.Layout.FillJobKeccak.KeccakBlockIn`) given cut facts
`fact` that the start meets (with the ghosts `startG`) and that are `EAt` at the end, and, for every placement and
start (`Start`), each cut's step (`StepOk`): from `node n` with its facts the machine reaches the piece's end with
`FillBlockPost`, a stop entry, or another cut of smaller measure, by steps within the block's `Rd` and `Wr`. The end
`cE` gives `FillBlockPost` at once (`e_done`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff keep regs FrameAt GotAt KeccakBlockIn)

@[expose] public section

/-! ## The table -/

/-- The cuts before `keccak_f`'s loop, in execution order: the start, the gather's (`cG 32` unreached), the groups'
(`cGr 8` unreached), `cR`. -/
def preCuts : List Cut2 := [
    c0, cM0, (cG 0), (cL 0), (cG 1), (cL 1), (cG 2), (cL 2), (cG 3), (cL 3), (cG 4), (cL 4), (cG 5), (cL 5), (cG 6),
    (cL 6), (cG 7), (cL 7), (cG 8), (cL 8), (cG 9), (cL 9), (cG 10), (cL 10), (cG 11), (cL 11), (cG 12), (cL 12),
    (cG 13), (cL 13), (cG 14), (cL 14), (cG 15), (cL 15), (cG 16), (cL 16), (cG 17), (cL 17), (cG 18), (cL 18),
    (cG 19), (cL 19), (cG 20), (cL 20), (cG 21), (cL 21), (cG 22), (cL 22), (cG 23), (cL 23), (cG 24), (cL 24),
    (cG 25), (cL 25), (cG 26), (cL 26), (cG 27), (cL 27), (cG 28), (cL 28), (cG 29), (cL 29), (cG 30), (cL 30),
    (cG 31), (cL 31), cC1, (cGr 0), (cM1 0), (cP 0), (cA 0), (cGr 1), (cM1 1), (cP 1), (cA 1), (cGr 2), (cM1 2),
    (cP 2), (cA 2), (cGr 3), (cM1 3), (cP 3), (cA 3), (cGr 4), (cM1 4), (cP 4), (cA 4), (cGr 5), (cM1 5), (cP 5),
    (cA 5), (cGr 6), (cM1 6), (cP 6), (cA 6), (cGr 7), (cM1 7), (cP 7), (cA 7), cR]

/-- A row's cuts, from its head `cW`, in an order every edge within the row goes down. -/
def rowCuts : List Cut2 := [
    cW, rO, rZ0, rT0, rM0, rG0, rZ1, rT1, rM1, rG1, rZ2, rT2, rM2, rG2, rZ3, rT3, rM3, rG3, rZ4,
    rT4, rM4, rG4, rZ5, rT5, rM5, rG5, rZ6, rT6, rM6, rG6, rZ7, rT7, rM7, rG7, rZ8, rT8, rM8,
    rG8, rZ9, rT9, rM9, rG9, rZ10, rT10, rM10, rG10, rZ11, rT11, rM11, rG11, rWin, rWi, rWo, rC2,
    rTq0, rRq0, rGq0, rTq1, rRq1, rGq1, rTq2, rRq2, rGq2, rTq3, rRq3, rGq3, rTq4, rRq4,
    rGq4, rTq5, rRq5, rGq5, rTq6, rRq6, rGq6, rTq7, rRq7, rGq7, rTq8, rRq8, rGq8, rTq9,
    rRq9, rGq9, rTq10, rRq10, rGq10, rTq11, rRq11, rGq11, rTq12, rRq12, rGq12, rTq13,
    rRq13, rGq13, rTq14, rRq14, rGq14, rTq15, rRq15, rGq15, rTq16, rRq16, rGq16, rTq17,
    rRq17, rGq17, rTq18, rRq18, rGq18, rTq19, rRq19, rGq19, rTq20, rRq20, rGq20, rTq21,
    rRq21, rGq21, rTq22, rRq22, rGq22, rTq23, rRq23, rGq23, rTq24, rRq24, rGq24, rTq25,
    rRq25, rGq25, rTq26, rRq26, rGq26, rTq27, rRq27, rGq27, rTq28, rRq28, rGq28, rTq29,
    rRq29, rGq29, rZ12, rT12, rM12, rG12, rC3, rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11,
    rS12, rS13, rS14, rS15, rS16, rS17, rS18, rS19, rS20, rS21, rS22, rS23, rS24, rS25, rS26, rS27, rS28, rS29, rS30,
    rS31, rS32, rS33]

/-- The cuts: `preCuts`, `cK`, `cKr`, `rowCuts`, then `cE`. -/
def node (n : Nat) : Cut2 :=
  if n < preCuts.length then preCuts.getD n cE else if n = preCuts.length then cK
  else if n = preCuts.length + 1 then cKr else rowCuts.getD (n - preCuts.length - 2) cE

/-- The index of the end: past the rows' cuts. -/
def nE : Nat := preCuts.length + 2 + rowCuts.length

/-- A row's measure's span, more than its cuts. -/
def rowSpan : Nat := 256

/-- The measure: down `preCuts`, then `keccak_f`'s loop (two per state left, RBX `200` times them, three at most), then
`rowSpan` per row left less the cut's place in its row, then `0` at the end. -/
def μ (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  let top := rowSpan * 33
  if n < preCuts.length then top + 10 + (preCuts.length - n)
  else if n = preCuts.length then top + 2 * min ((g 101).toNat / 200) 4
  else if n = preCuts.length + 1 then top + 2 * min ((g 101).toNat / 200) 4 - 1
  else if n < nE then rowSpan * (32 - (g 50).toNat) + rowSpan - (n - preCuts.length - 2)
  else 0

theorem preCuts_length : preCuts.length = 100 := by decide +kernel
theorem rowCuts_length : rowCuts.length = 183 := by decide +kernel
theorem node_nE {n : Nat} (h : nE ≤ n) : node n = cE := by
  unfold node nE at *
  rw [preCuts_length, rowCuts_length] at *
  simp only [show ¬ n < 100 by omega, show ¬ n = 100 by omega, show ¬ n = 101 by omega, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [rowCuts_length]; omega)]
  rfl

/-! ## The job -/

/-- The block (`Block.Blk`), with `KECCAK`'s accessors. -/
abbrev Job := Block.Blk

section
variable [Kraken.Labels] (J : Job)

/-- The block's outer memory. -/
abbrev Job.Out : BitVec 64 → Prop := Block.Blk.Out shape J

/-- The ghosts that hold the start's at every cut: the regions' bases, `ctx`'s words, the frame words the piece
keeps (`FillJobKeccak.keep`), the registers live across its end. -/
def keepG : List Nat :=
  [18, 19, 20, 21, 22, 23, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209,
    210, 211, 1003, 1039, 1041, 1080, 1081, 1082, 1083, 1119, 1120, 1121, 1122]

/-- **What every cut's facts include**: memory the start's but on the block's stack, the live slots the start's; the
direction flag clear; the start's ghosts `keepG`. -/
def Common (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  (BlockMem J.S frameSize J.m0 m.dmem ∧ ∀ o ∈ shape.keep, ∀ i < o.2,
    m.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o.1 + i)) = J.m0.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o.1 + i))) ∧
    m.df = false ∧ ∀ x ∈ keepG, g x = startG J.y J.m0 x

variable {J} in
theorem Common.com {g : Nat → BitVec 64} {m : MachineData} (h : Common J g m) : Com shape J m := ⟨h.2.1, h.1⟩

variable {J} in
theorem Common.of {g : Nat → BitVec 64} {m : MachineData} (h : Com shape J m)
    (hg : ∀ x ∈ keepG, g x = startG J.y J.m0 x) : Common J g m := ⟨h.2, h.1, hg⟩

/-- **The end**: the common facts, the registers live across it the start's (ghosts `100 + r.idx`), the block in the
buffer. -/
def EAt (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Common J g m ∧ (∀ x ∈ [103, 105, 112, 113, 114], g x = startG J.y J.m0 x) ∧
    BufB m.dmem (rspOf J.m0 + BitVec.ofNat 64 bufOff) (blockOut .keccak J.a J.t)

end

/-- The block's start: its precondition, its GOT slots, at least 8 bytes of stack. -/
structure Start [Kraken.Labels] (J : Job) : Prop where
  pre : J.Pre shape
  got : GotAt J.S J.m0
  s8 : 8 ≤ J.S
  stops : J.Stops

section
variable [Host]

/-- The heap part of the cuts: none. -/
abbrev H0 : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The piece's end: at `FillPieces.keccakTl` with `FillBlockPost`, or a stop entry. -/
abbrev Q (k : Nat) (J : Job) (st : MachineState) : Prop := Block.Done shape J k FillPieces.keccakTl st

/-- **Cut `n`'s step**, under the facts `fact`: to the end, a stop entry, or a cut of smaller measure. -/
def StepOk (fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop) (k : Nat) (J : Job) (n : Nat) : Prop :=
  ∀ g st, At2 k J.m0 8 J.Out H0 (node n) (fact J n) g st →
    Eventually (J.tr shape) (fun st' ↦ Q k J st' ∨ ∃ n' g',
      At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st' ∧ μ n' g' st'.data < μ n g st.data) st

omit [Host] in
/-- A start ghost of a frame word `o(%rsp)` is the word the start holds there. -/
theorem startG_word [Kraken.Labels] (y : FillEnv) (m0 : MachineData) {x : Nat} (hx : 1000 ≤ x) :
    startG y m0 x = BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 * (x - 1000))) 8) := by
  simp only [startG, show ¬ x < 18 by omega, hx, ↓reduceIte]

omit [Host] in
/-- The end is a cut of `KECCAK`'s shape. -/
theorem cE_cut : shape.IsCut cE = true := by decide +kernel

/-- The buffer by bytes is the buffer. -/
theorem bufB_buf {J : Job} (hJ : Start J) {m : MachineData} {buf : ProverAsm.Model.Witness.Tables.Buf 137} :
    BufB m.dmem (J.bufA shape) buf ↔ BufAt m.dmem (J.bufA shape) buf := by
  have hnw : NoWrap (rspOf J.m0) frameSize := hJ.pre.2.2.2.2.2.2.2.2.1
  refine (bufB_iff ?_).symm
  unfold NoWrap at hnw ⊢
  rw [show J.bufA shape = rspOf J.m0 + BitVec.ofNat 64 bufOff from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := bufOff) (by decide), Nat.mod_eq_of_lt (by simp only [bufOff, frameSize] at hnw ⊢; omega)]
  simp only [bufOff, frameSize] at hnw ⊢
  omega

/-- **At the end, `FillBlockPost`**. -/
theorem e_done {k : Nat} {J : Job} (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cE (EAt J) g st) : Q k J st := by
  obtain ⟨⟨⟨hmem, hkeep⟩, hdf, -⟩, hrg, hbuf⟩ := hA.p
  refine .inl ⟨hA.pc, post_of hJ.pre hJ.s8 hmem hA.kept ?_ hdf ((bufB_buf hJ).mp hbuf) hkeep fun r hr => ?_⟩
  · rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 0 8) rfl]
    show (cE.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (frame_region cE_cut hA st.data)]
    exact BitVec.sub_add_cancel _ _
  · have hreg : ∀ (r : Reg64) (x : Nat), cE.S.reg r = some (.var x) → x ∈ [103, 105, 112, 113, 114] →
        startG J.y J.m0 x = reg J.m0 r → reg st.data r = reg J.m0 r := fun r x hm hx hs =>
      (hA.m.regs r (.var x) hm).trans ((hrg x hx).trans hs)
    have hr' : r ∈ regs := hr
    simp only [regs, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact hreg .rbx 103 rfl (by decide) rfl
    · exact hreg .rbp 105 rfl (by decide) rfl
    · exact hreg .r12 112 rfl (by decide) rfl
    · exact hreg .r13 113 rfl (by decide) rfl
    · exact hreg .r14 114 rfl (by decide) rfl

/-- **`KECCAK`'s block closure meets its contract**, given cut facts `fact` that hold at the start (ghosts `startG`),
that are `EAt` at the end, and each cut's step below the end. -/
theorem keccakBlockIn_of {rt : Runtime} {S : Nat} (hS8 : 8 ≤ S)
    (fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop)
    (h0 : ∀ J : Job, Start J → fact J 0 (startG J.y J.m0) J.m0)
    (hE : ∀ J : Job, ∀ n, nE ≤ n → ∀ g m, fact J n g m → EAt J g m)
    (hsteps : ∀ k, Placed code k → ∀ J : Job, J.rt = rt → J.S = S → Start J → ∀ n < nE, StepOk fact k J n) :
    KeccakBlockIn rt S := by
  intro k hp y a tb t m0 Stp hst hpre
  let J : Job := ⟨rt, S, y, a, tb, t, m0, Stp⟩
  have hJ : Start J := ⟨⟨hpre.1.1, hpre.2⟩, hpre.1.2, hS8, hst⟩
  have hA := c0_at hJ.pre hJ.got hS8 (k := k) (H := H0) (P := fact J 0) (h0 J hJ)
  refine Cfg.spec2R (tr := J.tr shape) node (fun _ => H0) (fact J) μ (Q := Q k J) (fun n g st hA => ?_) (j := 0) hA
  by_cases hn : n < nE
  · exact hsteps k hp J rfl rfl hJ n hn g st hA
  · have hnE : nE ≤ n := Nat.le_of_not_lt hn
    rw [node_nE hnE] at hA
    exact .done _ (.inl (e_done hJ { hA with p := hE J n hnE g st.data hA.p }))

end

end

#guard_axioms keccakBlockIn_of

end ProverAsm.Layout.FillJob.Keccak
