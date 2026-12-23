module

public import ProverAsm.Layout.Jobs.MemoryImage.Cols
import ProverAsm.Heavy

/-!
# The memory image's trampoline meets the pool's contract

`memoryImage_spec`: the memory image's closure (`build::{closure#5}::{closure#2}`), placed at `k`, with `S`
bytes of stack of which `memcpy` gets `S'` (`S' + 480 ≤ S`, the closure's frame), meets
`MemoryImageJobSpec`: on every claim of the job it writes block `t`'s cells' values to the four
columns, `t` in the claim (`wordsEff`), and returns, or it stops (a failed bound check).

The run, from the steps of `Head`, `Cells` and `Cols`: a line's cells (`cells_run`), its copies
(`cols_run`), the line (`line_run`), the block's lines (`lines_run`), the claim's blocks
(`blocks_run`), the claim (`claim_run`).
-/

namespace ProverAsm.Layout.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A line's cells** from cell `j`'s load: after the last, cell `7`'s check. -/
theorem cells_run (hp : Placed code k) (hx : Ok x) {t L : Nat} : ∀ n j, j + n = 7 → ∀ {g : Nat → BitVec 64}
    {st : MachineState}, At2 k x.m0 480 x.Out NoH (cL j) (PL x t L j) g st →
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 480 x.Out NoH (cM 7) (PM x t L 7) g' st') ∨ AtStop st') st
  | 0, j, hj, _, _, hA => by
    obtain rfl : j = 7 := by omega
    exact l_step hp hx (by decide) hA
  | n + 1, j, hj, _, _, hA =>
    (l_step hp hx (by omega) hA).bind fun _ h ↦ h.elim
      (fun ⟨_, hM⟩ ↦ (m_step hp hx (by omega) hM).bind fun _ h ↦ h.elim
        (fun ⟨_, hL⟩ ↦ cells_run hp hx n (j + 1) (by omega) hL) (fun hs ↦ .done _ (.inr hs)))
      (fun hs ↦ .done _ (.inr hs))

/-- **A line's copies** from column `c`'s first copy: after the last, `cR2 3`. -/
theorem cols_run (hp : Placed code k) (hx : Ok x) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024 ≤ x.cells)
    (hspec : MemcpySpec x.S') {t L : Nat} : ∀ n c, c + n = 3 → ∀ {g : Nat → BitVec 64} {st : MachineState},
    At2 k x.m0 480 x.Out NoH (cR1 c) (PR1 x t L c) g st →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cR2 3) (PR2 x t L 3) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro c hc g st hA
    obtain rfl : c = 3 := by omega
    refine (r1_step hp hx hcs (by decide) hA).bind fun _ h ↦ ?_
    rcases h with ⟨_, hT⟩ | ⟨_, hN⟩
    · exact t_step hp hx hS' hcs hspec (by decide) hT
    · exact (n_step hp hx hcs (by decide) hN).bind fun _ ⟨_, hT⟩ ↦ t_step hp hx hS' hcs hspec (by decide) hT
  | succ n ih =>
    intro c hc g st hA
    have hc4 : c < 4 := by omega
    have tail : ∀ {g' : Nat → BitVec 64} {st' : MachineState}, At2 k x.m0 480 x.Out NoH (cT c) (PT x t L c) g' st' →
        Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cR2 3) (PR2 x t L 3) g' st') st' :=
      fun hT ↦ (t_step hp hx hS' hcs hspec hc4 hT).bind fun _ ⟨_, hR2⟩ ↦
        (r2_step hp hx hS' hcs hspec (by omega) hR2).bind fun _ ⟨_, hR1⟩ ↦ ih (c + 1) (by omega) hR1
    refine (r1_step hp hx hcs hc4 hA).bind fun _ h ↦ ?_
    rcases h with ⟨_, hT⟩ | ⟨_, hN⟩
    · exact tail hT
    · exact (n_step hp hx hcs hc4 hN).bind fun _ ⟨_, hT⟩ ↦ tail hT

/-- **Line `L` of block `t`**: its cells and copies, then the next line's head, or the block's end. -/
theorem line_run (hp : Placed code k) (hx : Ok x) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024 ≤ x.cells)
    (hspec : MemcpySpec x.S') {t L : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 480 x.Out NoH cLH (PLH x t L) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ((L + 1 < 128 ∧ ∃ g', At2 k x.m0 480 x.Out NoH cLH (PLH x t (L + 1)) g' st') ∨
      (L + 1 = 128 ∧ ∃ g', At2 k x.m0 480 x.Out NoH c38 (P38 x t) g' st')) ∨ AtStop st') st :=
  (lh_step hp hx hA).bind fun _ h ↦ h.elim
    (fun ⟨_, hL⟩ ↦ (cells_run hp hx 7 0 rfl hL).bind fun _ h ↦ h.elim
      (fun ⟨_, hM⟩ ↦ (m7_step hp hx hS' hcs hspec hM).bind fun _ ⟨_, hR1⟩ ↦
        (cols_run hp hx hS' hcs hspec 3 0 rfl hR1).bind fun _ ⟨_, hR2⟩ ↦
          (r23_step hp hx hR2).mono fun _ h ↦ .inl h)
      (fun hs ↦ .done _ (.inr hs)))
    (fun hs ↦ .done _ (.inr hs))

/-- **Block `t`'s lines** from line `L`'s head: the block's end. -/
theorem lines_run (hp : Placed code k) (hx : Ok x) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024 ≤ x.cells)
    (hspec : MemcpySpec x.S') {t : Nat} : ∀ n L, L + n = 127 → ∀ {g : Nat → BitVec 64} {st : MachineState},
    At2 k x.m0 480 x.Out NoH cLH (PLH x t L) g st →
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 480 x.Out NoH c38 (P38 x t) g' st') ∨ AtStop st') st := by
  intro n
  induction n with
  | zero =>
    intro L hL g st hA
    refine (line_run hp hx hS' hcs hspec hA).mono fun _ h ↦ ?_
    rcases h with (⟨h1, -⟩ | ⟨-, h38⟩) | hs
    · omega
    · exact .inl h38
    · exact .inr hs
  | succ n ih =>
    intro L hL g st hA
    refine (line_run hp hx hS' hcs hspec hA).bind fun _ h ↦ ?_
    rcases h with (⟨-, _, hLH⟩ | ⟨h1, -⟩) | hs
    · exact ih (L + 1) (by omega) hLH
    · omega
    · exact .done _ (.inr hs)

/-- **The claim's blocks** from block `t`'s head: the epilogue. -/
theorem blocks_run (hp : Placed code k) (hx : Ok x) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024 ≤ x.cells)
    (hspec : MemcpySpec x.S') : ∀ n t, t + n + 1 = x.cl.stop → ∀ {g : Nat → BitVec 64} {st : MachineState},
    At2 k x.m0 480 x.Out NoH c50 (P50 x t) g st →
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 480 x.Out NoH c519 (P519 x) g' st') ∨ AtStop st') st := by
  intro n
  induction n with
  | zero =>
    intro t ht g st hA
    refine (head_step hp hx hcs hA).bind fun _ ⟨_, hLH⟩ ↦ (lines_run hp hx hS' hcs hspec 127 0 rfl hLH).bind
      fun _ h ↦ h.elim (fun ⟨_, h38⟩ ↦ (end_step hp hx hcs h38).mono fun _ h ↦ ?_) fun hs ↦ .done _ (.inr hs)
    rcases h with ⟨_, h50⟩ | h519
    · have := h50.p.1.hi; omega
    · exact .inl h519
  | succ n ih =>
    intro t ht g st hA
    refine (head_step hp hx hcs hA).bind fun _ ⟨_, hLH⟩ ↦ (lines_run hp hx hS' hcs hspec 127 0 rfl hLH).bind
      fun _ h ↦ h.elim (fun ⟨_, h38⟩ ↦ (end_step hp hx hcs h38).bind fun _ h ↦ ?_) fun hs ↦ .done _ (.inr hs)
    rcases h with ⟨_, h50⟩ | ⟨_, h519⟩
    · exact ih (t + 1) (by omega) h50
    · exact .done _ (.inl ⟨_, h519⟩)

/-- **A claim** `[start, stop)`, nonempty: the closure returns with the claim's blocks written, memory changed
only on the claim's stack and in the columns, or it stops. -/
theorem claim_run (hp : Placed code k) (hx : Ok x) (hS' : x.S' + 480 ≤ x.S) (hcs : x.cl.stop * 1024 ≤ x.cells)
    (hspec : MemcpySpec x.S') (hc : x.cl.start < x.cl.stop) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
      Saved x.m0 st.data ∧ x.MemAt (fun _ ↦ lineOff x.cl.stop 0) st.data.dmem ∧ st.data.df = false) ∨ AtStop st)
      ⟨x.m0, Kraken.label! memoryImageTrampoline⟩ :=
  (entry_step hp hx hc hcs).bind fun _ ⟨_, h50⟩ ↦
    (blocks_run hp hx hS' hcs hspec (x.cl.stop - x.cl.start - 1) x.cl.start (by omega) h50).bind fun _ h ↦ h.elim
      (fun ⟨_, h519⟩ ↦ (exit_step hp hx h519).mono fun _ h ↦ .inl h) (fun hs ↦ .done _ (.inr hs))

end

/-! ## The claim's effect -/

section
variable [Kraken.Labels] {x : Ctx}

/-- **The columns at the claim's end are its effect**: memory changed only on the claim's stack and in the
columns, the columns the image's on the claim's blocks, is `wordsEff`'s off the claim's stack. -/
theorem Ok.eff (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {d : DataMem}
    (hmem : x.MemAt (fun _ ↦ lineOff x.cl.stop 0) d) {p : BitVec 64} (hp : ¬ scratch x.m0 x.S p) :
    d.get? p = (wordsEff x.y.cols 1024 x.cells (memVal x.mem x.gpow) x.cl x.m0.dmem).get? p := by
  have hnw : ∀ c ∈ x.y.cols, NoWrap c (8 * x.cells) := fun c hc ↦ (hx.colsOut.1 c hc).2
  have hlen := hx.ncols
  have hmin : min (x.cl.stop * 1024) x.cells = x.cl.stop * 1024 := Nat.min_eq_left hcs
  by_cases hin : InColumns x.y.cols x.cells p
  · obtain ⟨cc, hcc, hr⟩ := hin
    obtain ⟨kk, hk, rfl⟩ := List.getElem_of_mem hcc
    have hk4 : kk < 4 := by omega
    have hcol : x.col kk = x.y.cols[kk] := getD_eq hk
    set o := (p - x.col kk).toNat with ho
    have hr' : o < 8 * x.cells := by rw [ho, hcol]; exact hr
    have hpo : p = x.col kk + BitVec.ofNat 64 o := by
      rw [ho, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hco : colOff x.y.cols kk p = o := rfl
    rw [hpo, hmem.2 kk hk4 o hr', ← hpo]
    by_cases hb : 8192 * x.cl.start ≤ o ∧ o < lineOff x.cl.stop 0
    · rw [ite_eq_left hb, get?_wordsEff_of hnw hx.colsOut.2.1 x.cl x.m0.dmem (k := kk)
        ⟨hk, by rw [hco]; omega, by rw [hco, hmin]; simp only [lineOff] at hb; omega⟩]
      simp only [wordsByte, hco, Ctx.colByte]
    · have hnot : ∀ k', ¬ InWordsOf x.y.cols (x.cl.start * 1024) (min (x.cl.stop * 1024) x.cells) k' p := by
        rintro k' ⟨hk', h1, h2⟩
        apply hb
        have hk'' : colOff x.y.cols k' p < 8 * x.cells := by
          rw [hmin] at h2; have := Nat.mul_le_mul_left 8 hcs; omega
        have := col_unique hnw hx.colsOut.2.1 hk' hk hk'' (by rw [hco]; exact hr')
        subst this
        rw [hco] at h1 h2
        rw [hmin] at h2
        simp only [lineOff]
        omega
      rw [ite_eq_right hb, get?_wordsEff_not hnw x.cl x.m0.dmem hnot]
  · rw [hmem.1 p fun h ↦ h.elim hp hin, get?_wordsEff_not hnw x.cl x.m0.dmem fun k' h ↦ hin
      ⟨_, getD_mem h.1, h.inRange (Nat.min_le_right _ _)⟩]

end

/-! ## The contract -/

/-- **The memory image's trampoline meets the pool's contract**: placed at `k`, with a stack of `S` bytes of
which `memcpy` gets `S'` below the closure's 480 (`S' + 480 ≤ S`), on every claim of the job its effect is
the claim's blocks of the four columns, the cells' values (`wordsEff`), or it stops (a failed bound check). It
needs no readiness of the claims and keeps no heap; it writes only the columns and its stack, off the
runtime's state (`OffRt`), so the runtime's state and the workers' scratches stay as they were. -/
theorem memoryImage_spec [Host] {k : Nat} (hp : Placed code k) {S S' : Nat} (hS : S' + 480 ≤ S)
    (hmc : MemcpySpec S') (rt : Runtime) (off : Nat) (cell : BitVec 64) : MemoryImageJobSpec rt S off cell := by
  intro T tbs y vt mem gpow cells Ready c ⟨hc, hcn, _⟩ σ lines m
    ⟨⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩, _, hrt, htls, hoff⟩
  let x : Ctx := ⟨m, rt, S, S', T, tbs, off, σ, lines, y, vt, cell, mem, gpow, cells, c⟩
  have hx : Ok x := ⟨hrdi, hrsi, hrdx, hst, hJ, hinv, hdf, hrt, htls, hoff, by show 480 ≤ S; omega⟩
  have hcs : x.cl.stop * 1024 ≤ x.cells := (Nat.le_div_iff_mul_le (by decide)).mp (show c.stop ≤ cells / 1024 from hcn)
  rw [show (memoryImageJob y.data vt cells).entry = Kraken.label! memoryImageTrampoline from rfl]
  refine (claim_run hp hx (by show S' + 480 ≤ S; omega) hcs hmc hc).mono fun st h ↦ ?_
  rcases h with ⟨hpc, hsp, hsv, hmem, hdf'⟩ | h
  · refine .inl ⟨hpc, hsp, σ, lines, ⟨⟨_, rfl, fun p hp ↦ hx.eff hcs hmem fun h ↦ hp (.inl h)⟩, hsv,
      hdf'⟩, ?_, fun _ h ↦ (nomatch h)⟩
    exact ProverX64V3Clmul.Runtime.rtStep_of_offRt hrt htls hsv.2 hmem.1 fun p h ↦ hoff p (h.elim
      (fun h ↦ .inr (by
        change InRange (rspOf m - BitVec.ofNat 64 S) S p at h
        change InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) p
        unfold InRange at h ⊢; omega)) fun h ↦ .inl (Ok.j_of_cols h))
  · exact .inr h

end

#guard_axioms memoryImage_spec

end ProverAsm.Layout.Jobs.MemoryImage
