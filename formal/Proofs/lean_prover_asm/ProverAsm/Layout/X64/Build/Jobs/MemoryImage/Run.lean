module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cols
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The memory image's closure is a confined walk

`memoryImage_run`: the memory image's closure (`build::{closure#5}::{closure#2}`), placed at `k`, with `S` bytes of
stack, `480` of them its frame and the rest `memcpy`'s, is a confined walk (`ClaimRunIn`) of the job: on every claim it
writes block `t`'s cells' values to the four columns, `t` in the claim (`wordsEff`), and returns; each step reads only
what the job's invariant states (`memoryImageReads`), `memcpy`'s GOT slot, the claim's words and its stack, and writes
only the words and its stack. No bound check fails: the counts are below `gpow`'s length (`Ok.bound`).

`memoryImage_call`: the closure called directly on a claim, under `memcpy`'s contract, has the same effect.

The run, from the steps of `Head`, `Cells` and `Cols`: a line's cells (`cells_run`), its copies
(`cols_run`), the line (`line_run`), the block's lines (`lines_run`), the claim's blocks
(`blocks_run`), the claim (`claim_run`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **A line's cells** from cell `j`'s load: after the last, cell `7`'s check. -/
theorem cells_run (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells) {t L : Nat}
    :
    ∀ n j, j + n = 7 → ∀ {g : Nat → BitVec 64} {st : MachineState}, At2 k x.m0 480 x.Out NoH (cL j) (PL x t L j) g st →
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cM 7) (PM x t L 7) g' st') st
  | 0, j, hj, _, _, hA => by
    obtain rfl : j = 7 := by omega
    exact l_step hp hx hW hcs (by decide) hA
  | n + 1, j, hj, _, _, hA =>
    (l_step hp hx hW hcs (by omega) hA).bindR fun _ ⟨_, hM⟩ ↦ (m_step hp hx hW (by omega) hM).bindR
      fun _ ⟨_, hL⟩ ↦ cells_run hp hx hW hcs n (j + 1) (by omega) hL

/-- **A line's copies** from column `c`'s first copy: after the last, `cR2 3`. -/
theorem cols_run (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S)
    (hcs : x.cl.stop * 1024 ≤ x.cells)
    {t L : Nat} : ∀ n c, c + n = 3 → ∀ {g : Nat → BitVec 64} {st : MachineState},
    At2 k x.m0 480 x.Out NoH (cR1 c) (PR1 x t L c) g st →
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cR2 3) (PR2 x t L 3) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro c hc g st hA
    obtain rfl : c = 3 := by omega
    refine (r1_step hp hx hW hcs (by decide) hA).bindR fun _ h ↦ ?_
    rcases h with ⟨_, hT⟩ | ⟨_, hN⟩
    · exact t_step hp hx hW hS' hcs (by decide) hT
    · exact (n_step hp hx hW hcs (by decide) hN).bindR fun _ ⟨_, hT⟩ ↦ t_step hp hx hW hS' hcs (by decide) hT
  | succ n ih =>
    intro c hc g st hA
    have hc4 : c < 4 := by omega
    have tail : ∀ {g' : Nat → BitVec 64} {st' : MachineState}, At2 k x.m0 480 x.Out NoH (cT c) (PT x t L c) g' st' →
        Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cR2 3) (PR2 x t L 3) g' st') st' :=
      fun hT ↦ (t_step hp hx hW hS' hcs hc4 hT).bindR fun _ ⟨_, hR2⟩ ↦
        (r2_step hp hx hW hS' hcs (by omega) hR2).bindR fun _ ⟨_, hR1⟩ ↦ ih (c + 1) (by omega) hR1
    refine (r1_step hp hx hW hcs hc4 hA).bindR fun _ h ↦ ?_
    rcases h with ⟨_, hT⟩ | ⟨_, hN⟩
    · exact tail hT
    · exact (n_step hp hx hW hcs hc4 hN).bindR fun _ ⟨_, hT⟩ ↦ tail hT

/-- **Line `L` of block `t`**: its cells and copies, then the next line's head, or the block's end. -/
theorem line_run (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S)
    (hcs : x.cl.stop * 1024 ≤ x.cells)
    {t L : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 480 x.Out NoH cLH (PLH x t L) g st) :
    Eventually tr (fun st' ↦ (L + 1 < 128 ∧ ∃ g', At2 k x.m0 480 x.Out NoH cLH (PLH x t (L + 1)) g' st') ∨
      (L + 1 = 128 ∧ ∃ g', At2 k x.m0 480 x.Out NoH c38 (P38 x t) g' st')) st :=
  (lh_step hp hx hW hA).bindR fun _ ⟨_, hL⟩ ↦ (cells_run hp hx hW hcs 7 0 rfl hL).bindR fun _ ⟨_, hM⟩ ↦
    (m7_step hp hx hW hS' hcs hM).bindR fun _ ⟨_, hR1⟩ ↦ (cols_run hp hx hW hS' hcs 3 0 rfl hR1).bindR fun _ ⟨_, hR2⟩ ↦
      r23_step hp hx hW hR2

/-- **Block `t`'s lines** from line `L`'s head: the block's end. -/
theorem lines_run (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S)
    (hcs : x.cl.stop * 1024 ≤ x.cells)
    {t : Nat} : ∀ n L, L + n = 127 → ∀ {g : Nat → BitVec 64} {st : MachineState},
    At2 k x.m0 480 x.Out NoH cLH (PLH x t L) g st →
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH c38 (P38 x t) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro L hL g st hA
    refine (line_run hp hx hW hS' hcs hA).monoR fun _ h ↦ ?_
    rcases h with ⟨h1, -⟩ | ⟨-, h38⟩
    · omega
    · exact h38
  | succ n ih =>
    intro L hL g st hA
    refine (line_run hp hx hW hS' hcs hA).bindR fun _ h ↦ ?_
    rcases h with ⟨-, _, hLH⟩ | ⟨h1, -⟩
    · exact ih (L + 1) (by omega) hLH
    · omega

/-- **The claim's blocks** from block `t`'s head: the epilogue. -/
theorem blocks_run (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S)
    (hcs : x.cl.stop * 1024 ≤ x.cells) :
    ∀ n t, t + n + 1 = x.cl.stop → ∀ {g : Nat → BitVec 64} {st : MachineState}, At2 k x.m0 480 x.Out NoH c50 (P50 x t) g
        st →
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH c519 (P519 x) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro t ht g st hA
    refine (head_step hp hx hW hcs hA).bindR fun _ ⟨_, hLH⟩ ↦ (lines_run hp hx hW hS' hcs 127 0 rfl hLH).bindR
      fun _ ⟨_, h38⟩ ↦ (end_step hp hx hW hcs h38).monoR fun _ h ↦ ?_
    rcases h with ⟨_, h50⟩ | h519
    · have := h50.p.1.hi; omega
    · exact h519
  | succ n ih =>
    intro t ht g st hA
    refine (head_step hp hx hW hcs hA).bindR fun _ ⟨_, hLH⟩ ↦ (lines_run hp hx hW hS' hcs 127 0 rfl hLH).bindR
      fun _ ⟨_, h38⟩ ↦ (end_step hp hx hW hcs h38).bindR fun _ h ↦ ?_
    rcases h with ⟨_, h50⟩ | h519
    · exact ih (t + 1) (by omega) h50
    · exact .done _ h519

/-- **A claim** `[start, stop)`, nonempty: the closure returns with the claim's blocks written, memory changed
only on the claim's stack and in the columns. -/
theorem claim_run (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S)
    (hcs : x.cl.stop * 1024 ≤ x.cells)
    (hc : x.cl.start < x.cl.stop) :
    Eventually tr (fun st ↦ st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
      Saved x.m0 st.data ∧ x.MemAt (fun _ ↦ lineOff x.cl.stop 0) st.data.dmem ∧ st.data.df = false)
      ⟨x.m0, Kraken.label! memoryImageTrampoline⟩ :=
  (entry_step hp hx hW hc hcs).bindR fun _ ⟨_, h50⟩ ↦
    (blocks_run hp hx hW hS' hcs (x.cl.stop - x.cl.start - 1) x.cl.start (by omega) h50).bindR fun _ ⟨_, h519⟩ ↦
      exit_step hp hx hW h519

end

/-! ## The claim's effect -/

section
variable [Host] {x : Ctx}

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

/-! ## The confined walk and the direct call -/

section
variable [Host] {k : Nat}

/-- **The counts' bound**: each of the `cells` cells was read fewer times than `gpow` has powers. -/
@[expose] def CountsBound (mem : ProverAsm.Model.Witness.Columns.Memory) (gpow : Array LeanVM.Parameters.K)
    (cells : Nat) : Prop :=
  ∀ i < cells, (mem.cell i).count < gpow.size

/-- **The memory image's closure is a confined walk**: placed at `k`, with `S ≥ rt.budget + 480` bytes of stack, its
code reads only `memoryImageReads`,
`memcpy`'s GOT slot, the claim's words and its stack, and writes only the words and its stack; it returns with the
claim's blocks of the four columns
written. The counts are in bounds, so it never stops; the columns are off the runtime's GOT slots. -/
theorem memoryImage_run (hp : Placed code k) (rt : Runtime) {S T : Nat} (hS : rt.budget + 480 ≤ S) (y : MemoryImageEnv)
    (vt : BitVec 64)
    (mem : ProverAsm.Model.Witness.Columns.Memory) (gpow : Array LeanVM.Parameters.K) (cells : Nat) (cell : BitVec 64)
    (hb : CountsBound mem gpow cells) (hpz : ∀ p < mem.pages.size, y.pages p ≠ 0) (hgc : ∀ q, InColumns y.cols cells q →
    GotApart q 1) (stop : MachineState → Prop) :
    ClaimRunIn rt S T (memoryImageJob y.data vt cells) cell (MemoryImageInv y mem gpow cells) (MemoryImageJ y mem gpow
        cells)
      (wordsEff y.cols 1024 cells (memVal mem gpow)) (wordsW y.cols 1024 cells)
      (fun _ q ↦ InRegions (memoryImageReads y mem gpow) q ∨ CallGot q) stop := by
  intro c ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, hal, hJ, _, hinv, _, hdf⟩ ⟨hg, hgs⟩
  let x : Ctx := ⟨m, S, rt.budget, y, mem, gpow, cells, c⟩
  have hx : Ok x := ⟨hrdi, hrsi, hrdx, hst, hJ, hinv, hdf, hg "memcpy" (by decide), fun p hp ↦ hp.elim (hgc p) (hgs p),
    by show 480 ≤ S; omega, hpz, hb, hal⟩
  have hcs : x.cl.stop * 1024 ≤ x.cells := (Nat.le_div_iff_mul_le (by decide)).mp (show c.stop ≤ cells / 1024 from hcn)
  have hW : Runs x (RunStepIn Host.exe rt.loose (fun q ↦ (InRegions (memoryImageReads y mem gpow) q ∨ CallGot q) ∨
      wordsW y.cols 1024 cells c q ∨
      scratchRet m S q) (fun q ↦ wordsW y.cols 1024 cells c q ∨ scratchRet m S q)) _ _ :=
    ⟨fun _ _ h ↦ .step1 (.single (.inl (step1Acc_iff.mp h))), fun m1 ⟨h1, h2, ⟨h3, _, _⟩, h4, h5⟩ ↦ memcpy_in le_rfl m1 ⟨h1, h2, h3, h4, h5⟩,
      fun q hq ↦ ⟨.inr (.inr hq), .inr hq⟩, fun q hq ↦
        .inl (.inl hq),
      fun i hi ↦ .inl (.inr ⟨"memcpy", by simp, inRange_ofNat hi (by decide)⟩), fun q hq ↦ ⟨.inr (.inl hq), .inl hq⟩⟩
  exact (claim_run hp hx hW (by show rt.budget + 480 ≤ S; omega) hcs hc).monoR fun st ⟨h1, h2, h3, h4, h5⟩ ↦
    .inl ⟨h1, h2, fun p hp ↦ hx.eff hcs h4 hp, h3, h5⟩

/-- **The closure called directly** on a claim `c` of the job (directive `2335`, `c = [0, ⌊cells / 1024⌋)`), under
`memcpy`'s contract with `S'` bytes of stack: it
returns with the claim's blocks written, memory changed only there and on its stack, the callee-saved registers kept.
-/
theorem memoryImage_call {rt : Runtime} (hp : Placed code k) {S S' : Nat} (hS : S' + 480 ≤ S) (hmc : MemcpySpec rt S')
    {y : MemoryImageEnv}
    {mem : ProverAsm.Model.Witness.Columns.Memory} {gpow : Array LeanVM.Parameters.K} {cells : Nat} {c : Claim}
    (hc : c.start < c.stop)
    (hcn : c.stop ≤ cells / 1024) (hb : CountsBound mem gpow cells)
    (hpz : ∀ p < mem.pages.size, y.pages p ≠ 0) {m : MachineData} (hrdi : reg m .rdi = y.data)
    (hrsi : (reg m .rsi).toNat = c.start) (hrdx : (reg m .rdx).toNat = c.stop) (hst : StackOk m S)
    (hJ : ∀ p, scratchRet m S p → ¬ MemoryImageJ y mem gpow cells p) (hinv : MemoryImageInv y mem gpow cells m.dmem)
    (hdr : DataRule rt (fun q ↦ InColumns y.cols cells q ∨ scratchRet m S q) m)
    (hg : WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8)
    (hgo : ∀ q, InColumns y.cols cells q ∨ scratchRet m S q → GotApart q 1) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SameOutside (wordsEff y.cols 1024 cells (memVal mem gpow) c m.dmem) st.data.dmem (scratch m S) ∧ Saved m st.data ∧
          st.data.df = false)
      ⟨m, Kraken.label! memoryImageTrampoline⟩ := by
  let x : Ctx := ⟨m, S, S', y, mem, gpow, cells, c⟩
  have hx : Ok x := ⟨hrdi, hrsi, hrdx, hst, hJ, hinv, hdr.1.2, hg, hgo, by show 480 ≤ S; omega, hpz, hb, hdr.1.1⟩
  have hcs : x.cl.stop * 1024 ≤ x.cells := (Nat.le_div_iff_mul_le (by decide)).mp hcn
  have hW : Runs x (step1 Host.exe) (fun _ ↦ True) (fun _ ↦ True) :=
    ⟨fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h, fun m1 ⟨h1, h2, ⟨h3, h4, h5⟩, _⟩ ↦ hmc m1 ⟨h1, h2,
        hdr.sub h3 (h4.mono fun q hq ↦ Or.elim hq (fun h ↦ .inr (by unfold scratch InRange at h; unfold scratchRet InRange; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) .inl)
          h5⟩,
      fun _ _ ↦ ⟨trivial, trivial⟩,
        fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun _ _ ↦ ⟨trivial, trivial⟩⟩
  exact (claim_run hp hx hW (by show S' + 480 ≤ S; omega) hcs hc).mono fun st ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨h1, h2, fun p hp ↦ hx.eff hcs h4 hp, h3, h5⟩

end

end

#guard_axioms memoryImage_run
#guard_axioms memoryImage_call

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
