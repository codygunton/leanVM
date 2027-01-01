module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E3.Row
public import ProverX64V3Clmul.Execute.WalkMem.Kit
public import ProverX64V3Clmul.Execute.WalkMem.Head
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Execute.WalkMem.Fails

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the 17 cells

From the entry (3497) in `OpPre` of `Op::Keccak { m, tail, b8, cap, out, x, flags }`, the entry's
walk `wEnt` spills the ten offsets to `1888(%rsp)` in `cell_parts`' order, the flags' words to
`1416`, `1344`, `1348`, zeroes the counts (`2208`), and enters the cells' loop (3555, RBX `4 c`):
cell `c` is `at(at(fp, offset)?, step)?` (`keccakCellAt`), stored to `2336 + 4 c`. A cell past
`MAX_CELLS` calls `ExecError::new` for `OutOfMemory` and leaves by the error exit (`oom_exitAt`):
`OpPost`'s error branch (`runOp_keccak_cell_error`). After the last cell, `out` and the placed
byte go to `2080(%rsp)` and `1296(%rsp)`, and the reads' loop starts (3736): `CellsDone`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (OpRun slot_load wordAt_of_write)
open ProverX64V3Clmul.Execute.WalkMem.E5 (keccakCellAt keccakCellAt_ok keccakCellAt_oom1
  keccakCellAt_oom2 runOp_keccak_cell_error)
open ProverAsm.Model.Execute (Op maxCells keccakOffsets cellParts keccakCells Fault)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec execErrorNewLabel errBytes faultBytes)
open LeanVM.Semantics (KeccakFlags)

@[expose] public section

/-! ## The model's cells -/

theorem cellParts_eq (offs : List Nat) (c : Nat) :
    cellParts offs c = (offs.getD (cellOp c) 0, cellStep c) := by
  unfold cellParts cellOp cellStep
  generalize keccakCells.getD c (0, 0) = p
  rcases p with ⟨o, st⟩
  rfl

theorem cellStep_le (c : Nat) : cellStep c ≤ 3 := by
  unfold cellStep
  by_cases hc : c < 17
  · exact (show ∀ c < 17, (keccakCells.getD c (0, 0)).2 ≤ 3 by decide) c hc
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [keccakCells]; omega)]
    simp

theorem cellOp_lt (c : Nat) : cellOp c < 10 := by
  unfold cellOp
  by_cases hc : c < 17
  · exact (show ∀ c < 17, (keccakCells.getD c (0, 0)).1 < 10 by decide) c hc
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [keccakCells]; omega)]
    simp

/-- Cell `c` of frame `fp`: `fp + offset + step`. -/
def cellOf (offs : List Nat) (fp c : Nat) : Nat := fp + offs.getD (cellOp c) 0 + cellStep c

/-! ## The flags' words -/

/-- The flags' word at `1416(%rsp)`: `in_odd`, `out_odd`, `val`, `state`, a byte each. -/
def flagsW (f : KeccakFlags) : Nat :=
  f.odd.toNat + 2 ^ 8 * f.outOdd.toNat + 2 ^ 16 * f.val.toNat + 2 ^ 24 * f.state.toNat

/-- The placed write's byte (the flags' byte `6`): `2 c` for a placed write at `c`. -/
def PlaceByte (f : KeccakFlags) (pb : Nat) : Prop := pb < 256 ∧ ∀ x, f.place = some x → pb = 2 * x.val

/-- **The entry's slots**: the ten offsets at `1888 + 4 i`, the flags' words at `1416` (`flagsW`),
`1344` (`two`, the placed write's tag and byte) and `1348` (the tag and the byte). -/
structure EntSlots (c : Ctx) (offs : List Nat) (f : KeccakFlags) (pb : Nat) (d : DataMem) : Prop where
  offs : ∀ i < 10, WordAt d (c.slot (1888 + 4 * i)) 4 (offs.getD i 0)
  flags : WordAt d (c.slot 1416) 8 (flagsW f)
  w1344 : WordAt d (c.slot 1344) 4 (f.two.toNat + 2 ^ 8 * f.place.isSome.toNat + 2 ^ 16 * pb)
  w1348 : WordAt d (c.slot 1348) 4 (f.place.isSome.toNat + 2 ^ 8 * pb)


/-! ## Arithmetic -/

section
variable [Kraken.Labels] {env : Env}

/-- A sum below `2^64`. -/
theorem add_eval {t u : Sym} {x y : Nat} (ht : t.eval env = BitVec.ofNat 64 x)
    (hu : u.eval env = BitVec.ofNat 64 y) (h : x + y < 2 ^ 64) :
    (Sym.bin .add .W64 t u).eval env = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add, ht,
    hu]
  rw [E1.toNat_ofNat_lt (by omega), E1.toNat_ofNat_lt (by omega), E1.toNat_ofNat_lt h,
    Nat.mod_eq_of_lt h]

/-- `fp + offset` and `fp + offset + step`, from the loads. -/
theorem sums_eval {c' fp v : Nat} (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (h1 : env.load 0 (1896 + 4 * cellOp c') 4 = BitVec.ofNat 64 v) (hfp : fp < 2 ^ 32)
    (hv : v < 2 ^ 32) :
    (sumA c').eval env = BitVec.ofNat 64 (fp + v) ∧
      (sumB c').eval env = BitVec.ofNat 64 (fp + v + cellStep c') := by
  have hA : (sumA c').eval env = BitVec.ofNat 64 (fp + v) := add_eval h0 h1 (by omega)
  refine ⟨hA, ?_⟩
  unfold sumB
  split
  · rename_i h; rw [h, Nat.add_zero]; exact hA
  · exact add_eval hA rfl (by have := cellStep_le c'; omega)

/-- A range check, `n < 2^64`. -/
theorem ult_eval {t : Sym} {n : Nat} (ht : t.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 t (.lit 268435456)).eval env = decide (n < maxCells) :=
  E3.Xor.lt_eval ht hn

/-- A value below `2^32`, truncated to 32 bits. -/
theorem trunc32_eval {t : Sym} {n : Nat} (ht : t.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (Sym.un .trunc .W32 t).eval env = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (t.eval env)).toNat = _
  rw [ht]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  rw [E1.toNat_ofNat_lt (by omega)]
  omega

end

/-! ## The loop's state -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m0 m : MachineData}

/-- **At cell `j`'s iteration** (3555): the loop at `s`, a run from the entry `m0` (`OpRun`); the
entry's slots; cells `i < j` at `2336 + 4 i` (`cellOf`) and in range; RBX `4 j`, R12 `out`, R13 the
`Mem`, R15 the placed byte; the row's 30 counts at `2208 + 4 i` zero. -/
structure CellLoop (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (offs : List Nat)
    (f : KeccakFlags) (pb out j : Nat) (m : MachineData) : Prop where
  run : OpRun c s L m0 s m
  ent : EntSlots c offs f pb m.dmem
  cells : ∀ i < j, WordAt m.dmem (c.slot (2336 + 4 * i)) 4 (cellOf offs s.r.fp i)
  inr : ∀ i < j, cellOf offs s.r.fp i < maxCells
  rbx : reg m .rbx = BitVec.ofNat 64 (4 * j)
  r12 : reg m .r12 = BitVec.ofNat 64 out
  r13 : reg m .r13 = c.ma
  r15 : reg m .r15 = BitVec.ofNat 64 pb
  zs : ∀ i < 30, WordAt m.dmem (c.slot (2208 + 4 * i)) 4 0

/-- **The cells done** (3736): the loop at `s`, a run from `m0`; the entry's slots; the 17 cells at
`2336 + 4 i`, in range; `out` at `2080(%rsp)`, the placed byte at `1296(%rsp)`; R15 `0`, R14 `272`,
R13 the `Mem`; the row's 30 counts at `2208 + 4 i` zero. -/
structure CellsDone (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (offs : List Nat)
    (f : KeccakFlags) (pb out : Nat) (m : MachineData) : Prop where
  run : OpRun c s L m0 s m
  ent : EntSlots c offs f pb m.dmem
  cells : ∀ i < 17, WordAt m.dmem (c.slot (2336 + 4 * i)) 4 (cellOf offs s.r.fp i)
  inr : ∀ i < 17, cellOf offs s.r.fp i < maxCells
  out : WordAt m.dmem (c.slot 2080) 8 out
  pb : WordAt m.dmem (c.slot 1296) 8 pb
  r15 : reg m .r15 = 0
  r14 : reg m .r14 = BitVec.ofNat 64 272
  r13 : reg m .r13 = c.ma
  zs : ∀ i < 30, WordAt m.dmem (c.slot (2208 + 4 * i)) 4 0



/-! ## The cells' walks' environment -/

/-- `cell_parts`' table: region `5` of the cells' walks. -/
abbrev partsReg [Kraken.Labels] : Region := (addrOf cellPartsLabel, 272)

/-- The cells' walks' environment at `m`: region `5` the table, read-only. -/
abbrev cellEnv (c : Ctx) (m : MachineData) : Env := c.env m [partsReg] [5] 0

omit [Host] in
theorem partsReg_mem [Kraken.Labels] : partsReg ∈ roData := by
  simp [roData, keccakRoLabels_eq, partsReg]

/-- **The cells' walks' environment is well formed**: the table is read-only data apart from the
loop's regions. -/
theorem cell_wf (h : On c s L m) : (cellEnv c m).WFRo := by
  have hro := h.held.roOk _ partsReg_mem
  refine h.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) fun j j' e e' hne _ he he' ↦ ?_
  · simp only [List.mem_singleton] at he; subst he; exact ⟨hro.1, hro.2.1⟩
  · simp only [List.mem_singleton] at he; subst he
    exact (h.held.ro r (List.mem_append_left _ hr) _ partsReg_mem).symm
  · have h1 := (List.getElem?_eq_some_iff.mp he).1
    have h2 := (List.getElem?_eq_some_iff.mp he').1
    simp at h1 h2; omega

/-- **The machine at cell `j`'s iteration matches `sCellAt j`**: the table's words from
`KeccakConsts`, RBX `4 j`. -/
theorem cell_match (h : On c s L m) {j : Nat} (hrbx : reg m .rbx = BitVec.ofNat 64 (4 * j)) :
    Match (cellEnv c m) (sCellAt j) m := by
  have hK := h.held.wconsts.2.2.2.2.1.1
  have hb5 : (cellEnv c m).base 5 = addrOf cellPartsLabel := E1.env_base5
  refine h.handler_match (fun l hl ↦ ?_) (fun q hq ↦ by cases hq) (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_)
    (fun q hq ↦ by cases hq)
  · simp only [List.mem_singleton] at hl; subst hl; exact hb5
  · simp only [List.mem_singleton] at hq; subst hq; exact hrbx
  · simp only [partsWords, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    obtain ⟨c', hc', rfl | rfl⟩ := hw
    · have hcl : c' < keccakCells.length := by simpa [keccakCells] using hc'
      have hw8 := (hK c' hcl).1
      have hv : keccakCells[c'].1 < 2 ^ 64 := by have := E1.wordAt_lt hw8; omega
      simp only at hi ⊢
      rw [hb5, BitVec.ofNat_add, ← BitVec.add_assoc, Hints.get?_of_wordAt hw8 hi, Hints.byteOf_eq',
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
      simp [Sym.eval, E1.toNat_ofNat_lt hv]
    · have hcl : c' < keccakCells.length := by simpa [keccakCells] using hc'
      have hw8 := (hK c' hcl).2
      have hv : keccakCells[c'].2 < 2 ^ 64 := by have := E1.wordAt_lt hw8; omega
      simp only at hi ⊢
      rw [hb5, BitVec.ofNat_add, ← BitVec.add_assoc, Hints.get?_of_wordAt hw8 hi, Hints.byteOf_eq',
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
      simp [Sym.eval, E1.toNat_ofNat_lt hv]

/-! ## The leaves' checks -/

omit [Host] in
theorem cellLeaf0_spec {j : Nat} {S : SState} (h : cellLeaf0 j S = true) :
    writesWithin S [(0, 2344 + 4 * j, 2348 + 4 * j)] = true ∧
      frameFree false [5] [(0, 2344 + 4 * j, 2348 + 4 * j)] = true ∧
      (∀ i < 4, findWrite 0 (2344 + 4 * j + i) S.mem = some (.un .trunc .W32 (sumB j), i)) ∧
      S.reg .rbx = some (.lit (4 * j + 4)) ∧ S.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ cellKeep, S.reg r = some (.reg r) := by
  simp only [cellLeaf0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

omit [Host] in
theorem cellErrLeaf_spec {S : SState} (h : cellErrLeaf S = true) :
    writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rsi = some (.load 0 80 8) ∧
      dxOk S = true := by
  simp only [cellErrLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## A cell's iteration -/

omit [Host] in
/-- A slot's address as region `0`'s offset. -/
theorem slot_eq0 (c : Ctx) (o : Nat) : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by
  simpa using (c.slot_add o 0).symm

/-- **The reads fail**: a cell past `MAX_CELLS`, or a word with a top limb. -/
def ReadsFail (x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow) (offs : List Nat) (fp : Nat) : Prop :=
  (∃ j < 17, keccakCellAt offs fp j = .error .outOfMemory) ∨ ProverAsm.Model.Execute.keccakReads x ((List.range 17).map (cellOf offs fp)) = .error .keccakInput

/-- **Cell `j`'s iteration** (3555, `j < 17`): the cell in range, on to `cellNext j` at cell
`j + 1`'s state; past `MAX_CELLS`, `ExecError::new` and the error exit: `OpPost`'s error branch. -/
theorem cell_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2}
    {fl : KeccakFlags} {pb : Nat} (h0 : On c s L m0) {j : Nat} (hj : j < 17) {st : MachineState}
    (hL : CellLoop c s L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out j st.data)
    (hpc : st.pc = Host.addrOf (k + 3555)) {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s L (.keccak mo tail b8 cap out xs fl) m0 st' →
      FailStop (OpFails c s (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' ∨ ReadsFail s.mem (keccakOffsets mo tail b8 cap out xs) s.r.fp → R st')
    (hnext : ∀ st' : MachineState, st'.pc = Host.addrOf (k + cellNext j) →
      CellLoop c s L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out (j + 1) st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  obtain ⟨S0, S1, S2, hw, hl0, hl1, hl2⟩ := cell_walk hj
  have hon := hL.run.on
  have H := hon.held
  have hwf := cell_wf hon
  have hm := cell_match hon hL.rbx
  have hfp : s.r.fp < 2 ^ 32 := E1.wordAt_lt H.fp
  have h56 : (cellEnv c st.data).load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    slot_load (o := 48) hL.run.iter.2.2.2.2.1
  have hvw := hL.ent.offs (cellOp j) (cellOp_lt j)
  have hv32 : offs.getD (cellOp j) 0 < 2 ^ 32 := by have := E1.wordAt_lt hvw; simpa using this
  have h1 : (cellEnv c st.data).load 0 (1896 + 4 * cellOp j) 4 =
      BitVec.ofNat 64 (offs.getD (cellOp j) 0) := by
    have := slot_load (c := c) (m := st.data) (ex := [partsReg]) (ro := [5]) (ret := 0) hvw
    rwa [show 1888 + 4 * cellOp j + 8 = 1896 + 4 * cellOp j by omega] at this
  have hst3 := cellStep_le j
  have hF : frameBytes = 2696 := rfl
  have hmc : maxCells = 2 ^ 28 := rfl
  obtain ⟨hA, hB⟩ := sums_eval h56 h1 hfp hv32
  have hcA := ult_eval (t := sumA j) hA (by omega)
  have hcB := ult_eval (t := sumB j) hB (by omega)
  -- The model: the cells before `j` and `j`'s parts.
  have hparts := cellParts_eq offs j
  have hok : ∀ i < j, keccakCellAt offs s.r.fp i = .ok (cellOf offs s.r.fp i) := fun i hi ↦
    keccakCellAt_ok (cellParts_eq offs i) (hL.inr i hi)
  -- An error: `ExecError::new` into `oo`, then the error exit; the model fails at `j`.
  have err : ∀ (st1 : MachineState) {oo of i0 i1 : Nat} {S1 : SState} {cuts : List Nat}
      {lv : List Leaf}, On c s L st1.data → KeepsSlots c m0 st1.data → Step c s s [] m0 st1.data →
      reg st1.data .rsi = c.ph.program → st1.pc = Host.addrOf (k + i0) →
      keccakCellAt offs s.r.fp j = .error .outOfMemory →
      oo + 8 + errBytes ≤ frameBytes → of + 8 + faultBytes ≤ frameBytes →
      (oo + errBytes ≤ of ∨ of + faultBytes ≤ oo) →
      frameFree true [] [(0, oo + 8, oo + 8 + errBytes)] = true →
      run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
        some [⟨[], S1, .call execErrorNewLabel i1⟩] →
      ((∀ t < 4, findWrite 0 (of + 8 + t) S1.mem = some (.lit 6, t)) ∧
        S1.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
        S1.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
        S1.reg .rsi = some (.reg .rsi) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
        writesWithin S1 [(0, 0, 8), (0, of + 8, of + 12)] = true ∧
        frameFree true [] [(0, 0, 8), (0, of + 8, of + 12)] = true) →
      run ExecuteMem.code jt cuts i1 (handlerS [] [] [] []) = some lv →
      lv.all (exitLeafOk oo []) = true → S1.reg .rdx = some (.reg .rdx) →
      c.PcIs (SegWalk.u32Arg st1.data .rdx) → Eventually (step1 Host.exe) R st1 := by
    intro st1 oo of i0 i1 S1 cuts lv hon1 hks1 hst1 hrsi hpc1 he hoo hof hap hfo hw1 hl1 hw2 hl2 hdx1
      hpcI
    refine (oom_exitAt hpl hS hbaby hoo hof hap hfo hw1 hl1 hw2 hl2 hon1 hpc1 hrsi
      fun m1 hm1 ↦ ?_).mono ?_
    · have e : reg m1 .rdx = reg st1.data .rdx := hm1.regs .rdx _ hdx1
      unfold SegWalk.u32Arg at hpcI ⊢
      rwa [e]
    rintro st' (⟨hpc', hkl, s', eb, hon', hstep', herrAt, hfresh, -, -⟩ | hstop)
    · refine herr st' (.inl ⟨fun p hp ↦ (hkl p (.inl hp)).trans (hks1 p hp), .inr (.inr
        ⟨hpc', s', eb, .outOfMemory, hon', Step.trans h0 hon1 hst1 hstep', herrAt, hfresh, ?_⟩)⟩) (.inr (.inl ⟨j, hj, he⟩))
      exact runOp_keccak_cell_error _ _ _ _ mo tail b8 cap out xs fl hj _ hok he
    · have h : FailStop (OpFails c s (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' := hstop.with ⟨_, runOp_keccak_cell_error _ _ _ _ mo tail b8 cap out xs fl hj _ hok he⟩
      exact herr st' (.inr h) (.inl h)
  -- The program, as RSI at the errors' leaves.
  have hprog : (cellEnv c st.data).load 0 80 8 = c.ph.program := by
    rw [slot_load (o := 72) hL.run.iter.2.2.2.2.2.1]
    simp
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      trivial⟩
  · -- In range: on to the next cell.
    have hinB : s.r.fp + offs.getD (cellOp j) 0 + cellStep j < maxCells :=
      of_decide_eq_true (hcB.symm.trans hc.1)
    obtain ⟨hww, hff, hwr, hrbx, hrsp, hkeep⟩ := cellLeaf0_spec hl0
    obtain ⟨hon', hkl, hstep⟩ := hon.leaf hwf hm' hrsp hww hff
    have keep : ∀ {o n v : Nat}, o + 8 + n ≤ 2344 + 4 * j → 0 < n →
        WordAt st.data.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
      fun hle hn hwv ↦ hon.slot_kept hwf hm' hww (by simp) (by rw [hF]; omega) hn
        (by simp; omega) hwv
    have hreg : ∀ r ∈ cellKeep, reg st'.data r = reg st.data r := fun r hr ↦ hm'.regs r _ (hkeep r hr)
    have hit := hL.run.iter
    have hent := hL.ent
    refine hnext st' hpc' ⟨⟨hon', Step.trans h0 hon hL.run.step hstep,
        fun p hp ↦ (hkl p (.inl hp)).trans (hL.run.keeps p hp),
        ⟨keep (by omega) (by omega) hit.1, keep (by omega) (by omega) hit.2.1,
          keep (by omega) (by omega) hit.2.2.1, keep (by omega) (by omega) hit.2.2.2.1,
          keep (by omega) (by omega) hit.2.2.2.2.1, keep (by omega) (by omega) hit.2.2.2.2.2.1,
          keep (by omega) (by omega) hit.2.2.2.2.2.2.1, keep (by omega) (by omega) hit.2.2.2.2.2.2.2⟩,
        keep (by omega) (by omega) hL.run.count⟩,
      ⟨fun i hi ↦ keep (by omega) (by omega) (hent.offs i hi), keep (by omega) (by omega) hent.flags,
        keep (by omega) (by omega) hent.w1344, keep (by omega) (by omega) hent.w1348⟩,
      fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_,
      fun i hi ↦ keep (by omega) (by omega) (hL.zs i hi)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact keep (by omega) (by omega) (hL.cells i hi)
      · have hcl : cellOf offs s.r.fp i = s.r.fp + offs.getD (cellOp i) 0 + cellStep i := rfl
        have hv : (Sym.un .trunc .W32 (sumB i)).eval (cellEnv c st.data) =
            BitVec.ofNat 64 (cellOf offs s.r.fp i) := trunc32_eval hB (by rw [hcl]; omega)
        have := wordAt_of_write hm' (show (cellEnv c st.data).regions[0]? =
          some (c.R - 8#64, frameBytes) from rfl) (o := 2344 + 4 * i) (n := 4)
          (by rw [hF]; omega) hwr (by rw [hv, E1.toNat_ofNat_lt (by rw [hcl]; omega), hcl]; omega)
        rw [hv, E1.toNat_ofNat_lt (by rw [hcl]; omega),
          show 2344 + 4 * i = 2336 + 4 * i + 8 by omega, slot_eq0] at this
        exact this
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hL.inr i hi
      · exact hinB
    · show st'.data.regs.get64 .rbx = _
      rw [hm'.regs .rbx _ hrbx]
      show BitVec.ofNat 64 (4 * j + 4) = _
      congr 1
    · rw [hreg .r12 (by simp [cellKeep])]; exact hL.r12
    · rw [hreg .r13 (by simp [cellKeep])]; exact hL.r13
    · rw [hreg .r15 (by simp [cellKeep])]; exact hL.r15
  · -- `fp + offset + step` past `MAX_CELLS`: the second error (3580).
    have hinA : s.r.fp + offs.getD (cellOp j) 0 < maxCells :=
      of_decide_eq_true (hcA.symm.trans hc.2.1)
    have houtB : maxCells ≤ s.r.fp + offs.getD (cellOp j) 0 + cellStep j :=
      Nat.le_of_not_lt (of_decide_eq_false (hcB.symm.trans hc.1))
    obtain ⟨hww, hrsp, hrsi, hdx⟩ := cellErrLeaf_spec hl1
    obtain ⟨hon', hkl, hstep⟩ := hon.leaf hwf hm' hrsp hww (hl := false) (by decide)
    obtain ⟨lv, hw2, hl2⟩ := e2r_ok
    exact err st' hon' (fun p hp ↦ (hkl p (.inl hp)).trans (hL.run.keeps p hp))
      (Step.trans h0 hon hL.run.step hstep) ((hm'.regs .rsi _ hrsi).trans hprog)
      hpc' (keccakCellAt_oom2 hparts hinA houtB) (by decide) (by decide) (.inr (by decide))
      (by decide) wE2 e2_leaf hw2 hl2 e_dx.2 (hon.pcIs_dx hm' hdx)
  · -- `fp + offset` past `MAX_CELLS`: the first error (3565).
    have houtA : maxCells ≤ s.r.fp + offs.getD (cellOp j) 0 :=
      Nat.le_of_not_lt (of_decide_eq_false (hcA.symm.trans hc.1))
    obtain ⟨hww, hrsp, hrsi, hdx⟩ := cellErrLeaf_spec hl2
    obtain ⟨hon', hkl, hstep⟩ := hon.leaf hwf hm' hrsp hww (hl := false) (by decide)
    obtain ⟨lv, hw2, hl2⟩ := e1r_ok
    exact err st' hon' (fun p hp ↦ (hkl p (.inl hp)).trans (hL.run.keeps p hp))
      (Step.trans h0 hon hL.run.step hstep) ((hm'.regs .rsi _ hrsi).trans hprog)
      hpc' (keccakCellAt_oom1 hparts houtA) (by decide) (by decide) (.inl (by decide))
      (by decide) wE1 e1_leaf hw2 hl2 e_dx.1 (hon.pcIs_dx hm' hdx)

end

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
