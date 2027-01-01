module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Start
public import ProverX64V3Clmul.Execute.WalkMem.E5.Row.Stage
public import ProverX64V3Clmul.Execute.WalkMem.E5.OpOk
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the unplaced write to `OpPost`

Without a placed write (`flags.place = none`), from 5750 (`RoundsDone`, the base in range and in
RCX): the loop's start (`start_step`), the `written` cells (`loop_run`), no placed fills (`wZ`,
6073), the row's staging and push (`kpush_ok`, from 6557), the back edge: `OpPost`
(`unplaced_ok`).

The step's row (`emitOf`) reads its fill from the words of the cells read (`Mem.word`), the handler
from the reads (`keccak_input`'s `fill`): the two agree where every cell at or past `used` has word
`0` (`readLimbs_eq_words`), which `unplaced_ok` takes of the op's entry.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Out

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (ev_at)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (XRun)
open ProverX64V3Clmul.Execute.WalkMem.E5 (KeccakCallees runOp_keccak_write keccakWrite_none
  keccakCellAt_ok readsAll_limbs)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (RoundsDone kWords cellOf cellParts_eq readLimbs
  kcells)
open ProverX64V3Clmul.Execute.WalkMem.E5.Row (KStageRun KPushPost kpush_ok)
open ProverAsm.Model.Execute (Op maxCells keccakOffsets keccakFill emitOf cellParts)
open ProverAsm.Model.Trace (Emit readCountsN)
open LeanVM.Semantics (KeccakFlags KeccakState)

@[expose] public section

/-! ## The step's row -/

/-- **The reads' limbs are the cells' words**, every cell at or past `used` of word `0`. -/
theorem readLimbs_eq_words {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    (offs : List Nat) (fp : Nat) (hW : ∀ a, x.used ≤ a → (x.cells a).word = 0) :
    readLimbs x offs fp = ((List.range 17).map fun c ↦
      let (o, s) := cellParts offs c; fp + o + s).map fun c ↦ ((x.word c).c0, (x.word c).c1) := by
  unfold readLimbs
  rw [readsAll_limbs x _ hW]
  unfold kcells
  congr 1

/-- **`KECCAK`'s row** without a placed write: on the `Krow` table (`5`), the pc and `fp`, no placed
fills, the fill `keccak_input`'s (the reads'), where every cell at or past `used` has word `0`. -/
theorem emit_keccak {prog : LeanVM.Semantics.LeanIsaProgram}
    {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {r : ProverAsm.Model.Execute.Run}
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags}
    (hins : OpIns (.keccak mo tail b8 cap out xs fl) (ProverAsm.Model.Trace.insAt prog r.pc))
    (hpc : r.pc < 2 ^ 32) (hfp : r.fp < 2 ^ 32) (hnone : fl.place = none)
    (hW : ∀ a, x.used ≤ a → (x.cells a).word = 0) :
    tableOf (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).ins = 5 ∧
      (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).pc.toNat = r.pc ∧
      (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).fp.toNat = r.fp ∧
      (∀ i < 4, ((emitOf prog x r (.keccak mo tail b8 cap out xs fl)).placed[i]!).toNat = 0) ∧
      (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).fill =
        (keccakFill fl (readLimbs x (keccakOffsets mo tail b8 cap out xs) r.fp)).lane := by
  refine ⟨?_, ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · revert hins
    simp only [emitOf]
    cases ProverAsm.Model.Trace.insAt prog r.pc <;> simp [OpIns, tableOf]
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hpc
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hfp
  · simp only [emitOf, hnone]
    interval_cases i <;> rfl
  · simp only [emitOf]
    rw [readLimbs_eq_words _ _ hW]

/-! ## The handler -/

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- A frame slot's bytes are mapped. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.slot_mapped {s : LS} {m : MachineData} (h : On c s L m) {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) : Mapped m.dmem (c.slot o) n := by
  intro i hi
  rw [c.slot_add]
  exact h.held.mapped c.frameReg (by simp [Ctx.fixedRegs]) _ (by
    show o + 8 + i < frameBytes; omega)

/-- **The unplaced write and its row**, from the loop's head with cell `0` next (5940) to the directive `iE` after the row's push; or the op's error exit, or a stop. -/
theorem unplaced_row {iE : Nat} (hE : Row.RowEnd iE) (C : KeccakCallees c.rt c.S) (hpl : Placed ExecuteMem.code k)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {lanes : KeccakState} {s0 : LS} {m0 : MachineData}
    (hpre : OpPre c s0 L (.keccak mo tail b8 cap out xs fl) m0)
    (hW : ∀ a, s0.mem.used ≤ a → (s0.mem.cells a).word = 0) {s : LS} {m : MachineData}
    (hP : E5.Pre.PushDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m) (hnone : fl.place = none)
    (hlt : s0.r.fp + out < maxCells) {st1 : MachineState} (hpc1 : st1.pc = Host.addrOf (k + 5940))
    (hL0 : LoopAt c s0 L m0 s (LeanVM.Semantics.keccakF1600 lanes) fl.outOdd (E5.Pre.rcOf s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp) fl.written (s0.r.fp + out)
      (keccakFill fl (readLimbs s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp)).lane.toNat 0 s st1.data) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ s' m', LoopAt c s0 L m0 s (LeanVM.Semantics.keccakF1600 lanes) fl.outOdd
        (E5.Pre.rcOf s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp) fl.written (s0.r.fp + out)
        (keccakFill fl (readLimbs s0.mem (keccakOffsets mo tail b8 cap out xs) s0.r.fp)).lane.toNat fl.written s' m' ∧
        Row.KPushAt iE c k s0 L m0 (emitOf c.prog s0.mem s0.r (.keccak mo tail b8 cap out xs fl)) s' st) ∨
      OpExit c k s0 L (.keccak mo tail b8 cap out xs fl) m0 st) st1 := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  set ys := LeanVM.Semantics.keccakF1600 lanes with hys
  set e := emitOf c.prog s0.mem s0.r (.keccak mo tail b8 cap out xs fl) with he
  have h0 := hpre.on
  have hpc32 : s0.r.pc < 2 ^ 32 := E1.wordAt_lt (hP.words (20, 4, s0.r.pc) (by simp [kWords]))
  have hfp32 : s0.r.fp < 2 ^ 32 := E1.wordAt_lt h0.held.fp
  obtain ⟨htab, hepc, hefp, heplaced, hefill⟩ :=
    emit_keccak (prog := c.prog) hpre.ins hpc32 hfp32 hnone hW
  -- The model: the cells, the reads, the input; the write the unplaced one.
  have hok : ∀ i < 17, E5.keccakCellAt offs s0.r.fp i = .ok (cellOf offs s0.r.fp i) := fun i hi ↦
    keccakCellAt_ok (cellParts_eq offs i) (hP.inr i hi)
  have hrun := runOp_keccak_write c.plan s0.ks s0.mem s0.r mo tail b8 cap out xs fl
    (cellOf offs s0.r.fp) hok hP.reads hP.input hlt
  rw [keccakWrite_none hnone] at hrun
  have hop : ∀ e', E5.unplacedWrite (s0.r.fp + out) ys fl.outOdd s.mem fl.written = .error e' →
      ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r
        (.keccak mo tail b8 cap out xs fl) = .error e' := fun e' h ↦ by
    rw [hrun, h]; rfl
  have hn1 : 1 ≤ fl.written := by
    simp only [LeanVM.Semantics.KeccakFlagBits.written, hnone]; split <;> omega
  refine ev_at hpc1 ((loop_run hpl C.execErrorNew C.memGrow C.memConflict C.memSpread
    babyBlocksPos h0 hop (fl.written - 1) 0 (by omega) hL0).bind ?_)
  rintro st2 (⟨hpc2, s', hL⟩ | hpost)
  swap
  · exact .done _ (.inr hpost)
  -- No placed fills (6073): `2176(%rsp)`'s 32 bytes zero.
  have hx := hL.run
  have hon := hx.on
  set env := c.env st2.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env E5.Pre.sNone st2.data := hon.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hrsp, hww, hsf, hz0, hz1, hz2, hz3, -⟩ := z_leaf
  refine walk_then hpl wZ hwf ⟨trivial, trivial⟩ hpc2 hm
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  obtain ⟨hx3, keep3⟩ := hx.slotLeaf h0 hwf hm3 hrsp hww hsf (by decide) (by decide)
  have hon3 := hx3.on
  -- The row's first 152 bytes at `2176(%rsp)`: the placed fills zero, then the counts.
  set g : Nat → Nat := fun i ↦ if i < 4 then 0 else wordOf st3.data.dmem (c.slot (2176 + 8 * i)) 8
    with hg
  have hz : ∀ {o : Nat}, o + 16 ≤ frameBytes → Out.wordW wZ.S0 (o + 8) (.lit 0) = true →
      WordAt st3.data.dmem (c.slot o) 8 0 := fun hle hw ↦ leaf_word hm3 hle hw rfl (by decide)
  have hK : KStageRun c s0 L m0 e g s' st3.data := by
    refine ⟨hon3, hx3.step, hx3.keeps, hx3.pc, hx3.steps,
      ⟨hL.same.1, hL.same.2.2.1, hL.same.2.2.2.1⟩, fun i hi ↦ ?_,
      fun i hi ↦ ?_, ?_, htab, hepc, hefp, by rw [← hpre.bc_prev.1]; exact hx3.count,
      by rw [← hpre.bc_prev.1]; exact hpre.bc_prev.2, fun i hi ↦ ?_⟩
    · by_cases h4 : i < 4
      · simp only [hg, h4, ↓reduceIte]
        interval_cases i
        · exact hz (o := 2176) (by decide) hz0
        · exact hz (o := 2184) (by decide) hz1
        · exact hz (o := 2192) (by decide) hz2
        · exact hz (o := 2200) (by decide) hz3
      · simp only [hg, h4, ↓reduceIte]
        exact E5.Row.wordAt_self (hon3.slot_mapped (by have : frameBytes = 2696 := rfl; omega))
    · simp only [hg, hi, ↓reduceIte]
      exact (heplaced i hi).symm
    · rw [hefill]
      exact keep3 (by decide) (by decide) (by decide) hL.fill
    · -- The counts: the slots' `u32`s, the reads' then the written cells' (`keccak_rowCounts`).
      have h4 : ¬ (4 + i / 2 < 4) := by omega
      simp only [hg, h4, ↓reduceIte]
      have hfb : frameBytes = 2696 := rfl
      have hslot : WordAt st3.data.dmem (c.slot (2208 + 4 * i)) 4
          ((E5.Pre.rcOf s0.mem offs s0.r.fp ++ readCountsN
            ((List.range fl.written).map (s0.r.fp + out + ·)) s.mem.cnt).getD i 0) := by
        rw [getD_append, E5.Pre.rcOf_length]
        split_ifs with h17
        · exact keep3 (by omega) (by decide)
            (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
              decide_eq_true_eq]; omega) (hL.cr i h17)
        · have hw := hL.cw (i - 17) (by omega)
          rw [show 2276 + 4 * (i - 17) = 2208 + 4 * i by omega] at hw
          exact keep3 (by omega) (by decide)
            (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
              decide_eq_true_eq]; omega) hw
      have hw8 := E5.Row.wordAt_self (d := st3.data.dmem) (a := c.slot (2176 + 8 * (4 + i / 2)))
        (n := 8) (hon3.slot_mapped (by omega))
      have hu := E5.Row.wordAt_u32 hw8 (o := i % 2) (Nat.mod_lt _ (by decide))
      rw [← c.slot_shift, show 2176 + 8 * (4 + i / 2) + 4 * (i % 2) = 2208 + 4 * i by omega] at hu
      rw [wordAt_unique hu hslot, ← hpre.rows.1, E5.Pre.keccak_rowCounts (E5.Row.countsOf_tab5 htab) hi,
        ← keccakReads_mem _ _ hP.reads]
  refine ev_at hpc3 ((kpush_ok hE C.malloc C.drowVecGrowOne hpl h0 hK).mono ?_)
  rintro st4 (h | hstop)
  · exact .inl ⟨s', _, hL, h⟩
  · exact .inr (.inr hstop)

/-- **The unplaced write to `OpPost`** (5750, `RoundsDone`, no placed write, the base `fp + out` in
range and in RCX), the op entered at `m0` in `s0` (`OpPre`), every cell at or past `used` of word
`0` there: the write, the row's staging and push, the back edge (`OpPost`); or the op's error
exit, or a stop. -/
theorem unplaced_ok (C : KeccakCallees c.rt c.S) (hpl : Placed ExecuteMem.code k)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {lanes : KeccakState} {s0 : LS} {m0 : MachineData}
    (hpre : OpPre c s0 L (.keccak mo tail b8 cap out xs fl) m0)
    (hW : ∀ a, s0.mem.used ≤ a → (s0.mem.cells a).word = 0) {s : LS} {m : MachineData}
    {st : MachineState}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data)
    (hpc : st.pc = Host.addrOf (k + 5750)) (hnone : fl.place = none)
    (hlt : s0.r.fp + out < maxCells)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out)) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0) st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  set ys := LeanVM.Semantics.keccakF1600 lanes with hys
  set e := emitOf c.prog s0.mem s0.r (.keccak mo tail b8 cap out xs fl) with he
  have h0 := hpre.on
  have hP := hD.done
  have hsks := hP.same.2.1
  have hfp32 : s0.r.fp < 2 ^ 32 := E1.wordAt_lt h0.held.fp
  -- The model: the cells, the reads, the input; the write the unplaced one.
  have hok : ∀ i < 17, E5.keccakCellAt offs s0.r.fp i = .ok (cellOf offs s0.r.fp i) := fun i hi ↦
    keccakCellAt_ok (cellParts_eq offs i) (hP.inr i hi)
  have hrun := runOp_keccak_write c.plan s0.ks s0.mem s0.r mo tail b8 cap out xs fl
    (cellOf offs s0.r.fp) hok hP.reads hP.input hlt
  rw [keccakWrite_none hnone] at hrun
  refine start_step hpl h0 hD hpc hnone hlt hrcx fun st1 hpc1 hL0 ↦ (unplaced_row Row.row_ok C hpl hpre hW hP hnone hlt hpc1 hL0).mono ?_
  rintro st4 (⟨s', _, hL, hpc4, hks4, s'', hon4, hst4, hmem4, hr4, hks4', hhk4, hes4, hrdi4, h1232⟩ | hpost)
  swap
  · exact hpost.post
  -- The back edge: `OpPost`'s first branch.
  obtain ⟨hcle, hcnt⟩ := hL.cnt
  obtain ⟨-, -, hbc, -⟩ := hpre.cnt
  have hwle : fl.written ≤ 13 := hL.le.2
  refine .inl ⟨hks4, .inl ⟨s'', hon4, hst4, ?_, hes4, hpc4, hrdi4, by rw [hr4],
    (by rw [hr4]; exact hfp32), h1232, ?_, ?_, fun i ↦ ?_⟩⟩
  · rw [hrun, hL.mem, hmem4, hr4, hks4', hL.same.2.1, hsks]
    rfl
  · rw [hmem4]; exact hcle
  · show s''.mem.counts ≤ 30 * (s0.r.steps + 1)
    rw [hmem4]; omega
  · show s''.r.bytecodeCount i ≤ s0.r.steps + 1
    rw [hr4]; exact hbc i

end

#guard_axioms unplaced_ok

end ProverX64V3Clmul.Execute.WalkMem.E5.Out
