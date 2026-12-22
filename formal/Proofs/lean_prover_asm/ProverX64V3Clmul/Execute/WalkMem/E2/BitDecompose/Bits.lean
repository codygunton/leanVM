module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.HeapSpec

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): `bits_base`

Past `Mem::get` (`GotBits`), `bits_base` gives the loop's start (`AtStart`, 2100) or fails
(`BitsOut`):

- a frame run (`stack_step`): at 2100 within `MAX_CELLS`, or past it at 7096 (`oom_exit`);
- a heap run (`heap_step`, from 1734): `cell_at(fp, ptr)`'s check (`w1734`: past `MAX_CELLS`, 7096),
  then `heap_base::<Mem>` (`MemHeapBaseSpec`, back at 1743, `wHeap`): its error (7551,
  `heapErr_exit`), or `run_at(k, 0, nbits)`'s check (7096, or 2100 with the `Mem` `heap_base`
  left).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec u32Arg)
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putEach runHint bitsBase heapBase runAt
  cellAt)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-! ## The model -/

/-- A frame run's `bits_base`. -/
theorem bitsBase_stack (x : Mem GPow) (fp off n : Nat) :
    bitsBase x fp (.stack off) n =
      if fp + off + n ≤ maxCells then .ok (fp + off, x) else .error .outOfMemory := by
  simp only [bitsBase, runAt_eq]
  split <;> rfl

/-- A heap run's `bits_base`, its cell past `MAX_CELLS`. -/
theorem bitsBase_heap_ge (x : Mem GPow) {fp ptr : Nat} (n : Nat) (h : maxCells ≤ fp + ptr) :
    bitsBase x fp (.heap ptr) n = .error .outOfMemory := by
  simp only [bitsBase, cellAt_eq, show ¬ fp + ptr < maxCells by omega, ↓reduceIte]
  rfl

/-- A heap run's `bits_base`, its cell below `MAX_CELLS`: `heap_base`, then `run_at`'s check. -/
theorem bitsBase_heap_lt (x : Mem GPow) {fp ptr : Nat} (n : Nat) (h : fp + ptr < maxCells) :
    bitsBase x fp (.heap ptr) n = match heapBase x (fp + ptr) with
      | .error e => .error e
      | .ok (kk, y) => if kk + n ≤ maxCells then .ok (kk, y) else .error .outOfMemory := by
  simp only [bitsBase, cellAt_eq, h, ↓reduceIte]
  change (heapBase x (fp + ptr) >>= fun p ↦ runAt p.1 0 n >>= fun b ↦ pure (b, p.2)) = _
  rcases heapBase x (fp + ptr) with e | ⟨kk, y⟩
  · rfl
  · show (runAt kk 0 n >>= fun b ↦ pure (b, y)) = _
    rw [runAt_eq]
    simp only [Nat.add_zero]
    split <;> rfl

/-- `bits_base`'s run in range. -/
theorem bitsBase_ok_le {x x' : Mem GPow} {fp : Nat} {d : Exec.BitsDest} {n bb : Nat}
    (h : bitsBase x fp d n = .ok (bb, x')) : bb + n ≤ maxCells := by
  cases d with
  | stack off =>
    rw [bitsBase_stack] at h
    split at h
    · cases h; omega
    · cases h
  | heap ptr =>
    by_cases hc : fp + ptr < maxCells
    · rw [bitsBase_heap_lt _ _ hc] at h
      split at h
      · cases h
      · split at h
        · cases h; omega
        · cases h
    · rw [bitsBase_heap_ge _ _ (by omega)] at h
      cases h

/-! ## The loop's start or a failure -/

/-- **Past `bits_base`**, from the entry `m` at `s`, the word `v`: the loop's start with
`bits_base`'s base and `Mem`, the handler's end with `bits_base` failing, or a stop. -/
def BitsOut [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (v : E)
    (bits : Exec.BitsDest) (nbits : Nat) (st : MachineState) : Prop :=
  (∃ bb x0, bitsBase s.mem s.r.fp bits nbits = .ok (bb, x0) ∧
      AtStart c k s L m x0 v bb nbits st) ∨
    (∃ f, bitsBase s.mem s.r.fp bits nbits = .error f ∧ EndAt c k s L m (.error f) st) ∨
    AtStop st

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **A step keeps the bytes the plan reads**: none is the runtime's, a region's, `TABLE`'s or
the stack's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Step.reads_kept {s' : LS} {L' : Nat} {eb : List Region} {m' : MachineData}
    (h : Step c s s' eb m m') (hon : On c s L m) (hon' : On c s' L' m') {p : BitVec 64}
    (hp : c.K.reads p) : m'.dmem.get? p = m.dmem.get? p := by
  refine h.frame.2.2.2.1 p fun hw ↦ ?_
  obtain ⟨ho, hmap, -, hst⟩ := hon.held.readsOk p hp
  rcases hw with hw | (hw | hw | hw) | hw | hw
  · exact ho hw
  · exact hon.held.reads p (inRegions_mono (fun r hr ↦ List.mem_append_left _ hr) hw) hp
  · exact (hon'.held.readsOk p hp).2.2.1 hw
  · exact hst (inRange_mono (by omega) hw)
  · exact hon.held.reads p (inRegions_mono (fun r hr ↦ List.mem_append_right _ hr) hw) hp
  · rw [Option.isNone_iff_eq_none] at hw
    rw [hw] at hmap
    exact absurd hmap (by simp)

omit [Host] in
/-- A word of the hint's 40 bytes, where memory kept them. -/
theorem wordAt_keep_hint {d d' : DataMem} {h : BitVec 64} {o w v : Nat}
    (hw : WordAt d (h + BitVec.ofNat 64 o) w v) (hle : o + w ≤ 40)
    (hk : ∀ j < 40, d'.get? (h + BitVec.ofNat 64 j) = d.get? (h + BitVec.ofNat 64 j)) :
    WordAt d' (h + BitVec.ofNat 64 o) w v :=
  hw.of_agree fun j hj ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk _ (by omega)

/-- **A frame run**: from `GotBits` of `.stack off`, `BitsOut`. -/
theorem stack_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (hon0 : On c s L m) {h : BitVec 64} {bits : Exec.BitsDest}
    {nbits : Nat} {v : E} {off : Nat} (hbits : bits = .stack off) {st0 : MachineState}
    (hG : GotBits c k s L m h bits nbits v st0) :
    Eventually (step1 Host.exe) (BitsOut c k s L m v bits nbits) st0 := by
  obtain ⟨hon, kl, hstep, h112, h120, h96, hrbx, hpcs⟩ := hG
  subst hbits
  rcases hpcs with ⟨off', hb', hc⟩ | ⟨ptr, hb', -⟩
  · cases hb'
    rcases hc with ⟨hpc, hrdx, hle⟩ | ⟨hpc, hgt⟩
    · exact .done _ (.inl ⟨s.r.fp + off, s.mem, by rw [bitsBase_stack]; simp only [hle, ↓reduceIte],
        hpc, s, hon, hstep, kl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, h112, h120, h96, hrbx, hrdx⟩)
    · have hbb : bitsBase s.mem s.r.fp (.stack off) nbits = .error .outOfMemory := by
        rw [bitsBase_stack]; simp only [show ¬ s.r.fp + off + nbits ≤ maxCells by omega, ↓reduceIte]
      exact (BitsBase.oom_exit hpl hS hbaby hon hpc (hon.slots.1 (40, 8, c.ph.program.toNat)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).mono
        fun st hf ↦ .inr (.inl ⟨_, hbb, EndAt.of_fault hon0 hon hstep kl ⟨rfl, rfl⟩ hf rfl rfl⟩)
  · cases hb'


#guard_axioms stack_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
