module

public import ProverAsm.Contract.Layout.BuildCallees

/-!
# A chunked word fill's dispatch on the machine

`wordsEff cols w n val` (`Contract.Layout.BuildCallees`) is the effect of the build fragment's pad tail, memory image
and bytecode counters jobs: task `t` writes, in each column `c`, the words `val c j` of its chunk
`[chunkLo w t, chunkHi w n t)`, little-endian at `cols[c] + 8j`.

`wordsEff_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, for every readiness, the
effect `wordsEff`), `drain`, entered with a job of `N` tasks published, the columns of `n` words, `w > 0` a chunk,
not wrapping around, pairwise apart and apart from the dispatcher's `WORKER_ID` word, and an invariant that survives
any change to the columns, leaves the columns' first `min (N·w) n` words `val c j` and every other byte as it was,
outside `DrainFrame` (`WordsPost`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The columns' bytes: the first `n` words of each column. -/
def InColumns (cols : List (BitVec 64)) (n : Nat) (p : BitVec 64) : Prop := ∃ c ∈ cols, InRange c (8 * n) p

/-- After a chunked word fill of `N` tasks: word `j < min (N·w) n` of each column `c` is `val c j`, when its bytes
lie outside `DrainFrame` (the scratch stack, the pool's counter and the memory the runtime may change); every byte
outside `DrainFrame` and those words is as it was; the callee-saved registers are kept and the direction flag is
clear. -/
def WordsPost (cols : List (BitVec 64)) (w n N : Nat) (val : Nat → Nat → BitVec 64) (S : Nat) (σ : RtState)
    (T : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∀ c < cols.length, ∀ j < min (N * w) n,
      (∀ i < 8, ¬ DrainFrame S σ T lines m (cols.getD c 0 + BitVec.ofNat 64 (8 * j + i))) →
      ProverAsm.Runtime.WordAt m'.dmem (cols.getD c 0 + BitVec.ofNat 64 (8 * j)) 8 (val c j).toNat) ∧
    (∀ p, ¬ DrainFrame S σ T lines m p → ¬ InColumns cols (min (N * w) n) p → m'.dmem.get? p = m.dmem.get? p) ∧
    Saved m m' ∧ m'.df = false

/-- **A chunked word fill's dispatch**: under the pool's contract for race-free jobs and the trampoline's contract
with the effect `wordsEff cols w n val` (for every readiness, as the jobs' `JobSpec`s state it), `drain`, entered with
the job published, the counter at `0`, the invariant `Inv` (which survives any change to the columns' bytes that keeps
mapped memory mapped), the runtime's state and the workers' scratches in place, the job's bytes and its stack off them
(`OffRt`), and its stack apart from the job's bytes `J`, writes the columns' words (`WordsPost`). The columns, `n`
words each, `w > 0` a chunk, do not wrap around, are pairwise apart and hold no byte of `WORKER_ID` (at `cell`). -/
theorem wordsEff_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {T w0 w n : Nat} (hw : 0 < w) {cols : List (BitVec 64)}
    (val : Nat → Nat → BitVec 64) {job : Job}
    (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (hcell : ∀ c ∈ cols, ∀ i < 8, ¬ InRange c (8 * n) (cell + BitVec.ofNat 64 i))
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : ∀ d d', Inv d → Kept d d' → SameOutside d d' (InColumns cols n) → Inv d')
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (wordsEff cols w n val) Eq (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (WordsPost cols w n job.tasks val S σ T lines) := by
  sorry

end

end ProverAsm.Contract.Layout
