module

public import ProverAsm.Runtime.BlocksSite
public import ProverAsm.Runtime.DrainAt

/-!
# The block dispatches on the machine

- `blocks_site`: the pool's `drain`, entered with a job whose trampoline has the effect `blocksEff`, leaves the tasks'
  bytes (`BlocksPost`);
- `bufs_site`: the same over buffers (`BufsPost`);
- `run_site`, `fromCommitted_site`: the dispatches of the witness's `run` and `from_committed`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

public section

variable {rg : Nat → List (BitVec 64 × Nat)} {I : Type} {decode : DataMem → I} {val : I → BitVec 64 → UInt8}
  {Rd : BitVec 64 → Prop} {cell : BitVec 64}

/-- **A block dispatch on the machine**: under `drain`'s return on the job (`DrainReturnAt`) and the
trampoline's contract (with the claims' effect `blocksEff`, up to the heap's scratch `H`), `drain`,
entered with the job of `n` tasks published, the counter at `0`, the job's invariant `Inv` (which
reads no byte a claim writes), the runtime's state and the workers' scratches in place, the job's
bytes and its stack off them (`OffRt`), and its stack apart from the job's bytes `J`, leaves the
tasks' bytes. -/
theorem blocks_site [Host] {rt : Runtime} {S off : Nat}
    {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    (h : BlocksOk rg decode Rd cell)
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {job : Job}
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} (hinv : InvFrame Inv (blocksW rg))
    (hinvS : InvSame (sameOff H) Inv)
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (blocksEff rg decode val) (sameOff H)
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T job 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (BlocksPost rg decode val job.tasks S H σ T lines) := by
  have hu := blocks_upToBlocks (val := val) h hH
  have he := commuteUpTo_sameOff H (blocks_commute (val := val) h)
  intro m hP
  refine (hd _ _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ True) hu (hjob.in (fun _ ↦ rfl) _) (fun _ _ _ ↦ rfl)
    (blocks_confined h) hinv (readyFrame_true _)
    hinvS (readySame_true _) (freeFrame_none _ _ _) (blocks_raceFree h) (fun _ h ↦ h.elim) he hcg m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, hs, hso⟩, hsv⟩ := hpost.inOrder hu he
  refine ⟨fun p hp hpH ↦ ?_, hsv⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), hs p hpH, runClaims_blocks h ht,
    get?_blocksLoop h.ok]

/-- **A block dispatch over buffers on the machine**: the job of `n` tasks, each buffer of at most
`n` blocks; `drain` leaves every buffer byte as `val x p`. -/
theorem bufs_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {bs : List Buf} (hb : BufsOk bs) {I : Type} {decode : DataMem → I} {val : I → BitVec 64 → UInt8}
    {Rd : BitVec 64 → Prop} (hR : ∀ b ∈ bs, ∀ p, InRange b.base b.size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ b ∈ bs, ∀ i < 8, ¬ InRange b.base b.size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {job : Job}
    (hn : ∀ b ∈ bs, b.G ≤ job.tasks) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (blocksW (bufsRanges bs))) (hinvS : InvSame (sameOff H) Inv)
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (blocksEff (bufsRanges bs) decode val) (sameOff H)
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T job 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (BufsPost bs decode val S H σ T lines) := by
  intro m hP
  refine (blocks_site (hd := hd) (blocksOk_bufs hb hR hdec hcell hcellR) hH hinv hinvS hjob hcg m hP).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost, hsv⟩
  refine ⟨hpc, hsp, fun p hp hpH ↦ ?_, hsv⟩
  rw [hpost p hp hpH]
  by_cases hc : ∃ b ∈ bs, InRange b.base b.size p
  · rw [ite_eq_left ((bufs_cover hb hn).2 hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' ↦ hc ((bufs_cover hb hn).1 h')), ite_eq_right hc]

/-- **`witness::run`'s dispatch**: `drain`, entered with `run`'s job of `nBlocks` tasks published
and the counter at `0`, leaves every byte of the column's states (and of the extent's blocks) as
`val x p`, `x` the inputs at the start, and every other byte as it was, outside the scratch stack,
the counter and the heap's scratch `H`. The hypotheses: `drain`'s return on the job, the trampoline's
contract with the effect `blocksEff`, the buffers apart and within memory, the inputs `Rd` apart
from them and from `H`, and the written blocks at most `nBlocks`. The trampoline's contract and
`drain`'s entry assume the job's invariant `SiteInv ws rs`: `ws` the environment's words
(`runWords …`), `rs` the regions the trampoline reads (the inputs, the padding lanes, its `.rodata`
constants), which reads no byte a claim writes (`siteInv_frame`); and the stack apart from the
job's bytes (`SiteJ`). -/
theorem run_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {col : BitVec 64} {slots nBlocks : Nat} {extent : Option (BitVec 64 × Nat)}
    (hb : BufsOk (runBufs col slots nBlocks extent))
    (hw : ∀ e, extent = some e → e.2 ≤ nBlocks)
    {I : Type} {decode : DataMem → I} {val : I → BitVec 64 → UInt8} {Rd : BitVec 64 → Prop}
    (hR : ∀ b ∈ runBufs col slots nBlocks extent, ∀ p, InRange b.base b.size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ b ∈ runBufs col slots nBlocks extent, ∀ i < 8,
      ¬ InRange b.base b.size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {data vt : BitVec 64}
    {ws rs : List (BitVec 64 × Nat)}
    (hHw : ∀ w ∈ ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ b ∈ runBufs col slots nBlocks extent, ∀ i < b.size, ¬ H (b.base + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S T tbs off (forEachJob runTrampoline data vt nBlocks) cell
      (SiteInv ws rs (runBufs col slots nBlocks extent)) (SiteJ ws rs (runBufs col slots nBlocks extent))
      (fun _ _ ↦ True) (blocksEff (bufsRanges (runBufs col slots nBlocks extent)) decode val) (sameOff H)
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (forEachJob runTrampoline data vt nBlocks) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob runTrampoline data vt nBlocks) cell 0 w0 m ∧
        SiteInv ws rs (runBufs col slots nBlocks extent) m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, SiteJ ws rs (runBufs col slots nBlocks extent) p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ SiteJ ws rs (runBufs col slots nBlocks extent) p)
      (BufsPost (runBufs col slots nBlocks extent) decode val S H σ T lines) := by
  refine bufs_site (hd := hd) hb hR hdec hcell hcellR hH (fun b hb' ↦ ?_) (siteInv_frame hb)
    (siteInv_sameOff hHw hHr hHb) hjob hcg
  cases extent with
  | none =>
    simp only [runBufs, List.mem_singleton] at hb'
    subst hb'; exact Nat.le_refl _
  | some e =>
    simp only [runBufs, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · exact Nat.le_refl _
    · exact hw e rfl

/-- **`Witness::from_committed`'s dispatch**: `drain`, entered with its job of `written` tasks
published and the counter at `0`, leaves every byte of the extent's blocks as `val x p`, `x` the
committed column's words at the start, and every other byte as it was, outside the scratch stack,
the counter and the heap's scratch `H` (each task allocates its inputs and its block's state). The
job's invariant is `SiteInv ws rs`, `ws` the environment's words (`fromCommittedWords …`), `rs`
the committed column and the trampoline's constants. -/
theorem fromCommitted_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {ext : BitVec 64} {written : Nat} (hb : BufsOk [extBuf ext written])
    {I : Type} {decode : DataMem → I} {val : I → BitVec 64 → UInt8} {Rd : BitVec 64 → Prop}
    (hR : ∀ p, InRange ext (extBuf ext written).size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ i < 8, ¬ InRange ext (extBuf ext written).size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, Rd p → ¬ H p) {T w0 : Nat} {data vt : BitVec 64}
    {ws rs : List (BitVec 64 × Nat)}
    (hHw : ∀ w ∈ ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ b ∈ [extBuf ext written], ∀ i < b.size, ¬ H (b.base + BitVec.ofNat 64 i))
    (hjob : JobSpec rt S T tbs off (forEachJob fromCommittedTrampoline data vt written) cell
      (SiteInv ws rs [extBuf ext written]) (SiteJ ws rs [extBuf ext written])
      (fun _ _ ↦ True) (blocksEff (bufsRanges [extBuf ext written]) decode val) (sameOff H)
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off)
    (hd : DrainReturnAt rt S cell off T (forEachJob fromCommittedTrampoline data vt written) 0 w0 σ tbs lines) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob fromCommittedTrampoline data vt written) cell 0 w0 m ∧
        SiteInv ws rs [extBuf ext written] m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, SiteJ ws rs [extBuf ext written] p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ SiteJ ws rs [extBuf ext written] p)
      (BufsPost [extBuf ext written] decode val S H σ T lines) := by
  refine bufs_site (hd := hd) hb (fun b hb' ↦ ?_) hdec (fun b hb' ↦ ?_) hcellR hH (fun b hb' ↦ ?_)
    (siteInv_frame hb) (siteInv_sameOff hHw hHr hHb) hjob hcg
  all_goals (simp only [List.mem_singleton] at hb'; subst hb')
  · exact hR
  · exact hcell
  · exact Nat.le_refl _

end

end ProverAsm.Runtime
