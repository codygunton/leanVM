module

public import ProverAsm.Commit.X64.Keep.PubEntry
public import ProverAsm.Commit.X64.Keep.SameRep
import ProverAsm.Heavy

/-!
# The fields `init`, `reads` and `final` of `SinkCodeSteps` for the published model

These fields speak only of memory and of the model's state. Here the representation is `readPRep` at a window `w`, the
job is `readJobP`, its bytes are `readJ`, and its heap is `merkleHeap`.

- `readPReady`: the `Pre` of the fields, the readiness of the window for `readJobP`.
- `samePRep_init`, `samePRep_reads`, `samePRep_final`: the fields for any job's bytes and heap. `reads` takes the bytes
  of the job in the old memory, as the field does. `samePRep_frame` takes those in the new memory. The heap reads only
  the builder's header, which is the job's, so the two heaps are equal.
- `readPRep_init`, `readPRep_reads`, `readPRep_final`: the fields for `readJobP`. `pubDataFields` joins them.

Not here: the fields that speak of the machine's run (`start`, `rep`, `seg` and those after them).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## Any job's bytes and heap -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- `init`: a run invariant's memory represents itself. -/
theorem samePRep_init {s : DataMem × (Claim → MLoc)} (hO : ∀ q, MerkleOwn p base units uptr N cut tabs q → J q)
    (h : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H s.1 s :=
  ⟨h, s.1, MerkleSame.refl _, hO, fun _ _ ↦ rfl⟩

/-- **`reads`**: a change outside the job's bytes keeps the representation. The heap `H` reads only the header (`hHr`),
which is the job's (`hJ`), so the job has the same bytes in both memories. -/
theorem samePRep_reads (hJ : ∀ q, Hdr p q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M M' : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    (hs : ∀ q, JobByte J H M q → M'.get? q = M.get? q) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M' s := by
  obtain ⟨hq, d, hd, hO, ha⟩ := h
  have hH : H M' = H M := hHr M M' fun q hq' ↦ hs q (.inl (hJ q hq'))
  refine ⟨hq, d, hd, hO, fun q hb ↦ ?_⟩
  have hb' : JobByte J H M q := by
    unfold JobByte at hb ⊢
    rwa [← hH]
  exact (hs q hb').trans (ha q hb')

/-- `final`: the renaming of the model's memory agrees with the machine's on the job's bytes. -/
theorem samePRep_final {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    ∃ d, MerkleSame p Arena Free d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q :=
  let ⟨_, d, hd, _, ha⟩ := h
  ⟨d, hd, ha⟩

end

/-! ## The job with the read bytes -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **The published model's `Pre` at the window `w`**: the window is ready for `readJobP`. The sink's invariant holds,
no row of the window is done, and each block has its `MerklePreP`: memory represents a configuration, or the flags are
allocated and no block is begun. It is the `Pre` that `WinRealized` gives to `SinkStepsRealized`, at the job
`readJobP`. It is also the `Pre` of `pubReadySteps` and `pubLinearizable`, so `SinkAdmissible` can use one `Pre` for the
three. -/
abbrev readPReady (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) (w : Nat) : DataMem → Prop :=
  (readJobP cx σ0 T sc lanes m0 msg pin a).Ready (keepArgs m0 msg pin.b w pin.buf).firstRow
    (keepArgs m0 msg pin.b w pin.buf).windowRows cx.sh.b
    (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)

/-- **`init`**: memory with the window ready represents the model's first state. -/
theorem readPRep_init (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) (a : BitVec 64) (w : Nat) (d : DataMem)
    (hd : readPReady cx σ0 T sc lanes m0 msg pin a w d) :
    readPRep cx σ0 T sc lanes m0 pin w d (d, MerkleInst.l0) := by
  have hh : codeLogOf m0 = cx.sh.h := hcx.hh.symm
  have hbb : cx.sh.b + pin.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact (b_of_pin h hps).2
  have hwr : (keepArgs m0 msg pin.b w pin.buf).windowRows =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    show 2 ^ (codeLogOf m0 - pin.b) = _
    rw [hh, ← Nat.pow_add]; congr 1; omega
  refine samePRep_init (s := (d, MerkleInst.l0)) (fun _ hq ↦ .inl hq)
    (mqP_of_window (layout_of_pin h hS hps) ?_ ?_ (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hd)
  · show (keepArgs m0 msg pin.b w pin.buf).windowRows * (w - 1) = _
    rw [hwr, Nat.mul_right_comm]
  · rw [hwr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **`reads`**: memory with the same bytes of the job represents the same state. The other bytes can change, or be
unmapped. -/
theorem readPRep_reads (w : Nat) (M M' : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRep cx σ0 T sc lanes m0 pin w M s)
    (hs : ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M'.get? q = M.get? q) :
    readPRep cx σ0 T sc lanes m0 pin w M' s :=
  samePRep_reads (fun _ hq ↦ readJ_hdr hq) merkleHeap_hdr h hs

/-- **`final`**: on the job's bytes the machine's memory is the model's up to `MerkleSame`. This is the `Same` of
`readJobP`, of `pubLinearizable` and of `WinRealized`. -/
theorem readPRep_final (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRep cx σ0 T sc lanes m0 pin w M s) :
    ∃ d, MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d s.1 ∧
      ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M.get? q = d.get? q :=
  samePRep_final h

/-- **The fields `init`, `reads` and `final` of `SinkCodeSteps`** for the published model at the window `w`, with the
representation `readPRep` and the precondition `readPReady`. -/
theorem pubDataFields (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) (a : BitVec 64) (w : Nat) :
    (∀ d, readPReady cx σ0 T sc lanes m0 msg pin a w d →
      readPRep cx σ0 T sc lanes m0 pin w d (d, MerkleInst.l0)) ∧
    (∀ M M' s, readPRep cx σ0 T sc lanes m0 pin w M s →
      (∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M'.get? q = M.get? q) →
      readPRep cx σ0 T sc lanes m0 pin w M' s) ∧
    ∀ M s, readPRep cx σ0 T sc lanes m0 pin w M s →
      ∃ d, MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d s.1 ∧
        ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M.get? q = d.get? q :=
  ⟨readPRep_init h hS hps hcx a w, readPRep_reads w, readPRep_final w⟩

end

end

#guard_axioms samePRep_reads
#guard_axioms readPRep_init
#guard_axioms readPRep_reads
#guard_axioms readPRep_final
#guard_axioms pubDataFields

end ProverAsm.Commit.X64.Keep
