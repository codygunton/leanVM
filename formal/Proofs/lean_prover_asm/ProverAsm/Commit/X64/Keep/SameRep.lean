module

public import ProverAsm.Commit.X64.Keep.FirstData
import ProverAsm.Heavy

/-!
# The Merkle sink's representation up to the flags' place

`SinkCodeSteps` relates the machine's memory to the model's state by a `Rep` with three fields of its own: `init`,
`reads` and `final`. `sinkRep` (`Keep/SinkRep.lean`) keeps the model's memory mapped in the machine's, so it holds only
while the machine's flags' block is where the model puts it, and its `reads` takes that all memory stays mapped.
`sameRep` takes neither: the machine's memory agrees on the job's bytes with some renaming of the model's memory
(`MerkleSame`: the flags' block anywhere in `Arena`).

- `sameRep_init`, `sameRep_reads`, `sameRep_final`: the three fields, for any job's bytes `J` and heap `H`. `reads` has
  no premise on the bytes that are not the job's: they may be unmapped.
- `readRep_init`, `readRep_reads`, `readRep_final`: the fields for the job with the read bytes (`readJob`, `readJ`) at
  each window. The pins are those of Keep's start.
- `first_rep`: the machine's memory at `transform`'s first call represents the model's first state.

The other fields of `SinkCodeSteps` stay open.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The representation -/

/-- **The Merkle sink's representation up to the flags' place**, the window the `wt` tasks from `first0`: the model's
state meets the run invariant (`MQ`), and the machine's memory `M` agrees on the job's bytes (`JobByte J H`), which
hold the builder's own, with some renaming `d` of the model's memory (`MerkleSame`). -/
def sameRep (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (first0 wt : Nat)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (M : DataMem)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s ∧ ∃ d, MerkleSame p Arena Free d s.1 ∧
    (∀ q, MerkleOwn p base units uptr N cut tabs q → J q) ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q

/-- The Merkle heap reads only the builder's header. -/
theorem merkleHeap_hdr {p : BitVec 64} (d d' : DataMem) (h : ∀ q, Hdr p q → d'.get? q = d.get? q) :
    merkleHeap p d' = merkleHeap p d := by
  have e : ∀ o n, o + n ≤ mbBytes → wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
    fun o n ho ↦ wordOf_congr fun i hi ↦ h _ ⟨o + i, by omega, add_ofNat_add _ _ _⟩
  simp only [merkleHeap, flagsPtr, flagsLen]
  rw [e mbOnce 4 (by decide), e mbFlagsPtr 8 (by decide), e mbFlagsLen 8 (by decide)]

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **Any renaming of the model's memory represents it**, the flags' block at another place of `Arena` included. -/
theorem sameRep_of_same {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (hO : ∀ q, MerkleOwn p base units uptr N cut tabs q → J q)
    (h : MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s) (hs : MerkleSame p Arena Free M s.1) :
    sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s :=
  ⟨h, M, hs, hO, fun _ _ ↦ rfl⟩

/-- `init`: a run invariant's memory represents itself. -/
theorem sameRep_init {s : DataMem × (Claim → MLoc)} (hO : ∀ q, MerkleOwn p base units uptr N cut tabs q → J q)
    (h : MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H s.1 s :=
  sameRep_of_same hO h (MerkleSame.refl _)

/-- `final`: the renaming of the model's memory agrees with the machine's on the job's bytes. -/
theorem sameRep_final {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    ∃ d, MerkleSame p Arena Free d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q :=
  let ⟨_, d, hd, _, ha⟩ := h
  ⟨d, hd, ha⟩

/-- **`reads`**: a change outside the job's bytes keeps the representation, the heap `H` reading only the header
(`hHr`), which is the job's (`hJ`). -/
theorem sameRep_reads (hJ : ∀ q, Hdr p q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M M' : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    (hs : ∀ q, JobByte J H M q → M'.get? q = M.get? q) :
    sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M' s := by
  obtain ⟨hq, d, hd, hO, ha⟩ := h
  have hH : H M' = H M := hHr M M' fun q hq' ↦ hs q (.inl (hJ q hq'))
  refine ⟨hq, d, hd, hO, fun q hb ↦ ?_⟩
  have hb' : JobByte J H M q := by
    rcases hb with hb | ⟨b, hbH, hin⟩
    · exact .inl hb
    · exact .inr ⟨b, hH ▸ hbH, hin⟩
  rw [hs q hb', ha q hb']

end

/-! ## The job with the read bytes -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **The representation for the job with the read bytes**, at the window `w` of the `2^pin.b`, `1` the lowest:
`2^(h - b - pin.b)` tasks from task `2^(h - b - pin.b) · (w - 1)`. -/
def readRep (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins)
    (w : Nat) : DataMem → DataMem × (Claim → MLoc) → Prop :=
  sameRep cx (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (readJ m0 lanes pin)
    (merkleHeap (frameAt m0 1344))

/-- The builder's header is of the job's bytes. -/
theorem readJ_hdr {q : BitVec 64} (h : Hdr (frameAt m0 1344) q) : readJ m0 lanes pin q := by
  obtain ⟨i, hi, rfl⟩ := h
  have hin : InRange (frameAt m0 1344) mbBytes (frameAt m0 1344 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  by_cases hp : PtrWord (frameAt m0 1344) (frameAt m0 1344 + BitVec.ofNat 64 i)
  · exact .inr (.inl hp)
  · exact .inl (.inl ⟨hin, hp⟩)

/-- **`init` for the job with the read bytes**: memory with the window ready represents the model's first state. -/
theorem readRep_init (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) (a : BitVec 64) (w : Nat) {blkR : Nat → List K} (d : DataMem)
    (hd : (readJob cx σ0 T sc lanes m0 msg pin a).Ready (keepArgs m0 msg pin.b w pin.buf).firstRow
      (keepArgs m0 msg pin.b w pin.buf).windowRows cx.sh.b blkR d) :
    readRep cx σ0 T sc lanes m0 pin w d (d, l0) := by
  have hh : codeLogOf m0 = cx.sh.h := hcx.hh.symm
  have hbb : cx.sh.b + pin.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact (b_of_pin h hps).2
  have hwr : (keepArgs m0 msg pin.b w pin.buf).windowRows =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    show 2 ^ (codeLogOf m0 - pin.b) = _
    rw [hh, ← Nat.pow_add]; congr 1; omega
  refine sameRep_init (s := (d, l0)) (fun _ hq ↦ .inl hq)
    (mq_of_window (layout_of_pin h hS hps) ?_ ?_ (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hd)
  · show (keepArgs m0 msg pin.b w pin.buf).windowRows * (w - 1) = _
    rw [hwr, Nat.mul_right_comm]
  · rw [hwr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **`reads` for the job with the read bytes**: memory with the same bytes of the job represents the same state.
Nothing is asked of the other bytes, mapped or not. -/
theorem readRep_reads (w : Nat) (M M' : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readRep cx σ0 T sc lanes m0 pin w M s)
    (hs : ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M'.get? q = M.get? q) :
    readRep cx σ0 T sc lanes m0 pin w M' s :=
  sameRep_reads (fun _ hq ↦ readJ_hdr hq) merkleHeap_hdr h hs

/-- **`final` for the job with the read bytes**: on the job's bytes the machine's memory is the model's up to the job's
`Same`. -/
theorem readRep_final (a : BitVec 64) (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readRep cx σ0 T sc lanes m0 pin w M s) :
    ∃ d, (readJob cx σ0 T sc lanes m0 msg pin a).Same d s.1 ∧
      ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M.get? q = d.get? q :=
  sameRep_final h

/-- **The machine's memory at `transform`'s first call represents the model's first state**, the window the topmost. -/
theorem first_rep {k : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg)
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    readRep cx σ0 T sc lanes m0 pin (2 ^ pin.b) s.data.dmem (s.data.dmem, l0) := by
  obtain ⟨σ, lines, -, hD, -⟩ := first_data (Sr := 0) h hS hR hG hX hcx hs a
  obtain ⟨⟨σp, dp, hps⟩, -⟩ := hs
  have hk : (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf).blockLog T = cx.sh.b := hcx.hb.symm
  have hr := hD.1.1
  rw [hk] at hr
  exact readRep_init h hS hps hcx a _ _ hr

end

end

#guard_axioms sameRep_of_same
#guard_axioms sameRep_reads
#guard_axioms readRep_init
#guard_axioms readRep_reads
#guard_axioms readRep_final
#guard_axioms first_rep

end ProverAsm.Commit.X64.Keep
