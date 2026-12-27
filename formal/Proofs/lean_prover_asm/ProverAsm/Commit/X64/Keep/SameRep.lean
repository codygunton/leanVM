module

public import ProverAsm.Commit.X64.Keep.ClaimRead
import ProverAsm.Heavy

/-!
# The Merkle sink's representation up to the flags' place

`SinkCodeSteps` relates the machine's memory to the model's state by a `Rep` with three fields of its own: `init`,
`reads` and `final`. The machine's flags' block need not be where the model puts it, and memory can become unmapped. So
`sameRep` asks for neither: the machine's memory agrees on the job's bytes with some renaming of the model's memory
(`MerkleSame`: the flags' block anywhere in `Arena`).

- `sameRep_init`, `sameRep_reads`, `sameRep_final`: the three fields, for any job's bytes `J` and heap `H`. `reads` has
  no premise on the bytes that are not the job's: they may be unmapped.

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

/-- The builder's header is of the job's bytes. -/
theorem readJ_hdr {q : BitVec 64} (h : Hdr (frameAt m0 1344) q) : readJ m0 lanes pin q := by
  obtain ⟨i, hi, rfl⟩ := h
  have hin : InRange (frameAt m0 1344) mbBytes (frameAt m0 1344 + BitVec.ofNat 64 i) := Runtime.inRange_add hi
  by_cases hp : PtrWord (frameAt m0 1344) (frameAt m0 1344 + BitVec.ofNat 64 i)
  · exact .inr (.inl hp)
  · exact .inl (.inl ⟨hin, hp⟩)

end

end

#guard_axioms sameRep_of_same
#guard_axioms sameRep_reads

end ProverAsm.Commit.X64.Keep
