module

public import ProverAsm.Commit.X64.Keep.SameRep
import ProverAsm.Heavy

/-!
# From the representation to the sink's precondition at a call

A claim of the Merkle sink starts from `SinkCallPre`: the machine's precondition of a call (`SinkCallAt`, `RtFresh`),
and the job's `Inv`, `Pre`, `Done` and `Fits` at the machine's memory. In a dispatch a call gets the job's clauses at
the model's state instead (`SinkCodeSteps.start`), with a representation. `readCallPre_of_rep` joins the two for the
job with the read bytes.

- `sameRep_agree`: the machine's memory and a renaming of the model's agree on what the sink reads: the builder's own
  bytes, its header, its nodes and counters, and the flags' block, which the job's heap holds once allocated.
- `sameRep_merkle`: the machine's memory meets the sink's invariant, and represents the run's configuration from
  itself.
- `sameRep_pre`, `sameRep_fits`: a block's `Pre` and `Fits` at the model's state hold at the machine's memory. `¬ Done`
  follows from `Pre`: the block's task is at its first step.

No premise says that memory stays mapped, or where the flags' block is. The call's stack is not a premise here:
`SinkCallAt` puts it off the job's bytes and heap, and that is all a claim's precondition asks.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The representation read at the machine's memory -/

/-- **The invariant holds in memory that agrees on the builder's own bytes and the flags' pointer.** -/
theorem inv_of_agree {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d d' : DataMem}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (h : ∀ q, MerkleOwn p base units uptr N cut tabs q → d'.get? q = d.get? q)
    (hp : ∀ i < 8, d'.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i)) = d.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d' := by
  obtain ⟨hown, hat, hptr, htab, hnw, hap⟩ := hi
  have hr : ∀ q, MerkleRead p units N tabs q → d.get? q = d'.get? q := fun q hq ↦ (h q (merkleRead_own hq)).symm
  refine ⟨fun q hq ↦ ?_, hat.congr hr, fun i hi' ↦ by rw [hp i hi']; exact hptr i hi',
    fun t ht ↦ bytesAt_congr (htab t ht)
      (fun i hi' ↦ (hr _ (.inr (.inr ⟨t, ht, Runtime.inRange_add hi'⟩))).symm), hnw, hap⟩
  obtain ⟨h1, h2, h3, h4⟩ := hown q hq
  exact ⟨h1, h2, h3, by rw [h q hq]; exact h4⟩

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **What the machine's memory `M` shares with a renaming `d` of the model's**: the builder's own bytes, the header,
the nodes and counters, and the flags' block once allocated. The job's bytes hold the header, the nodes and counters
(`hJ`); its heap holds the flags' block (`hH`) and reads only the header (`hHr`). -/
theorem sameRep_agree (hJ : ∀ q, Hdr p q ∨ InBuilder base uptr N cut q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    ∃ d, MerkleSame p Arena Free d s.1 ∧ (∀ q, MerkleOwn p base units uptr N cut tabs q → M.get? q = d.get? q) ∧
      (∀ i < mbBytes, M.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) ∧
      (∀ q, InBuilder base uptr N cut q → M.get? q = d.get? q) ∧
      (OnceDone p d → ∀ i < flagsLen p d,
        M.get? (flagsPtr p d + BitVec.ofNat 64 i) = d.get? (flagsPtr p d + BitVec.ofNat 64 i)) := by
  obtain ⟨-, d, hd, hO, ha⟩ := h
  have hhdr : ∀ q, Hdr p q → M.get? q = d.get? q := fun q hq ↦ ha q (.inl (hJ q (.inl hq)))
  have hs : ∀ i < mbBytes, M.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ hhdr _ ⟨i, hi, rfl⟩
  have hHM : H M = H d := hHr d M hhdr
  have hf : OnceDone p d → ∀ i < flagsLen p d,
      M.get? (flagsPtr p d + BitVec.ofNat 64 i) = d.get? (flagsPtr p d + BitVec.ofNat 64 i) := by
    intro ho i hi
    have hmem : (flagsPtr p d, flagsLen p d) ∈ H M := by rw [hHM]; exact hH d ho
    exact ha _ (.inr ⟨_, hmem, Runtime.inRange_add hi⟩)
  exact ⟨d, hd, fun q hq ↦ ha q (.inl (hO q hq)), hs, fun q hq ↦ ha q (.inl (hJ q (.inr hq))), hf⟩

/-- **The machine's memory represents the model's configuration**: from a representation, the machine's memory meets
the sink's invariant and represents, from itself as start memory, the configuration the run invariant gives, every task
outside the window at its first step or done and each held by one claim at most. The builder's nodes and counters are
off `Free` (`hF`), so the renaming keeps them. -/
theorem sameRep_merkle (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q) (hJ : ∀ q, Hdr p q ∨ InBuilder base uptr N cut q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    MerkleInv p base units uptr N cut lh tabs Arena Free M ∧ ∃ x,
      Rep cx p base uptr N cut M Arena Free first0 (M, s.2) x ∧
      (∀ t, t / wt ≠ first0 / wt → AtStart (x.2 t) ∨ x.2 t = .done) ∧ HoldOne s.2 := by
  obtain ⟨d, hd, hown, hs, hb, hf⟩ := sameRep_agree hJ hH hHr h
  obtain ⟨e, ls⟩ := s
  obtain ⟨⟨hi, d0, x, hR, hout, h1⟩, -⟩ := h
  exact ⟨inv_of_agree (merkle_invSame base units uptr N cut lh tabs e d hd.symm hi) hown
    fun i hi' ↦ hs _ (by unfold mbFlagsPtr mbBytes; omega), x,
    rep_reanchor (rep_of_same hL hF hd.symm hR) hs hb hf, hout, h1⟩

/-- **A block ready in the model's state is ready in the machine's memory**: `MerklePre`. -/
theorem sameRep_pre (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q) (hJ : ∀ q, Hdr p q ∨ InBuilder base uptr N cut q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) {w f : Nat} {blk : Nat → List K}
    {xs : List K} (hP : MerklePre cx p base uptr N cut Arena Free w blk f xs s.1) :
    MerklePre cx p base uptr N cut Arena Free w blk f xs M := by
  obtain ⟨d, hd, -, hs, hb, hf⟩ := sameRep_agree hJ hH hHr h
  obtain ⟨hxs, d0, x, hR, hst, hq⟩ := hP
  exact ⟨hxs, M, x, rep_reanchor (rep_of_same hL hF hd.symm hR) hs hb hf, hst, hq⟩

/-- **A block that fits in the model's state fits in the machine's memory**: `MerkleFits` reads only the header. -/
theorem sameRep_fits (hJ : ∀ q, Hdr p q ∨ InBuilder base uptr N cut q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sameRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) {k f words : Nat}
    (hfit : MerkleFits p k f words s.1) : MerkleFits p k f words M := by
  obtain ⟨d, hd, -, hs, -⟩ := sameRep_agree hJ hH hHr h
  have hfd := (hd.fits_iff k f words).mpr hfit
  have h1 : mbRows p M = mbRows p d := hdr_word hs (by decide)
  have h2 : mbLeaves p M = mbLeaves p d := hdr_word hs (by decide)
  have h3 : mbCutW p M = mbCutW p d := hdr_word hs (by decide)
  have h4 : flagsLen p M = flagsLen p d := hdr_word hs (by decide)
  have h5 : OnceDone p M ↔ OnceDone p d := by unfold OnceDone; rw [hdr_word hs (by decide)]
  simp only [MerkleFits, h1, h2, h3, h4, h5]
  exact hfd

end

/-! ## The call -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **The representation gives the job's invariant and the run's configuration at the machine's memory**, for the job
with the read bytes at each window. -/
theorem readRep_merkle (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (a : BitVec 64) {w : Nat}
    {M : DataMem} {s : DataMem × (Claim → MLoc)} (hM : readRep cx σ0 T sc lanes m0 pin w M s) :
    (readJob cx σ0 T sc lanes m0 msg pin a).Inv M ∧ ∃ x,
      Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut M
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (M, s.2) x ∧
      (∀ t, t / 2 ^ (cx.sh.h - cx.sh.b - pin.b) ≠
        2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) / 2 ^ (cx.sh.h - cx.sh.b - pin.b) →
          AtStart (x.2 t) ∨ x.2 t = .done) ∧ HoldOne s.2 :=
  sameRep_merkle (layout_of_pin h hS hps)
    (fun q hq => ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1)
    (fun _ hq => hq.elim readJ_hdr fun hq => .inl (.inr (.inr (.inr (.inl hq)))))
    (fun _ ho => mem_merkleHeap ho) merkleHeap_hdr hM

/-- **A call of the sink in a dispatch meets the sink's precondition** (`SinkCallPre`, which `claim_seg_read` takes),
for the job with the read bytes: the machine's part at the call `m` with the runtime at `σ` (`SinkCallAt`, `RtFresh`),
its memory representing the model's state `s`, and at `s` the block's `Pre` and `Fits`. The other premises of
`SinkCodeSteps.start` are not used. -/
theorem readCallPre_of_rep (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {w : Nat} {σ : RtState} {k first : Nat} {xs : List K}
    {m : MachineData} {s : DataMem × (Claim → MLoc)}
    (hc : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) σ first xs m)
    (hf : RtFresh (readJob cx σ0 T sc lanes m0 msg pin a) σ m.dmem) (hM : readRep cx σ0 T sc lanes m0 pin w m.dmem s)
    (hP : (readJob cx σ0 T sc lanes m0 msg pin a).Pre first xs s.1)
    (hfit : (readJob cx σ0 T sc lanes m0 msg pin a).Fits k first xs.length s.1) :
    Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩ := hc
  have hL := layout_of_pin h hS hps
  have hJ : ∀ q, Hdr (frameAt m0 1344) q ∨ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut q → readJ m0 lanes pin q :=
    fun _ hq => hq.elim readJ_hdr fun hq => .inl (.inr (.inr (.inr (.inl hq))))
  have hInv := (readRep_merkle h hS hps a hM).1
  have hPm := sameRep_pre hL (fun q hq => ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1) hJ
    (fun _ ho => mem_merkleHeap ho) merkleHeap_hdr hM hP
  have hlv : mbLeaves (frameAt m0 1344) m.dmem = 2 ^ cx.sh.h := (inv_leaves hInv).trans (by rw [hcx.hh])
  refine ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hPm, fun hd => ?_,
    sameRep_fits hJ (fun _ ho => mem_merkleHeap ho) merkleHeap_hdr hM hfit, hdf, hal, hsJ, hJo, hHl, hoff, hrown,
    hrgot, hrJ, hrH, hf, hHS⟩
  obtain ⟨-, d0, x, hR, hst, -⟩ := hPm
  exact ((merkleDone_iff_at hL hR hlv first).mp hd).2 hst

end

end

#guard_axioms inv_of_agree
#guard_axioms sameRep_merkle
#guard_axioms sameRep_pre
#guard_axioms sameRep_fits
#guard_axioms readRep_merkle
#guard_axioms readCallPre_of_rep

end ProverAsm.Commit.X64.Keep
