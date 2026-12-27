module

public import ProverAsm.Commit.X64.Absorb.OnceCut
public import ProverAsm.Commit.X64.Keep.SegXchg
import ProverAsm.Runtime.Mono

/-!
# The cut of a sink call after `Once::call`

`SinkCodeSteps` asks for segments in which `Once::call`, which uses the runtime's memory, is the last step.

- `ClaimCut`: the machine right after the call's `Once::call` returned. `ClaimAt`: the machine at the claim's `xchgb`.
- `claimCut_sees`: at the cut the runtime is in a state `σ'` that the call returned, and `SinkSees` holds of it: the
  flags' new block is the job's heap and is live in `σ'`. The builder's blocks stay live.

Between two segments other calls take steps. `ClaimCut` does not survive them: it fixes the memory by `OnceInitPost`,
which names all changes since `initialize`'s entry, and the flags as clear. `Keep/SegBack.lean` has the return in a
changed memory.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- **A sink call right after `Once::call` returned**, entered at `m`: `absorb`'s cut `InitBack`, `absorb` entered at
`m1` by the closure's tail jump. -/
def ClaimCut [Host] (rt : Runtime) (S Sc : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (ka ki : Nat) (m : MachineData) (s : MachineState) : Prop :=
  ∃ m1, Sink.Tail m m1 ∧
    Absorb.InitBack rt S Sc σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs ka ki s

/-- **A sink call at its claim's `xchgb`** (`absorb`'s `cX`), entered at `m`. -/
def ClaimAt [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (ka : Nat) (m : MachineData) (s : MachineState) : Prop :=
  ∃ m1, Sink.Tail m m1 ∧ ∃ g, AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
    (Absorb.PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {Rd Wr : BitVec 64 → Prop} {m : MachineData}

variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins}

omit [Host] in
/-- The rows' bytes are data memory. -/
theorem rows_mapped {d : DataMem} {a : BitVec 64} (h : KsAt d a xs) {q : BitVec 64} (hq : InRange a (8 * xs.length) q) :
    (d.get? q).isSome := by
  have hlen : ∀ l : List K, (l.flatMap K.toBytes).length = 8 * l.length := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
      omega
  have hv := h.2 (q - a).toNat (by rw [hlen]; exact hq)
  rw [← eq_add_of_inRange hq] at hv
  rw [hv]; rfl

/-- **The state of the runtime at the cut** (`Absorb.InitBack.runtime`), for a call with the read bytes in its job that
started at `σ₀`: `SinkSees` holds of a state `σ'` that the call returned, in the memory there; the job's heap is one
block, the flags, clear, live in `σ'` and new; the blocks and threads of `σ₀` stay. -/
theorem claimCut_sees {cx : Ctx} {a : BitVec 64} {Ss Sc ka ki : Nat} {σ₀ : RtState} {k first : Nat} {xs : List K}
    (hR : reg m .rdi = frameAt m0 296 ∧ word m.dmem (frameAt m0 296) = frameAt m0 1344)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ₀ k first xs m) {s : MachineState}
    (hs : ClaimCut rt Ss Sc σ₀ st np up ups fp done first xs ka ki m s) :
    ∃ σ' f n, SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
        (merkleHeap (frameAt m0 1344)) xs σ' m s.data.dmem ∧ KeepsLive σ₀ σ' ∧ SameThreads σ₀ σ' ∧
      merkleHeap (frameAt m0 1344) s.data.dmem = [(f, n)] ∧ (f, n) ∈ σ'.live ∧ (f, n) ∉ σ₀.live ∧
      ∀ i < n, s.data.dmem.get? (f + BitVec.ofNat 64 i) = some 0 := by
  obtain ⟨m1, ht, hs⟩ := hs
  obtain ⟨σ', f, n, hrt', hkl, hth, hown, hunm, hol, hl, hnl, hflags⟩ := hs.runtime
  obtain ⟨hrt, -, -, -, hks, hInv, -, -, -, -, -, -, hJo, -, -, hrown, -, -, -, hfr, -⟩ := hpre
  have hp : reg m1 .rdi = frameAt m0 1344 := by rw [ht.2.2.1, hR.1]; exact hR.2
  have hum : ∀ q, Unm m1 q → (m.dmem.get? q).isNone := fun q hq ↦ by unfold Unm at hq; rwa [ht.1] at hq
  -- a byte that was data memory and not the runtime's is not the runtime's now
  have hno : ∀ q, ¬ σ₀.own q → (m.dmem.get? q).isSome → ¬ σ'.own q := fun q h1 h2 h3 ↦ by
    rcases hown q h3 with h | h
    · exact h1 h
    · rw [Option.isNone_iff_eq_none.mp (hum q h)] at h2; cases h2
  have hheap : merkleHeap (frameAt m0 1344) s.data.dmem = [(f, n)] := by
    obtain ⟨hw, hu, hu8, -⟩ := hol
    rw [hp] at hw hu hu8
    have h304 : wordOf s.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbOnce) 4 = 0 := by
      have := hw.2
      unfold off at this
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have hf : flagsPtr (frameAt m0 1344) s.data.dmem = f := by
      show BitVec.ofNat 64 (wordOf s.data.dmem (off (frameAt m0 1344) 288) 8) = _
      rw [wordOf_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hn : flagsLen (frameAt m0 1344) s.data.dmem = n := by
      unfold off at hu8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hu8
      exact wordOf_of_usizeAt hu8
    unfold merkleHeap
    rw [ite_eq_left h304, hf, hn]
  have hJm : ∀ q, readJ m0 lanes pin q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq
    · exact (hInv.1 q hq).2.2.2
    · by_cases hw : PtrWord (frameAt m0 1344) q
      swap
      · exact (hInv.1 q (.inl ⟨hdrW_slot hq, hw⟩)).2.2.2
      have := hInv.2.2.1 _ hw
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← eq_add_of_inRange hw] at this
  refine ⟨σ', f, n, ⟨hrt', fun b hb ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩, hkl, hth, hheap, hl, hnl,
    fun i hi ↦ (hflags i hi).1⟩
  · rw [hheap, List.mem_singleton] at hb; rw [hb]; exact hl
  · rcases hq with hq | hq | ⟨w, hw, -⟩
    · exact (hown q hq).elim (fun h ↦ hfr q (.inl h)) fun h ↦ hfr q (.inr (.inl (hum q h)))
    · exact (hunm q hq).elim (fun h ↦ hfr q (.inl h)) fun h ↦ hfr q (.inr (.inl (hum q h)))
    · exact absurd hw (Nat.not_lt_zero _)
  · rcases hq with hq | hq | hq | ⟨b, hb, hq⟩
    · exact hno q (hrt.2.2.2.1 q hq) (mapped_of_scratchRet hrt.1 hq)
    · refine hno q ?_ (rows_mapped hks hq)
      have := hrown _ hq
      unfold off at this
      rwa [← eq_add_of_inRange hq] at this
    · exact hno q (hJo q hq).1 (hJm q hq)
    · rw [hheap, List.mem_singleton] at hb
      subst hb
      have := (hflags _ hq).2
      rwa [← eq_add_of_inRange hq] at this

end

end

#guard_axioms claimCut_sees

end ProverAsm.Commit.X64.Keep
