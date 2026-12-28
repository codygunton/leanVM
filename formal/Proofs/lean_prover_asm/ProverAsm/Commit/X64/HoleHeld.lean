module

public import ProverAsm.Contract.Prove.HoldAlloc
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Commit.X64.Finish.Flag
public import ProverAsm.Commit.X64.Finish.Nodes
public import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# `finish` and `add_root` leave the hole alone

The contracts of `MerkleBuilder::finish` and of `add_root` do not say that the hole stays unmapped (`HoleKept`). Their
proofs hold for each runtime. So they hold for the runtime that also owns the hole's unmapped bytes and keeps them as
they are (`Runtime.hold`, with `holeSet`), and there the end of the call has the fact.

- `holeSet`, `holeSet_at`: the hole's bytes that are not data memory at a call are held there.
- `finishSpecH_of`: `finish`'s contract with `HoleKept` (`FinishSpecH`).
- `addRootSpecH_of`: `add_root`'s contract with `HoleKept` (`AddRootSpecH`).
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open LeanVM.Protocol (Digest256)

@[expose] public section

/-- **The hole's bytes that are not data memory in `m`**, as a set of held bytes. -/
def holeSet (σ : RtState) (m : MachineData) : HoldSet where
  F q := InHole q ∧ (m.dmem.get? q).isNone
  L := []
  d₀ := m.dmem
  tls := σ.tls
  thr := σ.thr

section
variable {σ σ' : RtState} {m m' : MachineData} {S : Nat} {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat}

theorem holeSet_live : (σ'.hold (holeSet σ m)).live = σ'.live := by
  simp [RtState.hold, holeSet]

theorem holeSet_some {q : BitVec 64} (h : (m.dmem.get? q).isSome) : ¬ (holeSet σ m).F q := fun hq =>
  isNone_not_some hq.2 h

/-- If the hole's bytes are held to the end, the hole is left alone. -/
theorem holeKept_of_held (h : Held (holeSet σ m) σ' m'.dmem) : HoleKept m m' := fun _ hp hn => h.isNone ⟨hp, hn⟩ hp

theorem handed_unhold (h : Handed S (σ.hold (holeSet σ m)) (σ'.hold (holeSet σ m)) G m m' p n) :
    Handed S σ σ' G m m' p n := by
  refine ⟨h.1, h.2.1, fun i hi => ⟨?_, fun ho => (h.2.2 i hi).2.1 (.inl ho), (h.2.2 i hi).2.2⟩⟩
  rcases (h.2.2 i hi).1 with (hx | hx) | hx | hx
  · exact .inl hx
  · exact .inr (.inl hx.2)
  · exact .inr (.inl hx)
  · exact .inr (.inr hx)

end

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {m : MachineData} {S : Nat}

/-- **At each call the hole's unmapped bytes are held.** -/
theorem holeSet_at (h : RtPre rt S σ m) : HeldAt (holeSet σ m) S σ m := by
  obtain ⟨h1, -, h3, -, h7, -⟩ := h
  refine { same := fun _ _ => rfl, mapped := fun q hq hh => absurd hq.1 hh, hole := fun q hq _ => hq.2,
           own := fun q hq hh => absurd hq.1 hh, vis := fun b hb _ i hi => holeSet_some ((h3.2.2 b hb).1 i hi),
           hid := fun b hb => absurd hb List.not_mem_nil, disj := h3.2.1, threads := ⟨rfl, rfl⟩,
           stack := fun q hq hs => ?_, got := fun l hl i hi => holeSet_some ((h7.1 l hl).1.1 i hi) }
  obtain ⟨i, hi, rfl⟩ := range_offset hs
  exact holeSet_some (h1.2.2 i hi) hq

/-- `Regions` of data memory at the runtime that holds the hole's bytes. -/
theorem regions_holeSet {rs : List (BitVec 64 × Nat)} (h : Regions σ m S rs)
    (hm : ∀ r ∈ rs, ∀ i < r.2, (m.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    Regions (σ.hold (holeSet σ m)) m S rs :=
  ⟨fun r hr => ⟨(h.1 r hr).1, fun i hi ho => ho.elim ((h.1 r hr).2.1 i hi) (holeSet_some (hm r hr i hi)),
    (h.1 r hr).2.2⟩, h.2⟩

end

/-! ## `MerkleBuilder::finish` -/

section
variable [Host] {rt : Runtime} {S lanes : Nat} {E : Bool → Prop}

/-- **`finish`'s contract, with `E` of the direction flag at its return and the hole left alone.** -/
def FinishSpecH (rt : Runtime) (S lanes : Nat) (E : Bool → Prop) : Prop :=
  ∀ σ st np up ups fp, SpecOrStop (Kraken.label! finishLabel) (FinishPre rt S lanes σ st np up ups fp)
    fun m m' ↦ FinishPost rt S σ st np up ups fp m m' ∧ E m'.df ∧ HoleKept m m'

/-- **`finish` leaves the hole alone**, from its contract for each set of held bytes. -/
theorem finishSpecH_of (h : ∀ H, FinishSpecF (rt.hold H) S lanes E) : FinishSpecH rt S lanes E := by
  intro σ st np up ups fp m ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hF := holeSet_at h1
  refine (h _ (σ.hold (holeSet σ m)) st np up ups fp m ⟨h1.hold hF, h2, h3, h4, h5,
    regions_holeSet h6 fun r hr i hi => ?_, fun r hr h0 => by rw [holeSet_live]; exact h7 r hr h0, h8⟩).mono
    fun s hs => hs.imp_left fun ⟨a, b, hp, hE⟩ => ?_
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact h5 i hi
    rcases List.mem_cons.mp (show r ∈ (reg m .rsi, builderBytes) ::
        (builderRegions (reg m .rsi) np up ups fp st).tail from hr) with rfl | hr
    · exact h4 i hi
    · exact (h1.2.2.1.2.2 r (h7 r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))).1 i hi
  · obtain ⟨σ', t, np', q1, q2, q3, q4, cap, q5, q6, q7, q8, q9, q10⟩ := hp
    obtain ⟨r, rfl, hr, hH⟩ := RtPostRel.unhold q2 hF
    rw [holeSet_live] at q6 q9 q10
    rw [holeSet_live] at q9 q10
    exact ⟨a, b, ⟨r, t, np', q1, hr, fun q hq ho => q3 q hq (.inl ho), q4, cap, q5, q6, q7, handed_unhold q8, q9, q10⟩,
      hE, holeKept_of_held hH⟩

end

/-! ## `add_root` -/

section
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

theorem proverStateAt_live {σ σ' : RtState} {d : DataMem} {a : BitVec 64} {sponge : Sponge} {proof : List UInt8}
    {openings : List (List UInt8)} {h : PsHeap} (hl : σ'.live = σ.live)
    (hp : ProverStateAt σ d a sponge proof openings h) : ProverStateAt σ' d a sponge proof openings h := by
  unfold ProverStateAt BytesVecAt BlocksLive at *
  rw [hl]
  exact hp

/-- The `ProverState`'s bytes are data memory. -/
theorem proverStateAt_mapped {σ : RtState} {d : DataMem} {a : BitVec 64} {sponge : Sponge} {proof : List UInt8}
    {openings : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ d a sponge proof openings h) :
    Mapped d a psSize := fun i hi => by
  obtain ⟨hfs, ⟨⟨h0, h8, h16, -⟩, -⟩, ⟨o0, o8, o16, -⟩, -⟩ := hp
  have hi : i < 288 := hi
  have W : ∀ {j v : Nat} {x : BitVec 64}, WordAt d x 8 v → x = a + BitVec.ofNat 64 j → j ≤ i → i < j + 8 →
      (d.get? (a + BitVec.ofNat 64 i)).isSome := fun {j v x} hw hx h1 h2 => by
    have := hw.1 (i - j) (by omega)
    rwa [hx, ProverAsm.Runtime.add_ofNat_add, show j + (i - j) = i by omega] at this
  by_cases h1 : i < 240
  · exact ProverAsm.Transcript.X64Tier.FsAt.mapped hfs i h1
  by_cases h2 : i < 248
  · exact W (j := 240) h0 rfl (by omega) (by omega)
  by_cases h3 : i < 256
  · exact W (j := 248) h8 (ProverAsm.Runtime.add_ofNat_add a 240 8) (by omega) (by omega)
  by_cases h4 : i < 264
  · exact W (j := 256) h16 (ProverAsm.Runtime.add_ofNat_add a 240 16) (by omega) (by omega)
  by_cases h5 : i < 272
  · exact W (j := 264) o0 rfl (by omega) (by omega)
  by_cases h6 : i < 280
  · exact W (j := 272) o8 (ProverAsm.Runtime.add_ofNat_add a 264 8) (by omega) (by omega)
  · exact W (j := 280) o16 (ProverAsm.Runtime.add_ofNat_add a 264 16) (by omega) (by omega)

variable [Host] {rt : Runtime} {S : Nat}

/-- **`add_root`'s contract, with the hole left alone.** For a proof shorter than `2^61` bytes a stop is a failed
allocation. -/
def AddRootSpecH (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h root, SpecOrAllocIf (proof.length < 2 ^ 61) (Kraken.label! addRootSym)
    (AddRootPre rt S σ sponge proof openings h root)
    fun m m' ↦ AddRootPost rt S σ sponge proof openings h root m m' ∧ HoleKept m m'

/-- **`add_root` leaves the hole alone**, from its contract for each set of held bytes. -/
theorem addRootSpecH_of (hA : ∀ H σ sponge proof openings h root,
    SpecOrAllocIf (proof.length < 2 ^ 61) (Kraken.label! addRootSym)
      (AddRootPre (rt.hold H) S σ sponge proof openings h root)
      (AddRootPost (rt.hold H) S σ sponge proof openings h root)) : AddRootSpecH rt S := by
  intro σ sponge proof openings h root m ⟨⟨p1, p2, p3, p4, p5, p6, p7⟩, p8, p9, p10⟩
  have hF := holeSet_at p3
  refine (hA _ (σ.hold (holeSet σ m)) sponge proof openings h root m ⟨⟨p1, p2, p3.hold hF,
    proverStateAt_live holeSet_live p4, p5, fun q hq ho => ho.elim (p6 q hq) (holeSet_some ?_), p7⟩, p8, p9, p10⟩).mono
    fun s hs => hs.imp_left fun ⟨a, b, σ', pv, q1, q2, q3, q4, q5, q6, q7⟩ => ?_
  · obtain ⟨r, hr, hin⟩ := hq
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact proverStateAt_mapped p4 i hi
    · exact ProverAsm.Transcript.X64Tier.BytesAt.mapped p8 i hi
    · refine ProverAsm.Transcript.X64Tier.BytesAt.mapped p10 i ?_
      rw [ProverAsm.Commit.X64.Finish.length_digestBytes]
      exact hi
  · obtain ⟨r, rfl, hr, hH⟩ := RtPostRel.unhold q1 hF
    refine ⟨a, b, ⟨r, pv, hr, proverStateAt_live holeSet_live.symm q2, fun b => ?_,
      q4.imp_right fun hq b hb => handed_unhold (hq b hb), fun q hq ho => q5 q hq (.inl ho), q6, q7⟩,
      holeKept_of_held hH⟩
    have := q3 b
    rwa [holeSet_live, holeSet_live] at this

end

#guard_axioms finishSpecH_of
#guard_axioms addRootSpecH_of

end

end ProverAsm.Commit.X64
