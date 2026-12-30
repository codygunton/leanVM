module

public import ProverX64V3Clmul.Shim.StartK.Contract
import ProverX64V3Clmul.Shim.Inv

/-!
# The random statics in memory that keeps their bytes

`randomStatics_congr`: their values are the same. `RandomInit.later`: the entry's facts of `hashmap_random_keys` hold at a later point.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (InRegions)

public section

/-- A word whose bytes are kept. -/
theorem wordAt_same {d1 d2 : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d1 a n v)
    (hk : ∀ i < n, d2.get? (a + BitVec.ofNat 64 i) = d1.get? (a + BitVec.ofNat 64 i)) : WordAt d2 a n v :=
  ⟨fun i hi ↦ by rw [hk i hi]; exact h.1 i hi, by rw [ProverAsm.Runtime.wordOf_congr hk]; exact h.2⟩

/-- The random statics' values in memory that keeps their bytes. -/
theorem randomStatics_congr [Kraken.Labels] {d1 d2 : DataMem} (h : RandomStatics d1)
    (hW : ∀ r ∈ hrkWrites, ∀ i < r.2, d2.get? (r.1 + BitVec.ofNat 64 i) = d1.get? (r.1 + BitVec.ofNat 64 i)) :
    RandomStatics d2 := by
  have hA : ((Kraken.label! hrkAvail).toBitVec, 1) ∈ hrkWrites := by simp [hrkWrites, getrandomStatics, hrkAvail]
  have hI : ((Kraken.label! hrkInsecure).toBitVec, 1) ∈ hrkWrites := by
    simp [hrkWrites, getrandomStatics, hrkInsecure]
  have hD : ((Kraken.label! hrkDevice).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites, getrandomStatics, hrkDevice]
  obtain ⟨⟨b, hb, h1⟩, ⟨b', hb', h2⟩, h3⟩ := h
  exact ⟨⟨b, hb, wordAt_same h1 fun i hi ↦ hW _ hA i hi⟩, ⟨b', hb', wordAt_same h2 fun i hi ↦ hW _ hI i hi⟩,
    h3.imp (fun h ↦ wordAt_same h fun i hi ↦ hW _ hD i (by simp only; omega))
      fun h ↦ wordAt_same h fun i hi ↦ hW _ hD i (by simp only; omega)⟩

/-- What `hashmap_random_keys` only reads is data memory. -/
theorem randomInit_mapped [Kraken.Labels] {S : Nat} {σ : RtState} {m : MachineData} (h : RandomInit S σ m) :
    ∀ r ∈ hrkReads, Mapped m.dmem r.1 r.2 := by
  obtain ⟨-, hv, ho, ⟨hl, hg⟩, -, -, -, -, -, hop, hj0, hj1, hc, ht, -⟩ := h
  have hjt : ∀ {t : Label} {f : Nat → Label}, JumpAt m.dmem t f → Mapped m.dmem (Kraken.label! t).toBitVec 152 :=
    fun {t f} hj i hi ↦ by
      obtain ⟨v, hw, -⟩ := hj (i / 4) (by omega)
      have := hw.1 (i % 4) (by omega)
      rwa [ProverAsm.Model.End.Repr.addr_add, show 4 * (i / 4) + i % 4 = i by omega] at this
  intro r hr
  simp only [hrkReads, hrkLibcSyms, hrkImageReads, List.mem_append, List.mem_cons, List.mem_map, List.mem_nil_iff,
    or_false] at hr
  rcases hr with ((rfl | rfl) | ⟨l, (hl' | rfl), rfl⟩) | rfl | rfl | rfl | rfl
  · exact hv.1
  · exact ht
  · exact (hl l (by simpa [hrkLibcSyms] using hl')).1
  · exact hg.elim (fun h ↦ h.1) fun h ↦ h.1
  · exact hop.1
  · exact hjt hj0
  · exact hjt hj1
  · exact hc

/-- **`hashmap_random_keys`' entry facts at a later point** `m'`: its statics valid there and data memory, what it only
reads unchanged, RSP `8` modulo `16`, a stack inside the first one and no more of the runtime's memory in its bytes. -/
theorem RandomInit.later [Kraken.Labels] {S S' : Nat} {σ σ' : RtState} {m m' : MachineData} (h : RandomInit S σ m)
    (hs : RandomStatics m'.dmem) (hr : AgreeOn m.dmem m'.dmem hrkReads) (hrsp : (rspOf m').toNat % 16 = 8)
    (hx : ∀ p, InRegions hrkRegions p → ¬ scratchRet m' S' p ∧ ¬ σ'.own p) : RandomInit S' σ' m' := by
  obtain ⟨-, hv, ho, ⟨hl, hg⟩, hpw, hap, hreg, -, hgw, hop, hj0, hj1, hc, ht, hpe⟩ := h
  have hm : ∀ {r : BitVec 64 × Nat}, r ∈ hrkReads → ∀ i < r.2,
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun hr' i hi ↦ hr _ hr' i hi
  have hslot : ∀ l ∈ hrkLibcSyms ++ ["getrandom"], (gotAddr l, 8) ∈ hrkReads := fun l hl' ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl', rfl⟩))
  have hjt : ∀ {t : Label} {f : Nat → Label}, ((Kraken.label! t).toBitVec, 152) ∈ hrkReads → JumpAt m.dmem t f →
      JumpAt m'.dmem t f := fun ht' hj i hi ↦ by
    obtain ⟨v, hw, he⟩ := hj i hi
    refine ⟨v, wordAt_same hw fun j hj' ↦ ?_, he⟩
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact hm ht' _ (by simp only; omega)
  have hmp : ∀ {r : BitVec 64 × Nat}, r ∈ hrkReads → Mapped m.dmem r.1 r.2 → Mapped m'.dmem r.1 r.2 :=
    fun hr' h' i hi ↦ by rw [hm hr' i hi]; exact h' i hi
  refine ⟨hs, wordAt_same hv fun i hi ↦ hm (r := (_, 8)) (by simp [hrkReads]) i hi, wordAt_same ho fun i hi ↦ ?_,
    ⟨fun l hl' ↦ wordAt_same (hl l hl') fun i hi ↦ hm (hslot l (List.mem_append_left _ hl')) i hi,
      hg.imp (fun h' ↦ wordAt_same h' fun i hi ↦ hm (hslot _ (by simp)) i hi)
        fun h' ↦ wordAt_same h' fun i hi ↦ hm (hslot _ (by simp)) i hi⟩, hpw, hap,
    fun r hr' ↦ ⟨(hreg r hr').1, fun i hi ↦ hx _ ⟨r, hr', inRange_of (hreg r hr').1 hi⟩⟩, hrsp, hgw,
    wordAt_same hop fun i hi ↦ hm (r := (gotAddr "open64", 8)) (by simp [hrkReads, hrkImageReads]) i hi,
    hjt (by simp [hrkReads, hrkImageReads]) hj0, hjt (by simp [hrkReads, hrkImageReads]) hj1,
    hmp (r := (_, 16)) (by simp [hrkReads, hrkImageReads]) hc, hmp (r := (_, 24)) (by simp [hrkReads]) ht, hpe⟩
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Model.End.Repr.addr_add]
  exact hm (r := ((Kraken.label! hrkOsTable).toBitVec, 24)) (by simp [hrkReads]) _ (by simp only; omega)

end

end ProverX64V3Clmul.Shim.StartK
