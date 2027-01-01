module

public import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# What a later call may write or free, after a step at the real runtime

- `PoolNames.unique`: a state has one pool: the threads, the addresses, the thread-local blocks and the lines are its words;
- `NameStep V St r H d r1 H1 d1`: the clauses of `SharedStep` on the names: what the step writes of the held memory is what `V` names (`wr`), and the names at the
  end are the start's or are from memory that the step may take (`next`, `nextF`). `St`: the call's stack.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Prove
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)

@[expose] public section

/-- **The names over a step** that frees none of the shared memory's blocks. -/
structure NameStep [Kraken.Labels] (V : ExecVocab) (St : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop) (d : MachineData) (r1 : RtState)
    (H1 : BitVec 64 → Prop) (d1 : MachineData) : Prop where
  wr : ∀ q, ¬ Source r d (fun _ ↦ False) q → ¬ St q → ¬ V.writes r d.dmem H q → d1.dmem.get? q = d.dmem.get? q
  next : ∀ q, V.writes r1 d1.dmem H1 q → V.writes r d.dmem H q ∨ Source r d (fun _ ↦ False) q
  nextF : ∀ b, V.frees r1 d1.dmem H1 b → V.frees r d.dmem H b ∨ ∀ i < b.2, Source r d (fun _ ↦ False) (b.1 + BitVec.ofNat 64 i)

end

public section

section
variable [Kraken.Labels] {σ : RtState} {tb cell cell' : BitVec 64} {off : Nat} {M M' : BitVec 64 → Prop} {d : DataMem} {T T' : Nat} {p p' wp wp' : BitVec 64}
  {sc sc' : Scratches} {l l' : BitVec 64 × Nat}

omit [Kraken.Labels] in
/-- A byte that holds `0` as a 1-byte word. -/
theorem zero_byte {a : BitVec 64} (h : WordAt d a 1 0) : d.get? a = some 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.1 0 (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
  have hw : wordOf d a 1 = v.toNat := by
    simp only [ProverAsm.Runtime.wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hv]
    rfl
  rw [hv]
  congr 1
  apply UInt8.toNat.inj
  rw [← hw, h.2]
  rfl

theorem topologyAt_unique (h : TopologyAt T d) (h' : TopologyAt T' d) : T = T' := by
  obtain ⟨a, b, h1, h2, -, h3, -⟩ := h
  obtain ⟨a', b', h1', h2', -, h3', -⟩ := h'
  rw [h3, h3', h1.2.symm.trans h1'.2, h2.2.symm.trans h2'.2]

omit [Kraken.Labels] in
theorem scratchAt_unique (h : ScratchAt d cell l) (h' : ScratchAt d cell l') : l = l' :=
  Prod.ext (BitVec.eq_of_toNat_eq (h.2.2.1.2.symm.trans h'.2.2.1.2)) (h.2.1.2.symm.trans h'.2.1.2)

/-- **The pool's names are words of the state.** -/
theorem PoolNames.unique (h : PoolReady σ T p wp cell sc d) (ho : sc.off = off) (h' : PoolNames σ tb cell off M' d T' p' wp' sc') (h2 : 2 ≤ T) :
    T' = T ∧ p' = p ∧ wp' = wp ∧ sc'.off = sc.off ∧ ∀ i < T, sc'.tbs i = sc.tbs i ∧ sc'.lines i = sc.lines i := by
  obtain rfl := topologyAt_unique h.1.1 h'.2.2.1.1.1
  have a := (h.1.2.1 h2).pool
  have a' := (h'.2.2.1.1.2.1 h2).pool
  obtain rfl : p' = p := BitVec.eq_of_toNat_eq (a'.1.2.symm.trans a.1.2)
  have e : wp' = wp := BitVec.eq_of_toNat_eq (a'.2.2.2.2.2.2.2.1.2.symm.trans a.2.2.2.2.2.2.2.1.2)
  have eo : sc'.off = sc.off := h'.2.1.trans ho.symm
  refine ⟨rfl, rfl, e, eo, fun i hi ↦ ?_⟩
  have s := h.1.2.2.2.1 i hi
  have s' := h'.2.2.1.1.2.2.2.1 i hi
  have et : sc'.tbs i = sc.tbs i := s'.2.2.2.2.1.symm.trans s.2.2.2.2.1
  have hs := s'.1
  rw [et, eo] at hs
  exact ⟨et, scratchAt_unique hs s.1⟩

/-- **The threads' blocks are off the statics that a set-up writes**, at any names of the state's pool. -/
theorem ReadyState.words (h : ReadyState σ tb cell off M d) (hp : PoolReady σ T p wp cell' sc d) : WordsOff T σ.tls off := by
  intro i h0 hi
  rcases h.pool with hc | ⟨T', p', wp', sc', -, rfl, h3, h5, -⟩
  · exact absurd (hc.threads 1 Nat.one_pos) ((hp.2.2.2.1 (by omega)).2.1 1 Nat.one_pos (by omega))
  · obtain rfl := topologyAt_unique h3.1.1 hp.1.1
    exact (h5 (by omega)).words.congr (fun j hj ↦ (h3.1.2.2.2.1 j hj).2.2.2.2.1) i h0 hi

/-- The names in a larger memory. -/
theorem PoolNames.mono (h : PoolNames σ tb cell off M d T p wp sc) (hM : ∀ q, M q → M' q) : PoolNames σ tb cell off M' d T p wp sc :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun q hq ↦ (h.2.2.2.2 q hq).imp_left (hM q)⟩

/-- **With a pool, a later call writes only the pool's bytes**, and `TABLE` if it is not built. -/
theorem names_warm {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {q : BitVec 64} (h : PoolReady σ T p wp cell sc d) (ho : sc.off = off) (h2 : 2 ≤ T)
    (hq : (readyVocab tb cell off σs ms).writes σ d H q) :
    PoolMem p wp T d q ∨ LateOwn σ T sc.tbs q ∨ StartStatic q ∨ (∃ i < T, InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q) ∨
      TableCold d ∧ InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes q := by
  rcases hq with (⟨hn, -⟩ | ⟨⟨hu, -⟩, -⟩ | ⟨T', p', wp', sc', h2', hn, hq⟩) | hq
  · exact absurd ⟨T, h.1.1⟩ hn
  · exact absurd (hu.2.symm.trans (h.1.2.1 h2).pool.2.1.2) (by decide)
  · obtain ⟨rfl, rfl, rfl, eo, hs⟩ := PoolNames.unique h ho hn h2
    rcases hq with hq | hq | ⟨b, hb, hq⟩
    · exact .inl hq
    · rcases lateMem_iff.1 hq with (⟨i, h0, hi, hq⟩ | ⟨i, h0, hi, hq⟩) | hq
      · exact .inr (.inl (.inl ⟨i, h0, hi, (hs i hi).1 ▸ hq⟩))
      · exact .inr (.inl (.inr ⟨i, h0, hi, (hs i hi).1 ▸ hq⟩))
      · exact .inr (.inr (.inl hq))
    · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
      have hi := List.mem_range.1 hi
      obtain ⟨e1, e2⟩ := hs i hi
      rw [e1, e2, eo] at hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact .inr (.inr (.inr (.inl ⟨i, hi, .inl hq⟩)))
      · rw [List.mem_singleton.1 hb] at hq
        exact .inr (.inr (.inr (.inl ⟨i, hi, .inr hq⟩)))
  · exact .inr (.inr (.inr (.inr hq)))

/-- **With a pool, a later call frees only the threads' lines.** -/
theorem frees_warm {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {b : HeapBlock} (h : PoolReady σ T p wp cell sc d) (ho : sc.off = off) (h2 : 2 ≤ T)
    (hb : (readyVocab tb cell off σs ms).frees σ d H b) : ∃ i < T, b = lineBlock (sc.lines i) := by
  rcases hb with ⟨⟨hu, -⟩, -⟩ | ⟨T', p', wp', sc', h2', hn, hb⟩
  · exact absurd (hu.2.symm.trans (h.1.2.1 h2).pool.2.1.2) (by decide)
  · obtain ⟨rfl, rfl, rfl, eo, hs⟩ := PoolNames.unique h ho hn h2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ⟨i, List.mem_range.1 hi, by rw [(hs i (List.mem_range.1 hi)).2]⟩

/-- **Without a pool, with `TOPOLOGY`'s threads not one**: what the setup may write. -/
theorem names_cold {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {q : BitVec 64} (hc : PoolUninit d) (hsc : TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ l) d)
    (hT : ∃ T, TopologyAt T d) (hq : (readyVocab tb cell off σs ms).writes σ d H q) :
    PoolToStart d ∧ (InRange (addrOf poolLabel) 16 q ∨ InStatics (spawnStatics tb) q ∨ StartStatic q ∨ InScratch (scratchCell tb off) l q) ∨
      TableCold d ∧ InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes q := by
  rcases hq with (⟨hn, -⟩ | ⟨hu, hq⟩ | ⟨T', p', wp', sc', h2', hn, hq⟩) | hq
  · exact absurd hT hn
  · refine .inl ⟨hu, hq.imp_right (.imp_right (.imp_right fun ⟨l', ⟨h1, _⟩, hx⟩ ↦ ?_))⟩
    obtain rfl : l' = l := scratchAt_unique (h1 0 Nat.one_pos).1 (hsc 0 Nat.one_pos).1
    exact hx
  · exact absurd (hc.2.symm.trans (hn.2.2.1.1.2.1 h2').pool.2.1.2) (by decide)
  · exact .inr hq

theorem frees_cold {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {b : HeapBlock} (hc : PoolUninit d) (hsc : TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ l) d)
    (hb : (readyVocab tb cell off σs ms).frees σ d H b) : PoolToStart d ∧ b = lineBlock l := by
  rcases hb with ⟨hu, l', ⟨h1, -⟩, rfl⟩ | ⟨T', p', wp', sc', h2', hn, hb⟩
  · exact ⟨hu, congrArg lineBlock (scratchAt_unique (h1 0 Nat.one_pos).1 (hsc 0 Nat.one_pos).1 : l' = l)⟩
  · exact absurd (hc.2.symm.trans (hn.2.2.1.1.2.1 h2').pool.2.1.2) (by decide)

end

section
variable [Kraken.Labels] {V : ExecVocab} {St W : BitVec 64 → Prop} {r r1 r2 : RtState} {H H1 H2 : BitVec 64 → Prop} {d d1 d2 : MachineData}

theorem NameStep.refl : NameStep V St r H d r H d := ⟨fun _ _ _ _ ↦ rfl, fun _ ↦ .inl, fun _ ↦ .inl⟩

theorem NameStep.trans (h : NameStep V St r H d r1 H1 d1) (h' : NameStep V St r1 H1 d1 r2 H2 d2) (mv : RtMove W (fun _ ↦ False) r d r1 d1) :
    NameStep V St r H d r2 H2 d2 := by
  have src : ∀ q, Source r1 d1 (fun _ ↦ False) q → Source r d (fun _ ↦ False) q := fun q ↦ mv.source fun _ hf ↦ hf.elim
  refine ⟨fun q h1 h2 h3 ↦ (h'.wr q (fun hx ↦ h1 (src q hx)) h2 fun hx ↦ (h.next q hx).elim h3 h1).trans (h.wr q h1 h2 h3), fun q hq ↦ ?_, fun b hb ↦ ?_⟩
  · exact (h'.next q hq).elim (h.next q) fun hx ↦ .inr (src q hx)
  · exact (h'.nextF b hb).elim (h.nextF b) fun hx ↦ .inr fun i hi ↦ src _ (hx i hi)

end

end

#guard_axioms PoolNames.unique
#guard_axioms names_warm
#guard_axioms names_cold

end ProverAsm.Contract.Prove.EntryImage
