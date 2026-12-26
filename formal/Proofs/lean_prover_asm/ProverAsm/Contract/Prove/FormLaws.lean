module

public import ProverAsm.Contract.Prove.FormPool
public import ProverAsm.Contract.Prove.DispatchFrame
public import ProverAsm.Contract.Prove.PoolStart

/-!
# What a walk between two dispatches needs of the pool's words

`EnvVocab.Laws`: the bytes a dispatch reads and writes, and the pool's state, depend only on the bytes it reads;
`TOPOLOGY`, `POOL` and the read-only data are among them; a scratch's line is among the bytes it writes, and live if not
empty; `TOPOLOGY` in memory names the state's threads; `Same` composes. `poolLaws`: they hold of this line's words
(`poolVocab`).

`EnvVocab.ImageKeeps`: the law that the producer of `Image` owes.

* `source_outer`: a byte that a call may take or hand out, given nothing, is the runtime's, unmapped, or one that its
  dispatches may write.
* `not_line_of_off`: a block that is not empty and off the dispatches' writes is no scratch's line, so no dispatch frees
  it.
-/

namespace ProverAsm.Contract.Prove.Form

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

/-- **The laws of the pool's words.** -/
structure EnvVocab.Laws [Kraken.Labels] (V : EnvVocab) : Prop where
  bytes_congr : ∀ {E : V.Env} {d d' : DataMem}, (∀ q, V.Reads E d q → d'.get? q = d.get? q) →
    ∀ p, V.Bytes E d' p ↔ V.Bytes E d p
  writes_congr : ∀ {E : V.Env} {d d' : DataMem}, (∀ q, V.Reads E d q → d'.get? q = d.get? q) →
    ∀ p, V.Writes E d' p ↔ V.Writes E d p
  state_keep : ∀ {E : V.Env} {σ : RtState} {d d' : DataMem}, V.State E σ d →
    (∀ q, V.Reads E d q → d'.get? q = d.get? q) → Kept d d' →
    (∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone) → LiveApart σ d' → V.State E σ d'
  state_threads : ∀ {E : V.Env} {σ : RtState} {d : DataMem} {T : Nat}, V.State E σ d → TopologyAt T d →
    V.threads E = T
  lines_writes : ∀ {E : V.Env} {d : DataMem}, ∀ b ∈ V.lines E, ∀ p, InRange b.1 b.2 p → V.Writes E d p
  lines_live : ∀ {E : V.Env} {σ : RtState} {d : DataMem}, V.State E σ d → ∀ b ∈ V.lines E, 0 < b.2 → b ∈ σ.live
  topology_reads : ∀ {E : V.Env} {d : DataMem} {i : Nat}, i < 24 →
    V.Reads E d (addrOf topologyLabel + BitVec.ofNat 64 i)
  pool_reads : ∀ {E : V.Env} {d : DataMem} {i : Nat}, i < 16 → V.Reads E d (addrOf poolLabel + BitVec.ofNat 64 i)
  ro_reads : ∀ {E : V.Env} {d : DataMem} {p : BitVec 64}, InRegions proveRo p → V.Reads E d p
  ro_mapped : ∀ {E : V.Env} {σ : RtState} {d : DataMem} {p : BitVec 64}, V.State E σ d → InRegions proveRo p →
    (d.get? p).isSome
  same_refl : ∀ E : V.Env, V.Same E E
  same_trans : ∀ {E E' E'' : V.Env}, V.Same E E' → V.Same E' E'' → V.Same E E''

/-- **The law of `Image`**, which each line's producer proves: what the link and the loader fix holds again at a callee
whose stack is on the caller's, for a pool of the same dispatcher, in memory that keeps the mapped bytes and agrees on
the read-only data `proveRo`. So every byte that `Image` reads must be in `proveRo`: `Reads.frameOff` keeps `proveRo`
off what the calls write, and no other clause does it for `Image`. -/
@[expose] def EnvVocab.ImageKeeps [Kraken.Labels] (V : EnvVocab) : Prop :=
  ∀ {E E' : V.Env} {S S' : Nat} {m m' : MachineData}, V.Image E S m →
    (∀ cell tb off, V.On E cell tb off → V.On E' cell tb off) →
    (∀ p, scratchRet m' S' p → scratchRet m S p) → Kept m.dmem m'.dmem →
    (∀ p, InRegions proveRo p → m'.dmem.get? p = m.dmem.get? p) → V.Image E' S' m'

/-- **The laws hold of this line's words.** -/
theorem poolLaws [Kraken.Labels] (I : PoolEnv → Nat → MachineData → Prop) : (poolVocab I).Laws where
  bytes_congr h p := PoolEnv.bytes_congr h p
  writes_congr h p := PoolEnv.writes_congr h p
  state_keep {_ _ d _} hst h hk hh hla m' hm' := by
    subst hm'
    exact PoolEnv.State.keep (hst { m' with dmem := d } rfl) h hk hh hla
  state_threads {_ _ d _} hst ht := by
    rcases (hst { regs := {}, dmem := d } rfl).1 with ⟨-, hT, hs, -⟩ | ⟨-, -, hs, -⟩
    · exact hT.symm.trans (topologyAt_unique hs.2.1.1.1 ht)
    · rcases hs.2.1 with h | h
      · exact topologyAt_unique h.1 ht
      · obtain ⟨-, -, -, -, h0, -⟩ := ht
        exact absurd (h0.2.symm.trans h.2) (by decide)
  lines_writes b hb p hp := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact .inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.2
      ⟨i, hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, hp⟩)))
  lines_live {E _ d} hst b hb h0 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_range] at hi
    have hp : 0 < ((PoolEnv.sc E).lines i).2 := Nat.pos_of_ne_zero fun h ↦ by
      unfold ProverAsm.Runtime.lineBlock at h0
      simp [h] at h0
    rcases (hst { regs := {}, dmem := d } rfl).1 with ⟨-, -, h, -⟩ | ⟨-, hT, h, -⟩
    · exact (h.2.1.1.2.2.2.1 i hi).2.1 hp
    · exact (h.2.2.1.2.2.2.2.2.2.2.2.1 i (by omega)).2.1 hp
  topology_reads hi := .inl (.inr (.inl (ProverAsm.Runtime.inRange_add hi)))
  pool_reads hi := .inl (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
  ro_reads hp := .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))))
  ro_mapped {E _ d p} hst hp := by
    have hr : ProveUninitReads (PoolEnv.cell E) (PoolEnv.tb E) (PoolEnv.sc E) d p :=
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))
    rcases (hst { regs := {}, dmem := d } rfl).1 with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
    · exact h.2.2.2.2.2.2.2 p (.inr hr)
    · exact h.2.2.2.2.2.2.2.2.2.2 p hr
  same_refl _ := ⟨le_refl _, fun _ _ ↦ rfl, fun h ↦ ⟨h, fun _ _ _ ↦ rfl⟩⟩
  same_trans h h' := ⟨le_trans h.1 h'.1, fun i hi ↦ (h'.2.1 i (lt_of_lt_of_le hi h.1)).trans (h.2.1 i hi), fun hu ↦
    ⟨(h'.2.2 (h.2.2 hu).1).1, fun i h0 hi ↦
      ((h'.2.2 (h.2.2 hu).1).2 i h0 (lt_of_lt_of_le hi h.1)).trans ((h.2.2 hu).2 i h0 hi)⟩⟩

section
variable [Kraken.Labels] {V : EnvVocab} {E : V.Env} {σ : RtState} {m : MachineData}

/-- **`TOPOLOGY` in memory that agrees on the bytes a dispatch reads.** -/
theorem EnvVocab.Laws.topology_keep (hV : V.Laws) {d d' : DataMem} {T : Nat}
    (hr : ∀ q, V.Reads E d q → d'.get? q = d.get? q) (h : TopologyAt T d) : TopologyAt T d' :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun _ hi ↦
    hr _ (hV.topology_reads (Nat.lt_of_lt_of_le hi (by decide)))

/-- **`POOL` not set up**, in memory that agrees on the bytes a dispatch reads. -/
theorem EnvVocab.Laws.uninit_iff (hV : V.Laws) {d d' : DataMem} (hr : ∀ q, V.Reads E d q → d'.get? q = d.get? q) :
    PoolUninit d' ↔ PoolUninit d := by
  have key : ∀ i < 4, d'.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) =
      d.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hr _ (hV.pool_reads (by omega))
  exact ⟨fun h ↦ ProverAsm.Runtime.WordAt.of_agree h fun i hi ↦ (key i hi).symm,
    fun h ↦ ProverAsm.Runtime.WordAt.of_agree h key⟩

/-- **A byte that a call which is given nothing may take or hand out** is the runtime's, unmapped, or one that a
dispatch may write. -/
theorem source_outer (hV : V.Laws) {p : BitVec 64} (h : Source σ m (Freed V E []) p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ V.Writes E m.dmem p := by
  rcases h with h | h | ⟨b, hb | hb, hp⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact absurd hb List.not_mem_nil
  · exact .inr (.inr (hV.lines_writes b hb p hp))

/-- **A block off the dispatches' writes is no scratch's line.** -/
theorem not_line_of_off (hV : V.Laws) {d : DataMem} {b : HeapBlock} (hpos : 0 < b.2)
    (h : ∀ i < b.2, ¬ V.Writes E d (b.1 + BitVec.ofNat 64 i)) : b ∉ V.lines E := fun hb ↦
  h 0 hpos (hV.lines_writes b hb _ (ProverAsm.Runtime.inRange_add hpos))

end

#guard_axioms poolLaws
#guard_axioms source_outer
#guard_axioms not_line_of_off

end

end ProverAsm.Contract.Prove.Form
