module

public import ProverAsm.Runtime.X64.Worker.Meets

/-!
# The others' side of a worker's hand

What a worker's start relies on (`Others`) is what the other pinned threads keep:

- `seg_others`: a segment of ANOTHER worker's start is a step of the others for this worker. So `StartRely` is not
  assumed of the workers: each keeps it for the rest;
- `creator_others`: so is a stretch of the creator that leaves the handed bytes and `DTORS` alone, and keeps or drops
  its one reference;
- `did_keep`: what a worker's start has done (`WorkerDid`) stays, however the others run after its handle is published;
- `no_clash`: on the bytes that are neither shared nor the runtime's, the others' changes and the start's commute.

That the threads' places are apart is a hypothesis: the creator's layout gives it. So is one outside fact, `hkeys`: only
`pthread_key_delete` ends a key's life, and no other thread deletes a key that this thread made and has neither deleted
nor stored.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

public section

/-- The thread at `c` after the others left the memory `d'`, the runtime at `σ'`, and hold `x'` references. -/
@[expose] def moved (c : OneThread Nat) (d' : DataMem) (σ' : RtState) (x' : Nat) : OneThread Nat :=
  ⟨⟨{ c.st.data with dmem := d' }, c.st.pc⟩, σ', c.mine, x', c.keys, c.wrote⟩

section
variable [Kraken.Labels] {rt : Runtime} {Pk : PthreadKeys} {H Hu : Hand Nat} {c cu : OneThread Nat}
  {t tu : BitVec 64} {fr : BitVec 64 → Prop} {s' : MachineState} {σ' : RtState} {ks : Nat → Prop}

/-- **Another worker's segment, for this worker**: this one is at the cut `c`, the other at `cu`, in the same memory,
and the other's segment ends as `SegLeft` says. The other's own bytes and its `Thread`'s count are none of this
one's. -/
theorem seg_others (h : SegLeft rt Pk Hu cu fr s' σ' ks) (hd : cu.st.data.dmem = c.st.data.dmem) (hσ : cu.rt = c.rt)
    (hu : Shares Hu tu) (hug : ∀ d d', Hu.guar d d' → StartGuar d d') (hw : Shares H t) (hr : H.rely = StartRely t)
    (hap : Apart t 8 (addrOf dtorsKeyLabel) 8) (ht : NoWrap t 8) (hk : NoWrap (addrOf dtorsKeyLabel) 8)
    (hoff : ∀ q, cu.mine q ∨ InRange tu 8 q → ¬ c.Uses H q) (hsep : ∀ q, c.mine q ∨ H.ro q → ¬ H.atom q)
    (hmem : ∀ q, c.Uses H q → (c.st.data.dmem.get? q).isSome ∧ ¬ c.rt.own q)
    (hkeys : ∀ n, c.keys n → Pk.Live c.rt c.st.data.dmem n → Pk.Live σ' s'.data.dmem n) :
    Others rt Pk H c (moved c s'.data.dmem σ' c.aux) := by
  have same : ∀ q, c.Uses H q → ¬ InRange (addrOf dtorsKeyLabel) 8 q →
      s'.data.dmem.get? q = c.st.data.dmem.get? q := fun q hq hq' ↦ Classical.byContradiction fun hne ↦ by
    have h1 := h.changed q (by rw [hd]; exact (hmem q hq).1) (by rw [hσ]; exact (hmem q hq).2) (by rwa [hd])
    rcases h1 with h1 | h1
    · exact hoff q (.inl h1) hq
    · exact ((hu.atom q).mp h1).elim (fun h2 ↦ hoff q (.inr h2) hq) hq'
  have hg := hug _ _ h.guar
  rw [hd] at hg
  refine ⟨rfl, rfl, h.rt, fun q hq ↦ same q (hq.imp id .inl) fun h' ↦ hsep q hq ((hw.atom q).mpr (.inr h')), ?_,
    fun q hq h1 h2 ↦ ?_, fun b hb ⟨q, hq, hq'⟩ ↦ ?_, fun q hq hn ↦ h.hole q hq (by rwa [hd]), rfl, rfl, hkeys⟩
  · rw [hr]
    exact ⟨Nat.le_refl _, fun r hw' ↦ hw'.of_agree fun i hi ↦ same _ (.inr (.inr ((hw.atom _).mpr
      (.inl (inRange_at ht hi))))) (off_word ht hk hap hi), hg.1, hg.2⟩
  · rcases h.own q h2 with h3 | h3 | h3
    · exact h1 (hσ ▸ h3)
    · exact not_isNone_of_isSome (hmem q hq).1 (hd ▸ h3)
    · exact hoff q (.inl (h.gave q h3)) hq
  · rcases h.live b (hσ ▸ hb) with h1 | h1
    · exact h1
    · exact absurd hq' (hoff q (.inl (h.gave q (h1 q hq))))

/-- **The creator, for this worker**: a stretch of any other thread that writes none of this worker's bytes nor `DTORS`,
takes none of them for the runtime, and either leaves the count alone or drops one reference, the others then holding
one less. -/
theorem creator_others {d' : DataMem} {x' : Nat} (hr : H.rely = StartRely t) (hrt : RtAt rt σ' d')
    (hsame : ∀ q, c.mine q ∨ H.ro q ∨ InRange (addrOf dtorsKeyLabel) 8 q → d'.get? q = c.st.data.dmem.get? q)
    (hcount : (x' = c.aux ∧ ∀ i < 8, d'.get? (t + BitVec.ofNat 64 i) = c.st.data.dmem.get? (t + BitVec.ofNat 64 i)) ∨
      (c.aux = x' + 1 ∧ ∀ n, WordAt c.st.data.dmem t 8 (n + 1) → WordAt d' t 8 n))
    (hk : NoWrap (addrOf dtorsKeyLabel) 8) (hown : ∀ q, c.Uses H q → ¬ c.rt.own q → ¬ σ'.own q)
    (hlive : ∀ b ∈ c.rt.live, (∃ q, InRange b.1 b.2 q ∧ c.Uses H q) → b ∈ σ'.live)
    (hhole : ∀ q, InHole q → (c.st.data.dmem.get? q).isNone → (d'.get? q).isNone)
    (hkeys : ∀ n, c.keys n → Pk.Live c.rt c.st.data.dmem n → Pk.Live σ' d' n) :
    Others rt Pk H c (moved c d' σ' x') := by
  have hdt : ∀ i < 8, d'.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) =
      c.st.data.dmem.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    hsame _ (.inr (.inr (inRange_at hk hi)))
  refine ⟨rfl, rfl, hrt, fun q hq ↦ hsame q (hq.imp id .inl), ?_, hown, hlive, hhole, rfl, rfl, hkeys⟩
  rw [hr]
  refine ⟨?_, fun r hw ↦ ?_, fun hm i hi ↦ (hdt i hi).symm ▸ hm i hi, fun _ _ hw ↦ hw.of_agree hdt⟩
  · rcases hcount with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Nat.le_of_eq h1
    · show x' ≤ c.aux
      omega
  · rcases hcount with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · show WordAt d' t 8 (x' + r)
      rw [h1]
      exact hw.of_agree h2
    · refine h2 _ ?_
      rwa [h1, Nat.add_right_comm] at hw

/-- **No byte is changed by both** (the placement's case 1): over a segment and what the others do after it, a mapped
byte that is not the runtime's, not shared and not freed keeps the segment's change, or had none. So the two changes
commute on it. -/
theorem no_clash {c1 c' : OneThread Nat} (h : SegLeft rt Pk H c fr s' σ' ks) (ho : Others rt Pk H c1 c')
    (hd : c1.st.data.dmem = s'.data.dmem) (hm : c1.mine = fun q ↦ c.mine q ∧ ¬ fr q) {q : BitVec 64}
    (h1 : (c.st.data.dmem.get? q).isSome) (h2 : ¬ c.rt.own q) (h3 : ¬ H.atom q) (h4 : ¬ fr q) :
    c'.st.data.dmem.get? q = s'.data.dmem.get? q ∨ s'.data.dmem.get? q = c.st.data.dmem.get? q := by
  by_cases he : s'.data.dmem.get? q = c.st.data.dmem.get? q
  · exact .inr he
  · have hq := (h.changed q h1 h2 he).resolve_right h3
    exact .inl ((ho.2.2.2.1 q (.inl (by rw [hm]; exact ⟨hq, h4⟩))).trans (by rw [hd]))

/-- **After the publication**: what a worker's start has done stays, however the others run. -/
theorem did_keep {num e tb sp arg : BitVec 64} {n off : Nat} {d1 : DataMem} {c' : OneThread Nat}
    (hr : H.rely = StartRely t) (h : WorkerDidAt H t num e n off tb sp arg d1 c) (ho : Others rt Pk H c c')
    (hcell : ∀ r ∈ tlsCells tb off, NoWrap r.1 r.2) (he : NoWrap e 12) :
    WorkerDidAt H t num e n off tb sp arg d1 c' := by
  obtain ⟨-, hm, -, hsame, hrel, hown, -, -, -, hwr, -⟩ := ho
  rw [hr] at hrel
  obtain ⟨hx, hcnt, -, hkey⟩ := hrel
  have hcellm : ∀ r ∈ tlsCells tb off, ∀ q, InRange r.1 r.2 q → c.mine q := fun r hr' q hq ↦
    (h.mine q).mpr (.inl (.inl ⟨r, hr', hq⟩))
  have word : ∀ (a : BitVec 64) (o w N v : Nat), (∀ q, InRange a N q → c.mine q) → NoWrap a N → o + w ≤ N →
      WordAt c.st.data.dmem (a + BitVec.ofNat 64 o) w v → WordAt c'.st.data.dmem (a + BitVec.ofNat 64 o) w v :=
    fun a o w N v hM hn hle hw ↦ hw.of_agree fun i hi ↦ hsame _ (.inl (hM _ (by
      rw [addr_add]
      exact inRange_at hn (by omega))))
  have cell : ∀ (a : BitVec 64) (w v : Nat), (a, w) ∈ tlsCells tb off → WordAt c.st.data.dmem a w v →
      WordAt c'.st.data.dmem a w v := fun a w v ha hw ↦ hw.of_agree fun i hi ↦
    hsame _ (.inl (hcellm _ ha _ (inRange_at (hcell _ ha) hi)))
  have hem : ∀ q, InRange e 12 q → c.mine q := fun q hq ↦ (h.mine q).mpr (.inr hq)
  have mscr : (scratchCell tb off, scratchCellBytes) ∈ tlsCells tb off := by simp [tlsCells]
  refine ⟨⟨h.handle.1.of_agree fun i hi ↦ hsame _ (.inl (hem _ (inRange_at he (by omega)))),
      word e 8 4 12 0 hem he (by decide) h.handle.2⟩,
    ⟨cell _ _ _ (by simp [tlsCells]) h.cells.1, cell _ _ _ (by simp [tlsCells]) h.cells.2.1,
      cell _ _ _ (by simp [tlsCells]) h.cells.2.2⟩,
    fun q hq ↦ ⟨(hsame q (.inl (hcellm _ mscr q hq))).trans (h.scratch q hq).1,
      hown q (.inl (hcellm _ mscr q hq)) (h.scratch q hq).2⟩,
    ⟨Nat.le_trans hx h.count.1, hcnt 2 h.count.2⟩, ⟨?_, fun v hv hw ↦ hkey v hv (h.key.2 v hv hw)⟩,
    fun q hq ↦ (hsame q (.inr hq)).trans (h.ro q hq), fun q ↦ by rw [hm]; exact h.mine q,
    fun q hq ↦ h.wrote q (hwr ▸ hq)⟩
  obtain ⟨v, hv, hw⟩ := h.key.1
  exact ⟨v, hv, hkey v hv hw⟩

end

end

end ProverAsm.Runtime.Worker
