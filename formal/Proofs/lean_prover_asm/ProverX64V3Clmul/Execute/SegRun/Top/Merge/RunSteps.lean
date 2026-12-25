module

public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs

/-!
# `merge`'s head in `segments::run` (x86-64): the `Run`'s steps written

`run.steps += r.steps` (`wSteps`, `segments.rs:374`) writes the `Run`'s word `264` and nothing else
of the objects. `RunAt.setSteps`: the `Run` with its steps the new word where memory agrees on its
other bytes, its streams' and its counts'. `ObjsHeld.setSteps`: the objects hold the walk state
with the new steps where memory agrees on what they read (`ObjsFoot`) off that word, which none of
their other reads (`ObjsFootOff`: the `Mem`, the steps' `Vec`, the blocks, the shared reads,
`TABLE`, the static empty group) touches (`hex`). The word is apart from the `Run`'s other bytes
(`not_steps_word`, the `Run` not wrapping).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt wAgree)

public section

/-- **What the objects read besides the `Run`** (`ObjsFoot` but its second part). -/
@[expose] def ObjsFootOff [Kraken.Labels] (c : Ctx) (tb : Option GPowHdr) (d : DataMem)
    (bl : List Region) (p : BitVec 64) : Prop :=
  InRange c.ma WalkMem.memBytes p ∨ InRange c.la 24 p ∨ InRegions bl p ∨ c.K.reads p ∨
    TableMem tb p ∨
    ∃ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat ∧ WordAt d (c.ma + 704#64) 8 0 ∧
      InRange ctrl 16 p

theorem ObjsFootOff.foot [Kraken.Labels] {c : Ctx} {tb : Option GPowHdr} {d : DataMem}
    {bl : List Region} {p : BitVec 64} (h : ObjsFootOff c tb d bl p) : ObjsFoot c tb d bl p := by
  rcases h with h | h | h | h | h | h
  exacts [.inl h, .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))),
    .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr (.inl h))))),
    .inr (.inr (.inr (.inr (.inr (.inr h)))))]

/-- **The `Run`'s steps word is none of its other bytes** (the `Run`'s `288` bytes not
wrapping). -/
theorem not_steps_word {a : BitVec 64} (hnw : a.toNat + 288 ≤ 2 ^ 64) {k : Nat} (hk : k < 288)
    (hav : k < 264 ∨ 272 ≤ k) : ¬ InRange (a + 264#64) 8 (a + BitVec.ofNat 64 k) := by
  have toNat_off : ∀ {o : Nat}, o < 288 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    fun {o} ho ↦ by
      have ho' : o < 2 ^ 64 := Nat.lt_of_lt_of_le ho (by norm_num)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho']
      clear ho'
      generalize (2 : Nat) ^ 64 = N at hnw ⊢
      exact Nat.mod_eq_of_lt (by omega)
  have e1 : (a + 264#64).toNat = a.toNat + 264 := toNat_off (by decide)
  have e2 : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_off hk
  have hnw' : (a + 264#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [e1]
    generalize (2 : Nat) ^ 64 = N at hnw ⊢
    omega
  intro h
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e1, e2] at h
  clear hnw hnw' toNat_off e1 e2
  omega

variable {d d' : DataMem}

/-- **The `Run` with its steps `n`** where memory agrees on its bytes but the steps' word
(`264` to `271`), on each stream's `40` and each bytecode count's `4`, the new word holding `n`. -/
theorem RunAt.setSteps {a : BitVec 64} {hs : VecHdr} {es : Nat → BitVec 64 × Nat} {hc : VecHdr}
    {pcs : Nat} {r : ProverAsm.Model.Execute.Run} (h : RunAt d a hs es hc pcs r)
    (ha : ∀ i < 288, (i < 264 ∨ 272 ≤ i) →
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hst : ∀ i < r.streams.size, AgreeAt d d' (hs.ptr + BitVec.ofNat 64 (40 * i)) 40)
    (hcn : ∀ i < pcs, AgreeAt d d' (hc.ptr + BitVec.ofNat 64 (4 * i)) 4) {n : Nat}
    (hn : WordAt d' (a + 264#64) 8 n) : RunAt d' a hs es hc pcs { r with steps := n } := by
  have sub : ∀ o k, o + k ≤ 288 → (o + k ≤ 264 ∨ 272 ≤ o) →
      AgreeAt d d' (a + BitVec.ofNat 64 o) k := fun o k h1 h2 i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ha (o + i) (by omega) (by omega)
  exact ⟨wAgree h.pc (sub 272 4 (by decide) (by decide)),
    wAgree h.fp (sub 276 4 (by decide) (by decide)),
    wAgree h.nextFree (sub 280 4 (by decide) (by decide)), hn,
    SegWalk.VecHdrAt.agree h.streams fun i hi ↦ ha i (by omega) (by omega),
    fun i hi ↦ (h.stream i hi).agree (hst i hi),
    SegWalk.VecHdrAt.agree h.counts (sub 24 24 (by decide) (by decide)),
    fun i hi ↦ wAgree (h.count i hi) (hcn i hi)⟩

variable [Host] {c : Ctx}

/-- **The objects with the `Run`'s steps `n`** (the walk state `w` but its run's steps), where
memory stays mapped and agrees on what they read (`ObjsFoot`) off the `Run`'s steps word, which
none of their other reads touches (`hex`), the new word holding `n`. As `ObjsHeld.agree`. -/
theorem ObjsHeld.setSteps {σ : RtState} {tb : Option GPowHdr}
    {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (h : ObjsHeld c σ tb d w es bl)
    (hk : Kept d d')
    (hag : ∀ p, ObjsFoot c tb d bl p → ¬ InRange (c.ra + 264#64) 8 p → d'.get? p = d.get? p)
    (hex : ∀ p, InRange (c.ra + 264#64) 8 p → ¬ ObjsFootOff c tb d bl p)
    (hnw : c.ra.toNat + 288 ≤ 2 ^ 64) {n : Nat} (hn : WordAt d' (c.ra + 264#64) 8 n) :
    ObjsHeld c σ tb d' (w.1, { w.2.1 with steps := n }, w.2.2) es bl := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk', hM, hR, hE, h240, hRS, hV, hH, hbl, hEG⟩ := h
  have hoff : ∀ p, ObjsFootOff c tb d bl p → d'.get? p = d.get? p := fun p hp ↦
    hag p hp.foot fun hs ↦ hex p hs hp
  have hinR : ∀ L : List Region, (∀ r ∈ L, r ∈ bl) → ∀ p, InRegions L p →
      d'.get? p = d.get? p := fun L hL p ⟨r, hr, hin⟩ ↦
    hoff p (.inr (.inr (.inl ⟨r, hL r hr, hin⟩)))
  have sub : ∀ L : List Region, (∀ r ∈ L, r ∈ hm.blocks (gless w.1) ++ hs.block 40 ++
      hc.block 4 ++ rowSetBlocks rh ++ hk'.block lanesBytes) → ∀ r ∈ L, r ∈ bl :=
    fun L hL r hr ↦ hbl ▸ hL r hr
  have hra0 : ∀ i < 288, (i < 264 ∨ 272 ≤ i) →
      d'.get? (c.ra + BitVec.ofNat 64 i) = d.get? (c.ra + BitVec.ofNat 64 i) := fun i h1 h2 ↦
    hag _ (.inr (.inl (inRange_off0 h1))) (not_steps_word hnw h1 h2)
  have hra : ∀ o i, o + i < 264 → d'.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hra0 (o + i) (by omega) (.inl h)
  have hma : ∀ o i, o + i < 768 → d'.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hoff _ (.inl (inRange_off h))
  refine ⟨hm, hs, ent, hc, pcs, rh, hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbl, ?_⟩
  · -- the `Mem`
    refine hM.agree hk fun p hp ↦ ?_
    rcases hp with (⟨r, hr, hin⟩ | ⟨hz, hin⟩) | hp
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hoff p (.inl hin)
      · exact hinR (hm.blocks (gless w.1)) (sub _ fun r hr ↦ by simp [hr]) p ⟨r, hr, hin⟩
    · obtain ⟨hl1, hl2⟩ := links_words hM.full
      rw [hz] at hl2
      exact hoff p (.inr (.inr (.inr (.inr (.inr ⟨hm.ctrl, hl1, hl2, hin⟩)))))
    · exact hoff p (.inr (.inr (.inr (.inr (.inl hp)))))
  · -- the `Run`, its steps `n`
    refine RunAt.setSteps hR hra0 (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_) hn
    · exact hinR (hs.block 40) (sub _ fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi hj)
    · exact hinR (hc.block 4) (sub _ fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.counts hi hj)
  · -- the streams' entries and names
    exact fun i hi ↦ ⟨c.K.entries_frame d d' _ _ (hE i hi).1 fun p hp ↦
        hoff p (.inr (.inr (.inr (.inl hp)))),
      (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hinR (hs.block 40)
        (sub _ fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi (by omega))⟩
  · -- the profile's `None`
    exact WordAt.of_agree h240 fun i hi ↦ hra 240 i (by omega)
  · -- the `RowSet`
    refine hRS.agree (fun i hi ↦ hra 48 i (by omega)) fun j hj i hi k hk ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    refine hinR ((rh[j]'hj).outer.block 24) (sub _ fun r hr ↦ ?_) _ (vec_elem_in hn.1 hi hk)
    have hrs : r ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hr⟩
    simp [hrs]
  · -- the steps' `Vec`
    exact SegWalk.VecHdrAt.agree hV (SegWalk.AgreeAt.of_inRange fun p hp ↦
      hoff p (.inr (.inl hp)))
  · -- the steps
    refine c.K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra 48 i (by omega)) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact hoff p (.inr (.inl hp))
    · exact hinR _ (sub _ fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) p hp
  · -- the links' static empty group
    intro ctrl h1 h2
    have h1' : WordAt d (c.ma + 696#64) 8 ctrl.toNat :=
      WordAt.of_agree h1 fun i hi ↦ (hma 696 i (by omega)).symm
    have h2' : WordAt d (c.ma + 704#64) 8 0 :=
      WordAt.of_agree h2 fun i hi ↦ (hma 704 i (by omega)).symm
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, a3, a4, a5⟩
    have hi16 : i < 16 := by simpa using hi
    rw [hoff _ (.inr (.inr (.inr (.inr (.inr ⟨ctrl, h1', h2', inRange_off0 hi16⟩)))))]
    exact a2 i hi

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
