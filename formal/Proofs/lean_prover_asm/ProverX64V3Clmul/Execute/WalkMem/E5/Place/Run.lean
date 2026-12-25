module

public import ProverX64V3Clmul.Execute.WalkMem.TempBlocks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackKit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.ChunkCall
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write's run, temporary blocks held

The placed write holds up to three temporary blocks (the cells' `Vec<u32>`, the prior words,
`place_value`'s result) across its calls. `PRun` is `XRun` (`E3/Xor`) with them: from the op's
entry, a `Step` that hands out the blocks `eb`, each a temporary block (`TempSafe`), apart and not
wrapping.

- `PRun.ofX`, `PRun.toX`: no blocks held, `XRun`;
- `PRun.next`: a step of the loop that keeps the fixed slots;
- `PRun.slotLeaf`: a leaf that wrote frame spills;
- `On.of_tempW`, `Step.of_tempW`, `PRun.tempLeaf`: a leaf that wrote frame spills and the bytes of
  one of the blocks.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (XRun slot_notLim)
open ProverX64V3Clmul.Execute.SegWalk (handed_byte handed_later)
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome)

/-- **Writes at the end of a `Frame`**: bytes the runtime does not own, none of its GOT slots. -/
private theorem frame_ext [Kraken.Labels] {rt : Runtime} {σ σc : RtState}
    {W W' G : BitVec 64 → Prop} {m0 d d' : MachineData} (hf : Frame rt σ σc W G m0 d)
    (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem W') (hown : ∀ p, W' p → ¬ σc.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W' (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σc (fun p ↦ W p ∨ W' p) G m0 d' := by
  obtain ⟨hk0, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p hp ↦ hk p (hk0 p hp), rt.inv_frame σc _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ ?_, ho,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hw hgot⟩
  refine (hw p fun h ↦ hp (.inr (.inl (.inr h)))).trans (hs p fun h ↦ hp ?_)
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

@[expose] public section

/-- **A frame's writes moved to the caller's gift**: what `W` wrote is in `W1` or `G1`. -/
theorem frame_shift [Kraken.Labels] {rt : Runtime} {σ σ' : RtState}
    {W G W1 G1 : BitVec 64 → Prop} {m m' : MachineData} (h : Frame rt σ σ' W G m m')
    (hW : ∀ p, W p → W1 p ∨ G1 p) (hG : ∀ p, G p → G1 p) : Frame rt σ σ' W1 G1 m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · rcases hW p h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

/-- Two distinct regions of a pairwise apart list are apart. -/
theorem pairwise_apart {l : List Region} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {a b : Region} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hne
    · exact h.1 _ hb'
    · exact Or.symm (h.1 _ ha')
    · exact ih h.2 ha' hb'

variable [Host] {c : Ctx} {L : Nat} {s0 s : LS} {m0 m : MachineData} {eb : List Region}

/-- A temporary block is none of the loop's blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.not_block {b : Region} (h : TempSafe c s m b) : b ∉ s.blocks := fun hb ↦
  (h.2 b.1 (by simpa using Hints.inRange_off0 (b := b.1) (i := 0) h.1)).2.2.2.1
    ⟨b, List.mem_append_right _ hb, by simpa using Hints.inRange_off0 (b := b.1) (i := 0) h.1⟩

/-- **The placed write's run** from the op's entry (`m0`, `s0`) to `s` at `m`: `XRun` with the
temporary blocks `eb` held, handed out by the step, each a temporary block (`TempSafe`), not
wrapping, apart. -/
structure PRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (eb : List Region) (s : LS)
    (m : MachineData) : Prop where
  on : On c s L m
  step : Step c s0 s eb m0 m
  keeps : KeepsSlots c m0 m
  pc : WordAt m.dmem (c.slot 20) 4 s0.r.pc
  program : WordAt m.dmem (c.slot 72) 8 c.ph.program.toNat
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps
  count : WordAt m.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)
  temp : ∀ b ∈ eb, TempSafe c s m b
  nowrap : ∀ b ∈ eb, NoWrap b.1 b.2
  apart : eb.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2

/-- `XRun` is the run with no blocks held. -/
theorem PRun.ofX (h : XRun c s0 L m0 s m) : PRun c s0 L m0 [] s m :=
  ⟨h.on, h.step, h.keeps, h.pc, h.program, h.steps, h.count, fun _ hb ↦ absurd hb List.not_mem_nil,
    fun _ hb ↦ absurd hb List.not_mem_nil, List.Pairwise.nil⟩

/-- The run with no blocks held is `XRun`. -/
theorem PRun.toX (h : PRun c s0 L m0 [] s m) : XRun c s0 L m0 s m :=
  ⟨h.on, h.step, h.keeps, h.pc, h.program, h.steps, h.count⟩

/-- A block held is live. -/
theorem PRun.live (h : PRun c s0 L m0 eb s m) {b : Region} (hb : b ∈ eb) : b ∈ s.σ.live :=
  h.step.eb_live hb

/-- **A step of the loop** to `s'` at `m'` that keeps the fixed slots and the run's words: the run
holds the same blocks. -/
theorem PRun.next (h0 : On c s0 L m0) (h : PRun c s0 L m0 eb s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m') (hk : KeepsSlots c m m')
    (h20 : WordAt m'.dmem (c.slot 20) 4 s0.r.pc)
    (h72 : WordAt m'.dmem (c.slot 72) 8 c.ph.program.toNat)
    (h1232 : WordAt m'.dmem (c.slot 1232) 8 s0.r.steps)
    (h1264 : WordAt m'.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)) :
    PRun c s0 L m0 eb s' m' where
  on := hon
  step := by
    have := Step.trans_eb h0 h.on h.step hst fun b hb ↦ ⟨TempSafe.not_block (h.temp b hb), (h.temp b hb).1⟩
    rwa [List.append_nil] at this
  keeps := fun p hp ↦ (hk p hp).trans (h.keeps p hp)
  pc := h20
  program := h72
  steps := h1232
  count := h1264
  temp := fun b hb ↦ (TempSafe.of_step hon hst (h.temp b hb)).1
  nowrap := h.nowrap
  apart := h.apart

/-- **The run past a leaf that wrote only frame spills `lim`** (region `0`, missing the fixed
slots `20`, `72`, `1232`, `1264`), at a machine `x` of the leaf's memory with RSP `R` (the leaf's
own, or for a call's leaf the machine before the call); a frame slot `lim` misses kept, and the
blocks' bytes. -/
theorem PRun.slotLeaf (h0 : On c s0 L m0) (h : PRun c s0 L m0 eb s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    {m' : MachineData} (hm : Match (c.env m ex ro ret) S m') {x : MachineData}
    (hxd : x.dmem = m'.dmem) (hxr : rspOf x = c.R) (hxf : x.df = m'.df)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hok : slotFree ro lim = true)
    (hl0 : lim.all (fun q ↦ q.1 == 0) = true)
    (hmiss : [(20, 4), (72, 8), (1232, 8), (1264, 8)].all (fun on ↦ lim.all fun q ↦
      decide (q.2.2 ≤ on.1 + 8) || decide (on.1 + 8 + on.2 ≤ q.2.1)) = true) :
    PRun c s0 L m0 eb s x ∧ (∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt x.dmem (c.slot o) n v) ∧
      ∀ b ∈ eb, ∀ p, InRange b.1 b.2 p → x.dmem.get? p = m.dmem.get? p := by
  have hk : Kept m.dmem x.dmem := hxd ▸ hm.kept_ro hwf
  have hs : SameOutside m.dmem x.dmem (limW (c.env m ex ro ret) lim) :=
    hxd ▸ hm.sameOutside_within hwf hw
  have hok' := h.on.spills_okS (ex := ex) (ret := ret) hok
  have hdf : x.df = false := hxf.trans (hm.df.trans h.on.df)
  have hon : On c s L x := h.on.of_frame hxr hdf hk hs hok'
  have hks : KeepsSlots c m x := fun p hp ↦ hs p fun hw ↦ (hok' p hw).2.2 hp
  have hst : Step c s s [] m x :=
    Step.of_fixed h.on hk hs fun p hp ↦ c.frame_or_name (hok' p hp).1
  have hnw := h.on.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt x.dmem (c.slot o) n v := fun hle hn hmi hwd ↦
    wordAt_keep hwd fun p hp ↦ hs p (slot_notLim hb0 hnw hl0 hle hn hmi hp)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmiss
  obtain ⟨m20, m72, m1232, m1264⟩ := hmiss
  exact ⟨h.next h0 hon hst hks (keep (by decide) (by decide) m20 h.pc)
    (keep (by decide) (by decide) m72 h.program) (keep (by decide) (by decide) m1232 h.steps)
    (keep (by decide) (by decide) m1264 h.count), keep,
    fun b hb ↦ (TempSafe.of_step hon hst (h.temp b hb)).2⟩

/-! ## Writes into a held block -/

/-- **The loop after writes into a temporary block and frame spills** (`On.of_swap`, the block
given and handed back): memory changed only in the spills (`OpScratch`) and the live block `b`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.of_tempW {m' : MachineData} (h : On c s L m) {b : Region} (hT : TempSafe c s m b)
    (hlive : b ∈ s.σ.live) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → OpScratch c s p ∨ InRange b.1 b.2 p)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) :
    On c s L m' ∧ KeepsLocals c false m m' := by
  obtain ⟨-, hinv, hla, -, hgs, -⟩ := h.rt
  have hnil : ∀ {r : Region}, r ∉ ([] : List Region) := fun hr ↦ absurd hr List.not_mem_nil
  have hown : ∀ p, W p → ¬ s.σ.own p := fun p hp ↦ by
    rcases hW p hp with hp | hp
    · exact (h.spill_facts hp).2.1
    · exact (hT.2 p hp).2.1
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi hp
    rcases hW _ hp with hp | hp
    · have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
      exact h.held.got c.frameReg hFr l hl i hi hp.1
    · exact hgs.2.1 b hlive l hl i hi hp
  have F0 := ProverX64V3Clmul.Execute.WalkMem.frame_of_safe hinv hla hgs hk hs hown hgot
  have F : Frame c.rt s.σ s.σ (fun p ↦ OpScratch c s p) (InRegions ([] ++ [b])) m m' :=
    frame_shift F0 (fun p hp ↦ (hW p hp).imp id fun hp ↦ ⟨b, List.mem_singleton_self _, hp⟩)
      fun _ hp ↦ hp.elim
  have hls : LiveSwap s.σ s.σ ([] ++ [b]) ([] ++ [b]) := fun b' ↦ by
    simp only [List.nil_append, List.mem_singleton]
    constructor
    · intro hl
      by_cases he : b' = b
      · exact .inr he
      · exact .inl ⟨hl, he⟩
    · rintro (⟨hl, -⟩ | rfl)
      · exact hl
      · exact hlive
  exact h.of_swap (X := fun _ ↦ False) (Ob := []) (N := []) (KB := s.blocks) (T := [b]) (E := [b])
    (es' := s.es) (ks' := s.ks) (rh' := s.rh) (hk' := s.hk) F (fun p hp ↦ .inr (.inl hp))
    (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun p hp ↦ (hp.elim id fun ⟨_, hr, _⟩ ↦ hnil hr).elim)
    (fun ag ↦ let H' := h.held.of_agree F.1 fun p hp ↦ ag p hp id fun ⟨_, hr, _⟩ ↦ hnil hr
      ⟨H'.rows, H'.lanes, H'.held⟩)
    hrsp hdf (by rw [List.nil_append]) (by rw [List.nil_append]) hls
    (fun _ hr ↦ absurd hr hnil) (fun _ hr ↦ absurd hr hnil) List.Pairwise.nil
    (fun _ hr ↦ absurd hr hnil) hT.tempOff (fun b' hb' ↦ by rw [List.mem_singleton.1 hb']; exact hT.1)
    fun b' hb' i hi ↦ by
      obtain rfl := List.mem_singleton.1 hb'
      exact .inr (.inr ⟨_, List.mem_singleton_self _, Hints.inRange_off0 hi⟩)

/-- **The step past writes into a held block and the fixed regions**: a step from the entry that
hands out `eb`, then memory changed only in the fixed regions and `eb`'s blocks, is a step to the
same state. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Step.of_tempW (h : Step c s0 s eb m0 m) (hon : On c s L m) {m' : MachineData}
    (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions c.fixedRegs p ∨ InRegions eb p) : Step c s0 s eb m0 m' := by
  have H := hon.held
  have hoff : ∀ p, W p → ¬ s.σ.own p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun p hp ↦ by
    rcases hW p hp with ⟨r, hr, hpr⟩ | ⟨b, hb, hpb⟩
    · have hr' : r ∈ s.regions c := List.mem_append_left _ hr
      exact ⟨H.notOwned p ⟨r, hr', hpr⟩, fun l hl i hi he ↦ H.got r hr' l hl i hi (he ▸ hpr)⟩
    · exact h.frame.live_off (h.eb_live hb) hpb
  obtain ⟨hk', hinv, hla, hso, ho, hgs⟩ := frame_ext h.frame hk hs (fun p hp ↦ (hoff p hp).1)
    fun l hl i hi hw ↦ (hoff _ hw).2 l hl i hi rfl
  refine ⟨⟨hk', hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_, ho, hgs⟩, h.live, fun b hb ↦ ?_,
    h.table, h.g, h.mask⟩
  · rcases h' with h' | (h' | h') | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases hW p h' with h'' | ⟨b, hb, hpb⟩
      · exact .inr (.inl (.inl h''))
      · rcases h.handed b (List.mem_append_right _ hb) with hb0 | hd
        · exact .inr (.inr (.inl ⟨b, hb0, hpb⟩))
        · rcases (handed_byte hd hpb).1 with h'' | h'' | h''
          · exact .inl h''
          · exact .inr (.inr (.inr h''))
          · exact .inr (.inr (.inl h''))
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · rcases h.handed b hb with hb0 | hd
    · exact .inl hb0
    · exact .inr (handed_later hd hk fun p hp ↦
        (h.frame.live_off ((h.live b).2 (.inr hb)) hp).1)

/-- A frame byte of a range in region `0` that `frameFree` passes is an op handler's spill. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.opScratch_of_free (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hok : frameFree false ro lim = true)
    (hl0 : lim.all (fun q ↦ q.1 == 0) = true) {p : BitVec 64}
    (hp : limW (c.env m ex ro ret) lim p) : OpScratch c s p := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hnw := h.frame_noWrap
  obtain ⟨⟨-, hnr, -⟩, hnl⟩ := h.spills_ok (ex := ex) (ret := ret) hok p hp
  refine ⟨?_, hnr, fun h' ↦ hnl (h'.elim .inl fun h' ↦ .inr (.inl h'))⟩
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have hq0 : q.1 = 0 := by simpa using List.all_eq_true.mp hl0 q hq
  have hqF : q.2.2 ≤ frameBytes := by
    simp only [frameFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hok
    rcases hok.2 q hq with ⟨⟨-, h3⟩, -⟩ | ⟨⟨h3, -⟩, -⟩
    · exact h3
    · omega
  rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- **The run past a leaf that wrote frame spills `lim` and the bytes `[a, z)` of a held block**
(region `5 + i`, the block `b`), at a machine `x` of the leaf's memory with RSP `R` (the leaf's
own, or for a call's leaf the machine before the call): the run holds the same blocks; the frame slots `lim` misses kept,
and the other blocks' bytes, and `b`'s outside `[a, z)`. -/
theorem PRun.tempLeaf (h : PRun c s0 L m0 eb s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    {m' : MachineData} (hm : Match (c.env m ex ro ret) S m') {x : MachineData}
    (hxd : x.dmem = m'.dmem) (hxr : rspOf x = c.R) (hxf : x.df = m'.df)
    {lim : List (Nat × Nat × Nat)} {i a z : Nat} {b : Region} (hb : b ∈ eb)
    (hex : ex[i]? = some b) (hz : z ≤ b.2)
    (hw : writesWithin S ((5 + i, a, z) :: lim) = true) (hok : frameFree false ro lim = true)
    (hl0 : lim.all (fun q ↦ q.1 == 0) = true)
    (hmiss : [(20, 4), (72, 8), (1232, 8), (1264, 8)].all (fun on ↦ lim.all fun q ↦
      decide (q.2.2 ≤ on.1 + 8) || decide (on.1 + 8 + on.2 ≤ q.2.1)) = true) :
    PRun c s0 L m0 eb s x ∧ (∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt x.dmem (c.slot o) n v) ∧
      (∀ b' ∈ eb, b' ≠ b → ∀ p, InRange b'.1 b'.2 p → x.dmem.get? p = m.dmem.get? p) ∧
      ∀ p, InRange b.1 b.2 p → ¬ (b.1.toNat + a ≤ p.toNat ∧ p.toNat < b.1.toNat + z) →
        x.dmem.get? p = m.dmem.get? p := by
  set env := c.env m ex ro ret with henv
  have hon := h.on
  have hnw := hon.frame_noWrap
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hk : Kept m.dmem x.dmem := hxd ▸ hm.kept_ro hwf
  have hs : SameOutside m.dmem x.dmem (limW env ((5 + i, a, z) :: lim)) :=
    hxd ▸ hm.sameOutside_within hwf hw
  have hT := h.temp b hb
  have hbnw := h.nowrap b hb
  have hreg : env.regions[5 + i]? = some (b.1, b.2) := by
    show (c.fixedRegs ++ ex)[5 + i]? = _
    rw [List.getElem?_append_right (by simp [Ctx.fixedRegs]), show 5 + i - c.fixedRegs.length = i
      by simp [Ctx.fixedRegs], hex]
  -- A written byte: a spill, or a byte of `b` in `[a, z)`.
  have hsplit : ∀ p, limW env ((5 + i, a, z) :: lim) p →
      limW env lim p ∨ (b.1.toNat + a ≤ p.toNat ∧ p.toNat < b.1.toNat + z) := by
    rintro p ⟨q, hq, bb, sz, hbb, h1, h2⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [hreg, Option.some.injEq, Prod.mk.injEq] at hbb
      obtain ⟨rfl, rfl⟩ := hbb
      exact .inr ⟨h1, h2⟩
    · exact .inl ⟨q, hq, bb, sz, hbb, h1, h2⟩
  have hinb : ∀ p, b.1.toNat + a ≤ p.toNat ∧ p.toNat < b.1.toNat + z → InRange b.1 b.2 p :=
    fun p hp ↦ by
      unfold NoWrap at hbnw
      rw [ProverX64V3Clmul.Runtime.inRange_iff hbnw]
      omega
  have hdf : x.df = false := hxf.trans (hm.df.trans hon.df)
  have hrs : rspOf x = c.R := hxr
  obtain ⟨hon', hkl⟩ := hon.of_tempW hT (h.live hb) hk hs (fun p hp ↦
    (hsplit p hp).imp (hon.opScratch_of_free hok hl0) (hinb p)) hrs hdf
  have hst : Step c s0 s eb m0 x := Step.of_tempW h.step hon hk hs fun p hp ↦ by
    rcases hsplit p hp with hp | hp
    · exact .inl (c.frame_or_name (.inl (hon.opScratch_of_free hok hl0 hp).1))
    · exact .inr ⟨b, hb, hinb p hp⟩
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt x.dmem (c.slot o) n v := fun hle hn hmi hwd ↦
    wordAt_keep hwd fun p hp ↦ hs p fun hw' ↦ by
      rcases hsplit p hw' with hw' | hw'
      · exact slot_notLim hb0 hnw hl0 hle hn hmi hp hw'
      · refine (hT.2 p (hinb p hw')).2.2.2.1 ⟨c.frameReg, List.mem_append_left _ List.mem_cons_self,
          ?_⟩
        have := slot_range hnw hle hn hp
        show InRange (c.R - 8#64) frameBytes p
        unfold NoWrap at hnw
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
        omega
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmiss
  obtain ⟨m20, m72, m1232, m1264⟩ := hmiss
  -- Bytes off the writes: the other blocks' (apart from `b` and the frame), `b`'s off `[a, z)`.
  have hother : ∀ b' ∈ eb, b' ≠ b → ∀ p, InRange b'.1 b'.2 p → x.dmem.get? p = m.dmem.get? p := by
    intro b' hb' hne p hp
    refine hs p fun hw' ↦ ?_
    rcases hsplit p hw' with hw' | hw'
    · exact ((h.temp b' hb').2 p hp).2.2.2.1 ⟨c.frameReg,
        List.mem_append_left _ List.mem_cons_self, (hon.opScratch_of_free hok hl0 hw').1⟩
    · have hap : Apart b'.1 b'.2 b.1 b.2 :=
        pairwise_apart h.apart hb' hb hne
      exact not_inRange_of_apart hap (h.nowrap b' hb') hbnw hp (hinb p hw')
  have hself : ∀ p, InRange b.1 b.2 p → ¬ (b.1.toNat + a ≤ p.toNat ∧ p.toNat < b.1.toNat + z) →
      x.dmem.get? p = m.dmem.get? p := by
    intro p hp hout
    refine hs p fun hw' ↦ ?_
    rcases hsplit p hw' with hw' | hw'
    · exact (hT.2 p hp).2.2.2.1 ⟨c.frameReg, List.mem_append_left _ List.mem_cons_self,
        (hon.opScratch_of_free hok hl0 hw').1⟩
    · exact hout hw'
  exact ⟨⟨hon', hst, fun p hp ↦ (hkl p (.inl hp)).trans (h.keeps p hp),
    keep (by decide) (by decide) m20 h.pc, keep (by decide) (by decide) m72 h.program,
    keep (by decide) (by decide) m1232 h.steps, keep (by decide) (by decide) m1264 h.count,
    fun b' hb' ↦ ⟨(h.temp b' hb').1, fun p hp ↦ ⟨hk p ((h.temp b' hb').2 p hp).1,
      ((h.temp b' hb').2 p hp).2⟩⟩, h.nowrap, h.apart⟩, keep, hother, hself⟩

end

#guard_axioms PRun.slotLeaf
#guard_axioms PRun.tempLeaf
#guard_axioms PRun.next

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
