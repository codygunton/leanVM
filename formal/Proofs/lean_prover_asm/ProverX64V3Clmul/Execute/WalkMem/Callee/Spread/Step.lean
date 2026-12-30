module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.SegWalk.Step

/-!
# `Mem::spread` (x86-64): a run on the blocks it holds

`Mem::spread` holds the `Mem`'s blocks and, besides, blocks of its own: the stack `todo` and the
`Vec` of links it moved out of the table. A run between two of its states is a `BStep`: from the
blocks `B` to `B'`, as `MemCallPost` has it for a call on the `Mem` (`SegWalk.SegStep` for a
segment's): memory changed only in `B`, `TABLE`'s memory and `W`; the runtime owning only what it
owned, what was unmapped and `B`'s bytes; `B` swapped for `B'`, each new block handed out.

`BHeld` is what a state holds of its blocks. `BStep.trans` composes two steps.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte tableMem_mono tableStep_trans
  tableNew_trans mem_tableNew not_own_of_live inRange_of_lt handed_later)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The blocks `B` held** in `d`, the runtime at `σ`, `TABLE`'s blocks `tb`: `B` live, mapped,
not wrapping, none empty; `TABLE`'s blocks live, not empty, none of `B`. -/
structure BHeld (σ : RtState) (d : DataMem) (B : List Region) (tb : Option GPowHdr) : Prop where
  live : BlocksLive σ d B
  pos : ∀ b ∈ B, 0 < b.2
  table : ∀ h, tb = some h → ∀ b ∈ h.blocks babyTable, b ∈ σ.live ∧ 0 < b.2 ∧ b ∉ B

/-- **A run on the blocks held**, from `m` to `m'`, the runtime from `σ` to `σ'`, with `S` bytes
of stack: memory changed only in `B`, `TABLE`'s memory and `W`; the runtime owns only what it owned,
what was unmapped and `B`'s bytes; `B` swapped for `B'` and `TABLE`'s new blocks, each new one handed
out. -/
structure BStep [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (B : List Region)
    (tb : Option GPowHdr) (W : BitVec 64 → Prop) (σ' : RtState) (B' : List Region)
    (tb' : Option GPowHdr) (m m' : MachineData) : Prop where
  frame : Frame rt σ σ' (fun p ↦ InRegions B p ∨ TableMem tb' p ∨ W p) (InRegions B) m m'
  table : TableStep tb tb'
  live : LiveSwap σ σ' B (B' ++ tableNew tb tb')
  handed : ∀ b ∈ B', b ∈ B ∨ Handed S σ σ' (InRegions B) m m' b.1 b.2
  tableHanded : ∀ b ∈ tableNew tb tb', Handed S σ σ' (InRegions B) m m' b.1 b.2

variable [Kraken.Labels] {rt : Runtime} {S S1 : Nat} {σ σ1 σ2 : RtState}
  {B B1 B2 : List Region} {tb tb1 tb2 : Option GPowHdr} {W W1 W2 : BitVec 64 → Prop}
  {m m1 m2 : MachineData}

/-- A byte of a step's new blocks was the runtime's, unmapped or the old blocks'. -/
theorem BStep.src (hs : BStep rt S σ B tb W σ1 B1 tb1 m m1) {p : BitVec 64}
    (hp : InRegions B1 p) : σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p := by
  obtain ⟨c, hc, hin⟩ := hp
  rcases hs.handed c hc with hc' | hd
  · exact .inr (.inr ⟨c, hc', hin⟩)
  · exact (handed_byte hd hin).1

/-- A byte the runtime owns after a step: it owned it, it was unmapped, or the old blocks'. -/
theorem BStep.own (hs : BStep rt S σ B tb W σ1 B1 tb1 m m1) {p : BitVec 64} (hp : σ1.own p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p :=
  hs.frame.2.2.2.2.1 p hp

/-- A live block of the start, not among the blocks taken, is not a new one. -/
theorem BStep.not_new (hs : BStep rt S σ B tb W σ1 B1 tb1 m m1) (hl : LiveApart σ m.dmem)
    (hb : BlocksLive σ m.dmem B) {b : Region} (hbl : b ∈ σ.live) (hbh : b ∉ B) (hpos : 0 < b.2)
    (hb1 : b ∈ B1) : False := by
  rcases hs.handed b hb1 with h' | hd
  · exact hbh h'
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]; exact hpos
  rcases (handed_byte hd h0).1 with ho | hu | ⟨c, hc, hin⟩
  · exact hl.1 b hbl 0 hpos (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  · have := (hl.2.2 b hbl).1 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact not_isNone_of_isSome this hu
  · have hne : b ≠ c := fun e ↦ hbh (e ▸ hc)
    have hap := apart_of_pairwise hl.2.1 hbl (hb c hc).1 hne
    exact not_inRange_of_apart' (hl.2.2 b hbl).2.1 (hb c hc).2.2 hap h0 hin

/-- **A block handed by the second of two steps** was handed from the start. -/
theorem handed_earlier {b : BitVec 64} {k : Nat}
    (hd : Handed S1 σ1 σ2 (InRegions B1) m1 m2 b k) (hs1 : BStep rt S σ B tb W1 σ1 B1 tb1 m m1)
    (hfr : ∀ p, scratchRet m S p → ¬ scratchRet m1 S1 p →
      (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions B p) :
    Handed S σ σ2 (InRegions B) m m2 b k := by
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  obtain ⟨hsrc, hno, hsr⟩ := hd.2.2 i hi
  have hsrc' : σ.own (b + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b + BitVec.ofNat 64 i)).isNone ∨
      InRegions B (b + BitVec.ofNat 64 i) := by
    rcases hsrc with h' | h' | h'
    · exact hs1.own h'
    · exact or_assoc.1 (or_right_comm.1 (hs1.frame.none_at h'))
    · exact hs1.src h'
  refine ⟨hsrc', hno, fun hs ↦ ?_⟩
  by_cases h1 : scratchRet m1 S1 (b + BitVec.ofNat 64 i)
  · exact hsr h1
  · obtain ⟨hm, ho, hr⟩ := hfr _ hs h1
    rcases hsrc' with h' | h' | h'
    · exact ho h'
    · exact not_isNone_of_isSome hm h'
    · exact hr h'

/-- **Two steps are one**, the second's stack `S1` at `m1` inside the first's (`hfr`). -/
theorem BStep.trans (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem B)
    (hs1 : BStep rt S σ B tb W1 σ1 B1 tb1 m m1) (hh1 : BHeld σ1 m1.dmem B1 tb1)
    (hs2 : BStep rt S1 σ1 B1 tb1 W2 σ2 B2 tb2 m1 m2) (hh2 : BHeld σ2 m2.dmem B2 tb2)
    (hfr : ∀ p, scratchRet m S p → ¬ scratchRet m1 S1 p →
      (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions B p) :
    BStep rt S σ B tb (fun p ↦ W1 p ∨ W2 p) σ2 B2 tb2 m m2 := by
  have hts := tableStep_trans hs1.table hs2.table
  have hsrc : ∀ p, σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions B1 p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact hs1.own hp
    · exact or_assoc.1 (or_right_comm.1 (hs1.frame.none_at hp))
    · exact hs1.src hp
  refine ⟨⟨fun p hp hm ↦ hs2.frame.1 p (fun h ↦ (hsrc p (h.imp_right .inr)).elim (fun h ↦ hp (.inl h))
      fun h ↦ h.elim (not_isNone_of_isSome hm) fun h ↦ hp (.inr h)) (hs1.frame.1 p hp hm), hs2.frame.2.1, hs2.frame.2.2.1, ?_, ?_,
    hs2.frame.2.2.2.2.2.1, hs1.frame.2.2.2.2.2.2.trans hs2.frame.2.2.2.2.2.2⟩, hts, ?_, ?_, ?_⟩
  · -- memory
    intro p hp
    have hp' : ¬ (σ.own p ∨ (InRegions B p ∨ TableMem tb2 p ∨ W1 p ∨ W2 p) ∨
        InRegions B p ∨ (m.dmem.get? p).isNone) := hp
    have hno : ¬ (σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p) := fun h' ↦ by
      rcases h' with h' | h' | h'
      · exact hp' (.inl h')
      · exact hp' (.inr (.inr (.inr h')))
      · exact hp' (.inr (.inr (.inl h')))
    rw [hs2.frame.2.2.2.1 p fun h' ↦ ?_, hs1.frame.2.2.2.1 p fun h' ↦ ?_]
    · rcases h' with h' | h' | h' | h'
      · exact hp' (.inl h')
      · rcases h' with h' | h' | h'
        · exact hp' (.inr (.inl (.inl h')))
        · exact hp' (.inr (.inl (.inr (.inl (tableMem_mono hs2.table h')))))
        · exact hp' (.inr (.inl (.inr (.inr (.inl h')))))
      · exact hp' (.inr (.inr (.inl h')))
      · exact hp' (.inr (.inr (.inr h')))
    · rcases h' with h' | h' | h' | h'
      · exact hno (hs1.own h')
      · rcases h' with h' | h' | h'
        · exact hno (hs1.src h')
        · exact hp' (.inr (.inl (.inr (.inl h'))))
        · exact hp' (.inr (.inl (.inr (.inr (.inr h')))))
      · exact hno (hs1.src h')
      · exact hno (hsrc p (.inr (.inl h')))
  · -- the runtime's memory
    intro p hp
    exact hsrc p (hs2.own hp)
  · -- the live blocks
    intro b
    rw [hs2.live b, hs1.live b]
    simp only [List.mem_append]
    constructor
    · rintro (⟨(⟨hbl, hbh⟩ | hb1 | hbt), hb1'⟩ | hb2 | hbt)
      · exact .inl ⟨hbl, hbh⟩
      · exact absurd hb1 hb1'
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inl hbt)))
      · exact .inr (.inl hb2)
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inr hbt)))
    · rintro (⟨hbl, hbh⟩ | hb2 | hbt)
      · by_cases hb1 : b ∈ B1
        · exact absurd (hs1.not_new hl hb hbl hbh (hh1.pos b hb1) hb1) id
        · exact .inl ⟨.inl ⟨hbl, hbh⟩, hb1⟩
      · exact .inr (.inl hb2)
      · rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt | hbt
        · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
          exact .inl ⟨.inr (.inr hbt), (hh1.table x hx b hbx).2.2⟩
        · exact .inr (.inr hbt)
  · -- the new blocks
    intro b hb2
    rcases hs2.handed b hb2 with hb1 | hd
    · rcases hs1.handed b hb1 with hb0 | hd
      · exact .inl hb0
      · exact .inr (handed_later hd (hh2.live b hb2).2.1 fun p hp ↦
          not_own_of_live hs2.frame.2.2.1 (hh2.live b hb2).1 hp)
    · exact .inr (handed_earlier hd hs1 hfr)
  · intro b hbt
    rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt1 | hbt2
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt1
      have hx2 : tb2 = some x := hs2.table (by rw [hx]; rfl) ▸ hx
      exact handed_later (hs1.tableHanded b hbt1) (hs2.frame.2.2.1.2.2 b (hh2.table x hx2 b hbx).1).1 fun p hp ↦
        not_own_of_live hs2.frame.2.2.1 (hh2.table x hx2 b hbx).1 hp
    · exact handed_earlier (hs2.tableHanded b hbt2) hs1 hfr

/-- **A step's writes grow** and its blocks may be listed otherwise. -/
theorem BStep.mono {W' : BitVec 64 → Prop} {B' : List Region}
    (hs : BStep rt S σ B tb W σ1 B1 tb1 m m1) (hW : ∀ p, W p → W' p)
    (hB : ∀ b, b ∈ B' ↔ b ∈ B1) : BStep rt S σ B tb W' σ1 B' tb1 m m1 := by
  refine ⟨hs.frame.mono (fun p h ↦ ?_) fun _ h ↦ h, hs.table, fun b ↦ ?_,
    fun b hb ↦ hs.handed b ((hB b).1 hb), hs.tableHanded⟩
  · rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hW p h))
  · rw [hs.live b]
    simp only [List.mem_append, hB b]

/-- **No run**, but memory written in `W`, none of it the runtime's or a GOT slot. -/
theorem BStep.of_writes {B' : List Region} (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem)
    (hgs : GotSlots σ m.dmem) (hlive : ∀ b ∈ B, b ∈ σ.live) (hk : Kept m.dmem m1.dmem)
    (hw : SameOutside m.dmem m1.dmem W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i))
    (hB : ∀ b, b ∈ B' ↔ b ∈ B) : BStep rt S σ B tb W σ B' tb m m1 := by
  refine ⟨⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hw p fun h ↦ hp
      (.inr (.inl (.inr (.inr h)))), fun p hp ↦ .inl hp,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hw hgot, rfl, rfl⟩, fun _ ↦ rfl, fun b ↦ ?_,
    fun b hb ↦ .inl ((hB b).1 hb), fun b hb ↦ ?_⟩
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self]
    simp only [List.append_nil, hB b]
    constructor
    · rintro hb
      by_cases h : b ∈ B
      · exact .inr h
      · exact .inl ⟨hb, h⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact hlive b hb
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self] at hb
    exact absurd hb List.not_mem_nil

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
