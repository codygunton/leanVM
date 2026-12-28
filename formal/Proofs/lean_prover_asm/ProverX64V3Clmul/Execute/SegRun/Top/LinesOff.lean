module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write

/-!
# `segments::run`'s blocks are no worker's scratch line (x86-64)

`LinesOffLv T lines lv`: no block of `lv` of a byte or more is a worker's scratch line
(`lineBlock (lines i)`, `i < T`). It is a separate invariant beside `Sofar`, indexed by the workers'
lines (`TlsScratch`'s, as `PoolSite` holds them at a dispatch site), not a field of `Sofar`. Its
steps, for `Sofar`'s `lv`:

- the call's own writes (`Sofar.write`: `lv` and the lines unchanged): nothing to show;
- a free (`Sofar.free`: `lv'` inside `lv`) and any step that drops blocks: `LinesOffLv.of_sub`;
- a call into the runtime that hands out blocks `nb` (`Sofar.call`: `nb ++ lv`, each `Handed`; an
  allocation keeps the lines): `LinesOffLv.of_handed`. A handed byte was the runtime's, unmapped or
  given (`G`), and a line of a byte or more is live (`TlsScratch`), so holds none of the runtime's
  bytes and is mapped (`LiveApart`);
- a dispatch (`RtStep` from `lines` to `lines'`, the job's kept blocks `nb` no new line, as
  `NewLive` states them): `LinesOffLv.of_rtStep`. Each byte of a new line was `RtMem`: the
  runtime's, unmapped or an old line's, none of which an old block of `lv` holds
  (`LinesOffLv.not_inRange`);
- where no worker holds a line (`scratchEmpty`, a thread's start): `LinesOffLv.of_empty`.

`AtFin.blkLine` (Top/FinLink.lean) reads `FinishPre.blkLine` off it for `steps`' block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **No block of `lv` of a byte or more is one of the `T` workers' scratch lines** `lines`. -/
def LinesOffLv (T : Nat) (lines : Nat → BitVec 64 × Nat) (lv : List Region) : Prop :=
  ∀ b ∈ lv, 0 < b.2 → ∀ i < T, b ≠ lineBlock (lines i)

variable {σ : RtState} {T : Nat} {lines lines' : Nat → BitVec 64 × Nat} {lv : List Region}
  {d : DataMem}

/-- A block of a byte or more holds its first byte. -/
private theorem inRange_first {b : Region} (h : 0 < b.2) : InRange b.1 b.2 b.1 := by
  show (b.1 - b.1).toNat < b.2
  rw [BitVec.sub_self]
  simpa using h

/-- A live block's bytes are none of the runtime's, and mapped. -/
private theorem live_byte (hla : LiveApart σ d) {x : Region} (hx : x ∈ σ.live) {q : BitVec 64}
    (hq : InRange x.1 x.2 q) : ¬ σ.own q ∧ (d.get? q).isSome := by
  obtain ⟨hj, he⟩ := eq_add_of_inRange hq
  have h1 := hla.1 x hx _ hj
  have h2 := (hla.2.2 x hx).1 _ hj
  rw [he] at h1 h2
  exact ⟨h1, h2⟩

/-- Two blocks of a list pairwise apart, distinct, are apart. -/
private theorem apart_of_pairwise {l : List Region}
    (hd : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {b b' : Region}
    (hb : b ∈ l) (hb' : b' ∈ l) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  induction l with
  | nil => simp at hb
  | cons y t ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hb with rfl | hb1
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact absurd rfl hne
      · exact hd.1 _ hb1'
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact Or.symm (hd.1 _ hb1)
      · exact ih hd.2 hb1 hb1'

/-- A line of a byte or more holds a worker's line of one or more. -/
private theorem line_pos {i : Nat} (h : 0 < (lineBlock (lines i)).2) : 0 < (lines i).2 := by
  rcases Nat.eq_zero_or_pos (lines i).2 with h0 | h0
  · simp [lineBlock, h0] at h
  · exact h0

/-- **Across a call that hands out blocks `nb`** (`Handed`, from `m` with the runtime at `σ`; the
lines kept): a handed byte was the runtime's, unmapped or given (`G`, in no line), and a line of a
byte or more is live in `σ`, none of its bytes the runtime's and all mapped. -/
theorem LinesOffLv.of_handed {S : Nat} {σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}
    {nb : List Region} (h : LinesOffLv T lines lv) (hla : LiveApart σ m.dmem)
    (hlive : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live)
    (hG : ∀ q, G q → ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q)
    (hnb : ∀ b ∈ nb, Handed S σ σ' G m m' b.1 b.2) : LinesOffLv T lines (nb ++ lv) := by
  intro b hb hpos i hi he
  rcases List.mem_append.1 hb with hn | hl
  · have hq0 := inRange_first hpos
    obtain ⟨hj, hej⟩ := eq_add_of_inRange hq0
    obtain ⟨hsrc, -, -⟩ := (hnb b hn).2.2 _ hj
    rw [hej] at hsrc
    have hL := hlive i hi (line_pos (lines := lines) (i := i) (he ▸ hpos))
    have hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 b.1 := he ▸ hq0
    obtain ⟨hno, hmap⟩ := live_byte hla hL hq
    rcases hsrc with ho | hu | hg
    · exact hno ho
    · rw [Option.isNone_iff_eq_none.mp hu] at hmap
      cases hmap
    · exact hG _ hg i hi hq
  · exact h b hl hpos i hi he

end

end ProverX64V3Clmul.Execute.SegRun.Top
