module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.Table.Prove.Sizes
import ProverAsm.Model.Table.Driver
import ProverAsm.Heavy

/-!
# What the cuts of a round have besides the shared part, across a step

- `Stay.same`: the bytes of a range of the frame. `low_stay'`, `split_keep`, `kar_keep`: the three forms of an element there.
- `RoundWords.stay`, `Drawn.stay`: these parts of a cut.
- `roundMsg_length`, `Entry.drawn_sizes`: six tables and a point of `n` coordinates while the challenge is bound.
- `limbs_add`, `limbs_one`: the limbs of a sum.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Model.Table ProverAsm.Bus.X64.BodyKit
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The ranges `rs` of the frame (offset, bytes) are clear of `L`. -/
def rangesClear (L rs : List (Nat × Nat)) : Bool := rs.all fun r ↦ clear L r.1 r.2 && Nat.ble (r.1 + r.2) 3840

/-- The ranges of `Drawn`. -/
def drawnRanges : List (Nat × Nat) :=
  [(1984, 16), (2016, 8), (2400, 16), (2432, 8), (2336, 16), (2368, 8), (1664, 16), (2304, 8), (1888, 16), (2048, 16), (2080, 16), (1872, 16), (1272, 8), (448, 24), (2272, 16), (1824, 8), (1952, 8), (1632, 8)]

end

public section

section
variable {d d' : DataMem} {lo mid cross hi : BitVec 64} {x : E}

theorem split_keep (h : SplitAt d lo hi x) (h1 : Same d d' lo 16) (h2 : Same d d' hi 8) : SplitAt d' lo hi x := ⟨low_keep h.1 h1, word_same h.2 h2⟩

theorem kar_keep (h : KarAt d lo mid cross x) (h1 : Same d d' lo 16) (h2 : Same d d' mid 16) (h3 : Same d d' cross 16) : KarAt d' lo mid cross x :=
  ⟨split_keep h.1 h1 (h2.head (by decide)), word_same h.2.1 (h2.part 8 8 (by decide)), word_same h.2.2.1 (h3.head (by decide)), word_same h.2.2.2 (h3.part 8 8 (by decide))⟩

end

section
variable {c : TCall} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {m m' : MachineData}

/-- **The bytes of a range of the frame** that the step leaves. -/
theorem StayW.same {W : List (BitVec 64 × Nat)} (s : StayW c W L bs m m') {rs : List (Nat × Nat)} (hc : rangesClear L rs = true) {o n : Nat} (hr : (o, n) ∈ rs) : Same m.dmem m'.dmem (tf c.m0 o) n := fun i hi ↦ by
  have := List.all_eq_true.mp hc _ hr
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact s.frame.byte this.1 this.2 hi

theorem Stay.same (s : Stay c L bs m m') {rs : List (Nat × Nat)} (hc : rangesClear L rs = true) {o n : Nat} (hr : (o, n) ∈ rs) : Same m.dmem m'.dmem (tf c.m0 o) n := StayW.same s hc hr

theorem RoundWords.stay {W : List (BitVec 64 × Nat)} {r : Nat} (h : RoundWords c r m) (s : StayW c W L bs m m') (hc : clearAll L [152, 536, 680, 1944, 1928] = true := by decide) : RoundWords c r m' :=
  ⟨h.lt, s.word hc (by decide) h.half, s.word hc (by decide) h.zetaM, ⟨s.word hc (by decide) h.var.1, s.word hc (by decide) h.var.2⟩, s.word hc (by decide) h.round⟩

theorem Drawn.stay {r : Nat} {d : Driver} {rk : E} (h : Drawn c r d rk m) (s : Stay c L bs m m') (hc : rangesClear L drawnRanges = true := by decide) : Drawn c r d rk m' := by
  have k := fun {o n : Nat} (hr : (o, n) ∈ drawnRanges) ↦ s.same hc hr
  exact ⟨split_keep h.h0 (k (by decide)) (k (by decide)), split_keep h.h1 (k (by decide)) (k (by decide)), split_keep h.h2 (k (by decide)) (k (by decide)), split_keep h.h3 (k (by decide)) (k (by decide)),
    kar_keep h.k (k (by decide)) (k (by decide)) (k (by decide)), split_keep h.waiting (k (by decide)) (k (by decide)), ⟨ea_keep h.challenge.1 (k (by decide)), low_keep h.challenge.2 (k (by decide))⟩,
    word_same h.limbs.1 (k (by decide)), word_same h.limbs.2.1 (k (by decide)), word_same h.limbs.2.2 (k (by decide))⟩

end

/-! ## Sizes -/

theorem roundMsg_length (zeta : List E) (v : Nat) (d : Driver) : (roundMsg zeta v d).2.1.length = d.tables.length := by
  unfold roundMsg
  rw [messages_eq]
  exact List.length_map _

section
variable [Kraken.Labels] {c : TCall}

/-- **While the challenge is bound**: six tables, and a point of `n` coordinates. -/
theorem Entry.drawn_sizes (he : Entry c) {r : Nat} (hr : r < c.a.n) {sp' : Sponge} {d : Driver} {rk : E} {bytes : List UInt8} (h : transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, rk), sp', bytes)) :
    d.tables.length = 6 ∧ (roundMsg c.a.zeta (varAt c.a r) d).2.1.length = 6 ∧ (d.chi.set (varAt c.a r) rk).length = c.a.n := by
  obtain ⟨_, _, h⟩ := drawnAt_driver h
  obtain ⟨h1, h2⟩ := he.sizes hr.le h
  exact ⟨h1, (roundMsg_length _ _ _).trans h1, by rw [List.length_set, h2]⟩

/-- The half of a round's rows is a small number. -/
theorem Entry.half_lt (he : Entry c) (r : Nat) : 2 ^ varAt c.a r < 2 ^ 56 := by
  have := he.small
  exact Nat.pow_lt_pow_right (by decide) (by unfold varAt; omega)

end

/-! ## Limbs -/

theorem limbs_add (a b : E) : (F192.ofE (a + b)).c0 = (F192.ofE a).c0 ^^^ (F192.ofE b).c0 ∧ (F192.ofE (a + b)).c1 = (F192.ofE a).c1 ^^^ (F192.ofE b).c1 ∧
    (F192.ofE (a + b)).c2 = (F192.ofE a).c2 ^^^ (F192.ofE b).c2 := ⟨congrArg UInt64.toBitVec (K.lane_add _ _), congrArg UInt64.toBitVec (K.lane_add _ _), congrArg UInt64.toBitVec (K.lane_add _ _)⟩

theorem limbs_one : (F192.ofE 1).c0 = 1#64 ∧ (F192.ofE 1).c1 = 0#64 ∧ (F192.ofE 1).c2 = 0#64 := ⟨rfl, rfl, rfl⟩

end

#guard_axioms Drawn.stay
#guard_axioms Entry.drawn_sizes

end ProverAsm.Bus.X64.Table.Prove
