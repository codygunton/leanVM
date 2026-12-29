module

public import ProverAsm.Layout.X64.Build.Columns.Spec
public import ProverAsm.Layout.X64.Build.Columns.Placed
public import ProverAsm.Contract.Prove.TranscriptSizes
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Contract.Bus.LayoutMove
public import ProverAsm.Contract.Prove.CommitArgs
public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Model.Witness.Columns.BuildWindows
import Mathlib.Tactic.SplitIfs
import ProverAsm.Heavy

/-!
# `Witness::columns`: its premise from the `Witness` in memory, and its result as `prove_balance` reads it

The `Witness` is at `1824(%rsp)` (`WitnessAt`, from `layout::build`).

- `colsPre_of_witness`: the premise `ColsPre` of `columns_run` holds, with the addresses that the `Witness` has. So it
is satisfiable: `WitnessAt` and `PlacedIn` are what the model's `build` and `layout_of` give (`build_counts`,
  `placedIn_of_layoutOf`);
- `slices`: each slice of the result holds its column of the model's `StackWitness.columns`;
- `colsAt_of_end`: `prove_balance`'s `ColsAt`, from `ColsEnd`.

Open premise `ColsGeo`: the blocks of the `Witness` are data memory, apart from the frame and the result. Writer: the
heap at 4599 (`Wiring.Run`), whose live blocks they are.
-/

namespace ProverAsm.Layout.X64.Columns

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime (WordAt)
open ProverAsm.Statement (NatAt KAt at')
open ProverAsm.Statement.Commit (KsAt off)
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Model.Witness.Columns

@[expose] public section

/-! ## Words of the two languages of layouts -/

theorem wordAt_natAt {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {v : Nat} (h : NatAt R d a 8 v) :
    WordAt d a 8 v := by
  refine ProverAsm.Runtime.wordAt_of_digits h.1 fun i hi => ?_
  have := h.2.1 i (by simpa [ProverAsm.Statement.leBytes] using hi)
  rw [this]
  simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range]
  congr 1
  apply UInt8.toNat_inj.mp
  simp

/-- The bytes of a `K` from its word. -/
theorem kBytes_at {d : DataMem} {a : BitVec 64} {x : K} (h : WordAt d a 8 x.lane.toNat) : BytesAt d a x.toBytes := by
  have := (ProverAsm.Bus.X64.usizeAt_of_wordAt h (UInt64.toNat_lt _)).2
  rwa [show x.lane.toNat.toUInt64 = x.lane from by simp] at this

/-- **Words one by one are a slice of words.** -/
theorem ksAt_of {d : DataMem} {a : BitVec 64} {xs : List K} (hn : NoWrap a (8 * xs.length))
    (h : ∀ i (hi : i < xs.length), WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 xs[i].lane.toNat) : KsAt d a xs :=
  ⟨hn, ProverAsm.Contract.Prove.ks_bytes xs a fun i hi => kBytes_at (h i hi)⟩

/-- **A piece of the stack** at `Q` is a slice of its words. -/
theorem ksAt_piece {d : DataMem} {Q : BitVec 64} {q : Array K} (h : KsAt d Q q.toList) (h0 : Q ≠ 0)
    (h8 : Q.toNat % 8 = 0) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ q.size) :
    n = (q.extract o (o + n)).size ∧ Q + BitVec.ofNat 64 (o * 8) ≠ 0 ∧ (Q + BitVec.ofNat 64 (o * 8)).toNat % 8 = 0 ∧
      KsAt d (Q + BitVec.ofNat 64 (o * 8)) (q.extract o (o + n)).toList := by
  have hw := h.1
  unfold NoWrap at hw
  rw [Array.length_toList] at hw
  have hs : (q.extract o (o + n)).size = n := by rw [Array.size_extract]; omega
  have ht : (Q + BitVec.ofNat 64 (o * 8)).toNat = Q.toNat + o * 8 :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨hs.symm, fun hz => ?_, by rw [ht]; omega, ⟨?_, ?_⟩⟩
  · have := congrArg BitVec.toNat hz
    rw [ht] at this
    have h1 : Q.toNat = 0 := by
      have : (0 : BitVec 64).toNat = 0 := rfl
      omega
    exact h0 (BitVec.eq_of_toNat_eq h1)
  · unfold NoWrap
    rw [ht, Array.length_toList, hs]
    omega
  · refine ProverAsm.Contract.Prove.ks_bytes _ _ fun i hi => ?_
    rw [Array.length_toList, hs] at hi
    have := ProverAsm.Commit.X64.Twiddle.KsAt.word h (i := o + i) (by rw [Array.length_toList]; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o * 8 + 8 * i = 8 * (o + i) by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Array.length_toList]; omega),
      Option.getD_some] at this
    rw [Array.getElem_toList, Array.getElem_extract]
    exact this

/-- A `Vec<F64>`'s words: its address `p` and its length. -/
theorem vecK {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {xs : List K}
    (h : ProverAsm.Statement.VecKAt R d a xs) : ∃ p : BitVec 64, WordAt d (a + BitVec.ofNat 64 8) 8 p.toNat ∧
      WordAt d (a + BitVec.ofNat 64 16) 8 xs.length ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ NoWrap p (8 * xs.length) ∧
      ∀ i (hi : i < xs.length), WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 xs[i].lane.toNat := by
  obtain ⟨_, ptr, -, hp, hl, -, -, hne, hal, hnw, hx⟩ := h
  have hlt : ptr < 2 ^ 64 := hp.1
  have e : (BitVec.ofNat 64 ptr).toNat = ptr := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine ⟨BitVec.ofNat 64 ptr, by rw [e]; exact wordAt_natAt hp, wordAt_natAt hl, fun h0 => hne ?_,
    by rw [e]; exact hal, by unfold NoWrap; rw [e]; exact hnw, fun i hi => ?_⟩
  · rw [← e, h0]
    rfl
  · have := wordAt_natAt (hx i hi)
    rwa [BitVec.ofNat_add] at this

/-- The headers of a `Vec<Vec<F64>>`. -/
theorem vecVecK {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {xs : List (List K)}
    (h : ProverAsm.Statement.VecAt R 24 8 (ProverAsm.Statement.VecKAt R) d a xs) :
    ∃ (V : BitVec 64) (o : Nat → BitVec 64 × Nat), WordAt d (a + BitVec.ofNat 64 8) 8 V.toNat ∧
      WordAt d (a + BitVec.ofNat 64 16) 8 xs.length ∧ HeadersAt d V xs.length o ∧
      ∀ j (hj : j < xs.length), (o j).2 = xs[j].length ∧ (o j).1 ≠ 0 ∧ (o j).1.toNat % 8 = 0 ∧
        KsAt d (o j).1 xs[j] := by
  obtain ⟨_, ptr, -, hp, hl, -, -, -, -, -, hx⟩ := h
  have hlt : ptr < 2 ^ 64 := hp.1
  have e : (BitVec.ofNat 64 ptr).toNat = ptr := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  choose p h1 h2 h3 h4 h5 h6 using fun j (hj : j < xs.length) => vecK (hx j hj)
  refine ⟨BitVec.ofNat 64 ptr, fun j => if hj : j < xs.length then (p j hj, xs[j].length) else (0, 0),
    by rw [e]; exact wordAt_natAt hp, wordAt_natAt hl, fun j hj => ?_, fun j hj => ?_⟩
  · have a1 := h1 j hj
    have a2 := h2 j hj
    rw [BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at a1 a2
    simp only [hj, ↓reduceDIte]
    exact ⟨a1, a2⟩
  · simp only [hj, ↓reduceDIte]
    exact ⟨trivial, h3 j hj, h4 j hj, ksAt_of (h5 j hj) (h6 j hj)⟩

/-! ## The premise of `columns_run` -/

/-- What `Witness::columns` reads of the layout `L` and of a stack of `n` words at `q`. -/
def argsOf (q : BitVec 64) (n : Nat) (L : ProverAsm.Model.Layout.LayoutRs) : LoopArgs where
  q := q
  len := n
  ix := ((L.placements.getD 5 none).map (·.index)).getD 0
  tau := L.taus.toList.getD opKeccak 0
  pl i := (L.placements.getD i none).map fun p => (p.variableCount, p.index)

/-- **The blocks that the code reads and writes**: the frame, the placements at `P`, the two `Vec<Vec<F64>>` at `V1`
and `V2` and the result at `B` are data memory that does not wrap around, the first off all others, the result too. -/
structure ColsGeo (P V1 V2 B : BitVec 64) (m : MachineData) : Prop where
  place : CopyMem P B 210 m
  out : CopyMem V1 B 36 m
  inp : CopyMem V2 B 27 m

theorem two_pow_lt {v n : Nat} (h : 2 ^ v ≤ n) (hn : n < 2 ^ 61) : v < 64 := by
  have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt h hn)
  omega

theorem slot_add (m : MachineData) (o k : Nat) : frameAt m o + BitVec.ofNat 64 k = frameAt m (o + k) := by
  show rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 k = rspOf m + BitVec.ofNat 64 (o + k)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`ColsPre` from the `Witness`** at `1824(%rsp)`. The registers and the words at `144(%rsp)` and `224(%rsp)` are the
code's own, and `ColsGeo` is the heap's. -/
theorem colsPre_of_witness {R : BitVec 64 → Prop} {m : MachineData} {q : List K} {words inputs : List (List K)}
    {L : ProverAsm.Model.Layout.LayoutRs} {logMem nLog depth steps : Nat}
    (hw : ProverAsm.Statement.WitnessAt R m.dmem (frameAt m 1824) q words inputs (fun d p => LayoutAt d p L) logMem nLog
      depth steps) (h36 : words.length = 36) (h27 : inputs.length = 27) (hL : PlacedIn L q.length) :
    ∃ (Q P V1 V2 : BitVec 64) (o1 o2 : Nat → BitVec 64 × Nat),
      (∀ (B x : BitVec 64), ColsGeo P V1 V2 B m → reg m .rax = B → B ≠ 0 →
        reg m .r12 = BitVec.ofNat 64 (argsOf Q q.length L).tau → reg m .r14 = P →
        reg m .r15 = BitVec.ofNat 64 (argsOf Q q.length L).ix → WordAt m.dmem (frameAt m 144) 8 210 →
        WordAt m.dmem (frameAt m 224) 8 x.toNat → ColsPre (argsOf Q q.length L) P V1 V2 B x o1 o2 m) ∧
      WordAt m.dmem (frameAt m 1832) 8 Q.toNat ∧ WordAt m.dmem (frameAt m 1976) 8 P.toNat ∧
      WordAt m.dmem (frameAt m 1856) 8 V1.toNat ∧ WordAt m.dmem (frameAt m 1880) 8 V2.toNat ∧
      Q ≠ 0 ∧ Q.toNat % 8 = 0 ∧ KsAt m.dmem Q q ∧
      (∀ j (hj : j < words.length), (o1 j).2 = words[j].length ∧ (o1 j).1 ≠ 0 ∧ (o1 j).1.toNat % 8 = 0 ∧
        KsAt m.dmem (o1 j).1 words[j]) ∧
      ∀ j (hj : j < inputs.length), (o2 j).2 = inputs[j].length ∧ (o2 j).1 ≠ 0 ∧ (o2 j).1.toNat % 8 = 0 ∧
        KsAt m.dmem (o2 j).1 inputs[j] := by
  obtain ⟨hq, hv1, hv2, hl, -⟩ := hw
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := vecK hq
  obtain ⟨V1, o1, u1, u2, u3, u4⟩ := vecVecK hv1
  obtain ⟨V2, o2, w1, w2, w3, w4⟩ := vecVecK hv2
  obtain ⟨-, -, -, ⟨P, ⟨_, -, hP, -⟩, hpl⟩, -⟩ := hl
  have p1 := ProverAsm.Bus.X64.wordAt_of_usizeAt hP
  simp only [at', off, slot_add] at q1 q2 u1 u2 w1 w2 p1
  refine ⟨Q, P, V1, V2, o1, o2, fun B x hg hax hB h12 h14 h15 h144 h224 => ?_, q1, p1, u1, w1, q3, q4,
    ksAt_of q5 q6, u4, w4⟩
  have hget : ∀ i < 210, ProverAsm.Contract.Bus.Callees.OptPlacementAt m.dmem (P + BitVec.ofNat 64 (24 * i))
      (L.placements.getD i none) := fun i hi => by
    have hi' : i < L.placements.length := by rw [hL.count]; exact hi
    have := hpl i hi'
    rwa [show L.placements.getD i none = L.placements[i] from by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]]
  obtain ⟨p5, h5, hs⟩ := hL.slots
  refine ⟨⟨hg.place, h144, fun i hi => ?_, fun i hi v y hv => ?_, fun s hs' => ?_, ?_, hL.len⟩, hg.out, hg.inp,
    h36 ▸ u3, h27 ▸ w3, hax, h12, h14, h15, hB, q1, q2, h224, u1, h36 ▸ u2, w1, h27 ▸ w2⟩
  · have := hget i hi
    show WordAt _ _ _ (if ((L.placements.getD i none).map _).isSome then 1 else 0)
    rcases hp : L.placements.getD i none with _ | p
    · rw [hp] at this
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt this
    · rw [hp] at this
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt this.1
  · have := hget i hi
    have hv : (L.placements.getD i none).map (fun p => (p.variableCount, p.index)) = some (v, y) := hv
    rcases hp : L.placements.getD i none with _ | p
    · rw [hp] at hv
      cases hv
    · rw [hp] at this hv
      cases hv
      have hf := hL.fits i p hp
      have a1 := ProverAsm.Bus.X64.wordAt_of_usizeAt this.2.1
      have a2 := ProverAsm.Bus.X64.wordAt_of_usizeAt this.2.2
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add] at a1 a2
      exact ⟨a1, a2, two_pow_lt (Nat.le_trans (Nat.le_add_left _ _) hf) hL.len, hf⟩
  · show ((L.placements.getD 5 none).map (·.index)).getD 0 + _ + _ ≤ _
    rw [h5]
    exact hs s hs'
  · have := hs 0 (by decide)
    exact two_pow_lt (Nat.le_trans (Nat.le_add_left _ _) this) hL.len

/-! ## The columns -/

theorem slotOf_eq (i : Nat) : slotOf i = keccakSlot i := (keccakSlot_eq i).symm

/-- What the code reads of the layout, as the model has it. -/
def stackOf (L : ProverAsm.Model.Layout.LayoutRs) : StackLayout :=
  ⟨L.placements, L.shape.mu, L.shape.nLanes, L.taus.toList⟩

/-- **A column of the model's `Witness::columns`.** -/
theorem columns_getD {w : StackWitness} {L : ProverAsm.Model.Layout.LayoutRs} (h210 : L.placements.length = 210)
    (h36 : w.words.size = 36) (h27 : w.inputs.size = 27) :
    (w.columns (stackOf L)).size = 210 ∧ ∀ i < 210, (w.columns (stackOf L)).getD i #[] =
      if 116 ≤ i ∧ i < 152 then w.words.getD (i - 116) #[] else if 152 ≤ i ∧ i < 179 then w.inputs.getD (i - 152) #[]
      else match slotOf i, L.placements.getD i none with
        | some s, _ => w.q.extract ((argsOf 0 0 L).ix + s * 2 ^ (argsOf 0 0 L).tau)
            ((argsOf 0 0 L).ix + s * 2 ^ (argsOf 0 0 L).tau + 2 ^ (argsOf 0 0 L).tau)
        | none, none => #[]
        | none, some p => w.q.extract p.index (p.index + 2 ^ p.variableCount) := by
  constructor
  · unfold StackWitness.columns
    dsimp only
    rw [size_fold_set_add, size_fold_set_add]
    simp [stackOf, h210]
  intro i hi
  unfold StackWitness.columns
  dsimp only
  rw [getD_fold_set_add _ _ 27 h27 (fun k => w.inputs.getD k #[]) _ (by
      rw [size_fold_set_add]
      simp only [stackOf, List.size_toArray, List.length_map, List.length_zipIdx, h210]
      decide), getD_fold_set_add _ _ 36 h36 (fun k => w.words.getD k #[]) _ (by
      simp only [stackOf, List.size_toArray, List.length_map, List.length_zipIdx, h210]
      decide)]
  rw [show keccakBase + LeanVM.Protocol.Verifier.keccakInw = 152 from rfl,
    show keccakBase + LeanVM.Protocol.Verifier.keccakOut = 116 from rfl]
  by_cases h2 : 152 ≤ i ∧ i < 179
  · rw [ite_eq_left (show 152 ≤ i ∧ i < 152 + 27 from h2),
      ite_eq_right (show ¬(116 ≤ i ∧ i < 152) by omega), ite_eq_left h2]
  rw [ite_eq_right (show ¬(152 ≤ i ∧ i < 152 + 27) from h2)]
  by_cases h1 : 116 ≤ i ∧ i < 152
  · rw [ite_eq_left (show 116 ≤ i ∧ i < 116 + 36 from h1), ite_eq_left h1]
  rw [ite_eq_right (show ¬(116 ≤ i ∧ i < 116 + 36) from h1), ite_eq_right h1, ite_eq_right h2]
  have hi' : i < L.placements.length := by omega
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx]
  simp only [stackOf, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some, qkeccakSlotOf_eq, Nat.zero_add,
    slotOf_eq, List.getD_eq_getElem?_getD, argsOf]
  rfl

/-- **The slices are the model's columns**: at the end of the code, the 210 slices of the result are, in the memory
`d'` that holds the `Witness`'s words, the columns of `StackWitness.columns`, as `prove_balance` reads them. An
empty column's slice has the address 8. -/
theorem colsAt_of_end {m d : MachineData} {w : StackWitness} {L : ProverAsm.Model.Layout.LayoutRs} {Q B x : BitVec 64}
    {o1 o2 : Nat → BitVec 64 × Nat} (he : ColsEnd (argsOf Q w.q.size L) B x o1 o2 m d) (hB : NoWrap B 3360)
    (h36 : w.words.size = 36) (h27 : w.inputs.size = 27) (hL : PlacedIn L w.q.size) (hQ0 : Q ≠ 0)
    (hQ8 : Q.toNat % 8 = 0) (hQ : KsAt d.dmem Q w.q.toList)
    (hW : ∀ j < 36, (o1 j).2 = (w.words.getD j #[]).size ∧ (o1 j).1 ≠ 0 ∧ (o1 j).1.toNat % 8 = 0 ∧
      KsAt d.dmem (o1 j).1 (w.words.getD j #[]).toList)
    (hI : ∀ j < 27, (o2 j).2 = (w.inputs.getD j #[]).size ∧ (o2 j).1 ≠ 0 ∧ (o2 j).1.toNat % 8 = 0 ∧
      KsAt d.dmem (o2 j).1 (w.inputs.getD j #[]).toList) :
    ProverAsm.Statement.Bus.ColsAt d.dmem B ((List.range 210).map fun i => (colOf (argsOf Q w.q.size L) o1 o2 i).1)
      ((w.columns (stackOf L)).toList.map Array.toList) := by
  obtain ⟨hs, hc⟩ := columns_getD (w := w) hL.count h36 h27
  have hl : ((w.columns (stackOf L)).toList.map Array.toList).length = 210 := by simp [hs]
  refine ⟨by rw [hl]; exact hB, by rw [hl]; simp, fun i hi => ?_⟩
  rw [hl] at hi
  have ec : ((w.columns (stackOf L)).toList.map Array.toList)[i]'(by rw [hl]; exact hi) =
      ((w.columns (stackOf L)).getD i #[]).toList := by
    rw [List.getElem_map, Array.getElem_toList, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have ea : ((List.range 210).map fun i => (colOf (argsOf Q w.q.size L) o1 o2 i).1).getD i 0 =
      (colOf (argsOf Q w.q.size L) o1 o2 i).1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  obtain ⟨c1, c2⟩ := he.cols i hi
  have key : (colOf (argsOf Q w.q.size L) o1 o2 i).2 = ((w.columns (stackOf L)).getD i #[]).size ∧
      (colOf (argsOf Q w.q.size L) o1 o2 i).1 ≠ 0 ∧ (colOf (argsOf Q w.q.size L) o1 o2 i).1.toNat % 8 = 0 ∧
      KsAt d.dmem (colOf (argsOf Q w.q.size L) o1 o2 i).1 ((w.columns (stackOf L)).getD i #[]).toList := by
    rw [hc i hi]
    unfold colOf
    by_cases h1 : 116 ≤ i ∧ i < 152
    · rw [ite_eq_left h1, ite_eq_left h1]
      exact hW _ (by omega)
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 152 ≤ i ∧ i < 179
    · rw [ite_eq_left h2, ite_eq_left h2]
      exact hI _ (by omega)
    rw [ite_eq_right h2, ite_eq_right h2]
    have hslot : ∀ s, slotOf i = some s → s < 64 := fun s h => by
      unfold slotOf at h
      split_ifs at h <;> cases h <;> omega
    unfold sliceOf
    rcases hsi : slotOf i with _ | s
    · rcases hp : L.placements.getD i none with _ | p
      · have e : (argsOf Q w.q.size L).pl i = none := by
          show (L.placements.getD i none).map _ = none
          rw [hp]
          rfl
        dsimp only
        rw [e]
        exact ⟨rfl, (by decide : (8 : BitVec 64) ≠ 0), (by decide : (8 : BitVec 64).toNat % 8 = 0),
          (by decide : (8 : BitVec 64).toNat + 8 * 0 ≤ 2 ^ 64), fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · have e : (argsOf Q w.q.size L).pl i = some (p.variableCount, p.index) := by
          show (L.placements.getD i none).map _ = _
          rw [hp]
          rfl
        dsimp only
        rw [e]
        exact ksAt_piece hQ hQ0 hQ8 (Nat.two_pow_pos _) (hL.fits i p hp)
    · have hsl := hL.slots
      obtain ⟨p5, h5, hs'⟩ := hsl
      have hs64 : s < 64 := hslot s hsi
      have := hs' s hs64
      have ei : (argsOf 0 0 L).ix = p5.index := by
        show ((L.placements.getD 5 none).map (·.index)).getD 0 = _
        rw [h5]
        rfl
      dsimp only
      refine ksAt_piece hQ hQ0 hQ8 (Nat.two_pow_pos _) ?_
      rw [ei]
      exact this
  rw [ec, ea]
  exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt c1 (BitVec.isLt _), by
    rw [Array.length_toList, ← key.1]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt c2 (by
      have := ProverAsm.Runtime.wordOf_lt_pow d.dmem (B + BitVec.ofNat 64 (16 * i + 8)) 8
      rw [c2.2] at this
      exact Nat.lt_of_lt_of_le this (by decide)), key.2⟩

end

end ProverAsm.Layout.X64.Columns
