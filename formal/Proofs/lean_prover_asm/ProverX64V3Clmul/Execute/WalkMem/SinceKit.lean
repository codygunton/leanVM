module

public import ProverX64V3Clmul.Execute.ExecOnce.RowsHeld
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.E3.Row

/-!
# The serial walk's kit that counts from a state

The handlers of `walk::<Mem>` are proved for every kit (`MemWalkKit`), whose `Held` says what the rows and the lanes' `Vec` are in memory. So a handler's proof, taken at the kit `sinceLaws es0 n0`,
says at each of its states what was pushed since the steps `es0`: the rows of the steps after them, each at its place after the first `n0 j`, and the whole `Vec<Lanes>`. Of the rows before it says
only how many they are.

- `Ctx.since`: a walk's context with this kit; `OpPre.since`: the precondition of an op's handler gives the one at this kit, the lanes' `Vec` being the model's at the entry;
- `On.seen`: what the loop's state says of the `Krow` table and of the lanes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Trace (Emit esCnt esBc rowCounts)

@[expose] public section

/-- **The rows pushed since the steps `es0`**, after the first `n0 j` rows of each table, of which nothing is said. -/
def SinceHold (es0 : List Emit) (n0 : Nat → Nat) (d : DataMem) (rw : BitVec 64) (rh : List RowsHdr) (es : List Emit) : Prop :=
  ∃ t, es = es0 ++ t ∧ RowSetHolds d rw rh fun j ↦ List.replicate (n0 j) [] ++ stepRows j es0 t

theorem since_le {es0 t : List Emit} {n0 : Nat → Nat} (j i : Nat) (fs : List (Nat × Nat × Nat)) (h : (List.replicate (n0 j) [] ++ stepRows j es0 t)[i]? = some fs) :
    ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes.getD j 0 := by
  by_cases hi : i < n0 j
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_replicate, ite_eq_left hi] at h
    cases h
    exact fun _ hf ↦ absurd hf List.not_mem_nil
  · rw [List.getElem?_append_right (by simpa using hi)] at h
    exact stepRows_le h

/-- **The kit's half that counts from the steps `es0`.** -/
def sinceLaws (es0 : List Emit) (n0 : Nat → Nat) : HeldLaws :=
  heldOf (SinceHold es0 n0) (fun ⟨t, he, H⟩ h1 h2 ↦ ⟨t, he, H.move since_le h1 h2⟩)
    (fun {_ _ _ _ _ _ es'} ⟨t, he, H⟩ A h1 h2 ↦ ⟨t ++ es', by rw [he, List.append_assoc], by
      subst he
      have h := RowSetHolds.append H since_le A h1 h2
      simpa only [RowSetHolds, stepRows_append, List.append_assoc] using h⟩)
    fun ⟨_, _, H⟩ ↦ ⟨H.1, fun j hj ↦ ⟨_, (H.2 j hj).1⟩⟩

/-- A kit with another half for the rows and the lanes. -/
def MemWalkKit.withHeld (K : MemWalkKit) (H : HeldLaws) : MemWalkKit :=
  { K with
    Held := H.Held
    held_move := H.move
    held_lanes_append := H.lanes
    held_append := H.rows }

/-- **The walk's context with the kit that counts from `es0`.** -/
def Ctx.since (c : Ctx) (es0 : List Emit) (n0 : Nat → Nat) : Ctx := { c with K := c.K.withHeld (sinceLaws es0 n0) }

end

public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- The loop's state at another kit's half. -/
theorem On.withHeld (h : On c s L m) {H : HeldLaws} (hH : H.Held m.dmem c.rows c.la s.es s.ks (rowSetBlocks s.rh ++ s.hk.block lanesBytes)) :
    On { c with K := c.K.withHeld H } s L m :=
  { h with held := { h.held with held := hH } }

/-- **An op's precondition at the kit that counts from its steps.** -/
theorem OpPre.since {op : ProverAsm.Model.Execute.Op} (h : OpPre c s L op m) (hL : LanesHold m.dmem s.hk.ptr s.ks) :
    ∃ n0 : Nat → Nat, (∀ j < 6, RowsAt m.dmem (c.rows + BitVec.ofNat 64 (32 * j)) (tableHdr s.rh j) (n0 j)) ∧ OpPre (c.since s.es n0) s L op m := by
  have hr := h.on.held.rows
  have hn : ∀ j, ∃ n, j < 6 → RowsAt m.dmem (c.rows + BitVec.ofNat 64 (32 * j)) (tableHdr s.rh j) n := fun j ↦ by
    by_cases hj : j < 6
    · obtain ⟨n, hn⟩ := h.on.rowsAt hj
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose n0 hn0 using hn
  refine ⟨n0, hn0, { h with on := h.on.withHeld ⟨s.rh, s.hk, rfl, ⟨[], (List.append_nil _).symm, hr.1, fun j hj ↦ ?_⟩, h.on.held.lanes, hL⟩ }⟩
  have e : List.replicate (n0 j) [] ++ stepRows j s.es [] = List.replicate (n0 j) ([] : List (Nat × Nat × Nat)) := by simp [stepRows]
  simp only [e, List.length_replicate]
  refine ⟨hn0 j hj, fun i fs hi f hf ↦ ?_⟩
  rw [List.getElem?_replicate] at hi
  split at hi
  · cases hi; cases hf
  · cases hi

/-- **What the loop's state says at that kit**: the lanes' `Vec`, and the `Krow` table with the rows pushed since. -/
theorem On.seen {es0 : List Emit} {n0 : Nat → Nat} (h : On (c.since es0 n0) s L m) :
    ∃ hk t rh, VecHdrAt m.dmem c.la hk s.ks.size ∧ LanesHold m.dmem hk.ptr s.ks ∧ s.es = es0 ++ t ∧
      RowsAt m.dmem (c.slot 1648) (tableHdr rh 5) (n0 5 + (stepRows 5 es0 t).length) ∧
      ∀ i fs, (stepRows 5 es0 t)[i]? = some fs → ∀ f ∈ fs, WordAt m.dmem (rowAddr (tableHdr rh 5) 176 (n0 5 + i) + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
  obtain ⟨rh, hk, -, ⟨t, he, -, H⟩, hV, hL⟩ := h.held.held
  obtain ⟨hR, hF⟩ := H 5 (by decide)
  rw [List.length_append, List.length_replicate] at hR
  have ha : c.rows + BitVec.ofNat 64 (32 * 5) = c.slot 1648 := by
    simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨hk, t, rh, hV, hL, he, ha ▸ hR, fun i fs hi f hf ↦ hF (n0 5 + i) fs ?_ f hf⟩
  rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  exact hi

end

end ProverX64V3Clmul.Execute.WalkMem
