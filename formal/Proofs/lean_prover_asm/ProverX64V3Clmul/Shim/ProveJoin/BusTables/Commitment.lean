import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Live
import ProverAsm.Commit.X64.Keep.End
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Heavy

/-!
# The commitment and the bus's result, kept

`commitment_keep`: the commitment is there in each memory that has the same bytes in its words of the frame and in its blocks. `vecHeld_keep`, `claimsHeld_keep`, `formsHeld_keep`: the same for what the bus's result holds.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.BodyKit
open ProverAsm.Commit.X64.Keep (dataBlocks dataBlocks_copy proverDataAt_copy usize_copy ksAt_same)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

variable {own own' : List (BitVec 64 × Nat)} {d d' : DataMem} {p : BitVec 64}

theorem off_add (p : BitVec 64) (o i : Nat) : off p o + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (o + i) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]

theorem value_keep {e : E} (h : BytesAt d p e.toBytes) (hs : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : BytesAt d' p e.toBytes := fun i hi ↦
  (hs i (by rwa [ProverAsm.Bus.X64.ProductsInto.E.toBytes_length] at hi)).trans (h i hi)

theorem vecAt_keep {ptr : BitVec 64} {n : Nat} (h : VecAt d p ptr n) (hs : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : VecAt d' p ptr n := by
  obtain ⟨cap, h1, h2, h3, h⟩ := h
  exact ⟨cap, usize_copy h1 fun i hi ↦ hs i (by omega), usize_copy h2 fun i hi ↦ by rw [off_add]; exact hs _ (by omega), usize_copy h3 fun i hi ↦ by rw [off_add]; exact hs _ (by omega), h⟩

theorem held_same {n : Nat} (h : Held own p n) (hb : OwnSame own d d') : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ by
  rcases h with rfl | ⟨b, hb', rfl, hn⟩
  · omega
  · exact hb b hb' _ (inRange_lt' (by omega))

theorem held_sub {n : Nat} (h : Held own p n) (ho : ∀ b ∈ own, b ∈ own') : Held own' p n := h.imp id fun ⟨b, hb, h⟩ ↦ ⟨b, ho b hb, h⟩

theorem vecHeld_keep {xs : List E} (h : VecHeld own d p xs) (hb : OwnSame own d d') (ho : ∀ b ∈ own, b ∈ own') (hs : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : VecHeld own' d' p xs := by
  obtain ⟨ptr, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨ptr, ⟨vecAt_keep h1 hs, ProverAsm.Bus.X64.Sret.esAt_congr h2 (held_same h3 hb)⟩, held_sub h3 ho⟩

/-- A part of a held range keeps its bytes. -/
theorem part_same {q : BitVec 64} {N : Nat} (h : ∀ i < N, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) {o n : Nat} (hon : o + n ≤ N) :
    ∀ i < n, d'.get? (off q o + BitVec.ofNat 64 i) = d.get? (off q o + BitVec.ofNat 64 i) := fun i hi ↦ by rw [off_add]; exact h _ (by omega)

theorem claimsHeld_keep {cs : List LeanVM.Protocol.Verifier.ColumnClaim} (h : ClaimsHeld own d p cs) (hb : OwnSame own d d') (ho : ∀ b ∈ own, b ∈ own') (hs : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    ClaimsHeld own' d' p cs := by
  obtain ⟨b, h1, h2, h3⟩ := h
  refine ⟨b, vecAt_keep h1 hs, held_sub h2 ho, fun i hi ↦ ?_⟩
  obtain ⟨⟨c1, c2, c3⟩, c4⟩ := h3 i hi
  have V := vecHeld_keep c4 hb ho fun j hj ↦ part_same (held_same h2 hb) (o := 56 * i) (n := 56) (by omega) j (by omega)
  have B : ∀ {o n : Nat}, o + n ≤ 56 → ∀ j < n, d'.get? (off (off b (56 * i)) o + BitVec.ofNat 64 j) = d.get? (off (off b (56 * i)) o + BitVec.ofNat 64 j) := fun {o n} h j hj ↦ by
    rw [off_add (off b (56 * i)) o j]
    exact part_same (held_same h2 hb) (o := 56 * i) (n := 56) (by omega) _ (by omega)
  exact ⟨⟨let ⟨c, h, _⟩ := V; ⟨c, h⟩, usize_copy c2 (B (by decide)), value_keep c3 (B (by decide))⟩, V⟩

theorem vecOwn_keep {size : Nat} (h : VecOwn own d size p) (hs : ∀ i < 16, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : VecOwn own d' size p :=
  let ⟨b, cap, h1, h2, h3⟩ := h
  ⟨b, cap, usize_copy h1 fun i hi ↦ hs i (by omega), usize_copy h2 fun i hi ↦ by rw [off_add]; exact hs _ (by omega), h3⟩

theorem prodsAt_keep {ps : List (Nat × Nat × E)} (h : ProdsAt d p ps) (hs : ∀ i < 40 * ps.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : ProdsAt d' p ps :=
  ⟨h.1, fun i hi ↦ have ⟨h1, h2, h3⟩ := h.2 i hi
    ⟨usize_copy h1 (part_same hs (by omega)), usize_copy h2 (part_same hs (by omega)), value_keep h3 (part_same hs (by omega))⟩⟩

theorem formsHeld_keep {fs : Array BusForm} (h : FormsHeld own d p fs) (hb : OwnSame own d d') (ho : ∀ b ∈ own, b ∈ own') (hs : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : FormsHeld own' d' p fs := by
  obtain ⟨b, h1, h2, h3⟩ := h
  refine ⟨b, vecAt_keep h1 hs, held_sub h2 ho, fun t ht ↦ ?_⟩
  obtain ⟨⟨-, ⟨pq, e1, e2⟩, e3⟩, h5, q, h6, h7⟩ := h3 t ht
  have B : ∀ {o n : Nat}, o + n ≤ 72 → ∀ j < n, d'.get? (off b (72 * t + o) + BitVec.ofNat 64 j) = d.get? (off b (72 * t + o) + BitVec.ofNat 64 j) := fun {o n} h ↦ part_same (held_same h2 hb) (by omega)
  have V5 := vecHeld_keep h5 hb ho (B (o := 0) (by omega))
  have V6 := vecAt_keep h6 (B (o := 24) (by omega))
  have eq : off (off b (72 * t)) 24 = off b (72 * t + 24) := off_add _ _ _
  obtain rfl : pq = q := (ProverAsm.Contract.Layout.vec_unique (eq ▸ e1) h6).1
  refine ⟨⟨let ⟨c, h, _⟩ := V5; ⟨c, h⟩, ⟨pq, eq ▸ V6, ?_⟩, ?_⟩, V5, pq, V6, held_sub h7 ho⟩
  · exact prodsAt_keep e2 (held_same h7 hb)
  · refine value_keep e3 fun i hi ↦ ?_
    rw [off_add (off b (72 * t)) 48 i]
    exact part_same (held_same h2 hb) (o := 72 * t) (n := 72) (by omega) _ (by omega)

/-- **The commitment, kept.** -/
theorem commitment_keep {T : Nat} {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {mx m m' : MachineData} {q zb : BitVec 64} {stack : List K} {bufs : DataBufs} (h : CommitmentKept own T x W z mx q stack bufs zb m)
    (h1 : ∀ i < 24, m'.dmem.get? (xf mx 1824 + BitVec.ofNat 64 i) = m.dmem.get? (xf mx 1824 + BitVec.ofNat 64 i)) (h2 : ∀ i < 240, m'.dmem.get? (xf mx 2192 + BitVec.ofNat 64 i) = m.dmem.get? (xf mx 2192 + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ own, b ∈ dataBlocks bufs m.dmem (xf mx 2192) ∨ b.1 = q ∨ b.1 = zb → b ∈ own' ∧ ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p) :
    CommitmentKept own' T x W z mx q stack bufs zb m' ∧ dataBlocks bufs m'.dmem (xf mx 2192) = dataBlocks bufs m.dmem (xf mx 2192) := by
  obtain ⟨c1, ⟨c2, c3⟩, c4, ⟨c5, c6, ⟨⟨c7, c8⟩, c9, c10⟩, c11, c12⟩, c13, c14, c15, c16⟩ := h
  have hd := dataBlocks_copy bufs (p := xf mx 2192) (p' := xf mx 2192) (d := m.dmem) (d' := m'.dmem) fun i hi ↦ h2 i (by omega)
  have keep : ∀ {a : BitVec 64} {n : Nat}, Held own a n → a = q ∨ a = zb → Held own' a n ∧ ∀ i < n, m'.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := fun {a n} h ha ↦ by
    rcases h with rfl | ⟨b, hb', rfl, hn⟩
    · exact ⟨.inl rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    · obtain ⟨k1, k2⟩ := hb b hb' (.inr ha)
      exact ⟨.inr ⟨b, k1, rfl, hn⟩, fun i hi ↦ k2 _ (inRange_lt' (by omega))⟩
  obtain ⟨k1, k2⟩ := keep c4 (.inl rfl)
  obtain ⟨k3, k4⟩ := keep c13 (.inr rfl)
  have P := fun {o n : Nat} (h : o + n ≤ 240) ↦ part_same h2 (o := o) (n := n) h
  refine ⟨⟨c1, ⟨vecAt_keep c2 h1, ksAt_same c3 k2⟩, k1, ⟨?_, ?_, ⟨⟨vecAt_keep c7 (P (by decide)), ProverAsm.Bus.X64.Sret.esAt_congr c8 k4⟩, ?_, ?_⟩, usize_copy c11 (P (by decide)), usize_copy c12 (P (by decide))⟩, k3, ?_, ?_, c16⟩, hd⟩
  · intro i hi
    rw [h2 i hi]
    exact c5 i hi
  · exact proverDataAt_copy c6 (fun i hi ↦ h2 i (by omega)) fun r hr i hi ↦ (hb r (c14 r hr) (.inl hr)).2 _ (inRange_lt' hi)
  · refine usize_copy c9 fun i hi ↦ ?_
    rw [off_add]
    exact P (n := 64) (by decide) _ (by omega)
  · refine value_keep c10 fun i hi ↦ ?_
    rw [off_add]
    exact P (n := 64) (by decide) _ (by omega)
  · intro b hb'
    rw [hd] at hb'
    exact (hb b (c14 b hb') (.inl hb')).1
  · have U : ∀ {o v : Nat}, o + 8 ≤ 240 → UsizeAt m.dmem (off (xf mx 2192) o) v → UsizeAt m'.dmem (off (xf mx 2192) o) v := fun h hu ↦ usize_copy hu (P h)
    have U0 : ∀ {v : Nat}, UsizeAt m.dmem (xf mx 2192) v → UsizeAt m'.dmem (xf mx 2192) v := fun hu ↦ usize_copy hu fun i hi ↦ h2 i (by omega)
    obtain ⟨e1, e2, e3⟩ := c15
    exact ⟨U (by decide) e1, U (by decide) e2, e3.imp U0 fun e ↦ e.imp (fun e ↦ ⟨U0 e.1, U (by decide) e.2⟩) fun e ↦ ⟨U0 e.1, U (by decide) e.2.1, e.2.2⟩⟩

#guard_axioms commitment_keep
#guard_axioms formsHeld_keep
#guard_axioms claimsHeld_keep

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
