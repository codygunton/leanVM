module

public import ProverAsm.Bus.X64.Table.Jobs.Fold
public import ProverAsm.Bus.X64.Table.Jobs.Expand
public import ProverAsm.Bus.X64.Table.Jobs.Evals
public import Elf.X64.Sym.Cfg.At2
public import NativeProver.Transcript.Bytes
import all ProverAsm.Contract.Bus.Lanes

/-!
# What the claims of `table_sumcheck::prove`'s jobs share

`fold_use`, `expand_use`, `evals_use`: `SlotUse` of each job. Two claims take other tasks, so they write other vectors of the state (`pair_unique`,
`vec_mine`); they touch the same byte only in the slot of one worker that runs both. `ClaimRunSlots.dispatch` takes each with the job's contract.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table

public section

/-! ## Memory that agrees on the bytes read -/

section
variable {d d' : DataMem} {a : BitVec 64}

theorem inRange_at (a : BitVec 64) {o i n : Nat} (h : o + i < n) (hn : n ≤ 2 ^ 64) : InRange a n (off a o + BitVec.ofNat 64 i) := by
  show InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_ofNat h hn

theorem bytesAt_agree {bs : List UInt8} (h : BytesAt d a bs) (hd : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (hd i hi).trans (h i hi)

theorem x8At_agree {v : Nat → E} (h : X8At d a v) (hd : ∀ q, InRange a 192 q → d'.get? q = d.get? q) : X8At d' a v := by
  obtain ⟨⟨x, h1, h2⟩, ⟨y, h3, h4⟩⟩ := h
  refine ⟨⟨x, bytesAt_agree h1 fun i hi ↦ hd _ ?_, h2⟩, ⟨y, bytesAt_agree h3 fun i hi ↦ hd _ ?_, h4⟩⟩
  · rw [regBytes_length] at hi
    exact inRange_ofNat (by omega) (by decide)
  · rw [regBytes_length] at hi
    exact inRange_at a (by omega) (by decide)

theorem prodBytes_length (p : FieldE.Prod8) : (prodBytes p).length = 384 := by
  simp [prodBytes, regBytes_length, List.finRange_succ]

theorem prod8At_agree {v : Vec8} (h : Prod8At d a v) (hd : ∀ q, InRange a 384 q → d'.get? q = d.get? q) : Prod8At d' a v := by
  obtain ⟨p, h1, h2⟩ := h
  refine ⟨p, bytesAt_agree h1 fun i hi ↦ hd _ ?_, h2⟩
  rw [prodBytes_length] at hi
  exact inRange_ofNat hi (by decide)

/-- A range inside another. -/
theorem inRange_sub {o n m : Nat} {q : BitVec 64} (h : o + n ≤ m) (hm : m ≤ 2 ^ 64) (hq : InRange (off a o) n q) : InRange a m q := by
  have e : q = off a o + BitVec.ofNat 64 (q - off a o).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hq' : (q - off a o).toNat < n := hq
  rw [e]
  exact inRange_at a (by omega) hm

/-- Objects of one array with the same byte are the same object. -/
theorem stride_mine {k n i j : Nat} (hk : NoWrap a (k * n)) (hi : i < n) (hj : j < n) {w : Nat} (hw : w ≤ k) {q : BitVec 64}
    (h : InRange (off a (k * i)) w q) (h' : InRange (off a (k * j)) w q) : i = j := by
  have b : ∀ {t}, t < n → k * t + k ≤ k * n := fun {t} ht ↦ by
    have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt ht)
    rwa [Nat.mul_succ] at this
  unfold NoWrap at hk
  have bi := b hi
  have bj := b hj
  have hpos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have e : ∀ {t}, k * t + k ≤ k * n → (off a (k * t)).toNat = a.toNat + k * t := fun ht ↦ toNat_add_ofNat _ _ (by omega)
  have h1 := (Sym.inRange_iff (by rw [e bi]; omega)).1 h
  have h2 := (Sym.inRange_iff (by rw [e bj]; omega)).1 h'
  rw [e bi] at h1
  rw [e bj] at h2
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt c)
    rw [Nat.mul_succ] at this
    omega
  · exact c
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt c)
    rw [Nat.mul_succ] at this
    omega

end

/-! ## The vectors of a task -/

/-- Block `b` of two parts of `blocks` blocks, `width` vectors a block: what both jobs' `taskVecs` are. -/
@[expose] def pairVecs (width blocks per t : Nat) : List Nat :=
  (taskRange t blocks per).flatMap fun b ↦ (List.range width).flatMap fun c ↦ [b * width + c, (blocks + b) * width + c]

theorem mem_pairVecs {width blocks per t v : Nat} (h : v ∈ pairVecs width blocks per t) :
    ∃ j < 2, ∃ b c, t * per ≤ b ∧ b < (t + 1) * per ∧ b < blocks ∧ c < width ∧ v = (j * blocks + b) * width + c := by
  simp only [pairVecs, taskRange, List.mem_flatMap, List.mem_range'_1, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨b, ⟨h1, h2⟩, c, hc, h3⟩ := h
  rcases h3 with rfl | rfl
  · exact ⟨0, by decide, b, c, h1, by omega, by omega, hc, by rw [Nat.zero_mul, Nat.zero_add]⟩
  · exact ⟨1, by decide, b, c, h1, by omega, by omega, hc, by rw [Nat.one_mul]⟩

theorem pairVecs_lt {width blocks per t v : Nat} (h : v ∈ pairVecs width blocks per t) : v < 2 * (blocks * width) := by
  obtain ⟨j, hj, b, c, -, -, hb, hc, rfl⟩ := mem_pairVecs h
  have h1 : j * blocks + b + 1 ≤ 2 * blocks := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
  have := Nat.mul_le_mul_right width h1
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
  omega

/-- **A vector is of one task.** -/
theorem pair_unique {width blocks per t t' v : Nat} (h : v ∈ pairVecs width blocks per t) (h' : v ∈ pairVecs width blocks per t') : t = t' := by
  obtain ⟨j, hj, b, c, h1, h2, hb, hc, e⟩ := mem_pairVecs h
  obtain ⟨j', hj', b', c', h1', h2', hb', hc', e'⟩ := mem_pairVecs h'
  have d : ∀ {x y : Nat}, y < width → (x * width + y) / width = x := fun {x y} hy ↦ by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, Nat.zero_add]
  have hq : j * blocks + b = j' * blocks + b' := (d hc).symm.trans ((congrArg (· / width) (e.symm.trans e')).trans (d hc'))
  have hbb : b = b' := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases (by omega : j' = 0 ∨ j' = 1) with rfl | rfl <;> omega
  subst hbb
  rcases Nat.lt_trichotomy t t' with c | c | c
  · have := Nat.mul_le_mul_right per (show _ + 1 ≤ _ from c)
    omega
  · exact c
  · have := Nat.mul_le_mul_right per (show _ + 1 ≤ _ from c)
    omega

theorem mem_tasksOf {c : Claim} {t : Nat} : t ∈ tasksOf c ↔ c.start ≤ t ∧ t < c.start + (c.stop - c.start) := by
  simp only [tasksOf, List.mem_range'_1]

/-- Claims on other ranges have no task together. -/
theorem tasks_apart {T n : Nat} {c c' : Claim} (hc : ClaimOf T n c) (hc' : ClaimOf T n c') (h : RangesApart c c') {t : Nat} (ht : t ∈ tasksOf c)
    (ht' : t ∈ tasksOf c') : False := by
  rw [mem_tasksOf] at ht ht'
  have := hc.1
  have := hc'.1
  rcases h with h | h <;> omega

/-! ## The three jobs -/

/-- **`fold_and_message`'s claims share only their worker's slot.** -/
theorem fold_use [Host] : FoldShares := fun y J e hi hp ↦
  have vmine : ∀ {t t' v v' : Nat} {q : BitVec 64}, v ∈ y.taskVecs t → v' ∈ y.taskVecs t' → InRange (y.vec v) 192 q → InRange (y.vec v') 192 q → t = t' :=
    fun {t t' v v' q} h h' hq hq' ↦ by
      have b := pairVecs_lt h
      have b' := pairVecs_lt h'
      have : v = v' := stride_mine hi.stateEnd (by show v < 4 * y.quarter; unfold FoldJob.quarter; omega)
        (by show v' < 4 * y.quarter; unfold FoldJob.quarter; omega) (Nat.le_refl _) hq hq'
      subst this
      exact pair_unique h h'
  have smine : ∀ {w w' : Nat} {q : BitVec 64}, w < y.T → w' < y.T → y.slotV w q → y.slotV w' q → w = w' :=
    fun h h' hq hq' ↦ stride_mine hi.slotsEnd h h' (by decide) hq hq'
  { apart := fun c c' hc hc' ha q hW h ↦ by
      rcases hW with hW | hW
      · rcases h with (h | h) | h
        · exact ⟨smine hc.2.2 hc'.2.2 hW h, hW⟩
        · exact absurd hW ((hp.own c' hc' q h).2.2.2 _ hc.2.2)
        · exact absurd h (hp.slot _ hc.2.2 q hW).2.2
      · rcases h with (h | h) | h
        · exact absurd h ((hp.own c hc q hW).2.2.2 _ hc'.2.2)
        · obtain ⟨t, ht, v, hv, hq⟩ := hW
          obtain ⟨t', ht', v', hv', hq'⟩ := h
          obtain rfl := vmine hv hv' hq hq'
          exact (tasks_apart hc hc' ha ht ht').elim
        · exact absurd h (hp.own c hc q hW).2.2.1
    mine := fun c w q hc hw h h' ↦ h.elim (fun h ↦ smine hc.2.2 hw h h') fun h ↦ absurd h' ((hp.own c hc q h).2.2.2 _ hw)
    sub := fun _ _ _ h ↦ .inl h
    slot := fun w q hw h ↦ (hp.slot w hw q h).1
    frame := fun c bs d d' hc h hd ↦ ⟨h.1, fun t ht v hv ↦ x8At_agree (h.2 t ht v hv) fun q hq ↦
      have ho : y.own c q := ⟨t, ht, v, hv, hq⟩
      hd q (.inl ⟨.inr (.inr ho), (hp.own c hc q ho).2.2.2 _ hc.2.2⟩)⟩
    blocks := fun _ _ _ _ ↦ rfl
    keep := fun w ks d d' h hd ↦ by
      have hV : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 800 → InRange (off (y.slot w) o) n q → d'.get? q = d.get? q := fun ho hq ↦
        hd _ (.inl (inRange_sub ho (by decide) hq))
      have h1 : ∀ {b : UInt8}, BytesAt d (y.slot w) [b] → BytesAt d' (y.slot w) [b] := fun h ↦ bytesAt_agree h fun i hi ↦
        hd _ (.inl (inRange_ofNat (Nat.lt_of_lt_of_le hi (show 1 ≤ 800 by decide)) (by decide)))
      exact h.imp (fun h ↦ ⟨h.1, h1 h.2⟩) fun h ↦ ⟨h.1, h1 h.2.1, prod8At_agree h.2.2.1 fun q ↦ hV (by decide), prod8At_agree h.2.2.2 fun q ↦ hV (by decide)⟩
    init := fun w hw ↦ ⟨rfl, .inl ⟨rfl, hi.empty w hw⟩⟩ }

/-- The blocks that a worker's slot names depend on the slot's bytes alone. -/
theorem expand_blocks [Host] {y : ExpandJob} (w : Nat) (d d' : DataMem) (hd : ∀ q, y.slotV w q → d'.get? q = d.get? q) : y.K.H w d' = y.K.H w d := by
  have off0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have e : ∀ o, o + 8 ≤ 1184 → wordOf d' (off (y.slot w) o) 8 = wordOf d (off (y.slot w) o) 8 := fun o ho ↦
    wordOf_congr fun i hi ↦ hd _ (inRange_at _ (by omega) (by decide))
  have e0 := e 0 (by decide)
  rw [off0] at e0
  show (if _ then _ else _) = (if _ then _ else _)
  rw [e0, e 8 (by decide)]

/-- **`expand`'s claims share only their worker's slot.** -/
theorem expand_use [Host] : ExpandShares := fun y J e hi hp ↦
  have vmine : ∀ {t t' v v' : Nat} {q : BitVec 64}, v ∈ y.taskVecs t → v' ∈ y.taskVecs t' → InRange (y.vec v) 192 q → InRange (y.vec v') 192 q → t = t' :=
    fun {t t' v v' q} h h' hq hq' ↦ by
      have b : v < 2 * y.side := pairVecs_lt h
      have b' : v' < 2 * y.side := pairVecs_lt h'
      have : v = v' := stride_mine hi.stateEnd b b' (Nat.le_refl _) hq hq'
      subst this
      exact pair_unique h h'
  have smine : ∀ {w w' : Nat} {q : BitVec 64}, w < y.T → w' < y.T → y.slotV w q → y.slotV w' q → w = w' :=
    fun h h' hq hq' ↦ stride_mine hi.slotsEnd h h' (by decide) hq hq'
  have word : ∀ {d d' : DataMem} {w o v : Nat}, o + 8 ≤ 1184 → (∀ q, y.slotV w q → d'.get? q = d.get? q) → WordAt d (off (y.slot w) o) 8 v →
      WordAt d' (off (y.slot w) o) 8 v := fun ho hd h ↦ h.of_agree fun i hi ↦ hd _ (inRange_at _ (by omega) (by decide))
  have off0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have blocks := @expand_blocks _ y
  { apart := fun c c' hc hc' ha q hW h ↦ by
      rcases hW with hW | hW
      · rcases h with (h | h) | h
        · exact ⟨smine hc.2.2 hc'.2.2 hW h, hW⟩
        · exact absurd hW ((hp.own c' hc' q h).2.2.2 _ hc.2.2)
        · exact absurd h (hp.slot _ hc.2.2 q hW).2.2
      · rcases h with (h | h) | h
        · exact absurd h ((hp.own c hc q hW).2.2.2 _ hc'.2.2)
        · obtain ⟨t, ht, v, hv, hq⟩ := hW
          obtain ⟨t', ht', v', hv', hq'⟩ := h
          obtain rfl := vmine hv hv' hq hq'
          exact (tasks_apart hc hc' ha ht ht').elim
        · exact absurd h (hp.own c hc q hW).2.2.1
    mine := fun c w q hc hw h h' ↦ h.elim (fun h ↦ smine hc.2.2 hw h h') fun h ↦ absurd h' ((hp.own c hc q h).2.2.2 _ hw)
    sub := fun _ _ _ h ↦ .inl h
    slot := fun w q hw h ↦ (hp.slot w hw q h).1
    frame := fun c bs d d' hc h hd t ht v hv ↦ x8At_agree (h t ht v hv) fun q hq ↦
      have ho : y.own c q := ⟨t, ht, v, hv, hq⟩
      hd q (.inl ⟨.inr (.inr ho), (hp.own c hc q ho).2.2.2 _ hc.2.2⟩)
    blocks := fun w d d' h ↦ blocks w d d' fun q hq ↦ h q (.inl hq)
    stay := Slots.stays blocks
    keep := fun w ks d d' h hd ↦ by
      have hV : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 1184 → InRange (off (y.slot w) o) n q → d'.get? q = d.get? q := fun ho hq ↦
        hd _ (.inl (inRange_sub ho (by decide) hq))
      have h0 : ∀ {v : Nat}, WordAt d (y.slot w) 8 v → WordAt d' (y.slot w) 8 v := fun {v} h ↦ by
        have := word (w := w) (o := 0) (v := v) (by decide) (fun q hq ↦ hd q (.inl hq)) (by rw [off0]; exact h)
        rwa [off0] at this
      refine h.imp (fun h ↦ ⟨h.1, h0 h.2⟩) fun ⟨h1, ⟨p, a1, a2, a3, a4⟩, h2, h3, h4⟩ ↦ ⟨h1,
        ⟨p, h0 a1, word (by decide) (fun q hq ↦ hd q (.inl hq)) a2, word (by decide) (fun q hq ↦ hd q (.inl hq)) a3, a4⟩,
        prod8At_agree h2 fun q ↦ hV (by decide), prod8At_agree h3 fun q ↦ hV (by decide), prod8At_agree h4 fun q ↦ hV (by decide)⟩
    init := fun w hw ↦ ⟨ite_eq_left (hi.empty w hw).2, .inl ⟨rfl, hi.empty w hw⟩⟩ }

theorem toBytes_length (e : E) : e.toBytes.length = 24 := NativeProver.Transcript.length_toBytes e

/-- **The columns' claims share nothing.** -/
theorem evals_use [Host] : EvalsShares := fun y T J e hi hp ↦
  { apart := fun c c' hc hc' ha q hW h ↦ by
      rcases h with h | h
      · obtain ⟨t, ht, hq⟩ := hW
        obtain ⟨t', ht', hq'⟩ := h
        have b := mem_tasksOf.1 ht
        have b' := mem_tasksOf.1 ht'
        have h1 := hc.2.1
        have h2 := hc.1
        have h1' := hc'.2.1
        have h2' := hc'.1
        obtain rfl : t = t' := stride_mine hi.outEnd (by omega) (by omega) (Nat.le_refl _) hq hq'
        exact (tasks_apart hc hc' ha ht ht').elim
      · exact absurd h (hp.own c hc q hW).2.2.1
    mine := fun _ _ _ _ _ _ h ↦ h.elim
    sub := fun _ _ _ h ↦ h.elim
    slot := fun _ _ _ h ↦ h.elim
    frame := fun c bs d d' hc h hd ↦ ⟨h.1, fun t ht ↦ bytesAt_agree (h.2 t ht) fun i hi ↦ hd _ (.inl ⟨.inr ⟨t, ht, inRange_ofNat (by
      rwa [toBytes_length] at hi) (by decide)⟩, id⟩)⟩
    blocks := fun _ _ _ _ ↦ rfl
    keep := fun _ _ _ _ _ _ ↦ trivial
    init := fun _ _ ↦ ⟨rfl, trivial⟩ }

#guard_axioms fold_use
#guard_axioms expand_use
#guard_axioms evals_use

end

end ProverAsm.Bus.X64.Table
