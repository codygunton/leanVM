module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Row
import ProverAsm.Heavy

/-!
# `step_sums`' folds: the blocks that a claim keeps, and its tasks

- `DoneT`: what a finished task leaves; `Lay.segs`: its segment ends.
- `Lay.blks`: the blocks of the `BitFold`s of `n` groups from `s`, the newest first; `FoldsAt`: these groups' places in the output hold their
  `BitFold`s with these blocks.
- `tasks_go`: the loop on the tasks, for any copy of the code whose task is a run as `DoneT` says.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.BitFold (inRange_of_lt tableBytes entryBytes)
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt AgreeOn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)

@[expose] public section

/-- The segment ends of task `t`: `malloc`, a `realloc` for each doubling of the vector, `BitFold::new`'s two calls of `malloc`, and `free`. -/
def Lay.segs {K : Nat} (y : Lay K) (t : Nat) : Nat := Nat.clog 2 (y.m t) + 4

/-- **What task `t` leaves** in the memory `d`, from `d0` with the blocks `bs0`: the group's `BitFold` in the output, its two blocks, and the claim's other
bytes as they were. -/
structure DoneT {K : Nat} [Kraken.Labels] (x : Ctx K) (bs0 : List (BitVec 64 × Nat)) (d0 : DataMem) (t : Nat) (T N : BitVec 64) (d : DataMem) : Prop where
  fold : FoldAt d (x.y.outA t) (x.y.row t) T N
  outM : Mapped d (x.y.outA t) 56
  blockT : NewBlock x.S x.R x.W x.m0 bs0 d T (tableBytes * x.y.nc t)
  blockN : NewBlock x.S x.R x.W x.m0 (x.y.tB t T :: bs0) d N (entryBytes * (24 * x.y.nc t))
  kp : ∀ q, AllocRd x.S x.R x.W x.m0 bs0 q → ¬ scratchRet x.m0 x.S q → (d0.get? q).isSome → ¬ InRange (x.y.outA t) 56 q → d.get? q = d0.get? q

/-- The blocks of the `BitFold`s of the groups `s` to `s + n - 1`, whose places `tn` says, the newest first. -/
def Lay.blks {K : Nat} (y : Lay K) (tn : Nat → BitVec 64 × BitVec 64) (s : Nat) : Nat → List (BitVec 64 × Nat)
  | 0 => []
  | n + 1 => y.nB (s + n) (tn (s + n)).2 :: y.tB (s + n) (tn (s + n)).1 :: y.blks tn s n

/-- The segment ends of `n` tasks from `t`. -/
def Lay.segsN {K : Nat} (y : Lay K) : Nat → Nat → Nat
  | _, 0 => 0
  | t, n + 1 => y.segsN (t + 1) n + y.segs t

/-- **The groups `s` to `s + n - 1` have their `BitFold`s in the output**, with the blocks `bs`, none of them empty, no two with a byte in common. -/
def FoldsAt {K : Nat} (y : Lay K) (s n : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ tn, bs = y.blks tn s n ∧ (∀ u < n, FoldAt d (y.outA (s + u)) (y.row (s + u)) (tn (s + u)).1 (tn (s + u)).2) ∧
    (∀ b ∈ bs, b.1 ≠ 0 ∧ NoWrap b.1 b.2 ∧ 0 < b.2) ∧ bs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2

/-- **Between two tasks**: the first `n` groups of the claim are done, and their blocks are data memory off the claim's other bytes. -/
structure Mids [Kraken.Labels] {K : Nat} (x : Ctx K) (n : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  folds : FoldsAt x.y x.start n bs d
  map : ∀ b ∈ bs, Mapped d b.1 b.2
  off : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ AllocRd x.S x.R x.W x.m0 [] q
  out : ∀ t, x.start ≤ t → t < x.stop → Mapped d (x.y.outA t) 56

/-- **The claim's return.** -/
structure Done [Kraken.Labels] {K : Nat} (x : Ctx K) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = retOf x.m0
  rsp : rspOf st.data = rspOf x.m0 + 8#64
  regs : ∀ g, calleeSaved g = true → st.data.regs.get64 g = x.m0.regs.get64 g
  df : st.data.df = false
  folds : FoldsAt x.y x.start (x.stop - x.start) bs st.data.dmem
  /-- The return address is as the caller left it. -/
  ret : ∀ i < 8, st.data.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 i) = x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 i)

end

public section

/-! ## The blocks -/

theorem blks_congr {K : Nat} (y : Lay K) {tn tn' : Nat → BitVec 64 × BitVec 64} {s : Nat} : ∀ {n : Nat}, (∀ u < n, tn (s + u) = tn' (s + u)) → y.blks tn s n = y.blks tn' s n
  | 0, _ => rfl
  | n + 1, h => by rw [Lay.blks, Lay.blks, h n (Nat.lt_succ_self n), blks_congr y fun u hu ↦ h u (Nat.lt_succ_of_lt hu)]

theorem blks_mem {K : Nat} (y : Lay K) (tn : Nat → BitVec 64 × BitVec 64) (s : Nat) : ∀ {n u : Nat}, u < n →
    y.tB (s + u) (tn (s + u)).1 ∈ y.blks tn s n ∧ y.nB (s + u) (tn (s + u)).2 ∈ y.blks tn s n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, u, h => by
    by_cases e : u = n
    · subst e; exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := blks_mem y tn s (n := n) (u := u) (by omega)
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩

/-- Two blocks of a list that is pairwise related, by their tasks. -/
theorem blks_pair {K : Nat} (y : Lay K) {R : BitVec 64 × Nat → BitVec 64 × Nat → Prop} {tn : Nat → BitVec 64 × BitVec 64} {s : Nat} : ∀ {n : Nat},
    (y.blks tn s n).Pairwise R → (∀ u < n, R (y.nB (s + u) (tn (s + u)).2) (y.tB (s + u) (tn (s + u)).1)) ∧
      ∀ u < n, ∀ v < u, ∀ a b, (a = y.nB (s + u) (tn (s + u)).2 ∨ a = y.tB (s + u) (tn (s + u)).1) →
        (b = y.nB (s + v) (tn (s + v)).2 ∨ b = y.tB (s + v) (tn (s + v)).1) → R a b
  | 0, _ => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h2
    obtain ⟨i1, i2⟩ := blks_pair y h4
    refine ⟨fun u hu ↦ ?_, fun u hu v hv a b ha hb ↦ ?_⟩
    · by_cases e : u = n
      · subst e; exact h1 _ List.mem_cons_self
      · exact i1 u (by omega)
    · by_cases e : u = n
      · subst e
        have hm : b ∈ y.blks tn s u := hb.elim (fun e ↦ e ▸ (blks_mem y tn s hv).2) fun e ↦ e ▸ (blks_mem y tn s hv).1
        exact ha.elim (fun e ↦ e ▸ h1 b (List.mem_cons_of_mem _ hm)) fun e ↦ e ▸ h3 b hm
      · exact i2 u (by omega) v hv a b ha hb

/-- **The done groups in a memory that agrees** on their places in the output and on their blocks. -/
theorem FoldsAt.agree {K : Nat} {y : Lay K} {s n : Nat} {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : FoldsAt y s n bs d)
    (ho : ∀ u < n, ∀ i < 56, d'.get? (y.outA (s + u) + BitVec.ofNat 64 i) = d.get? (y.outA (s + u) + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ bs, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) : FoldsAt y s n bs d' := by
  obtain ⟨tn, rfl, h1, h2⟩ := h
  exact ⟨tn, rfl, fun u hu ↦ foldAt_move (h1 u hu) (ho u hu) (hb _ (blks_mem y tn s hu).1) (hb _ (blks_mem y tn s hu).2), h2⟩

section
variable {K : Nat} [Kraken.Labels] {x : Ctx K} {n : Nat} {bs : List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
/-- Two groups' places in the output are apart. -/
theorem outA_apart {K : Nat} {y : Lay K} (h : NoWrap y.buf (56 * y.gs.length)) {t t' : Nat} (ht : t < y.gs.length) (ht' : t' < y.gs.length) {q : BitVec 64}
    (hq : InRange (y.outA t) 56 q) (hq' : InRange (y.outA t') 56 q) : t = t' := by
  unfold NoWrap at h
  have e : ∀ t, t < y.gs.length → (y.outA t).toNat = y.buf.toNat + 56 * t := fun t ht ↦ Sym.toNat_add_ofNat _ _ (by omega)
  have h1 := (Sym.inRange_iff (by rw [e t ht]; omega)).1 hq
  have h2 := (Sym.inRange_iff (by rw [e t' ht']; omega)).1 hq'
  rw [e t ht] at h1
  rw [e t' ht'] at h2
  omega

end

section
variable {K : Nat} [Host] {x : Ctx K} {n : Nat} {bs : List (BitVec 64 × Nat)} {End : List (BitVec 64 × Nat) → MachineState → Prop}

omit [Host] in
/-- **One more group is done.** -/
theorem Mids.step [Kraken.Labels] (hx : x.Ok) {d0 : DataMem} (h : Mids x n bs d0) (hn : x.start + n < x.stop) {T N : BitVec 64} {d : DataMem}
    (hD : DoneT x bs d0 (x.start + n) T N d) : Mids x (n + 1) (x.y.nB (x.start + n) N :: x.y.tB (x.start + n) T :: bs) d := by
  have hle := hx.le
  obtain ⟨⟨tn, hbs, h1, h2, h2'⟩, h3, h4, h5⟩ := h
  have out' : ∀ {q : BitVec 64} {t : Nat}, x.start ≤ t → t < x.stop → InRange (x.y.outA t) 56 q → x.W q := fun {q t} h1 h2 hq ↦ by
    have hw : NoWrap (x.y.outA t) 56 := by
      have := hx.outNw
      unfold NoWrap at this ⊢
      unfold Lay.outA
      rw [Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hw).1 hq).1 ((Sym.inRange_iff hw).1 hq).2
    exact (hx.out t h1 h2).2 u hu
  have sb : ∀ b ∈ bs, ∀ i < b.2, d.get? (b.1 + BitVec.ofNat 64 i) = d0.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ by
    have hq := inRange_of_lt b.1 hi
    exact hD.kp _ (.inr (.inr (.inr (.inr ⟨b, hb, hq⟩)))) (fun hs ↦ h4 b hb _ hq (.inr (.inr (.inl hs)))) (h3 b hb i hi)
      fun ho ↦ h4 b hb _ hq (.inr (.inl (out' (by omega) hn ho)))
  have so : ∀ t, x.start ≤ t → t < x.stop → t ≠ x.start + n → ∀ i < 56, d.get? (x.y.outA t + BitVec.ofNat 64 i) = d0.get? (x.y.outA t + BitVec.ofNat 64 i) :=
    fun t ht ht' hne i hi ↦ by
      have hw := (hx.out t ht ht').2 i hi
      exact hD.kp _ (.inr (.inl hw)) (hx.wstk _ hw) (h5 t ht ht' i hi) fun ho ↦ hne (outA_apart hx.outNw (by omega) (by omega) (inRange_of_lt _ hi) ho)
  let tn' : Nat → BitVec 64 × BitVec 64 := fun t ↦ if t = x.start + n then (T, N) else tn t
  have e1 : tn' (x.start + n) = (T, N) := by simp [tn']
  have e2 : ∀ u < n, tn' (x.start + u) = tn (x.start + u) := fun u hu ↦ by simp only [tn']; rw [ite_eq_right (by omega)]
  have hbs' : x.y.nB (x.start + n) N :: x.y.tB (x.start + n) T :: bs = x.y.blks tn' x.start (n + 1) := by
    rw [Lay.blks, e1, blks_congr x.y e2, hbs]
  refine ⟨⟨tn', hbs', fun u hu ↦ ?_, ?_, ?_⟩, ?_, ?_, fun t ht ht' ↦ ?_⟩
  · by_cases e : u = n
    · subst e; rw [e1]; exact hD.fold
    · have hu' : u < n := by omega
      rw [e2 u hu']
      have hm := blks_mem x.y tn x.start hu'
      rw [← hbs] at hm
      exact foldAt_move (h1 u hu') (so _ (by omega) (by omega) (by omega)) (sb _ hm.1) (sb _ hm.2)
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨hD.blockN.ne, hD.blockN.noWrap, hD.blockN.pos⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨hD.blockT.ne, hD.blockT.noWrap, hD.blockT.pos⟩
      · exact h2 b hb
  · have new : ∀ {bs0 : List (BitVec 64 × Nat)} {p : BitVec 64} {m : Nat}, NewBlock x.S x.R x.W x.m0 bs0 d p m → ∀ b ∈ bs0, 0 < b.2 → Apart p m b.1 b.2 :=
      fun hB b hb h0 ↦ ProverX64V3Clmul.Trace.apart_of_not_inRange hB.pos h0 fun i hi hin ↦ hB.off _ hin (.inr (.inr (.inr (.inr ⟨b, hb, inRange_of_lt _ hi⟩))))
    refine List.pairwise_cons.2 ⟨fun b hb ↦ new hD.blockN b hb ?_, List.pairwise_cons.2 ⟨fun b hb ↦ new hD.blockT b hb (h2 b hb).2.2, h2'⟩⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hD.blockT.pos
    · exact (h2 b hb).2.2
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hD.blockN.mapped
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact hD.blockT.mapped
      · exact fun i hi ↦ by rw [sb b hb i hi]; exact h3 b hb i hi
  · intro b hb q hq hr
    have hr' : AllocRd x.S x.R x.W x.m0 [] q := hr
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hD.blockN.off q hq (hr'.more fun _ h ↦ absurd h List.not_mem_nil)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact hD.blockT.off q hq (hr'.more fun _ h ↦ absurd h List.not_mem_nil)
      · exact h4 b hb q hq hr
  · by_cases e : t = x.start + n
    · subst e; exact hD.outM
    · exact fun i hi ↦ by rw [so t ht ht' e i hi]; exact h5 t ht ht' i hi

/-- **The loop on the tasks**, for a copy of the code with the loop's head `Head` and the epilogue `Fin`: `task` is its task, `fin` its return. -/
theorem tasks_go {Head : Nat → MachineState → Prop} {Fin : MachineState → Prop} (hx : x.Ok)
    (task : ∀ {n t : Nat} {bs0 : List (BitVec 64 × Nat)} {st : MachineState}, x.start ≤ t → t < x.stop → Head t st → Mapped st.data.dmem (x.y.outA t) 56 →
      (∀ b ∈ bs0, ∀ q, InRange b.1 b.2 q → ¬ x.Fix q) →
      (∀ T N s, DoneT x bs0 st.data.dmem t T N s.data.dmem → (t + 1 = x.stop ∧ Fin s ∨ t + 1 ≠ x.stop ∧ Head (t + 1) s) →
        x.Go End n (x.y.nB t N :: x.y.tB t T :: bs0) s) → x.Go End (n + x.y.segs t) bs0 st)
    (fin : ∀ bs s, Fin s → FoldsAt x.y x.start (x.stop - x.start) bs s.data.dmem → x.Go End 0 bs s) :
    ∀ (r n : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState), x.start + n + (r + 1) = x.stop → Head (x.start + n) st → Mids x n bs st.data.dmem →
      x.Go End (x.y.segsN (x.start + n) (r + 1)) bs st := by
  intro r
  induction r with
  | zero =>
    intro n bs st hr h hM
    refine task (Nat.le_add_right _ _) (by omega) h (hM.out _ (by omega) (by omega)) (fun b hb q hq hf ↦ hM.off b hb q hq hf.rd) fun T N s hD hn ↦ ?_
    rcases hn with ⟨-, h1⟩ | ⟨h1, -⟩
    · refine fin _ s h1 ?_
      have := (hM.step hx (by omega) hD).folds
      rwa [show n + 1 = x.stop - x.start by omega] at this
    · omega
  | succ r ih =>
    intro n bs st hr h hM
    refine task (Nat.le_add_right _ _) (by omega) h (hM.out _ (by omega) (by omega)) (fun b hb q hq hf ↦ hM.off b hb q hq hf.rd) fun T N s hD hn ↦ ?_
    rcases hn with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact ih (n + 1) _ s (by omega) h1 (hM.step hx (by omega) hD)

/-- **The claim's walk**, for such a copy of the code: `entry` is its prologue. -/
theorem claim_of {Head : Nat → MachineState → Prop} {Fin : MachineState → Prop} (hx : x.Ok) {st : MachineState}
    (entry : Eventually (x.w.tr []) (fun s ↦ Head x.start s ∧ ∀ q, x.W q → s.data.dmem.get? q = x.m0.dmem.get? q) st)
    (task : ∀ {n t : Nat} {bs0 : List (BitVec 64 × Nat)} {st : MachineState}, x.start ≤ t → t < x.stop → Head t st → Mapped st.data.dmem (x.y.outA t) 56 →
      (∀ b ∈ bs0, ∀ q, InRange b.1 b.2 q → ¬ x.Fix q) →
      (∀ T N s, DoneT x bs0 st.data.dmem t T N s.data.dmem → (t + 1 = x.stop ∧ Fin s ∨ t + 1 ≠ x.stop ∧ Head (t + 1) s) →
        x.Go (Done x) n (x.y.nB t N :: x.y.tB t T :: bs0) s) → x.Go (Done x) (n + x.y.segs t) bs0 st)
    (fin : ∀ bs s, Fin s → FoldsAt x.y x.start (x.stop - x.start) bs s.data.dmem → Eventually (x.w.tr bs) (Done x bs) s) :
    x.Go (Done x) (x.y.segsN x.start (x.stop - x.start)) [] st := by
  have hlt := hx.lt
  refine go_run (entry.monoR fun s ⟨h, hW⟩ ↦ .inr ?_)
  have := tasks_go hx task (fun bs s h hf ↦ go_end ((fin bs s h hf).monoR fun _ ↦ .inr)) (x.stop - x.start - 1) 0 [] s (by omega) h
    ⟨⟨fun _ ↦ (0, 0), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h List.not_mem_nil, .nil⟩, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
      fun t ht ht' i hi ↦ by rw [hW _ ((hx.out t ht ht').2 i hi)]; exact (hx.out t ht ht').1 i hi⟩
  rwa [Nat.add_zero, show x.stop - x.start - 1 + 1 = x.stop - x.start by omega] at this

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
