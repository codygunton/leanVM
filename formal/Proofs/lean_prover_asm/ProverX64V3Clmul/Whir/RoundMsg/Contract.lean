module

public import ProverX64V3Clmul.Whir.AdjacentDots.Contract
public import ProverX64V3Clmul.Whir.Slots.Turns
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Dispatch
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
public import Bridge.ProverX64V3Clmul.Code.Whir.RoundMsgLsbClosure2Closure1

/-!
# `whir::round_msg_lsb`'s job: its contract (x86-64)

`round_msg_lsb(f, b)` (`pcs/src/whir.rs`) gives the sums of a round's message. From `8192` elements on it sums on the pool: task `t` takes the elements from `2048 t` on,
at most `2048` of them, and adds their two unreduced sums (`adjacent_dots`) to its worker's slot, an `Option` of two `Acc8`.

- `MsgEnv`: where the job's objects are; `MsgIn`: what memory holds at the dispatch's start, and `MsgPlaces`: where the slots may not be. The code indexes `f` and `b`
  by `f`'s length, and panics if `b` is shorter: that the lengths are the same is an input fact (`debug_assert` in the code), and it is in `MsgIn`.
- `taskU`: a task's sums; `claimU`, `total`: a claim's and some claims' sums added; `slotVal`: a slot's sums. `MsgEnv.K`: the slots: after the claims `ks`, worker `w`'s slot holds
  their total, and is full if there is one: then its first word is `1`, all of it, which the function compares.
- `MsgEnv.tasksOf`, `ok`: the job as one of tasks that fold into slots, which `SlotTasks.run_of_turns` runs.
- `slots_total`: **the slots' sums add up to the two sums over all pairs**, `dots F G (n / 2)`, as elements, whoever ran which task.
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums unredZero sumsByte F192sAt unredAt)
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

/-- `adjacent_dots`' symbol. -/
def dotsSym : Label := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir13adjacent_dots"

/-- The elements of a task. -/
abbrev roundChunk : Nat := 2048

/-- The tasks of `n` elements. -/
def tasksN (n : Nat) : Nat := (n + 2047) / 2048

/-- **Where the job's objects are**: the environment, the slots' view, the run's word, the closure, the word with the length, the elements of `f` and `b`, the slots; `n`
the length, `T` the workers. -/
structure MsgEnv where
  data : BitVec 64
  view : BitVec 64
  run : BitVec 64
  clo : BitVec 64
  nAt : BitVec 64
  fp : BitVec 64
  bp : BitVec 64
  slots : BitVec 64
  n : Nat
  T : Nat

namespace MsgEnv
variable (E : MsgEnv)

/-- Worker `w`'s slot, `104` bytes of its `128`. -/
def slot (w : Nat) : BitVec 64 := E.slots + BitVec.ofNat 64 (128 * w)

/-- What the job only reads. -/
def objs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(E.data, 16), (E.view, 24), (E.run, 8), (E.clo, 40), (E.nAt, 8), (E.fp, 24 * E.n), (E.bp, 24 * E.n), (addrOf workerIdTlsIndexLabel, 16), (addrOf dotsOne, 8)]

/-- The bytes of worker `w`'s slot. -/
def slotV (w : Nat) (q : BitVec 64) : Prop := InRange (E.slot w) 104 q

end MsgEnv

/-- The sums of task `t`. -/
def taskU (F G : ℕ → F192) (n t : Nat) : Sums := dots (fun i ↦ F (2048 * t + i)) (fun i ↦ G (2048 * t + i)) (min 2048 (n - 2048 * t) / 2)

/-- The sums `s` with those of a claim's tasks. -/
def claimU (F G : ℕ → F192) (n : Nat) (s : Sums) (c : Claim) : Sums := (SlotTasks.tasks c).foldl (fun s t ↦ sxor s (taskU F G n t)) s

/-- The sums of the claims `ks`. -/
def total (F G : ℕ → F192) (n : Nat) (ks : List Claim) : Sums := ks.foldl (claimU F G n) szero

/-- The slot at `a` is full: the low bit of its first word. -/
def full (d : DataMem) (a : BitVec 64) : Prop := wordOf d a 8 % 2 = 1

open Classical in
/-- Its sums, zero for an empty one. -/
noncomputable def slotVal (d : DataMem) (a : BitVec 64) : Sums := if full d a then (unredAt d (a + 8#64), unredAt d (a + 56#64)) else szero

/-- **The slots.** -/
def MsgEnv.K (E : MsgEnv) (F G : ℕ → F192) : ProverAsm.Runtime.Slots where
  V := E.slotV
  H _ _ := []
  I w ks d := (full d (E.slot w) ↔ ks ≠ []) ∧ (ks ≠ [] → wordOf d (E.slot w) 8 = 1) ∧ slotVal d (E.slot w) = total F G E.n ks

/-- **The job's tasks**: they write their slot only. -/
def MsgEnv.tasksOf [Kraken.Labels] (E : MsgEnv) (F G : ℕ → F192) : SlotTasks where
  R := InRegions E.objs
  K := E.K F G
  P _ _ := False
  New _ _ := True

/-- **What memory holds at the dispatch's start.** -/
structure MsgIn [Kraken.Labels] (E : MsgEnv) (F G : ℕ → F192) (e : DataMem) : Prop where
  data : WordAt e E.data 8 E.view.toNat ∧ WordAt e (E.data + 8#64) 8 E.run.toNat
  /-- The slots, one a worker. -/
  view : WordAt e E.view 8 E.slots.toNat ∧ WordAt e (E.view + 8#64) 8 1 ∧ WordAt e (E.view + 16#64) 8 E.T
  run : WordAt e E.run 8 E.clo.toNat
  /-- The closure: the length's address, `f` and `b`, **of the same length**. -/
  clo : WordAt e E.clo 8 E.nAt.toNat ∧ WordAt e (E.clo + 8#64) 8 E.fp.toNat ∧ WordAt e (E.clo + 16#64) 8 E.n ∧ WordAt e (E.clo + 24#64) 8 E.bp.toNat ∧
    WordAt e (E.clo + 32#64) 8 E.n
  nAt : WordAt e E.nAt 8 E.n
  f : F192sAt e E.fp E.n F
  b : F192sAt e E.bp E.n G
  one : WordAt e (addrOf dotsOne) 8 1
  /-- `WORKER_ID`'s offset in its `tls_index`. -/
  idx : WordAt e (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  noWrap : ∀ r ∈ E.objs, NoWrap r.1 r.2
  slotsEnd : NoWrap E.slots (128 * E.T)
  empty : ∀ w < E.T, ¬ full e (E.slot w)

/-- **Where the job's bytes are**, `B` all of them: the slots are apart from what the job reads and from the runtime's GOT slots. -/
structure MsgPlaces [Kraken.Labels] (E : MsgEnv) (B : BitVec 64 → Prop) : Prop where
  read : ∀ q, InRegions E.objs q → B q
  slot : ∀ w < E.T, ∀ q, E.slotV w q → B q ∧ ¬ HeapGot q ∧ ¬ InRegions E.objs q

end

public section

/-! ## The slots -/

section
variable {d d' : DataMem} {a : BitVec 64}

theorem full_congr (h : ∀ q, InRange a 104 q → d'.get? q = d.get? q) : full d' a ↔ full d a := by
  unfold full
  rw [wordOf_congr fun i hi ↦ h _ (inRange_ofNat (by omega) (by decide))]

theorem slotVal_congr (h : ∀ q, InRange a 104 q → d'.get? q = d.get? q) : slotVal d' a = slotVal d a := by
  classical
  have e : ∀ o, o + 48 ≤ 104 → unredAt d' (a + BitVec.ofNat 64 o) = unredAt d (a + BitVec.ofNat 64 o) := fun o ho ↦ by
    have w : ∀ p, p + 16 ≤ 48 → wordOf d' (a + BitVec.ofNat 64 o + BitVec.ofNat 64 p) 16 = wordOf d (a + BitVec.ofNat 64 o + BitVec.ofNat 64 p) 16 := fun p hp ↦
      wordOf_congr fun i hi ↦ by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact h _ (inRange_ofNat (by omega) (by decide))
    have w0 := w 0 (by decide)
    rw [show a + BitVec.ofNat 64 o + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 o from BitVec.add_zero _] at w0
    show F192Unreduced.mk _ _ _ = F192Unreduced.mk _ _ _
    rw [w0, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, w 16 (by decide), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, w 32 (by decide)]
  unfold slotVal
  rw [show a + 8#64 = a + BitVec.ofNat 64 8 from rfl, show a + 56#64 = a + BitVec.ofNat 64 56 from rfl, e 8 (by decide), e 56 (by decide)]
  simp only [full_congr h]

/-- **A slot written**: the word `1` and the bytes of `s`. -/
theorem slotVal_of {s : Sums} (h1 : WordAt d a 8 1) (h : ∀ i < 96, d.get? (a + 8#64 + BitVec.ofNat 64 i) = some (sumsByte s i)) : full d a ∧ slotVal d a = s := by
  classical
  have hf : full d a := by unfold full; rw [h1.2]
  have e1 : unredAt d (a + 8#64) = s.1 := ProverX64V3Clmul.KeccakGkr.RowsSums.unredAt_bytes fun i hi ↦ by
    rw [h i (by omega), sumsByte, ite_eq_left hi]
  have e2 : unredAt d (a + 56#64) = s.2 := ProverX64V3Clmul.KeccakGkr.RowsSums.unredAt_bytes fun i hi ↦ by
    have := h (48 + i) (by omega)
    rw [show a + 8#64 + BitVec.ofNat 64 (48 + i) = a + 56#64 + BitVec.ofNat 64 i by bv_omega] at this
    rw [this, sumsByte, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨hf, ?_⟩
  unfold slotVal
  rw [ite_eq_left hf, e1, e2]

/-- A full slot's bytes are its sums'. -/
theorem slotVal_byte (hf : full d a) (hm : ∀ i < 104, (d.get? (a + BitVec.ofNat 64 i)).isSome) {i : Nat} (hi : i < 96) :
    d.get? (a + BitVec.ofNat 64 (8 + i)) = some (sumsByte (slotVal d a) i) := by
  classical
  have e : ∀ o, o + 48 ≤ 104 → ∀ i < 48, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some (ProverX64V3Clmul.KeccakGkr.RowsSums.unredByte (unredAt d (a + BitVec.ofNat 64 o)) i) :=
    fun o ho i hi ↦ ProverX64V3Clmul.KeccakGkr.RowsSums.unredAt_byte (fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)) hi
  unfold slotVal sumsByte
  rw [ite_eq_left hf]
  by_cases h : i < 48
  · rw [ite_eq_left h, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact e 8 (by decide) i h
  · rw [ite_eq_right h, show 8 + i = 56 + (i - 48) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact e 56 (by decide) _ (by omega)

end

theorem slotVal_empty {d : DataMem} {a : BitVec 64} (h : ¬ full d a) : slotVal d a = szero := by
  classical
  exact ite_eq_right h

theorem total_append (F G : ℕ → F192) (n : Nat) (ks : List Claim) (c : Claim) : total F G n (ks ++ [c]) = claimU F G n (total F G n ks) c := by
  unfold total
  rw [List.foldl_append]
  rfl

/-! ## The job -/

section
variable [Kraken.Labels] {E : MsgEnv} {F G : ℕ → F192} {e : DataMem} {B : BitVec 64 → Prop}

omit [Kraken.Labels] in
/-- Slots of different workers are apart. -/
theorem slotV_inj (h : NoWrap E.slots (128 * E.T)) {w w' : Nat} (h1 : w < E.T) (h3 : w' < E.T) {q : BitVec 64} (hq : E.slotV w q) (hq' : E.slotV w' q) : w = w' := by
  unfold NoWrap at h
  have a : ∀ v < E.T, InRange (E.slot v) 104 q → E.slots.toNat + 128 * v ≤ q.toNat ∧ q.toNat < E.slots.toNat + 128 * v + 104 := fun v hv hq ↦ by
    have e : (E.slot v).toNat = E.slots.toNat + 128 * v := KeccakGkr.toNat_add_of_lt (by omega)
    have := (Sym.inRange_iff (by rw [e]; omega)).1 hq
    omega
  have := a w h1 hq
  have := a w' h3 hq'
  omega

/-- **The job is one of tasks that fold into slots.** -/
theorem ok (h : MsgIn E F G e) (hp : MsgPlaces E B) : (E.tasksOf F G).Ok E.T (tasksN E.n) B e where
  noBlock _ _ := rfl
  reads q hq := ⟨hp.read q hq, fun w hw hv ↦ (hp.slot w hw q hv).2.2 hq, fun _ _ h ↦ h⟩
  slot w hw q hq := ⟨(hp.slot w hw q hq).1, fun _ hw' hq' ↦ slotV_inj h.slotsEnd hw hw' hq hq'⟩
  own _ _ _ h := h.elim
  got q hq := ⟨fun w hw hv ↦ (hp.slot w hw q hv).2.1 hq, fun _ _ h ↦ h⟩
  new _ _ _ _ _ _ := trivial
  keep w ks d d' hI hd := ⟨(full_congr hd).trans hI.1, fun hk ↦ (wordOf_congr fun i hi ↦ hd _ (inRange_ofNat (by omega) (by decide))).trans (hI.2.1 hk),
    (slotVal_congr hd).trans hI.2.2⟩
  init w hw := ⟨⟨fun hf ↦ absurd hf (h.empty w hw), fun hn ↦ absurd rfl hn⟩, fun hn ↦ absurd rfl hn, slotVal_empty (h.empty w hw)⟩
  idx := ⟨h.noWrap (addrOf workerIdTlsIndexLabel, 16) (by simp [MsgEnv.objs]), fun q hq ↦ ⟨(addrOf workerIdTlsIndexLabel, 16), by simp [MsgEnv.objs], hq⟩, h.idx⟩

end

/-! ## The slots add up -/

/-- Two sums, as elements. -/
@[expose] def sumsE (s : Sums) : E × E := (s.1.reduce.toE, s.2.reduce.toE)

theorem sumsE_sxor (s t : Sums) : sumsE (sxor s t) = sumsE s + sumsE t := Prod.ext (toE_reduce_xor _ _) (toE_reduce_xor _ _)

theorem sumsE_zero : sumsE szero = 0 := Prod.ext toE_reduce_zero toE_reduce_zero

theorem claimU_sum (F G : ℕ → F192) (n : ℕ) (ts : List ℕ) : ∀ s, sumsE (ts.foldl (fun s t ↦ sxor s (taskU F G n t)) s) = sumsE s + (ts.map fun t ↦ sumsE (taskU F G n t)).sum := by
  induction ts with
  | nil => intro s; simp
  | cons t ts ih => intro s; rw [List.foldl_cons, ih, sumsE_sxor, List.map_cons, List.sum_cons, add_assoc]

theorem total_sum (F G : ℕ → F192) (n : ℕ) (ks : List Claim) : ∀ s, sumsE (ks.foldl (claimU F G n) s) =
    sumsE s + (ks.map fun c ↦ ((SlotTasks.tasks c).map fun t ↦ sumsE (taskU F G n t)).sum).sum := by
  induction ks with
  | nil => intro s; simp
  | cons c ks ih => intro s; rw [List.foldl_cons, ih, claimU, claimU_sum, List.map_cons, List.sum_cons, add_assoc]

/-- The tasks' sums are those of all pairs. -/
theorem tasks_sum (F G : ℕ → F192) (n : ℕ) : ∀ k, k ≤ tasksN n → ((List.range k).map fun t ↦ sumsE (taskU F G n t)).sum = sumsE (dots F G (min (1024 * k) (n / 2)))
  | 0, _ => by simp [sumsE_zero, dots]
  | k + 1, hk => by
    have hk' : 2048 * k < n := by unfold tasksN at hk; omega
    rw [List.range_succ, List.map_append, List.sum_append, tasks_sum F G n k (by omega), List.map_singleton, List.sum_singleton, ← sumsE_sxor,
      show min (1024 * k) (n / 2) = 1024 * k by omega]
    unfold taskU
    rw [show 2048 * k = 2 * (1024 * k) by omega, dots_add]
    congr 2
    omega

/-- **The slots' sums add up to the sums over all pairs**: worker `w`'s slot holds the total of its claims. -/
theorem slots_total (F G : ℕ → F192) (n : ℕ) {T : ℕ} {cs : List Claim} (ht : Tiles T 0 (tasksN n) cs) {v : ℕ → Sums}
    (hv : ∀ w < T, v w = total F G n (cs.filter (·.worker == w))) : ∑ w ∈ Finset.range T, sumsE (v w) = sumsE (dots F G (n / 2)) := by
  let f : Claim → E × E := fun c ↦ ((SlotTasks.tasks c).map fun t ↦ sumsE (taskU F G n t)).sum
  have h1 : ∀ w ∈ Finset.range T, sumsE (v w) = ((cs.filter (·.worker == w)).map f).sum := fun w hw ↦ by
    rw [hv w (Finset.mem_range.1 hw), total, total_sum, sumsE_zero, zero_add]
  have h2 : ∀ l : List Claim, (∀ c ∈ l, c.worker < T) → ∑ w ∈ Finset.range T, ((l.filter (·.worker == w)).map f).sum = (l.map f).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons c l ih =>
      have hc := hl c List.mem_cons_self
      have e : ∀ w, (((c :: l).filter (·.worker == w)).map f).sum = (if c.worker = w then f c else 0) + ((l.filter (·.worker == w)).map f).sum := fun w ↦ by
        by_cases h : c.worker = w
        · rw [List.filter_cons_of_pos (by simp [h]), ite_eq_left h, List.map_cons, List.sum_cons]
        · rw [List.filter_cons_of_neg (by simp [h]), ite_eq_right h, zero_add]
      rw [Finset.sum_congr rfl fun w _ ↦ e w, Finset.sum_add_distrib, ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc), Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hc),
        List.map_cons, List.sum_cons]
  have h3 : (cs.map f).sum = ((cs.flatMap SlotTasks.tasks).map fun t ↦ sumsE (taskU F G n t)).sum := by
    generalize cs = l
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
  have h4 : cs.flatMap SlotTasks.tasks = List.range (tasksN n) := by
    rw [show cs.flatMap SlotTasks.tasks = List.range' 0 (tasksN n - 0) from ht.flatMap_tasks, Nat.sub_zero, List.range_eq_range']
  rw [Finset.sum_congr rfl h1, h2 cs fun c hc ↦ (ht.claimOf c hc).2.2, h3, h4, tasks_sum F G n _ (Nat.le_refl _)]
  congr 2
  unfold tasksN
  omega

#guard_axioms slots_total

end

end ProverX64V3Clmul.Whir.RoundMsg
