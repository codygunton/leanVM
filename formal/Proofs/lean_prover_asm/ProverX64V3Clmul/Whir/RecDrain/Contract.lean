module

public import ProverAsm.Whir.X64.RecDrain.Spec
public import ProverX64V3Clmul.Whir.Slots.Turns
public import ProverX64V3Clmul.Whir.ChunkWalk.Words
public import ProverAsm.Runtime.Sites.Commit.Merkle

/-!
# The recursive prover's out-of-domain value: the job beside other claims

`parallel::map_reduce` in `recursive_prover_with_prepared_basis` folds the chunks' sums `Σ p[i]·eq[i]` into the slot of the worker that runs the claim. `ProverAsm/Whir/X64/RecDrain` has the
trampoline's walk and its contract for one thread; this folder has the contract `ClaimRunSlots`, for a dispatch of the pool.

- `RecIn`: what memory holds at the dispatch's start. `RecPlaces`: where the job's bytes lie. Neither names a place of the worker's number: a claim finds it in its thread's storage.
- `claimsSum`: what the slot holds after the claims `ks` of its worker. `tasksOf`, `ok`: the job as one of tasks that fold into slots (`SlotTasks`).
- `slots_total`: **the slots' values add up to the sum over all chunks**.
-/

namespace ProverX64V3Clmul.Whir.RecDrain

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Whir
open ProverAsm.Whir.X64.RecDrain ProverX64V3Clmul.Whir.Slots

@[expose] public section

/-- The job's parameters for a worker whose number is at `cell`. -/
abbrev atCell (P : Prm) (cell : BitVec 64) : Prm := { P with cell := cell }

/-- **What memory holds at the dispatch's start**: the job's data (`RecDrainInv`), for any place of the worker's number that is apart from the slots; no value in a slot; and the
`tls_index` of the number's module is in no slot, which the contract for one thread does not say. -/
structure RecIn [Host] (P : Prm) (e : DataMem) : Prop where
  inv : ∀ cell, NoWrap cell 8 → Apart cell 8 P.base (slotBytes * P.T) → (atCell P cell).Inv e
  empty : ∀ w < P.T, OptEAt e (P.slot w) none
  few : slotBytes * P.T < 2 ^ 62
  tls : Apart tlsA 16 P.base (slotBytes * P.T)

/-- The same memory at the host with another cause of a refusal. -/
theorem RecIn.because [Host] {P : Prm} {e : DataMem} (short : Prop) (h : RecIn P e) : @RecIn (Host.because short) P e :=
  @RecIn.mk (Host.because short) _ _ h.inv h.empty h.few h.tls

/-- The environment's words, as `envRegions`, without the worker's number. -/
def rdEnv (P : Prm) : List (BitVec 64 × Nat) := [(P.data, 16), (P.v, 24), (P.rc, 8), (P.mc, 16), (P.pv + 8#64, 16), (P.ev + 8#64, 16)]

/-- **The bytes that every claim reads.** -/
def rdB [Kraken.Labels] (P : Prm) (q : BitVec 64) : Prop :=
  (∃ r ∈ rdEnv P, InRange r.1 r.2 q) ∨ InRange tlsA 16 q ∨ InRange tabA 16 q ∨ InRange P.pp (24 * P.p.length) q ∨ InRange P.ep (24 * P.eq.length) q

/-- **The job's bytes `B`**: what the claims read, and the slots, which hold none of the runtime's GOT slots. -/
structure RecPlaces [Kraken.Labels] (P : Prm) (B : BitVec 64 → Prop) : Prop where
  reads : ∀ q, rdB P q → B q
  slots : ∀ q, InRange P.base (slotBytes * P.T) q → B q ∧ GotApart q 1

/-- **The value after the claims `ks`**, from no value. -/
def claimsSum (P : Prm) (ks : List Claim) : Option E := ks.foldl (fun o c ↦ slotSum P.p P.eq o c.start c.stop) none

/-- The slots. -/
def slotsOf (P : Prm) : ProverAsm.Runtime.Slots := ⟨fun w q ↦ InRange (P.slot w) 32 q, fun _ _ ↦ [], fun w ks d ↦ OptEAt d (P.slot w) (claimsSum P ks)⟩

/-- **The job**: its claims write only the slots. -/
def tasksOf [Kraken.Labels] (P : Prm) : SlotTasks := ⟨rdB P, slotsOf P, fun _ _ ↦ False, fun _ _ ↦ True⟩

end

public section

variable [Host] {P : Prm} {e d : DataMem} {B : BitVec 64 → Prop}

omit [Host] in
/-- **The value in a slot** is what its bytes say. -/
theorem optOf_at {a : BitVec 64} {o : Option E} (h : OptEAt d a o) : optOf d a = o := by
  cases o with
  | none => unfold optOf; rw [show wordOf d a 8 = 0 from h.2]; rfl
  | some x =>
    have w : ∀ j : Fin 3, wordOf d (a + 8#64 + BitVec.ofNat 64 (8 * j.val)) 8 = (x.limb j).lane.toNat := fun j ↦ by
      have h1 := ProverAsm.Whir.X64.FoldRows.eAt_limb (show ProverAsm.Whir.X64.FoldRows.EAt d (a + 8#64) x from h.2) j
      refine (ChunkWalk.wordAt_of_bytes (v := (x.limb j).lane.toBitVec) fun i hi ↦ ?_).2
      have := h1.2 i (by rw [ChunkWalk.length_wordBytes]; exact hi)
      rw [this, ← ChunkWalk.wordBytes_get _ hi, List.getD_eq_getElem _ 0 (by rw [ChunkWalk.length_wordBytes]; exact hi)]
      congr 2
      simp
    have w0 := w 0; have w1 := w 1; have w2 := w 2
    rw [show a + 8#64 + BitVec.ofNat 64 (8 * (0 : Fin 3).val) = a + 8#64 from BitVec.add_zero _] at w0
    rw [show a + 8#64 + BitVec.ofNat 64 (8 * (1 : Fin 3).val) = a + 16#64 by rw [BitVec.add_assoc]; rfl] at w1
    rw [show a + 8#64 + BitVec.ofNat 64 (8 * (2 : Fin 3).val) = a + 24#64 by rw [BitVec.add_assoc]; rfl] at w2
    unfold optOf
    rw [show wordOf d a 8 = 1 from h.1.2, w0, w1, w2]
    show some (E.ofLimbs _ _ _) = some x
    congr 1
    have u : ∀ j : Fin 3, (x.limb j).lane.toNat.toUInt64 = (x.limb j).lane := fun j ↦ UInt64.ofNat_toNat
    rw [u, u, u]; rfl

omit [Host] in
/-- A value's bytes in memory. -/
theorem optE_of_bytes {a : BitVec 64} {x : E} (h : BytesAt d a (optBytes (some x))) : OptEAt d a (some x) := by
  have hl := ChunkWalk.length_wordBytes 1
  refine ⟨?_, fun i hi ↦ ?_⟩
  · refine ChunkWalk.wordAt_of_bytes (v := 1#64) fun i hi ↦ ?_
    have := h i (by rw [optBytes_length]; omega)
    rw [this]
    refine congrArg some ?_
    have e1 : (optBytes (some x))[i]'(by rw [optBytes_length]; omega) = (LeanVM.Protocol.KeccakHash.wordBytes 1)[i]'(by rw [hl]; exact hi) := List.getElem_append_left _
    rw [e1, ← List.getD_eq_getElem _ 0, ChunkWalk.wordBytes_get _ hi]; rfl
  · have hi' : i < 24 := by rwa [ChunkWalk.length_eBytes] at hi
    have hl' : 8 + i < (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ x.toBytes).length := by rw [List.length_append, hl]; omega
    have h1 : d.get? (a + BitVec.ofNat 64 (8 + i)) = some (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ x.toBytes)[8 + i] := h (8 + i) hl'
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by rw [BitVec.ofNat_add], h1, List.getElem_append_right (by omega)]
    simp only [hl, Nat.add_sub_cancel_left]

omit [Host] in
/-- A slot in later memory. -/
theorem optE_keep {a : BitVec 64} {o : Option E} (h : OptEAt d a o) {d' : DataMem} (hs : ∀ q, InRange a 32 q → d'.get? q = d.get? q) : OptEAt d' a o := by
  have r : ∀ i < 32, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun i hi ↦ hs _ (inRange_self (by decide) hi)
  cases o with
  | none => exact WordAt.of_agree h fun j hj ↦ r j (by omega)
  | some x =>
    refine ⟨WordAt.of_agree h.1 fun j hj ↦ r j (by omega), fun i hi ↦ ?_⟩
    have hi' : i < 24 := by rwa [ChunkWalk.length_eBytes] at hi
    have e1 : a + 8#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 + i) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
    have := h.2 i hi
    rw [e1] at this ⊢
    rw [r _ (by omega), this]

/-- **The job's data in later memory**, of the slots only worker `w`'s. -/
theorem inv_move {w : Nat} (h : P.Inv e) (hs : ∀ q, rdB P q → d.get? q = e.get? q) (ho : w < P.T → (∃ o, OptEAt d (P.slot w) o) ∧ Mapped d (P.slot w) 32) : P.InvOf w d := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -, t1, t2, t3, b1, h⟩ := h
  have W : ∀ (b : BitVec 64) (n : Nat), (b, n) ∈ rdEnv P → n ≤ 24 → ∀ {o v : Nat} {a : BitVec 64}, a = b + BitVec.ofNat 64 o → o + 8 ≤ n → WordAt e a 8 v → WordAt d a 8 v :=
      fun b n hr hr24 o v a ha ho hw ↦ by
    subst ha
    refine WordAt.of_agree hw fun j hj ↦ hs _ (.inl ⟨(b, n), hr, ?_⟩)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_self (n := n) (by omega) (by omega)
  have z : ∀ a : BitVec 64, a = a + BitVec.ofNat 64 0 := fun a ↦ (BitVec.add_zero a).symm
  have s8 : ∀ a : BitVec 64, a + 16#64 = a + 8#64 + BitVec.ofNat 64 8 := fun a ↦ by rw [BitVec.add_assoc]; rfl
  have Es : ∀ {a : BitVec 64} {xs : List E}, (∀ q, InRange a (24 * xs.length) q → rdB P q) → EsAt e a xs → EsAt d a xs := fun {a xs} hR hE ↦ ⟨hE.1, fun i hi ↦ by
    have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := by simp [List.length_flatMap, ChunkWalk.length_eBytes, Nat.mul_comm]
    have hN := hE.1
    unfold NoWrap at hN
    exact (hs _ (hR _ (inRange_self (by omega) (by omega)))).trans (hE.2 i hi)⟩
  have T : ∀ i < 16, d.get? (tlsA + BitVec.ofNat 64 i) = e.get? (tlsA + BitVec.ofNat 64 i) := fun i hi ↦ hs _ (.inr (.inl (inRange_self (by decide) hi)))
  refine ⟨W (P.data) 16 (by simp [rdEnv]) (by decide) (z _) (by decide) h0, W (P.data) 16 (by simp [rdEnv]) (by decide) (o := 8) rfl (by decide) h1,
    W (P.v) 24 (by simp [rdEnv]) (by decide) (z _) (by decide) h2, W (P.v) 24 (by simp [rdEnv]) (by decide) (o := 8) rfl (by decide) h3,
    W (P.v) 24 (by simp [rdEnv]) (by decide) (o := 16) rfl (by decide) h4, W (P.rc) 8 (by simp [rdEnv]) (by decide) (z _) (by decide) h5,
    W (P.mc) 16 (by simp [rdEnv]) (by decide) (z _) (by decide) h6, W (P.mc) 16 (by simp [rdEnv]) (by decide) (o := 8) rfl (by decide) h7,
    W (P.pv + 8#64) 16 (by simp [rdEnv]) (by decide) (z _) (by decide) h8, W (P.pv + 8#64) 16 (by simp [rdEnv]) (by decide) (o := 8) (s8 _) (by decide) h9,
    W (P.ev + 8#64) 16 (by simp [rdEnv]) (by decide) (z _) (by decide) h10, W (P.ev + 8#64) 16 (by simp [rdEnv]) (by decide) (o := 8) (s8 _) (by decide) h11,
    h12, Es (fun q hq ↦ .inr (.inr (.inr (.inl hq)))) h13, Es (fun q hq ↦ .inr (.inr (.inr (.inr hq)))) h14, h15, h16, fun i hi e ↦ by subst e; exact ho hi,
    fun i hi ↦ by rw [T i hi]; exact t1 i hi, t2, WordAt.of_agree t3 fun j hj ↦ ?_, fun i hi ↦ ?_, h⟩
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) by rw [BitVec.ofNat_add]]
    exact T _ (by omega)
  · have hi' : i < 16 := hi
    exact (hs _ (.inr (.inr (.inl (inRange_self (by decide) hi'))))).trans (b1 i hi)

/-- A place for the worker's number that gives the facts that do not speak of it. -/
theorem RecIn.any (hi : RecIn P e) : ∃ cell, (atCell P cell).Inv e := by
  have hf := hi.few
  by_cases h : P.base.toNat < 8
  · exact ⟨BitVec.ofNat 64 (2 ^ 63), hi.inv _ (by unfold NoWrap; decide) (.inr (by rw [BitVec.toNat_ofNat]; omega))⟩
  · exact ⟨0#64, hi.inv _ (by unfold NoWrap; decide) (.inl (by show 0 + 8 ≤ _; omega))⟩

omit [Host] in
/-- A slot's byte is one of the slots'. -/
theorem slot_sub {w : Nat} (hw : w < P.T) {q : BitVec 64} (h : InRange (P.slot w) 32 q) : InRange P.base (slotBytes * P.T) q := by
  rw [eq_base_add (P.slot w) q]
  exact slot_inRange hw h

/-- What the claims read is in no slot. -/
theorem reads_off (hi : RecIn P e) {q : BitVec 64} (h : rdB P q) : ¬ InRange P.base (slotBytes * P.T) q := by
  obtain ⟨cell, hI⟩ := hi.any
  obtain ⟨hlen, hp, he, ap, ae⟩ := inv_rows (inv_of hI 0)
  obtain ⟨-, tn, -⟩ := inv_tls (inv_of hI 0)
  obtain ⟨-, -, bn, ba⟩ := inv_tab (inv_of hI 0)
  have hN := (inv_slots (inv_of hI 0)).1
  have env := inv_env (inv_of hI 0)
  have off : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → Apart b n P.base (slotBytes * P.T) → InRange b n q → ¬ InRange P.base (slotBytes * P.T) q := fun hb ha h1 h2 ↦ by
    have h1 := (inRange_iff hb).1 h1
    have e : (atCell P cell).base = P.base ∧ (atCell P cell).T = P.T := ⟨rfl, rfl⟩
    rw [e.1, e.2] at hN
    have h2 := (inRange_iff hN).1 h2
    unfold Apart at ha; omega
  rcases h with ⟨r, hr, h⟩ | h | h | h | h
  · have hr' : r ∈ envRegions P.data P.v P.rc P.mc P.pv P.ev cell := by
      simp only [rdEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [envRegions]
    exact off (env r hr').1 (env r hr').2 h
  · exact off tn hi.tls h
  · exact off bn ba h
  · exact off hp.1 ap h
  · exact off he.1 ae h

/-- **The job's sets of bytes.** -/
theorem ok (hi : RecIn P e) (hpl : RecPlaces P B) : (tasksOf P).Ok P.T P.tasks B e where
  noBlock _ _ := rfl
  reads q h := ⟨hpl.reads q h, fun w hw hs ↦ reads_off hi h (slot_sub hw hs), fun _ _ h ↦ h⟩
  slot w hw q h := ⟨(hpl.slots q (slot_sub hw h)).1, fun w' hw' h' ↦ by
    obtain ⟨cell, hI⟩ := hi.any
    have hN := (inv_slots (inv_of hI 0)).1
    have f := hi.few
    have e1 := (inRange_iff (slot_noWrap hN hw)).1 h
    have e2 := (inRange_iff (slot_noWrap hN hw')).1 h'
    unfold NoWrap at hN
    unfold Prm.slot slotAddr slotBytes at *
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e1 e2
    have : (atCell P cell).base.toNat = P.base.toNat := rfl
    have : (atCell P cell).T = P.T := rfl
    omega⟩
  own _ _ _ h := h.elim
  got q h := ⟨fun w hw hs ↦ by
    obtain ⟨l, hl, -, hr⟩ := h
    have := (hpl.slots q (slot_sub hw hs)).2 l hl (q - gotAddr l).toNat hr
    rw [BarFix.at_off] at this
    exact this (BarFix.self q), fun _ _ h ↦ h⟩
  new _ _ _ _ _ _ := trivial
  keep w ks d d' h hs := optE_keep h hs
  init w hw := hi.empty w hw
  idx := by
    obtain ⟨cell, hI⟩ := hi.any
    obtain ⟨-, h2, h3⟩ := inv_tls (inv_of hI 0)
    exact ⟨h2, fun q hq ↦ .inr (.inl hq), h3⟩

/-! ## The sum over all chunks -/

omit [Host] in
theorem slotSum_val (p eq : List E) (s t : Nat) (o : Option E) :
    (slotSum p eq o s t).getD 0 = o.getD 0 + ((List.range' s (t - s)).map (dotChunk p eq)).sum := by
  unfold slotSum
  generalize List.range' s (t - s) = l
  induction l generalizing o with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    cases o <;> simp

omit [Host] in
theorem claimsSum_val (ks : List Claim) : (claimsSum P ks).getD 0 = (ks.map fun c ↦ ((SlotTasks.tasks c).map (dotChunk P.p P.eq)).sum).sum := by
  have : ∀ (o : Option E), (ks.foldl (fun o c ↦ slotSum P.p P.eq o c.start c.stop) o).getD 0 = o.getD 0 + (ks.map fun c ↦ ((SlotTasks.tasks c).map (dotChunk P.p P.eq)).sum).sum := by
    induction ks with
    | nil => intro o; simp
    | cons c ks ih => intro o; rw [List.foldl_cons, ih, slotSum_val, List.map_cons, List.sum_cons, add_assoc]; rfl
  exact (this none).trans (zero_add _)

omit [Host] in
/-- **The slots' values add up to the sum over all chunks**: worker `w`'s slot holds the sum of its claims. -/
theorem slots_total {cs : List Claim} (ht : Tiles P.T 0 P.tasks cs) {v : ℕ → Option E} (hv : ∀ w < P.T, v w = claimsSum P (cs.filter (·.worker == w))) :
    ∑ w ∈ Finset.range P.T, (v w).getD 0 = ((List.range P.tasks).map (dotChunk P.p P.eq)).sum := by
  let f : Claim → E := fun c ↦ ((SlotTasks.tasks c).map (dotChunk P.p P.eq)).sum
  have h1 : ∀ w ∈ Finset.range P.T, (v w).getD 0 = ((cs.filter (·.worker == w)).map f).sum := fun w hw ↦ by rw [hv w (Finset.mem_range.1 hw), claimsSum_val]
  have h2 : ∀ l : List Claim, (∀ c ∈ l, c.worker < P.T) → ∑ w ∈ Finset.range P.T, ((l.filter (·.worker == w)).map f).sum = (l.map f).sum := by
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
  have h3 : (cs.map f).sum = ((cs.flatMap SlotTasks.tasks).map (dotChunk P.p P.eq)).sum := by
    generalize cs = l
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [Finset.sum_congr rfl h1, h2 cs fun c hc ↦ (ht.claimOf c hc).2.2, h3, show cs.flatMap SlotTasks.tasks = List.range' 0 (P.tasks - 0) from ht.flatMap_tasks, Nat.sub_zero,
    List.range_eq_range']

#guard_axioms slots_total

end

end ProverX64V3Clmul.Whir.RecDrain
