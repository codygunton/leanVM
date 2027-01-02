module

public import ProverX64V3Clmul.Whir.FoldMsg.Task.Contract
public import ProverX64V3Clmul.Whir.RoundMsg.Contract
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirAccumulateMsgChunksClosure1

/-!
# `whir::fold_and_msg_lsb`'s job: its contract (x86-64)

`fold_and_msg_lsb(f, b, r)` (`pcs/src/whir.rs`) folds `f` and `b` at `r` into two new buffers of half their length, and sums the next round's message over the folds. From `8192` elements on it
runs on the pool: task `t` makes the elements from `2048 t` on of both buffers, at most `2048` of each, and adds their two unreduced sums to its worker's slot, an `Option` of two `Acc8`.

- `FoldEnv`: where the job's objects are; `FoldIn`: what memory holds at the dispatch's start, and `FoldPlaces`: where the slots and the buffers may not be.
- `fold`: a folded table. `FoldEnv.K`: the slots: after the claims `ks`, worker `w`'s slot holds their total (`RoundMsg.total`, of the folded tables), and is full if there is one. A full slot's
  first word is `1`, all of it: the code reads `32` bits of it.
- `FoldEnv.tasksOf`, `ok`: the job as one of tasks that fold into slots, and that write their chunks of the buffers. `new_all`: **after all tasks the buffers hold the folds**. The slots' total is
  `RoundMsg.slots_total`'s.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Whir.RoundMsg (tasksN taskU total full slotVal)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums F192sAt limb)
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

/-- **Where the job's objects are**: the environment, the slots' view, the closure, its pair, the word with the chunks' environment, that environment, and the two outputs with their chunks'
length; then the two tables, the scalar, the stream flag's place and value, the two buffers, and the slots; `half` the buffers' length, `T` the workers. -/
structure FoldEnv where
  data : BitVec 64
  view : BitVec 64
  clo : BitVec 64
  pair : BitVec 64
  ec : BitVec 64
  env : BitVec 64
  cks : BitVec 64
  fp : BitVec 64
  bp : BitVec 64
  rp : BitVec 64
  fl : BitVec 64
  stream : Bool
  fo : BitVec 64
  bo : BitVec 64
  slots : BitVec 64
  half : Nat
  T : Nat

/-- A folded table, `f`'s or `b`'s. -/
def fold (F G : ℕ → F192) (r : F192) (h : Bool) : ℕ → F192 := foldF (if h then G else F) r 0

namespace FoldEnv
variable (E : FoldEnv)

/-- Worker `w`'s slot, `104` bytes of its `128`. -/
def slot (w : Nat) : BitVec 64 := E.slots + BitVec.ofNat 64 (128 * w)

/-- What the job only reads. -/
def objs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(E.data, 16), (E.view, 24), (E.clo, 24), (E.pair, 16), (E.ec, 8), (E.env, 48), (E.cks, 48), (E.rp, 24), (E.fl, 1), (E.fp, 24 * (2 * E.half)), (E.bp, 24 * (2 * E.half)),
    (addrOf workerIdTlsIndexLabel, 16), (addrOf tab4L, 32), (addrOf tab2L, 16), (addrOf dotsOne, 8)]

/-- The bytes of worker `w`'s slot. -/
def slotV (w : Nat) (q : BitVec 64) : Prop := InRange (E.slot w) 104 q

/-- A buffer, task `t`'s chunk of it, and the chunk's elements. -/
def buf (h : Bool) : BitVec 64 := if h then E.bo else E.fo
def chunk (h : Bool) (t : Nat) : BitVec 64 := E.buf h + BitVec.ofNat 64 (49152 * t)
def part (t : Nat) : Nat := min 2048 (E.half - 2048 * t)

/-- The bytes that task `t` writes besides the slot. -/
def P (t : Nat) (q : BitVec 64) : Prop := ∃ h, InRange (E.chunk h t) (24 * E.part t) q

/-- What it leaves there. -/
def New (F G : ℕ → F192) (r : F192) (t : Nat) (d : DataMem) : Prop := ∀ h, F192sAt d (E.chunk h t) (E.part t) fun i ↦ fold F G r h (2048 * t + i)

/-- **The slots.** -/
def K (F G : ℕ → F192) (r : F192) : ProverAsm.Runtime.Slots where
  V := E.slotV
  H _ _ := []
  I w ks d := (full d (E.slot w) ↔ ks ≠ []) ∧ (ks ≠ [] → wordOf d (E.slot w) 8 = 1) ∧ slotVal d (E.slot w) = total (fold F G r false) (fold F G r true) E.half ks

/-- **The job's tasks.** -/
def tasksOf [Kraken.Labels] (F G : ℕ → F192) (r : F192) : SlotTasks where
  R := InRegions E.objs
  K := E.K F G r
  P := E.P
  New := E.New F G r

end FoldEnv

/-- **What memory holds at the dispatch's start.** -/
structure FoldIn [Kraken.Labels] (E : FoldEnv) (F G : ℕ → F192) (r : F192) (e : DataMem) : Prop where
  data : WordAt e E.data 8 E.view.toNat ∧ WordAt e (E.data + 8#64) 8 E.clo.toNat
  /-- The slots, one a worker. -/
  view : WordAt e E.view 8 E.slots.toNat ∧ WordAt e (E.view + 8#64) 8 1 ∧ WordAt e (E.view + 16#64) 8 E.T
  clo : WordAt e (E.clo + 16#64) 8 E.pair.toNat
  pair : WordAt e E.pair 8 E.ec.toNat ∧ WordAt e (E.pair + 8#64) 8 E.cks.toNat
  ec : WordAt e E.ec 8 E.env.toNat
  /-- The buffers, in chunks of `2048`. -/
  cks : WordAt e E.cks 8 E.fo.toNat ∧ WordAt e (E.cks + 8#64) 8 2048 ∧ WordAt e (E.cks + 16#64) 8 E.half ∧ WordAt e (E.cks + 24#64) 8 E.bo.toNat ∧ WordAt e (E.cks + 32#64) 8 2048 ∧
    WordAt e (E.cks + 40#64) 8 E.half
  /-- The chunks' environment: `f`, `r`, `b`, and the stream flag. -/
  env : WordAt e E.env 8 E.fp.toNat ∧ WordAt e (E.env + 8#64) 8 (2 * E.half) ∧ WordAt e (E.env + 16#64) 8 E.rp.toNat ∧ WordAt e (E.env + 24#64) 8 E.bp.toNat ∧
    WordAt e (E.env + 32#64) 8 (2 * E.half) ∧ WordAt e (E.env + 40#64) 8 E.fl.toNat
  scalar : ∀ l < 3, WordAt e (E.rp + BitVec.ofNat 64 (8 * l)) 8 (limb r l).toNat
  flag : e.get? E.fl = some (if E.stream then 1 else 0)
  f : F192sAt e E.fp (2 * E.half) F
  b : F192sAt e E.bp (2 * E.half) G
  consts : ConstsAt e
  /-- `WORKER_ID`'s offset in its `tls_index`. -/
  idx : WordAt e (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  noWrap : ∀ r ∈ E.objs, NoWrap r.1 r.2
  noWrapO : ∀ h, NoWrap (E.buf h) (24 * E.half)
  /-- Elements are on `8` bytes. -/
  align : ∀ h, (E.buf h).toNat % 8 = 0
  slotsEnd : NoWrap E.slots (128 * E.T)
  empty : ∀ w < E.T, ¬ full e (E.slot w)

/-- **Where the job's bytes are**, `B` all of them: the slots and the buffers are apart from each other, from what the job reads and from the runtime's GOT slots. -/
structure FoldPlaces [Kraken.Labels] (E : FoldEnv) (B : BitVec 64 → Prop) : Prop where
  read : ∀ q, InRegions E.objs q → B q
  slot : ∀ w < E.T, ∀ q, E.slotV w q → B q ∧ ¬ HeapGot q ∧ ¬ InRegions E.objs q
  buf : ∀ h q, InRange (E.buf h) (24 * E.half) q → B q ∧ ¬ HeapGot q ∧ ¬ InRegions E.objs q ∧ ∀ w < E.T, ¬ E.slotV w q
  apart : ∀ q, InRange E.fo (24 * E.half) q → ¬ InRange E.bo (24 * E.half) q

end

public section

/-- The folds from a chunk's first pair on. -/
theorem foldF_chunk (F : ℕ → F192) (r : F192) (t : Nat) : foldF F r (4096 * t) = fun i ↦ foldF F r 0 (2048 * t + i) := by
  funext i
  unfold foldF
  rw [show 4096 * t + 2 * i = 0 + 2 * (2048 * t + i) by omega]

section
variable [Kraken.Labels] {E : FoldEnv} {F G : ℕ → F192} {r : F192} {e : DataMem} {B : BitVec 64 → Prop} {b : Bool}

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

omit [Kraken.Labels] in
/-- A task has elements. -/
theorem part_pos {n t : Nat} (ht : t < tasksN n) : 2048 * t < n := by unfold tasksN at ht; omega

omit [Kraken.Labels] in
/-- **A task's chunk in its buffer.** -/
theorem chunk_num (h : NoWrap (E.buf b) (24 * E.half)) {t : Nat} (ht : t < tasksN E.half) : (E.chunk b t).toNat = (E.buf b).toNat + 49152 * t ∧
    (E.buf b).toNat + 49152 * t + 24 * E.part t ≤ (E.buf b).toNat + 24 * E.half ∧ 0 < E.part t ∧ (E.buf b).toNat + 24 * E.half ≤ 2 ^ 64 ∧
      ∀ q, InRange (E.chunk b t) (24 * E.part t) q ↔ (E.buf b).toNat + 49152 * t ≤ q.toNat ∧ q.toNat < (E.buf b).toNat + 49152 * t + 24 * E.part t := by
  have h1 := part_pos ht
  have h2 : 49152 * t + 24 * E.part t ≤ 24 * E.half ∧ 0 < E.part t := by unfold FoldEnv.part; omega
  unfold NoWrap at h
  have e : (E.chunk b t).toNat = (E.buf b).toNat + 49152 * t := KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨e, by omega, h2.2, h, fun q ↦ ?_⟩
  rw [Sym.inRange_iff (by rw [e]; omega), e]

omit [Kraken.Labels] in
theorem chunk_sub (h : NoWrap (E.buf b) (24 * E.half)) {t : Nat} (ht : t < tasksN E.half) {q : BitVec 64} (hq : InRange (E.chunk b t) (24 * E.part t) q) :
    InRange (E.buf b) (24 * E.half) q := by
  obtain ⟨-, h2, -, h4, h5⟩ := chunk_num h ht
  have := (h5 q).1 hq
  exact (Sym.inRange_iff h4).2 (by omega)

/-- **The job is one of tasks that fold into slots.** -/
theorem ok (h : FoldIn E F G r e) (hp : FoldPlaces E B) : (E.tasksOf F G r).Ok E.T (tasksN E.half) B e where
  noBlock _ _ := rfl
  reads q hq := ⟨hp.read q hq, fun w hw hv ↦ (hp.slot w hw q hv).2.2 hq, fun _ ht ⟨b, hq'⟩ ↦ (hp.buf b q (chunk_sub (h.noWrapO b) ht hq')).2.2.1 hq⟩
  slot w hw q hq := ⟨(hp.slot w hw q hq).1, fun _ hw' hq' ↦ slotV_inj h.slotsEnd hw hw' hq hq'⟩
  own t ht q := fun ⟨b, hq⟩ ↦ by
    have hb := hp.buf b q (chunk_sub (h.noWrapO b) ht hq)
    refine ⟨hb.1, hb.2.2.2, fun s hs ⟨b', hq'⟩ ↦ ?_⟩
    have same : b = b' := by
      have i1 := chunk_sub (h.noWrapO b) ht hq
      have i2 := chunk_sub (h.noWrapO b') hs hq'
      cases b <;> cases b'
      · rfl
      · exact absurd i2 (hp.apart q i1)
      · exact absurd i1 (hp.apart q i2)
      · rfl
    subst same
    have h1 := ((chunk_num (h.noWrapO b) ht).2.2.2.2 q).1 hq
    have h2 := ((chunk_num (h.noWrapO b) hs).2.2.2.2 q).1 hq'
    unfold FoldEnv.part at h1 h2
    omega
  got q hq := ⟨fun w hw hv ↦ (hp.slot w hw q hv).2.1 hq, fun _ ht ⟨b, hq'⟩ ↦ (hp.buf b q (chunk_sub (h.noWrapO b) ht hq')).2.1 hq⟩
  new t ht d d' hN hd b j hj i hi := (hd _ ⟨b, KeccakGkr.RowsSums.in_of (by
    obtain ⟨h1, h2, h3, h4, -⟩ := chunk_num (h.noWrapO b) ht
    unfold NoWrap
    omega) (by omega)⟩).trans (hN b j hj i hi)
  keep w ks d d' hI hd := ⟨(RoundMsg.full_congr hd).trans hI.1, fun hk ↦ (wordOf_congr fun i hi ↦ hd _ (inRange_ofNat (by omega) (by decide))).trans (hI.2.1 hk),
    (RoundMsg.slotVal_congr hd).trans hI.2.2⟩
  init w hw := ⟨⟨fun hf ↦ absurd hf (h.empty w hw), fun hn ↦ absurd rfl hn⟩, fun hn ↦ absurd rfl hn, RoundMsg.slotVal_empty (h.empty w hw)⟩
  idx := ⟨h.noWrap (addrOf workerIdTlsIndexLabel, 16) (by simp [FoldEnv.objs]), fun q hq ↦ ⟨(addrOf workerIdTlsIndexLabel, 16), by simp [FoldEnv.objs], hq⟩, h.idx⟩

omit [Kraken.Labels] in
/-- **After all tasks the buffers hold the folds.** -/
theorem new_all {d : DataMem} (h : ∀ t < tasksN E.half, E.New F G r t d) (b : Bool) : F192sAt d (E.buf b) E.half (fold F G r b) := fun j hj i hi ↦ by
  have ht : j / 2048 < tasksN E.half := by unfold tasksN; omega
  have := h _ ht b (j % 2048) (by unfold FoldEnv.part; omega) i hi
  refine Eq.trans ?_ (this.trans (show some (KeccakGkr.RowsSums.f192Byte (fold F G r b (2048 * (j / 2048) + j % 2048)) i) = _ by rw [show 2048 * (j / 2048) + j % 2048 = j by omega]))
  unfold FoldEnv.chunk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 49152 * (j / 2048) + (24 * (j % 2048) + i) = 24 * j + i by omega]

end

end

end ProverX64V3Clmul.Whir.FoldMsg.Job
