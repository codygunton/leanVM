module

public import ProverAsm.Runtime.Sites.MleEvalParSite
public import ProverAsm.FieldE.Model

/-!
# `AtInstance::value`'s job on the machine

`keccak_gkr::open::AtInstance::value(eq)` sums `eq[t]·sums[t][0]`, unreduced, over the steps `t`
by `parallel::fold_reduce(n / chunk, zero, fold, ^)`, which `map_reduce_with_state` runs through
`drain_into_slots`: each worker folds the tasks it claims into its own slot, and after `drain` the
dispatcher combines the slots. The job (`avJob`):

- the environment `data` holds two words: the slots' view `s` (the slots' address, the width `1`
  and the count `T`) and the closures `cl`; the word at `cl + 16` is `fa`, the address of the fold
  closure's word `fcap`, the captures: the address `chunkp` of `chunk`, `eq` (address and length,
  `F192`s) and the address `selfp` of the `AtInstance`, whose `sums` (`[F192; 2]`s) has its address
  and length at `selfp + 8` and `selfp + 16`;
- a slot is 128 bytes: an `Option<((), F192Unreduced)>`, its tag (the trampoline compares the low
  32 bits with `1`) then the accumulator's three 128-bit coefficients, 48 bytes;
- task `i` covers the steps `i·chunk` to `(i + 1)·chunk - 1`.

A claim of the worker `w < T` makes the slot `Some` (`get_or_insert_with`: when the tag's low 32
bits are not `1`, the tag word becomes `1` and the accumulator `0`), then XORs into the accumulator
`mul_unreduced(eq[t], sums[t][0])` for each step of its tasks (`avEff`). The products read only `eq`
and `sums` (`avProd`), apart from the slots.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.FieldE

@[expose] public section

/-- The trampoline: `drain_into_slots`'s closure for `AtInstance::value`'s `fold_reduce`. -/
def avTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceBL_NCNvMs_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4openNtB31_10AtInstance5value0NCB2W_s_0NCB2W_s0_0E0RB2U_NCB2y_s_0B4h_E0Es_0B33_"

/-- The job's layout: the environment's addresses, the `T` slots at `slots`, `eq` at `eqp`
(`eqLen` entries), `sums` at `sp` (`sl` entries), `chunk`, and the task count `tasks`. -/
structure AvLayout where
  data : BitVec 64
  s : BitVec 64
  cl : BitVec 64
  fa : BitVec 64
  fcap : BitVec 64
  chunkp : BitVec 64
  eqp : BitVec 64
  selfp : BitVec 64
  sp : BitVec 64
  slots : BitVec 64
  T : Nat
  tasks : Nat
  chunk : Nat
  eqLen : Nat
  sl : Nat

namespace AvLayout

/-- The 8-byte words the trampoline reads, with their values. -/
def words (y : AvLayout) : List (BitVec 64 × Nat) :=
  [(y.data, y.s.toNat), (y.data + 8#64, y.cl.toNat), (y.s, y.slots.toNat), (y.s + 8#64, 1),
    (y.s + 16#64, y.T), (y.cl + 16#64, y.fa.toNat), (y.fa, y.fcap.toNat),
    (y.fcap, y.chunkp.toNat), (y.fcap + 8#64, y.eqp.toNat), (y.fcap + 16#64, y.eqLen),
    (y.fcap + 24#64, y.selfp.toNat), (y.chunkp, y.chunk), (y.selfp + 8#64, y.sp.toNat),
    (y.selfp + 16#64, y.sl)]

/-- The slots' bytes. -/
def Slots (y : AvLayout) (p : BitVec 64) : Prop := InRange y.slots (128 * y.T) p

/-- The bytes the products read: `eq` and `sums`. -/
def Reads (y : AvLayout) (p : BitVec 64) : Prop :=
  InRange y.eqp (24 * y.eqLen) p ∨ InRange y.sp (48 * y.sl) p

/-- Slot `w`'s address. -/
def slot (y : AvLayout) (w : Nat) : BitVec 64 := y.slots + BitVec.ofNat 64 (128 * w)

end AvLayout

/-- The layout's conditions: the slots and the tables do not wrap around, the slots are apart from
the tables, and every step of every task has its `eq` and `sums` entries. -/
structure AvOk (y : AvLayout) : Prop where
  slots_lt : y.slots.toNat + 128 * y.T < 2 ^ 64
  apart : ∀ p, y.Slots p → ¬ y.Reads p
  eq_le : y.tasks * y.chunk ≤ y.eqLen
  sums_le : y.tasks * y.chunk ≤ y.sl
  eq_lt : y.eqp.toNat + 24 * y.eqLen < 2 ^ 64
  sums_lt : y.sp.toNat + 48 * y.sl < 2 ^ 64

/-- The job's invariant: the environment's words, the layout's conditions, the slots and the
tables mapped, the `tls_index` of `WORKER_ID` (offset `0`) mapped, the words and the `tls_index`
not wrapping around and apart from the slots, and the groups of words the code reads together not
wrapping around. -/
structure AvInv [Kraken.Labels] (y : AvLayout) (d : DataMem) : Prop where
  words : ∀ w ∈ y.words, WordAt d w.1 8 w.2
  ok : AvOk y
  slots_mapped : Mapped d y.slots (128 * y.T)
  eq_mapped : Mapped d y.eqp (24 * y.eqLen)
  sums_mapped : Mapped d y.sp (48 * y.sl)
  words_apart : ∀ w ∈ y.words, w.1.toNat + 8 ≤ 2 ^ 64 ∧
    ∀ i < 8, ¬ y.Slots (w.1 + BitVec.ofNat 64 i)
  tls_mapped : Mapped d (addrOf mleTlsIndex) 16
  tls_noWrap : NoWrap (addrOf mleTlsIndex) 16
  tls_off : WordAt d (addrOf mleTlsIndex + 8#64) 8 0
  tls_apart : ∀ i < 16, ¬ y.Slots (addrOf mleTlsIndex + BitVec.ofNat 64 i)
  groups_noWrap : y.data.toNat + 16 ≤ 2 ^ 64 ∧ y.s.toNat + 24 ≤ 2 ^ 64 ∧
    y.fcap.toNat + 32 ≤ 2 ^ 64 ∧ y.selfp.toNat + 24 ≤ 2 ^ 64

/-- The job's bytes, which the trampoline's stack must not hold, and which are not the runtime's:
those the invariant names, and the running thread's `WORKER_ID` at `cell`. -/
def AvJ [Kraken.Labels] (y : AvLayout) (cell : BitVec 64) (p : BitVec 64) : Prop :=
  y.Slots p ∨ y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange (addrOf mleTlsIndex) 16 p ∨
    InRange cell 8 p

/-- The job that `AtInstance::value` publishes. -/
def avJob [Kraken.Labels] (y : AvLayout) (vt : BitVec 64) : Job :=
  ⟨y.data, vt, y.tasks, Kraken.label! avTrampoline⟩

/-! ## The claims' effect -/

/-- The `F192` in the 24 bytes from `a`. -/
def f192At (d : DataMem) (a : BitVec 64) : F192 :=
  ⟨BitVec.ofNat 64 (wordOf d a 8), BitVec.ofNat 64 (wordOf d (a + 8#64) 8),
    BitVec.ofNat 64 (wordOf d (a + 16#64) 8)⟩

/-- An unreduced product's 48 bytes, as the slot holds them: the coefficients of `y^0`, `y^1` and
`y^2`, each low word first. -/
def u384 (u : F192Unreduced) : BitVec 384 := u.d2 ++ u.d1 ++ u.d0

/-- Step `t`'s product, `mul_unreduced(eq[t], sums[t][0])`, read from memory. -/
def avProd (y : AvLayout) (d : DataMem) (t : Nat) : BitVec 384 :=
  u384 (mulUnreduced (f192At d (y.eqp + BitVec.ofNat 64 (24 * t)))
    (f192At d (y.sp + BitVec.ofNat 64 (48 * t))))

/-- The XOR of the products of the steps of tasks `start` to `stop - 1`, task by task, step by
step. -/
def avFold (v : Nat → BitVec 384) (chunk start stop : Nat) : BitVec 384 :=
  (List.range' start (stop - start)).foldl
    (fun acc i ↦ (List.range' (i * chunk) chunk).foldl (fun acc t ↦ acc ^^^ v t) acc) 0

/-- The slot's tag holds `Some`: its low 32 bits are `1`. -/
def avTagSet (d : DataMem) (a : BitVec 64) : Bool := wordOf d a 4 == 1

/-- A slot's accumulator: its 48 bytes if the tag holds `Some`, else `0`. -/
def avAcc (d : DataMem) (a : BitVec 64) : BitVec 384 :=
  if avTagSet d a then BitVec.ofNat 384 (wordOf d (a + 8#64) 48) else 0

/-- Byte `i` of a 384-bit word. -/
def byte384 (w : BitVec 384) (i : Nat) : UInt8 := UInt8.ofNat (w.toNat / 256 ^ i)

/-- The 56 bytes the trampoline leaves in a slot from memory `d`: the tag word as it was if it held
`Some`, else `1`; then the accumulator `acc`. -/
def avBytes (d : DataMem) (a : BitVec 64) (acc : BitVec 384) (i : Nat) : UInt8 :=
  if i < 8 then
    (if avTagSet d a then (d.get? (a + BitVec.ofNat 64 i)).getD 0 else if i = 0 then 1 else 0)
  else byte384 acc (i - 8)

open Classical in
/-- A claim: on a claim a dispatch makes, its worker's slot becomes `Some` of the slot's
accumulator XOR its steps' products. -/
noncomputable def avEff (y : AvLayout) (c : Claim) (d : DataMem) : DataMem :=
  if ClaimOf y.T y.tasks c then
    writeBytes d (y.slot c.worker)
      (avBytes d (y.slot c.worker) (avAcc d (y.slot c.worker) ^^^
        avFold (avProd y d) y.chunk c.start c.stop)) 56
  else d

open Classical in
theorem get?_avEff (y : AvLayout) (c : Claim) (d : DataMem) (p : BitVec 64) :
    (avEff y c d).get? p =
      if ClaimOf y.T y.tasks c ∧ InRange (y.slot c.worker) 56 p then
        some (avBytes d (y.slot c.worker) (avAcc d (y.slot c.worker) ^^^
          avFold (avProd y d) y.chunk c.start c.stop) (p - y.slot c.worker).toNat)
      else d.get? p := by
  unfold avEff
  by_cases hc : ClaimOf y.T y.tasks c
  · rw [ite_eq_left hc, get?_writeBytes _ _ _ _ _ (by decide)]
    simp only [hc, true_and, InRange]
  · rw [ite_eq_right hc, ite_eq_right fun h ↦ hc h.1]

theorem av_slot_in {y : AvLayout} (hok : AvOk y) {w : Nat} (hw : w < y.T) {p : BitVec 64}
    (h : InRange (y.slot w) 56 p) : y.Slots p := by
  have := hok.slots_lt
  simp only [AvLayout.Slots, AvLayout.slot, InRange] at h ⊢
  bv_omega

end

end ProverAsm.Runtime
