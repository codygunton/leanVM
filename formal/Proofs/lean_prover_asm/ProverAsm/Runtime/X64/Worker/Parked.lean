module

public import ProverAsm.Runtime.X64.Worker.LoopWait
public import ProverAsm.Runtime.X64.Worker.Main

/-!
# The pool's own code: `parked`, and the worker's own number

- `parked_kept`: a worker writes no `parked` of the pool's array, its own included, before its first wait. The creator
  makes them `0` (its side), so they are `0` until then;
- `loop_changes`: in its wait loop, under the hand `loopHand`, a segment changes only the worker's own memory and the
  words of `shared`: of all entries' `parked`, the one at its own number. `loopHand_shares` meets what the loop asks of
  a hand (`LoopShares`).
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverAsm.Runtime.Worker.Main (entryAt)

@[expose] public section

/-- The byte `parked` of the entry `j` in the pool's array at `arr`. -/
def parkedAt (arr j : BitVec 64) : BitVec 64 := entryAt arr j + 16#64

/-- **A hand of the wait loop**: the words `shared`; the others only drop references to the worker's `Thread` and keep
every shared word mapped; the worker does what `LoopGuar` says. This is the loop's alone: what the dispatcher and the
other workers do with the pool's words is for the pool's contracts. -/
def loopHand [Kraken.Labels] (own ro : BitVec 64 → Prop) (pool pk t : BitVec 64) : Hand Nat where
  own := own
  ro := ro
  atom := InWords (shared pool pk t)
  x0 := 1
  rely x d x' d' := x' ≤ x ∧ (∀ r, WordAt d t 8 (x + r) → WordAt d' t 8 (x' + r)) ∧
    ∀ q, InWords (shared pool pk t) q → (d.get? q).isSome → (d'.get? q).isSome
  guar := LoopGuar pool
  wait := (pool, 8)

end

public section

section
variable [Kraken.Labels] {own ro : BitVec 64 → Prop} {pool pk t : BitVec 64}

theorem loopHand_shares (hg : ∀ r ∈ shared pool pk t, ∀ q, InRange r.1 r.2 q → GotApart q 1)
    (ha : (shared pool pk t).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hal : pool.toNat % 8 = 0 ∧ t.toNat % 8 = 0 ∧ (addrOf dtorsKeyLabel).toNat % 8 = 0)
    (ht : pool.toNat + 592 ≤ 2 ^ 64 ∧ t.toNat + 48 ≤ 2 ^ 64 ∧ t ≠ 0#64) :
    LoopShares (loopHand own ro pool pk t) pool pk t where
  atom r hr _ hq := ⟨r, hr, hq⟩
  got := hg
  apart := ha
  align := hal
  top := ht
  rely _ _ _ _ h := ⟨h.1, h.2.1, fun hm q hq ↦ h.2.2 q hq (hm q hq)⟩
  guar _ _ h := h

/-- **What a segment of the loop changes**: of the bytes that are mapped and not the runtime's, only the worker's own
and the shared words. -/
theorem loop_changes {rt : Runtime} {Pk : PthreadKeys} {c : OneThread Nat} {fr : BitVec 64 → Prop} {s' : MachineState}
    {σ' : RtState} {ks : Nat → Prop} (h : SegLeft rt Pk (loopHand own ro pool pk t) c fr s' σ' ks) {q : BitVec 64}
    (h1 : (c.st.data.dmem.get? q).isSome) (h2 : ¬ c.rt.own q) (h3 : ¬ c.mine q) (h4 : ¬ InWords (shared pool pk t) q) :
    s'.data.dmem.get? q = c.st.data.dmem.get? q :=
  Classical.byContradiction fun hne ↦ (h.changed q h1 h2 hne).elim h3 h4

end

theorem entry_toNat {arr j : BitVec 64} {nT o : Nat} (hj : j.toNat < nT) (hw : arr.toNat + nT * 24 ≤ 2 ^ 64)
    (ho : o < 24) : (entryAt arr j + BitVec.ofNat 64 o).toNat = arr.toNat + j.toNat * 24 + o := by
  have h1 : j.toNat * 24 + 24 ≤ nT * 24 := by omega
  have h2 : (j * 24#64).toNat = j.toNat * 24 := by
    rw [BitVec.toNat_mul, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h3 : (entryAt arr j).toNat = arr.toNat + j.toNat * 24 := by
    unfold entryAt
    rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
  rw [toNat_add_of_lt (by omega), h3]

/-- **No worker writes a `parked` before its first wait**: `j` is any entry of the array, of `nT` entries at `arr`.
`hoff` is the creator's layout: the array is not the thread's memory, its start block, its `Thread` or `DTORS`. -/
theorem parked_kept [Kraken.Labels] {H : Hand Nat} {t num arr tb sp arg j : BitVec 64} {n off nT : Nat} {d1 : DataMem}
    {c : OneThread Nat} (h : WorkerDidAt H t num (entryAt arr num) n off tb sp arg d1 c) (hj : j.toNat < nT)
    (hn : num.toNat < nT) (hw : arr.toNat + nT * 24 ≤ 2 ^ 64)
    (hoff : ¬ ThreadMem tb off sp n (parkedAt arr j) ∧ ¬ InRange arg 24 (parkedAt arr j) ∧
      ¬ InRange t 8 (parkedAt arr j) ∧ ¬ InRange (addrOf dtorsKeyLabel) 8 (parkedAt arr j)) :
    ¬ c.wrote (parkedAt arr j) := fun hq ↦ by
  rcases h.wrote _ hq with h1 | h1 | h1 | h1 | h1
  · exact hoff.1 h1
  · exact hoff.2.1 h1
  · obtain ⟨i, hi, hx⟩ := inRange_off h1
    have hi : i < 12 := hi
    have h2 := congrArg BitVec.toNat hx
    rw [entry_toNat hn hw (by omega)] at h2
    have h3 : (parkedAt arr j).toNat = arr.toNat + j.toNat * 24 + 16 := entry_toNat (o := 16) hj hw (by decide)
    omega
  · exact hoff.2.2.1 h1
  · exact hoff.2.2.2 h1

end

end ProverAsm.Runtime.Worker.Loop
