module

public import ProverAsm.Runtime.LibcWitness.HeapAlloc
public import ProverAsm.Runtime.LibcWitness.Alloc
public import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# An aligned allocation as a change of memory

`aligned_ok`: from the witness's heap at the bump value `h`, the block of `n` bytes at `q`, a multiple of 16 from
`h + 48` on. A filler block takes the bytes between. It is two allocations of `HeapInv.alloc`, and the filler is not
live after it. No code runs here.

`Taken` is what an allocation gives, for any state of the runtime after it. `AllocOk.taken`: the core's block.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- **An allocation of `n` bytes from `m` that left `d` with the block `q`**, and the runtime at `σ'`. -/
structure Taken [Kraken.Labels] (σ σ' : RtState) (m : MachineData) (d : DataMem) (q : BitVec 64) (n : Nat) :
    Prop where
  inv : ∃ h, HeapInv σ' d h
  apart : LiveApart σ' d
  same : SameOutside m.dmem d σ.own
  unm : ∀ p, (m.dmem.get? p).isNone → d.get? p = m.dmem.get? p
  kept : Kept m.dmem d
  mapped : Mapped d q n
  nowrap : NoWrap q n
  own : ∀ i < n, σ.own (q + BitVec.ofNat 64 i)
  off : ∀ i < n, ¬ σ'.own (q + BitVec.ofNat 64 i)
  sub : ∀ p, σ'.own p → σ.own p
  ne : q ≠ 0
  got : GotSlots σ' d
  live : σ'.live = (q, n) :: σ.live
  threads : SameThreads σ σ'

/-- The core's block. -/
theorem AllocOk.taken [Kraken.Labels] {σ : RtState} {m : MachineData} {d : DataMem} {q : BitVec 64} {n : Nat}
    (h : AllocOk σ m d q n) : Taken σ (grant σ q n) m d q n where
  inv := h.inv
  apart := h.apart
  same := h.same
  unm := h.unm
  kept := h.kept
  mapped := h.mapped
  nowrap := h.nowrap
  own i hi := h.own i (by omega)
  off i hi := fun ⟨_, h', _⟩ => h' (by
    have := h.nowrap
    unfold NoWrap at this
    exact inRange_ofNat hi (by omega))
  sub _ h' := h'.1
  ne := h.ne
  got := h.got
  live := rfl
  threads := ⟨rfl, rfl⟩

/-- The block handed out, in a state that keeps the allocation's memory mapped. -/
theorem Taken.handed [Kraken.Labels] {B S : Nat} {σ σ' : RtState} {m : MachineData} {d : DataMem} {q : BitVec 64}
    {n : Nat} (h : Taken σ σ' m d q n) (hpre : RtPre (wrt B) S σ m) (G : BitVec 64 → Prop) {m' : MachineData}
    (hk : Kept d m'.dmem) : Handed S σ σ' G m m' q n :=
  ⟨fun i hi => hk _ (h.mapped i hi), h.nowrap, fun i hi =>
    ⟨.inl (h.own i hi), h.off i hi, fun hs => hpre.2.2.2.1 _ hs (h.own i hi)⟩⟩

/-- **The aligned block**: `d` is `m` with the filler's header at `h + 8`, the block's header at `q - 8` and the bump
word after the block. -/
theorem aligned_ok [Kraken.Labels] {σ : RtState} {m : MachineData} {d : DataMem} {h q n : Nat}
    (hi : HeapInv σ m.dmem h) (hla : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem) (h0 : 0 < n) (hq : h + 48 ≤ q)
    (h16 : q % 16 = 0) (hn : q + n ≤ 0x1ffffff0) (hw0 : WordAt d bumpW 8 (bumpNext (q - 16) n))
    (hw1 : WordAt d (BitVec.ofNat 64 (h + 8)) 8 (q - h - 32)) (hw2 : WordAt d (BitVec.ofNat 64 (q - 8)) 8 n)
    (hout : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
      ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → ¬ (q - 8 ≤ p.toNat ∧ p.toNat < q) → d.get? p = m.dmem.get? p)
    (hk : Kept m.dmem d) :
    ∃ σ', Taken σ σ' m d (BitVec.ofNat 64 q) n ∧ HeapInv σ' d (bumpNext (q - 16) n) := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hal := hi.al
  -- the memory after the filler's allocation
  let d0 : DataMem := put m.dmem bumpW (BitVec.ofNat 64 (q - 16))
  let d1 : DataMem := put d0 (BitVec.ofNat 64 (h + 8)) (BitVec.ofNat 64 (q - h - 32))
  have e8 : ∀ p : BitVec 64, InRange (BitVec.ofNat 64 (h + 8)) 8 p ↔ h + 8 ≤ p.toNat ∧ p.toNat < h + 16 := fun p =>
    ⟨fun h' => rgN h' (by omega), fun h' => rgN' h' (by omega)⟩
  have eb : ∀ p : BitVec 64, InRange bumpW 8 p ↔ 0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008 := fun p =>
    ⟨fun h' => rgN (A := 0x10000000) h' (by decide), fun h' => rgN' (A := 0x10000000) h' (by decide)⟩
  have hd1 : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
      ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → d1.get? p = m.dmem.get? p := fun p h1 h2 =>
    (put_out fun h' => h2 ((e8 p).1 h')).trans (put_out fun h' => h1 ((eb p).1 h'))
  have hw1' : WordAt d1 (BitVec.ofNat 64 (h + 8)) 8 (q - h - 32) := by
    have := put_word d0 (BitVec.ofNat 64 (h + 8)) (BitVec.ofNat 64 (q - h - 32))
    rwa [show (BitVec.ofNat 64 (q - h - 32)).toNat = q - h - 32 by rw [BitVec.toNat_ofNat]; omega] at this
  have ebn : bumpNext h (q - h - 32) = q - 16 := by unfold bumpNext; omega
  have hb1 : WordAt d1 bumpW 8 (bumpNext h (q - h - 32)) := by
    have := put_word m.dmem bumpW (BitVec.ofNat 64 (q - 16))
    rw [show (BitVec.ofNat 64 (q - 16)).toNat = q - 16 by rw [BitVec.toNat_ofNat]; omega] at this
    rw [ebn]
    exact wnum (A := 0x10000000) this (by decide) fun p p1 p2 => put_out fun h' => by
      have := (e8 p).1 h'
      omega
  obtain ⟨A1, I1⟩ := HeapInv.alloc hi hla hg (d := d1) (n := q - h - 32) (by omega) (by omega) hb1 hw1' hd1
    fun p hp => put_kept _ _ _ _ (put_kept _ _ _ _ hp)
  rw [ebn] at I1
  -- the filler is not live
  let σ1 : RtState := ⟨(grant σ (BitVec.ofNat 64 (h + 16)) (q - h - 32)).own, σ.live, σ.tls, σ.thr, σ.arg⟩
  have hsub : σ.live.Sublist (grant σ (BitVec.ofNat 64 (h + 16)) (q - h - 32)).live := List.sublist_cons_self _ _
  have I1' : HeapInv σ1 d1 (q - 16) := I1.sub fun b hb => hsub.subset hb
  have hout2 : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
      ¬ (q - 16 + 8 ≤ p.toNat ∧ p.toNat < q - 16 + 16) → d.get? p = d1.get? p := fun p h1 h2 => by
    by_cases h3 : h + 8 ≤ p.toNat ∧ p.toNat < h + 16
    · have hr : (p - BitVec.ofNat 64 (h + 8)).toNat < 8 := (e8 p).2 h3
      have e : p = BitVec.ofNat 64 (h + 8) + BitVec.ofNat 64 (p - BitVec.ofNat 64 (h + 8)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact (hw1.byte hr).trans (hw1'.byte hr).symm
    · exact (hout p h1 h3 (by omega)).trans (hd1 p h1 h3).symm
  have hkd : Kept d1 d := fun p hp => by
    by_cases h1 : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008
    · have hr : (p - bumpW).toNat < 8 := (eb p).2 h1
      have := hw0.1 _ hr
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    · by_cases h2 : q - 16 + 8 ≤ p.toNat ∧ p.toNat < q - 16 + 16
      · exact hk p (hi.free p (by omega) (by show p.toNat < 0x20000000; omega)).2
      · rw [hout2 p h1 h2]
        exact hp
  obtain ⟨A2, I2⟩ := HeapInv.alloc (m := { m with dmem := d1 }) (d := d) (h := q - 16) (n := n) I1'
    (liveApart_sub A1.apart hsub) (gotSlots_sub A1.got hsub) h0 (by omega) hw0
    (by rwa [show q - 16 + 8 = q - 8 by omega]) hout2 hkd
  rw [show q - 16 + 16 = q by omega] at A2 I2
  have T := A2.taken
  have up : ∀ p, σ1.own p → σ.own p := fun p hp => hp.1
  refine ⟨_, ⟨T.inv, T.apart, fun p hp => (T.same p fun h' => hp (up p h')).trans (A1.same p hp), fun p hp => ?_, hk,
    T.mapped, T.nowrap, fun i hi => up _ (T.own i hi), T.off, fun p hp => up p (T.sub p hp), T.ne, T.got, T.live,
    T.threads⟩, I2⟩
  have e1 := A1.unm p hp
  exact (T.unm p (by show (d1.get? p).isNone; rw [e1]; exact hp)).trans e1

end

#guard_axioms aligned_ok

end ProverAsm.Runtime.LibcWitness
