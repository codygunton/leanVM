module

public import ProverAsm.Runtime.LibcWitness.Room
public import ProverAsm.Contract.Commit.RoomRealloc
import ProverAsm.Heavy

/-!
# An aligned allocation with room in the heap, on a host of the witness's library

`memalignTo_host`: on a host that places the library, `posix_memalign` of `n` bytes at an alignment from 8 to 4096 does
not fail with room for `alignedRoom n` bytes, and it stores a pointer that is not null.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime
open ProverAsm.Contract.Commit.Room

public section

theorem memalignTo_room [Host] {k B S : Nat} {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept)
    {j n : Nat} (a : Nat) (hj : j ≤ 12) :
    PosixMemalignTo (wrtR B (alignedRoom n + a)) (wrtR B a) False S (2 ^ j) n := fun σ m ⟨h1, h2, h3, h4⟩ => by
  obtain ⟨h, hi, hr⟩ := h1.1.2.1
  have ha : (reg m .rsi).toNat ≤ 4096 := h2 ▸ (Nat.pow_le_pow_right (by decide) hj : 2 ^ j ≤ 2 ^ 12)
  refine (memalign_room (B := B) (S := S) hp hdf σ m ⟨⟨RtPre.weak (wrtR_wrt _ _) h1.1, h1.2⟩, h4.df⟩).mono
    fun _ ⟨p1, p2, ⟨σ', ⟨hc, hh⟩, hR⟩, p3⟩ => ?_
  obtain ⟨h0, h', hi', hle⟩ := hR h hi ha (by rw [h3]; unfold alignedRoom at hr; omega)
  obtain ⟨-, q, hq, hP, hg, hw, hH, hal, hl⟩ := hc.resolve_right fun hx => hx.1 h0
  refine ⟨p1, p2, ⟨⟨σ', .inl ⟨h0, q, ⟨hP.1, ⟨h', hi', ?_⟩, hP.2.2⟩, hg, hw, hH, hal, hl⟩, hh⟩, fun hx => ?_⟩, p3⟩
  · rw [h3] at hle
    unfold alignedRoom at hr
    omega
  · rcases hx with hx | hx
    · exact hx h0
    · exact hq (BitVec.eq_of_toNat_eq (WordAt.inj hw hx))

/-- **An aligned allocation with room does not fail**, on a host that places the library. -/
theorem memalignTo_host [h : Host] {N : Names} {k : Nat} (B S : Nat) (hp : NativeRustcX64.Placed (libcOf N) k)
    (hno : (libcOf N).all noZmmsDf = true) {j n : Nat} (a : Nat) (hj : j ≤ 12) :
    PosixMemalignTo (wrtR B (alignedRoom n + a)) (wrtR B a) False S (2 ^ j) n := fun σ => by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have e := @memalignTo_room (stripZmmsDfHost h) k B S N (hp.toStripZmmsDf hno) (dfKept_stripZmmsDf h) j n a hj
  unfold PosixMemalignTo at e
  rw [hL] at e
  exact spec_of_strip (e σ)

end

#guard_axioms memalignTo_host

end ProverAsm.Runtime.LibcWitness
