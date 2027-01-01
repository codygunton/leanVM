module

public import ProverAsm.Runtime.LibcWitness.Room
public import ProverAsm.Runtime.LibcWitness.Realloc
public import ProverAsm.Runtime.LibcWitness.RoomMemalign
public import ProverAsm.Contract.Commit.RoomRealloc
import ProverAsm.Heavy

/-!
# `realloc` with room in the heap, on a host of the witness's library

`roomsM_host`: on a host that places the library, `memcpy` and `memset`, no allocation fails while the heap has room,
and `free` keeps the room (`RoomsM` with `Full` false, for the runtimes `wrtR B`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime
open ProverAsm.Contract.Commit.Room

public section

theorem reallocTo_room [Host] {k B S : Nat} {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept)
    (hmc : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost) {n : Nat} (a : Nat) (hn : 0 < n) :
    ReallocTo (wrtR B (blockRoom n + a)) (wrtR B a) False S n := fun σ n0 m ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
  obtain ⟨h, hi, hr⟩ := h1.2.1
  refine (realloc_fits (B := B) (S := S) hp hdf hmc σ n0 m
    ⟨RtPre.weak (wrtR_wrt _ _) h1, h2, h3, h4, h5, by omega, h7.df⟩).mono fun _ ⟨p1, p2, ⟨σ', ⟨hc, hh⟩, hR⟩, p3⟩ => ?_
  rw [h6] at hc hR
  obtain ⟨hne, hI⟩ := hR h hi (by unfold blockRoom at hr; omega)
  obtain ⟨-, hP, hc⟩ := hc.resolve_left fun hx => hne hx.1
  have hle : bumpNext h n + a ≤ 0x1fffffe0 := by unfold blockRoom at hr; unfold bumpNext; omega
  exact ⟨p1, p2, ⟨σ', .inr ⟨hne, ⟨hP.1, ⟨_, hI, hle⟩, hP.2.2⟩, hc⟩, hh⟩, p3⟩

/-- **The library's allocator on a host does not fail while the heap has room.** -/
theorem roomsM_host [h : Host] {N : Names} {k kc ks : Nat} (B S : Nat) (hp : NativeRustcX64.Placed (libcOf N) k)
    (hno : (libcOf N).all noZmmsDf = true) (hc : NativeRustcX64.Placed Common.Memcpy.code kc)
    (hs : NativeRustcX64.Placed Common.Memset.code ks) : RoomsM (wrtR B) False S := by
  obtain ⟨hR, hF⟩ := rooms_host B S hp hno hs
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hmc := @Mem.Memcpy.memcpy_spec (stripZmmsDfHost h) _ (hc.toStripZmmsDf Common.Memcpy.code_noZmmsDf)
  refine ⟨⟨hR, fun n a hn σ n0 => ?_, hF⟩, fun j n a _ hj _ => memalignTo_host B S hp hno a hj⟩
  have e := @reallocTo_room (stripZmmsDfHost h) k B S N (hp.toStripZmmsDf hno) (dfKept_stripZmmsDf h) hmc n a hn
  unfold ReallocTo at e
  rw [hL] at e
  exact spec_of_strip (e σ n0)

end

#guard_axioms roomsM_host

end ProverAsm.Runtime.LibcWitness
