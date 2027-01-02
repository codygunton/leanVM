module

public import ProverAsm.Runtime.LibcWitness.AnyHost
public import ProverAsm.Contract.Commit.Room
import ProverAsm.Heavy

/-!
# The heap's room on a host of the witness's library

`wrtR B r` is the witness's runtime with room for `r` bytes: the bump word is `r` bytes below the end that `malloc`
checks. `rooms_host`: on a host that places the library, the runtimes `wrtR B` are `Rooms` with `Full` false. So an
allocation with room does not fail there.

This is a fact of this host only. No theorem on the prover's code takes it: they take `Rooms R F S` for any `F`, and
`Rooms.const` gives it with `F` true from the contracts of the C library.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime
open ProverAsm.Contract.Commit.Room

@[expose] public section

/-- **The witness's runtime with room for `r` bytes.** -/
def wrtR (B r : Nat) : Runtime where
  budget := B
  Inv σ d := ∃ h, HeapInv σ d h ∧ h + r ≤ 0x1fffffe0
  inv_frame _ _ _ := fun ⟨h, hi, hr⟩ he => ⟨h, hi.frame he, hr⟩
  current := (wrt B).current
  pre _ := True
  inv_rec σ d := fun ⟨h, hi, _⟩ => (wrt B).inv_rec σ d ⟨h, hi⟩
  inv_tls σ σ' d := fun ⟨h, hi, _⟩ ⟨h', hi', _⟩ => (wrt B).inv_tls σ σ' d ⟨h, hi⟩ ⟨h', hi'⟩

end

public section

theorem wrtR_wrt (B r : Nat) : Weaker (wrtR B r) (wrt B) := fun _ _ ⟨h, hi, _⟩ => ⟨h, hi⟩

theorem wrtR_weak {B a b : Nat} (hab : a ≤ b) : Weaker (wrtR B b) (wrtR B a) :=
  fun _ _ ⟨h, hi, hr⟩ => ⟨h, hi, by omega⟩

/-- An allocation, with the room that is left. -/
theorem allocated_room [Kraken.Labels] {B S a n h h' : Nat} {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64}
    {al : BitVec 64 → Prop} (hA : Allocated (wrt B) S σ σ' m m' p n al) (hI : HeapInv σ' m'.dmem h')
    (hle : h' ≤ bumpNext h n) (hr : h + (blockRoom n + a) ≤ 0x1fffffe0) :
    Allocated (wrtR B a) S σ σ' m m' p n al :=
  ⟨⟨hA.1.1, ⟨h', hI, by unfold bumpNext at hle; unfold blockRoom at hr; omega⟩, hA.1.2.2⟩, hA.2⟩

section
variable [Host] {k B S : Nat} {N : Names}

theorem mallocTo_room (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) {n : Nat} (a : Nat) (hn : 0 < n) :
    MallocTo (wrtR B (blockRoom n + a)) (wrtR B a) False S n := fun σ m ⟨h1, h2, h3⟩ => by
  obtain ⟨h, hi, hr⟩ := h1.2.1
  refine (malloc_fits (B := B) (S := S) hp hdf σ m ⟨RtPre.weak (wrtR_wrt _ _) h1, by omega, h3.df⟩).mono
    fun _ ⟨p1, p2, ⟨⟨σ', hA, hR⟩, _⟩, p3⟩ => ?_
  rw [h2] at hA hR
  obtain ⟨hne, -, h', hle, hI⟩ := hR h hi (by unfold blockRoom at hr; omega)
  exact ⟨p1, p2, ⟨⟨σ', Allocated.because (allocated_room hA hI hle hr) fun h ↦ absurd h hne⟩, hne⟩, p3⟩

theorem callocTo_room (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept)
    (hms : Spec (Kraken.label! "memset") MemsetPre MemsetPost) {n : Nat} (a : Nat) (hn : 0 < n) :
    CallocTo (wrtR B (blockRoom n + a)) (wrtR B a) False S n := fun σ m ⟨h1, h2, h3⟩ => by
  obtain ⟨h, hi, hr⟩ := h1.2.1
  refine (calloc_fits (B := B) (S := S) hp hdf hms σ m ⟨RtPre.weak (wrtR_wrt _ _) h1, by omega, h3.df⟩).mono
    fun _ ⟨p1, p2, ⟨⟨_, _, hz⟩, hR⟩, p3⟩ => ?_
  rw [h2] at hz hR
  obtain ⟨hne, σ', hA, hI⟩ := hR h hi (by unfold blockRoom at hr; omega)
  exact ⟨p1, p2, ⟨⟨σ', Allocated.because (allocated_room hA hI (Nat.le_refl _) hr) fun h ↦ absurd h hne, hz⟩, hne⟩, p3⟩

/-- `free` keeps the room: the bump word stays. -/
theorem free_room (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) (r : Nat) : FreeSpec (wrtR B r) S := by
  intro σ n
  refine spec_df' hdf (fun _ h => h.2.df) fun m ⟨hpre, _⟩ => ?_
  rw [lbl hp (i := 47) rfl]
  refine Eventually.mono (ret0 hp rfl (by simp [fr]) e_fr rfl rfl rfl (by decide) (st := ⟨m, _⟩) rfl
    (stackOk_zero hpre.1.1) rfl rfl) fun st ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, ?_⟩
  by_cases h0 : reg m .rdi = 0
  · exact ⟨σ, .inl ⟨h0, rtPost_same hpre.1 h5 h3 _, rfl⟩, holeKept_of_eq h3⟩
  · obtain ⟨h, hi, hr⟩ := hpre.1.2.1
    have hsub : (σ.live.erase (reg m .rdi, n)).Sublist σ.live := List.erase_sublist
    exact ⟨⟨σ.own, σ.live.erase (reg m .rdi, n), σ.tls, σ.thr, σ.arg⟩, .inr ⟨h0, ⟨savedOff_of_saved h5,
      ⟨h, by rw [h3]; exact hi.sub fun _ hb => hsub.subset hb, hr⟩,
      by rw [h3]; exact liveApart_sub hpre.1.2.2.1 hsub, fun _ _ => by rw [h3], fun _ h => .inl h,
      by rw [h3]; exact gotSlots_sub hpre.1.2.2.2.2.1 hsub, rfl, rfl⟩, rfl⟩, holeKept_of_eq h3⟩

end

/-- **On a host that places the witness's library, an allocation with room does not fail**, and `free` keeps the room.
-/
theorem rooms_host [h : Host] {N : Names} {k ks : Nat} (B S : Nat) (hp : NativeRustcX64.Placed (libcOf N) k)
    (hno : (libcOf N).all noZmmsDf = true) (hs : NativeRustcX64.Placed Common.Memset.code ks) :
    Rooms (wrtR B) False S ∧ ∀ r, FreeSpec (wrtR B r) S := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hdf := dfKept_stripZmmsDf h
  have hp' := hp.toStripZmmsDf hno
  have hms := @Mem.Memset.memset_spec (stripZmmsDfHost h) _ (hs.toStripZmmsDf Common.Memset.code_noZmmsDf)
  refine ⟨⟨wrtR_weak, fun n a hn σ => ?_, fun n a hn σ => ?_⟩, fun r σ n => ?_⟩
  · have e := @mallocTo_room (stripZmmsDfHost h) k B S N hp' hdf n a hn
    unfold MallocTo at e
    rw [hL] at e
    exact spec_of_strip (e σ)
  · have e := @callocTo_room (stripZmmsDfHost h) k B S N hp' hdf hms n a hn
    unfold CallocTo at e
    rw [hL] at e
    exact spec_of_strip (e σ)
  · have e := @free_room (stripZmmsDfHost h) k B S N hp' hdf r
    unfold FreeSpec at e
    rw [hL] at e
    exact spec_of_strip (e σ n)

end

#guard_axioms rooms_host

end ProverAsm.Runtime.LibcWitness
