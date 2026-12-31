module

public import ProverGlibc.Memmove.Whole
public import ProverGlibc.Fixed
import ProverAsm.Heavy

/-!
# glibc's `memmove` meets the prover's contracts for `memmove` and `memcpy`

`memmove_avx2`: the text placed anywhere, with its names `memmove` and `memcpy` at its entry, and `endbr64` after them or not, meets `MemmoveSpec` and `MemcpySpec` for each stack budget, for a runtime whose fixed bytes include
the tuning words and say that the lowest 128 bytes are not mapped (`Tuned`).
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverGlibc.Text.Memmove

@[expose] public section

/-- **What `memmove` reads of the process**: glibc's tuning words, with the bounds that glibc itself sets, and that the lowest bytes are not mapped. -/
structure Tuned [Kraken.Labels] (rt : Runtime) : Prop where
  /-- `sysdeps/x86/dl-cacheinfo.h`, glibc 2.41: `minimum_non_temporal_threshold` is `0x4040` and the maximum is `SIZE_MAX >> 4`; the start clamps the value and refuses a tunable outside. -/
  nonTemporal : ∃ v, 0x4040 ≤ v ∧ v < 2 ^ 60 ∧ WordFixed rt "__x86_shared_non_temporal_threshold" 8 v
  /-- The same file: `minimum_rep_movsb_threshold` is 8 vectors, 256 bytes for vectors of 32, and `TUNABLE_SET_WITH_BOUNDS` keeps the tunable above it. Below 128 the loops would be wrong. -/
  movsb : ∃ v, 256 ≤ v ∧ v < 2 ^ 64 ∧ WordFixed rt "__x86_rep_movsb_threshold" 8 v
  movsbStop : ∃ v < 2 ^ 64, WordFixed rt "__x86_rep_movsb_stop_threshold" 8 v
  control : ∃ v < 2 ^ 32, WordFixed rt "__x86_string_control" 4 v
  /-- The lowest 128 bytes are not mapped: Linux gives no process a page below `vm.mmap_min_addr`. The backward loop may step 127 bytes below the destination, and its comparison is wrong if that passes zero. -/
  low : ∀ p : BitVec 64, p.toNat < 128 → rt.Fixes p none

end

public section

variable [Host] {k : Nat} {rt : Runtime} {m : MachineData}

/-- The entry state of a call by the contract. -/
theorem entry_of (ht : Tuned rt) {S : Nat} (hstk : StackOk m S) (hd : Mapped m.dmem (reg m .rdi) (reg m .rdx).toNat) (hs : Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat)
    (nd : NoWrap (reg m .rdi) (reg m .rdx).toNat) (ns : NoWrap (reg m .rsi) (reg m .rdx).toNat) (ha : Apart (reg m .rdi) (reg m .rdx).toNat (rspOf m) 8)
    (hr : DataRule rt (CopyMem S m) m) : Entry m where
  stk := stackOk_zero hstk
  ok := ⟨hd, hs, nd, ns⟩
  d0 := rfl
  apart := ha
  low hn := by
    refine Nat.le_of_not_lt fun h ↦ ?_
    have h0 := hd 0 (Nat.pos_of_ne_zero hn)
    rw [show reg m .rdi + BitVec.ofNat 64 0 = reg m .rdi from BitVec.add_zero _, (hr.2 _ _ (ht.low _ h)).1] at h0
    cases h0
  df := hr.1.2
  nt := let ⟨v, h1, h2, h⟩ := ht.nonTemporal; ⟨v, h1, h2, h.word (Nat.lt_trans h2 (by decide)) hr.2⟩
  movsb := let ⟨v, h1, h2, h⟩ := ht.movsb; ⟨v, h1, h2, h.word h2 hr.2⟩
  stop := let ⟨v, h2, h⟩ := ht.movsbStop; ⟨v, h2, h.word h2 hr.2⟩
  control := let ⟨v, h2, h⟩ := ht.control; ⟨v, h2, h.word h2 hr.2⟩

omit [Host] in
/-- What the return gives, in the contract's words. -/
theorem post_bytes {st : MachineState} (h : Post m st) : BytesAt st.data.dmem (reg m .rdi) (NativeRustcX64.bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) := fun i hi ↦ by
  simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  exact (h.2.2.2.1 i hi).trans (congrArg some ((F m).byte_src rfl _))

/-- **glibc's `memmove` meets `memmove`'s and `memcpy`'s contracts**, for each stack budget. -/
theorem memmove_avx2 {pre : List Directive} (hpre : IsEntry ["memmove", "memcpy"] pre) (hp : Placed (pre ++ code) k) (ht : Tuned rt) (S : Nat) : MemmoveSpec rt S ∧ MemcpySpec rt S := by
  obtain ⟨hp, hl, hrun⟩ := enter hpre hp
  constructor
  · rintro m ⟨⟨h1, h2, h3, h4, h5, h6⟩, hr⟩
    rw [hl "memmove" (by simp)]
    exact Eventually.mono (hrun (memmove_run hp (entry_of ht h1 h2 h3 h4 h5 h6 hr))) fun st p ↦
      ⟨p.1, p.2.1, ⟨⟨st.data.dmem, ⟨p.2.2.1, post_bytes p, p.2.2.2.2.1, p.2.2.2.2.2.1⟩, fun _ _ ↦ rfl⟩, p.2.2.2.2.2.1.2⟩, p.2.2.2.2.2.2.trans hr.1.2⟩
  · rintro m ⟨⟨-, h2, h3, h4, h5, -, h6⟩, h1, hr⟩
    rw [hl "memcpy" (by simp)]
    exact Eventually.mono (hrun (memmove_run hp (entry_of ht h1 h2 h3 h4 h5 h6 hr))) fun st p ↦
      ⟨p.1, p.2.1, ⟨⟨st.data.dmem, ⟨p.2.2.1, post_bytes p, p.2.2.2.2.1, p.2.2.2.2.2.1⟩, fun _ _ ↦ rfl⟩, p.2.2.2.2.2.1.2⟩, p.2.2.2.2.2.2.trans hr.1.2⟩

end

end ProverGlibc.Memmove
