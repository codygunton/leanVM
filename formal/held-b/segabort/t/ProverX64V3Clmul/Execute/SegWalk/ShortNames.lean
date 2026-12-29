module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverAsm.Runtime.ClaimOnce
public import ProverX64V3Clmul.Execute.SegWalk.Sites
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The names in the error texts are short

`ExecError::new` and `Stream::pop` print names. `format!` stops at a capacity overflow, which is a panic, when the text has more than `2 ^ 63` bytes. The
preconditions say only that a name has fewer than `2 ^ 63` bytes (`SitesAt`, `StreamNameIn`). So a run that may stop only at a failed allocation needs more:

- `Short E X`: the run accepts each allocation failure's entry (`AnyStop`), or no `2 ^ 59` consecutive bytes are all in `X` (`NoLong`). It is used for the bytes
  of the program's sites. It passes to a smaller set (`Short.mono`), as a step of the walk gives it.
- `NameLen d a v`: `v` is the length word of a stream's name, the streams' `Vec` at `a`. `NameFrom`: the length word at a stream is one of the entry's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt)

@[expose] public section

/-- The run may stop at each allocation failure's entry, also at a capacity overflow, as the program's own run. -/
def AnyStop [Kraken.Labels] (E : RunCfg) : Prop := ∀ st, ProverAsm.Statement.AtAllocFailure st → E.Stp st

/-- No `2 ^ 59` consecutive bytes are all in `X`. -/
def NoLong (X : BitVec 64 → Prop) : Prop := ∀ a n, NoWrap a n → (∀ i < n, X (a + BitVec.ofNat 64 i)) → n < 2 ^ 59

/-- A name among the bytes `X` is short, if the run needs it. -/
def Short [Kraken.Labels] (E : RunCfg) (X : BitVec 64 → Prop) : Prop := AnyStop E ∨ NoLong X

/-- `v` is the length word of a stream's name (at `8` of its 40 bytes), the streams' `Vec` at `a`. -/
def NameLen (d : DataMem) (a : BitVec 64) (v : Nat) : Prop :=
  ∃ (hs : VecHdr) (len i : Nat), VecHdrAt d a hs len ∧ i < len ∧ WordAt d (hs.ptr + BitVec.ofNat 64 (40 * i) + 8#64) 8 v

/-- The name's length word of the stream at `a` in `d` is one of the streams' at `a0` in `d0`. -/
def NameFrom (d0 : DataMem) (a0 : BitVec 64) (d : DataMem) (a : BitVec 64) : Prop := ∀ v, WordAt d (a + 8#64) 8 v → NameLen d0 a0 v

end

public section

theorem NoLong.mono {X Y : BitVec 64 → Prop} (h : NoLong X) (hs : ∀ q, Y q → X q) : NoLong Y := fun a n hn hY ↦ h a n hn fun i hi ↦ hs _ (hY i hi)

theorem Short.mono [Kraken.Labels] {E : RunCfg} {X Y : BitVec 64 → Prop} (h : Short E X) (hs : ∀ q, Y q → X q) : Short E Y := h.imp_right (·.mono hs)

/-- A run of bytes in `X` or in one more range. -/
theorem run_add {X : BitVec 64 → Prop} {N L : Nat} {b : BitVec 64} (hN : N ≤ 2 ^ 62) (hL : L ≤ 2 ^ 62)
    (h : ∀ a n, NoWrap a n → (∀ i < n, X (a + BitVec.ofNat 64 i)) → n < N) {a : BitVec 64} {n : Nat} (hw : NoWrap a n)
    (hX : ∀ i < n, X (a + BitVec.ofNat 64 i) ∨ InRange b L (a + BitVec.ofNat 64 i)) : n < 2 * N + L := by
  refine Classical.byContradiction fun hn ↦ ?_
  have hw' : a.toNat + n ≤ 2 ^ 64 := hw
  by_cases hall : ∀ i < N, X (a + BitVec.ofNat 64 i)
  · exact Nat.lt_irrefl _ (h a N (show a.toNat + N ≤ 2 ^ 64 by omega) hall)
  · simp only [Classical.not_forall] at hall
    obtain ⟨i0, hi0, hx⟩ := hall
    have ho : (a + BitVec.ofNat 64 i0 - b).toNat < L := (hX i0 (by omega)).resolve_left hx
    refine Nat.lt_irrefl _ (h (a + BitVec.ofNat 64 (i0 + L)) N ?_ fun j hj ↦ ?_)
    · show (a + BitVec.ofNat 64 (i0 + L)).toNat + N ≤ 2 ^ 64
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i0 + L < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (hX (i0 + L + j) (by omega)).resolve_right fun hr ↦ ?_
      have hr : (a + BitVec.ofNat 64 (i0 + L + j) - b).toNat < L := hr
      rw [show a + BitVec.ofNat 64 (i0 + L + j) - b = a + BitVec.ofNat 64 i0 - b + BitVec.ofNat 64 (L + j) by
        rw [Nat.add_assoc, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
        ac_rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L + j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at hr
      omega

/-- **The call's shared reads hold no long run**, as they are in live blocks but for the program's 216 bytes and the plan's 72. -/
theorem noLong_reads {rt : Runtime} (h : ShortRuns rt) {σ : RtState} {d : DataMem} (hi : rt.Inv σ d) (hl : LiveApart σ d) {R : BitVec 64 → Prop}
    (hR : ∃ a b : BitVec 64, ∀ q, R q → InWords σ.live q ∨ InRange a 216 q ∨ InRange b 72 q) : NoLong R := fun a n hw hX ↦ by
  obtain ⟨p, b, hR⟩ := hR
  have h1 : ∀ a n, NoWrap a n → (∀ i < n, InWords σ.live (a + BitVec.ofNat 64 i) ∨ InRange p 216 (a + BitVec.ofNat 64 i)) → n < 2 * 2 ^ 56 + 216 :=
    fun a n hw hX ↦ run_add (by decide) (by decide) (h σ d hi hl) hw hX
  exact Nat.lt_of_lt_of_le (run_add (X := fun q ↦ InWords σ.live q ∨ InRange p 216 q) (b := b) (L := 72) (by decide) (by decide) h1 hw fun i hi ↦
    (hR _ (hX i hi)).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.imp_left .inr) (by decide)

/-- The length word in a memory with the stream's first 16 bytes. -/
theorem name_word {d d' : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d (a + 8#64) 8 v)
    (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' (a + 8#64) 8 v :=
  h.of_agree fun j hj ↦ by
    rw [show a + 8#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 + j) by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact hag _ (by omega)

theorem NameFrom.keep {d0 d d' : DataMem} {a0 a : BitVec 64} (h : NameFrom d0 a0 d a)
    (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : NameFrom d0 a0 d' a :=
  fun v hv ↦ h v (name_word hv fun i hi ↦ (hag i hi).symm)

end

end ProverX64V3Clmul.Execute.SegWalk
