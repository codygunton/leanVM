module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverAsm.Runtime.ClaimOnce
public import ProverX64V3Clmul.Execute.SegWalk.Sites

/-!
# The names in the error texts are short

`ExecError::new` prints the names in the program's sites. `format!` stops at a capacity overflow, which is a panic, when the text has more than `2 ^ 63` bytes. The
precondition says only that a name has fewer than `2 ^ 63` bytes (`SitesAt`). So a run that may stop only at a failed allocation needs more:

- `Short E X`: the run accepts each allocation failure's entry (`AnyStop`), or no `2 ^ 59` consecutive bytes are all in `X` (`NoLong`). It is used for the bytes
  of the program's sites. It passes to a smaller set (`Short.mono`), as a step of the walk gives it;
- `NameFew d a`: the name of the stream at `a` has fewer than `2 ^ 59` bytes. The claims also read the g-power table, whose blocks have no such bound. So for the streams'
  names they carry this, not a bound on a set of reads.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The run may stop at each allocation failure's entry, also at a capacity overflow, as the program's own run. -/
def AnyStop [Kraken.Labels] (E : RunCfg) : Prop := ∀ st, ProverAsm.Statement.AtAllocFailure st → E.Stp st

/-- No `2 ^ 59` consecutive bytes are all in `X`. -/
def NoLong (X : BitVec 64 → Prop) : Prop := ∀ a n, NoWrap a n → (∀ i < n, X (a + BitVec.ofNat 64 i)) → n < 2 ^ 59

/-- A name among the bytes `X` is short, if the run needs it. -/
def Short [Kraken.Labels] (E : RunCfg) (X : BitVec 64 → Prop) : Prop := AnyStop E ∨ NoLong X

/-- The name of the stream at `a` is short: its length word is at `8`. -/
def NameFew (d : DataMem) (a : BitVec 64) : Prop := ∀ sl, WordAt d (a + 8#64) 8 sl → sl < 2 ^ 59

end

public section

theorem NoLong.mono {X Y : BitVec 64 → Prop} (h : NoLong X) (hs : ∀ q, Y q → X q) : NoLong Y := fun a n hn hY ↦ h a n hn fun i hi ↦ hs _ (hY i hi)

/-- **In memory that agrees on the stream's first 16 bytes.** -/
theorem NameFew.agree {d d' : DataMem} {a : BitVec 64} (h : NameFew d a) (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NameFew d' a := fun sl hw ↦ h sl (hw.of_agree fun i hi ↦ by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hag _ (by omega)).symm)

theorem Short.mono [Kraken.Labels] {E : RunCfg} {X Y : BitVec 64 → Prop} (h : Short E X) (hs : ∀ q, Y q → X q) : Short E Y := h.imp_right (·.mono hs)

end

end ProverX64V3Clmul.Execute.SegWalk
