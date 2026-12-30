module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverAsm.Runtime.ClaimOnce
public import ProverX64V3Clmul.Execute.SegWalk.Sites

/-!
# The names in the error texts are short

`ExecError::new` prints the names in the program's sites. `format!` stops at a capacity overflow, which is a panic, when the text has more than `2 ^ 63` bytes. The
precondition says only that a name has fewer than `2 ^ 63` bytes (`SitesAt`). So a run that may stop only at a failed allocation needs more:

- `Short E X`: the run accepts each allocation failure's entry (`AnyStop`), or no `2 ^ 59` consecutive bytes are all in `X` (`NoLong`). It is used for the bytes
  of the program's sites. It passes to a smaller set (`Short.mono`), as a step of the walk gives it.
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

end

public section

theorem NoLong.mono {X Y : BitVec 64 → Prop} (h : NoLong X) (hs : ∀ q, Y q → X q) : NoLong Y := fun a n hn hY ↦ h a n hn fun i hi ↦ hs _ (hY i hi)

theorem Short.mono [Kraken.Labels] {E : RunCfg} {X Y : BitVec 64 → Prop} (h : Short E X) (hs : ∀ q, Y q → X q) : Short E Y := h.imp_right (·.mono hs)

end

end ProverX64V3Clmul.Execute.SegWalk
