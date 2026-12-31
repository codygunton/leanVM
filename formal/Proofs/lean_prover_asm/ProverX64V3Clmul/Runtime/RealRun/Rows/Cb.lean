module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.State
public import ProverX64V3Clmul.Runtime.RealRun.Rt
public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverX64V3Clmul.Field.Powers.Contract

/-!
# Checks that rows C1, C9 and C11 share

Each check has the lemma that its `true` gives the premise.

- `f192Of s a`: the three words at `a` as an `F192`; `eAtB`, `eqEsAtB` (`eAt_of`, `eqEsAt_of`): `EAt` and `EsAt` of the elements `eqEsOf s a n` that these words are.
- `wordAtG` (`wordAtG_of`): `KeccakF.WordAt`, a `BitVec 64` word (as the Keccak and witness statements have it).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64 ProverX64V3Clmul.Mle.EqEval

@[expose] public section

/-- The three little-endian words at `a`, as an `F192`. -/
def f192Of (s : Stop) (a : BitVec 64) : ProverAsm.FieldE.F192 :=
  ⟨BitVec.ofNat 64 (wordVal s a 8), BitVec.ofNat 64 (wordVal s (a + 8#64) 8), BitVec.ofNat 64 (wordVal s (a + 16#64) 8)⟩

/-- `EAt` of the element that the words at `a` are: the three words are mapped, and hold their values. -/
def eAtB (s : Stop) (a : BitVec 64) : Bool :=
  wordAtB s a 8 (f192Of s a).c0.toNat && wordAtB s (a + 8#64) 8 (f192Of s a).c1.toNat &&
    wordAtB s (a + 16#64) 8 (f192Of s a).c2.toNat

/-- The `n` elements at `a`, 24 bytes each. -/
def eqEsOf (s : Stop) (a : BitVec 64) (n : Nat) : List LeanVM.Parameters.E :=
  (List.range n).map fun i ↦ (f192Of s (a + BitVec.ofNat 64 (24 * i))).toE

/-- `EsAt` of the `n` elements at `a`. -/
def eqEsAtB (s : Stop) (a : BitVec 64) (n : Nat) : Bool := allBelow (fun i ↦ eAtB s (a + BitVec.ofNat 64 (24 * i))) n

/-- `KeccakF.WordAt` at the stop: the 8 bytes of `w` at `a`. -/
def wordAtG (s : Stop) (a w : BitVec 64) : Bool := bytesB s a ((List.range 8).map (Sym.byteOf w))

/-- A check that needs the record: the chosen runtime state `Stop.σ R s` is read from it. -/
def atRec (id name : String) (f : Rec → Host → Stop → Bool) (values : Stop → String) (ghosts : Rec → Stop → String := fun _ _ ↦ "") : Premise :=
  { name, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ (verdictOf (f c.rcd h s) (values s), ghosts c.rcd s) }

/-- No byte of the `n` from `a` is the chosen runtime's (`Stop.σ`'s `own`). -/
def offRuntimeB (R : Rec) (s : Stop) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n < 2 ^ 64) && regionsApartB [(a, n)] (s.ownRanges R)

/-- `GotApart a n` at the stop. -/
def gotApartC [Kraken.Labels] (a : BitVec 64) (n : Nat) : Bool := regionsApartB [(a, n)] runtimeGotRanges

/-- The symbol that a pinned function's code starts with. -/
def symOfCode (F : List Directive) : String :=
  match F.head? with
  | some (.label l) => l
  | _ => ""

end

public section

theorem offRuntime_of {R : Rec} {s : Stop} {a : BitVec 64} {n : Nat} (h : offRuntimeB R s a n = true) :
    ∀ i < n, ¬ (s.σ R).own (a + BitVec.ofNat 64 i) := by
  simp only [offRuntimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  intro i hi ho
  exact regionsApart_of h.2 _ ⟨_, List.mem_singleton_self _, inRange_add h.1 hi⟩ ho.1

theorem gotApartC_of [Kraken.Labels] {a : BitVec 64} {n : Nat} (h : gotApartC a n = true) : GotApart a n := by
  intro l hl i hi hin
  exact regionsApart_of h _ ⟨_, List.mem_singleton_self _, hin⟩
    ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩

theorem wordAtG_of {s : Stop} {a w : BitVec 64} (h : wordAtG s a w = true) : KeccakF.WordAt s.data.dmem a w := bytes_of h

theorem eAt_of {s : Stop} {a : BitVec 64} (h : eAtB s a = true) : EAt s.data.dmem a (f192Of s a).toE := by
  simp only [eAtB, Bool.and_eq_true] at h
  have e : ProverAsm.Mle.F192.ofE (f192Of s a).toE = f192Of s a := rfl
  rw [EAt, e]
  exact ⟨wordAt_of h.1.1, wordAt_of h.1.2, wordAt_of h.2⟩

theorem eqEsAt_of {s : Stop} {a : BitVec 64} {n : Nat} (h : eqEsAtB s a n = true) : EsAt s.data.dmem a (eqEsOf s a n) := by
  intro i hi
  have hn : i < n := by simpa [eqEsOf] using hi
  have := eAt_of (allBelow_iff.mp h i hn)
  simpa [eqEsOf] using this

theorem eqEsOf_length (s : Stop) (a : BitVec 64) (n : Nat) : (eqEsOf s a n).length = n := by simp [eqEsOf]

end

end ProverX64V3Clmul.Runtime.RealRun
