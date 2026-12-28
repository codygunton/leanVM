module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2

/-!
# The edges of the claim closures' cuts

The cuts keep facts about addresses (`aliases`, `bounds`) from one to the next. `keepB` checks which of them a leaf keeps, so an edge (`edgeR`) asks
only for the new ones.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `A` has the alias `q`, and `σ` keeps it. -/
def keepA (σ : List (Nat × Sym)) (A B : Cut2) (q : Sym × Nat × Int) : Bool :=
  decide (A.aliases.lookup q.1 = some q.2) && decide (tsub σ [] A.toCut B.toCut q.1 = some q.1) &&
    decide (rmap σ [] A.toCut B.toCut q.2.1 = some q.2.1)

/-- `A` has every bound of `B`, and `σ` keeps it. -/
def keepB (σ : List (Nat × Sym)) (A B : Cut2) : Bool :=
  B.bounds.all fun q ↦ decide (q ∈ A.bounds) && decide (tsub σ [] A.toCut B.toCut q.1 = some q.1)

/-- **The check of an edge** with `p` common regions, the leaf's writes in `lim`; those of them in `lim'` are not the outer memory's. The aliases of
`B` that `A` does not have are `new`. -/
def edgeC (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (lim lim' : List (Nat × Nat × Nat)) (new : List (Sym × Nat × Int)) : Bool :=
  edgeOkF 18 σ A B p S lim && (A.dirty ++ lim').all (covered σ [] A B) && keepB σ A B &&
    B.aliases.all fun q ↦ keepA σ A B q || decide (q ∈ new)

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- No heap part. -/
@[expose] def noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

theorem base_keep {σ : List (Nat × Sym)} {d d' : MachineData} {r : Nat} (h : rmap σ [] A.toCut B.toCut r = some r) :
    (B.envAt k (gOf σ (A.envAt k g d)) d').base r = (A.envAt k g d).base r := by
  have hv : GOk σ [] (A.envAt k g d) (gOf σ (A.envAt k g d)) := fun _ _ ↦ rfl
  obtain ⟨b, nB, nA, h1, h2⟩ := rmap_spec hv h
  rw [Env.base_eq (env := A.envAt k g d) h2]
  exact Env.base_eq (env := B.envAt k (gOf σ (A.envAt k g d)) d') h1

/-- **An edge**: a leaf at `A` with the state `S`, at `B`'s directive. -/
theorem edgeR (hA : At2 k m0 fsz Out noH A P g st) (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim lim' : List (Nat × Nat × Nat)} {new : List (Sym × Nat × Int)} (hok : edgeC σ A B p S lim lim' new = true)
    (hl : ∀ a, InLim (A.envAt k g st.data) lim a → InLim (A.envAt k g st.data) lim' a ∨ Out a)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ new, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out noH B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ ↦ rfl
  unfold edgeC keepB at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have ev : ∀ {e : Sym}, tsub σ [] A.toCut B.toCut e = some e →
      e.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = e.eval (A.envAt k g st.data) := fun h ↦ tsub_eval hv h
  refine hA.nextFO hm hpc h1 hfr (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun a ha ↦ ?_) hP
  · rcases Bool.or_eq_true_iff.mp (h4 q hq) with h | h
    · unfold keepA at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ev h.1.2, base_keep h.2]
      exact hA.m.aliases _ _ _ h.1.1
    · exact hal q (of_decide_eq_true h)
  · rw [ev (h3 q hq).2]
    exact hA.m.bounds _ _ (h3 q hq).1
  · rcases ha with ha | ha
    · rcases inLim_append.mp ha with ha | ha
      · exact .inl (covered_all hv (List.all_eq_true.mpr h2) (inLim_append.mpr (.inl ha)))
      · rcases hl a ha with ha | ha
        · exact .inl (covered_all hv (List.all_eq_true.mpr h2) (inLim_append.mpr (.inr ha)))
        · exact .inr (.inr (.inl ha))
    · exact ha.elim

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
