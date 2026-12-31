module

public import ProverX64V3Clmul.Runtime.RealRun.Rt

/-!
# Checks of regions at a stop: apart, off the stack, none of the runtime's, off its GOT slots

Each check with the lemma that its `true` gives the premise, the runtime's memory being the chosen `Stop.σ` (`Rt.lean`):

- `disjointB` (`disjoint_of`): `TranscriptTier.Disjoint`, regions not wrapping and pairwise apart.
- `offStackRangeB` (`offStackRange_of`): `OffStack m S a n`.
- `notOwnedB` (`notOwned_of`): no byte of the `n` from `a` is `σ.own`.
- `gotApartB` (`gotApart_of`): `GotApart a n`.
- `regionsB` (`regions_of`): `Regions σ m S rs`.
- `regionsRoAtB` (`regionsRoAt_of`): `RegionsRo σ m S rs ts`, two regions of `ts` may share bytes.
- `rcAtB` (`rcAt_of`): `RcAt`, the round constants at their label.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (OffStack Regions RegionsRo InRegions)

@[expose] public section

/-- `TranscriptTier.Disjoint`. -/
def disjointB (rs : List (BitVec 64 × Nat)) : Bool :=
  rs.all (fun r ↦ noWrapB r.1 r.2) && decide (rs.Pairwise fun a b ↦ apartB a.1 a.2 b.1 b.2 = true)

/-- `OffStack` at the stop. -/
def offStackRangeB (s : Stop) (S : Nat) (a : BitVec 64) (n : Nat) : Bool :=
  noWrapB a n && apartB a n (s.reg .rsp - BitVec.ofNat 64 S) (S + 8)

/-- The `n` bytes from `a` are inside one of the regions. -/
def insideB (a : BitVec 64) (n : Nat) (rs : List (BitVec 64 × Nat)) : Bool :=
  rs.any fun b ↦ decide (b.1.toNat ≤ a.toNat ∧ a.toNat + n ≤ b.1.toNat + b.2 ∧ b.1.toNat + b.2 ≤ 2 ^ 64)

/-- No byte of the `n` from `a` is the chosen runtime's: they are off its regions, or inside a live block. -/
def notOwnedB (R : Rec) (s : Stop) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n < 2 ^ 64) && (regionsApartB [(a, n)] (s.ownRanges R) || insideB a n (s.liveBV.getD []))

/-- `GotApart a n`. -/
def gotApartB [Kraken.Labels] (a : BitVec 64) (n : Nat) : Bool := regionsApartB [(a, n)] runtimeGotRanges

/-- `Regions σ m S rs` at the stop, for the chosen `σ`. -/
def regionsB [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (rs : List (BitVec 64 × Nat)) : Bool :=
  rs.all (fun r ↦ offStackRangeB s S r.1 r.2 && notOwnedB R s r.1 r.2 && gotApartB r.1 r.2) &&
    decide (rs.Pairwise fun a b ↦ apartB a.1 a.2 b.1 b.2 = true)

/-- `RegionsRo σ m S rs ts` at the stop, for the chosen `σ`: nothing is asked of two regions of `ts`. -/
def regionsRoAtB [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (rs ts : List (BitVec 64 × Nat)) : Bool :=
  regionsB R s S rs && ts.all fun t ↦ regionsB R s S [t] && rs.all fun r ↦ apartB t.1 t.2 r.1 r.2

/-- `RcAt` at the stop. -/
def rcAtB [Kraken.Labels] (s : Stop) : Bool := bytesB s ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.Keccak.rcBytes

end

public section

theorem disjoint_of {rs : List (BitVec 64 × Nat)} (h : disjointB rs = true) : ProverAsm.Statement.TranscriptTier.Disjoint rs := by
  simp only [disjointB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun r hr ↦ noWrap_of (h.1 r hr), h.2.imp fun h ↦ apart_of h⟩

theorem offStackRange_of {s : Stop} {S : Nat} {a : BitVec 64} {n : Nat} (h : offStackRangeB s S a n = true) :
    OffStack s.data S a n := by
  simp only [offStackRangeB, Bool.and_eq_true] at h
  exact ⟨noWrap_of h.1, by rw [Stop.rsp_data]; exact apart_of h.2⟩

theorem inside_of {a : BitVec 64} {n : Nat} {rs : List (BitVec 64 × Nat)} (h : insideB a n rs = true) {p : BitVec 64} (hp : InRange a n p) :
    InRegions rs p := by
  simp only [insideB, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, h1, h2, h3⟩ := h
  have e := inRange_toNat (a := a) (n := n) (show _ ≤ _ by omega) hp
  refine ⟨b, hb, ?_⟩
  unfold InRange
  rw [BitVec.toNat_sub]
  have := p.isLt
  have := b.1.isLt
  omega

theorem notOwned_of {R : Rec} {s : Stop} {a : BitVec 64} {n : Nat} (h : notOwnedB R s a n = true) :
    ∀ i < n, ¬ (s.σ R).own (a + BitVec.ofNat 64 i) := by
  simp only [notOwnedB, Bool.and_eq_true, decide_eq_true_eq] at h
  intro i hi ho
  rw [Bool.or_eq_true] at h
  exact h.2.elim (fun h' ↦ regionsApart_of h' _ ⟨_, List.mem_singleton_self _, inRange_add h.1 hi⟩ ho.1) fun h' ↦ ho.2 (inside_of h' (inRange_add h.1 hi))

theorem gotApart_of [Kraken.Labels] {a : BitVec 64} {n : Nat} (h : gotApartB a n = true) : GotApart a n := by
  intro l hl i hi hin
  exact regionsApart_of h _ ⟨_, List.mem_singleton_self _, hin⟩
    ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩

theorem regions_of [Kraken.Labels] {R : Rec} {s : Stop} {S : Nat} {rs : List (BitVec 64 × Nat)}
    (h : regionsB R s S rs = true) : Regions (s.σ R) s.data S rs := by
  simp only [regionsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun r hr ↦ ?_, h.2.imp fun h ↦ apart_of h⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.1 r hr
  exact ⟨offStackRange_of h1, notOwned_of h2, gotApart_of h3⟩

theorem regionsRoAt_of [Kraken.Labels] {R : Rec} {s : Stop} {S : Nat} {rs ts : List (BitVec 64 × Nat)}
    (h : regionsRoAtB R s S rs ts = true) : RegionsRo (s.σ R) s.data S rs ts := by
  simp only [regionsRoAtB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨regions_of h.1, fun t ht ↦ (regions_of (h.2 t ht).1).1 t (List.mem_singleton_self _), fun t ht r hr ↦ apart_of ((h.2 t ht).2 r hr)⟩

theorem rcAt_of [Kraken.Labels] {s : Stop} (h : rcAtB s = true) : ProverAsm.Statement.TranscriptTier.RcAt s.data.dmem :=
  bytes_of h

end

end ProverX64V3Clmul.Runtime.RealRun
