module

public import ProverAsm.Contract.Sort.Specs
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Bus.X64.Sort.Stop
public import ProverAsm.Runtime.BarFix

/-!
# A sort leaves the hole alone

A sort's contract (`SortPost`) lets the callee change every byte that was no data memory. A caller that must keep the
runtime's hole unmapped
(`HoleKept`) needs more. `IpnsortHoleSpec` is the contract with it, and `ipnsort_hole` gives it from the contract for
EVERY runtime, as the sort's own
proof has it (`Bus.X64.Sort.IpnP.ipnsort_spec` is for each `rt`): read the contract at the runtime that also owns the
unmapped bytes of the hole and
whose invariant says that they are unmapped (`holeRt`). `sort_holeX`
is the step for any sort, `sort_hole` (`SortHoleSpec`) and `blocks_hole` (`BlocksHoleSpec`) for those without a stop.
-/

namespace ProverAsm.Contract.Sort

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **`ipnsort<(usize, Placement)>`'s contract with the hole left alone.** -/
def IpnsortHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! ipnsortLabel) (SortPre rt S σ TripleAt 24 21 xs)
    (fun m m' => SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs m m' ∧ HoleKept m m')

section
variable (U : BitVec 64 → Prop)

/-- `σ` that also owns `U`. -/
def withU (σ : RtState) : RtState := { σ with own := fun p => σ.own p ∨ U p }

/-- `σ'` less the bytes of `U` that `σ` does not own. -/
def lessU (σ σ' : RtState) : RtState := { σ' with own := fun p => σ'.own p ∧ (U p → σ.own p) }

theorem lessU_withU (σ : RtState) : lessU U σ (withU U σ) = σ := by
  unfold lessU withU
  cases σ
  simp only [RtState.mk.injEq, and_self, and_true]
  funext p
  exact propext ⟨fun h => h.1.elim id h.2, fun h => ⟨.inl h, fun _ => h⟩⟩

/-- **The runtime that also owns `U`**, bytes that are no data memory: its invariant is `rt`'s for the state less `U`,
and that `U` is its own and
unmapped. -/
def holeRt (rt : Runtime) (σ : RtState) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ' d := rt.Inv (lessU U σ σ') d ∧ ∀ p, U p → σ'.own p ∧ d.get? p = none
  inv_frame σ' d d' h hs := ⟨rt.inv_frame _ _ _ h.1 fun p hp => hs p hp.1, fun p hp => ⟨(h.2 p hp).1,
      (hs p (h.2 p hp).1).trans (h.2 p hp).2⟩⟩
  inv_rec σ' d h i hi ht := by
    obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec _ _ h.1 i hi ht
    exact ⟨fun q hq => (h1 q hq).1, v, h2, h3, fun hv => ⟨fun q hq => ((h4 hv).1 q hq).1, (h4 hv).2⟩⟩
  inv_tls σ1 σ2 d h1 h2 := rt.inv_tls (lessU U σ σ1) (lessU U σ σ2) d h1.1 h2.1

end

/-- The unmapped bytes of the hole. -/
def holeOf (m : MachineData) (p : BitVec 64) : Prop := InHole p ∧ m.dmem.get? p = none

/-- **A sort leaves the hole alone**, from its contract for each runtime, a run ending at its return or at `Stp`. `X` is
what the sort asks beside `SortPre`, and it holds too when the runtime also owns the unmapped bytes of the hole. -/
theorem sort_holeX [Host] {Stp : MachineState → Prop} {α : Type} {l : Label} {S sz n0 : Nat}
    {At : DataMem → BitVec 64 → α → Prop} {Sorted : List α → Prop} {xs : List α}
    (hmap : ProverAsm.Bus.X64.Sort.ElemMapped At sz) {X : RtState → MachineData → Prop}
    (hX : ∀ σ m, X σ m → X (withU (holeOf m) σ) m)
    (rt : Runtime) (h : ∀ U σ0 σ, ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! l)
      (fun m => SortPre (holeRt U rt σ0) S σ At sz n0 xs m ∧ X σ m) (SortPost (holeRt U rt σ0) S σ At sz Sorted xs))
    (σ : RtState) :
    ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! l) (fun m => SortPre rt S σ At sz n0 xs m ∧ X σ m)
      (fun m m' => SortPost rt S σ At sz Sorted xs m m' ∧ HoleKept m m') := by
  intro m ⟨hpre, hx⟩
  let U : BitVec 64 → Prop := holeOf m
  have hU : ∀ p, U p → (m.dmem.get? p).isSome → False := fun p hp hs => by rw [hp.2] at hs; cases hs
  have own : ∀ {p}, (m.dmem.get? p).isSome → ¬ σ.own p → ¬ (withU U σ).own p :=
      fun hs hn ho => ho.elim hn fun hp => hU _ hp hs
  obtain ⟨⟨hstk, hinv, hla, hscr, hgot, hgs⟩, hel, hlen, h21, hw1, hw2, hreg, hdf, hal⟩ := hpre
  have hmapd := ProverAsm.Bus.X64.Sort.ElemsAt.mapped hmap hel
  have hpre' : SortPre (holeRt U rt σ) S (withU U σ) At sz n0 xs m := by
    refine ⟨⟨hstk, ⟨by rw [lessU_withU]; exact hinv, fun p hp => ⟨.inr hp, hp.2⟩⟩, ⟨fun b hb i hi => own
        ((hla.2.2 b hb).1 i hi) (hla.1 b hb i hi), hla.2⟩,
      fun p hp => own (BarFix.mapped hstk.2.2 hp) (hscr p hp), ⟨fun l hl => ⟨(hgot.1 l hl).1, (hgot.1 l hl).2.1,
          fun i hi =>
        own ((hgot.1 l hl).1.1 i hi) ((hgot.1 l hl).2.2 i hi)⟩, hgot.2⟩, hgs⟩, hel, hlen, h21, hw1, hw2,
            ⟨fun r hr => ?_, hreg.2⟩, hdf, hal⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨(hreg.1 _ hr).1, fun i hi => own (hmapd i hi) ((hreg.1 _ hr).2.1 i hi), (hreg.1 _ hr).2.2⟩
  refine (h U σ (withU U σ) m ⟨hpre', hX σ m hx⟩).mono fun st hst => hst.imp_left fun ⟨h1, h2, σ', ys, hpost,
      hlive, hno, hrest⟩ =>
    ⟨h1, h2, ⟨lessU U σ σ', ys, ?_, hlive, fun p hp ho => hno p hp ho.1, hrest⟩, fun p hp hn => ?_⟩
  · obtain ⟨hsv, hinv', hla', hs, hown, hgot', hthr⟩ := hpost
    refine ⟨⟨hsv.1, fun p hp hs => hsv.2 p (fun ho => ho.elim (fun ho => own hs (fun h => hp (.inl h)) ho) id) hs⟩,
        hinv'.1,
      ⟨fun b hb i hi ho => hla'.1 b hb i hi ho.1, hla'.2⟩, hs.mono fun p hp => ?_, fun p hp => ?_,
      ⟨fun l hl => ⟨(hgot'.1 l hl).1, (hgot'.1 l hl).2.1, fun i hi ho => (hgot'.1 l hl).2.2 i hi ho.1⟩, hgot'.2⟩, hthr⟩
    · rcases hp with (hp | hp) | hp
      · exact .inl hp
      · exact .inr (.inr (.inr (by rw [hp.2]; rfl)))
      · exact .inr hp
    · rcases hown p hp.1 with (ho | ho) | ho
      · exact .inl ho
      · exact .inl (hp.2 ho)
      · exact .inr ho
  · rw [(hpost.2.1.2 p ⟨hp, Option.isNone_iff_eq_none.mp hn⟩).2]
    rfl

/-- **A sort returns with its slice sorted and leaves the hole alone.** -/
def SortHoleSpec [Host] {α : Type} (l : Label) (rt : Runtime) (S : Nat) (At : DataMem → BitVec 64 → α → Prop)
    (sz n0 : Nat) (Sorted : List α → Prop) : Prop :=
  ∀ σ xs, Spec (Kraken.label! l) (SortPre rt S σ At sz n0 xs) fun m m' =>
    SortPost rt S σ At sz Sorted xs m m' ∧ HoleKept m m'

/-- **A stable sort of `n0` to `n1` pointers to `LeafBlock`s, by their `offset`s, returns and leaves the hole
alone.** -/
def BlocksHoleSpec [Host] (l : Label) (rt : Runtime) (S n0 n1 : Nat) : Prop :=
  ∀ σ ps key, Spec (Kraken.label! l)
    (fun m => SortPre rt S σ UsizeAt 8 n0 ps m ∧ ps.length ≤ n1 ∧ OffsetsAt σ S m (reg m .rdi) ps key) fun m m' =>
      SortPost rt S σ UsizeAt 8 (· = ProverAsm.Model.Sort.stableSort key ps) ps m m' ∧ HoleKept m m'

/-- **A sort leaves the hole alone**, from its contract for each runtime, a run ending at its return or at `Stp`. -/
theorem sort_holeS [Host] {Stp : MachineState → Prop} {α : Type} {l : Label} {S sz n0 : Nat}
    {At : DataMem → BitVec 64 → α → Prop} {Sorted : List α → Prop} (hmap : ProverAsm.Bus.X64.Sort.ElemMapped At sz)
    (rt : Runtime) (h : ∀ U σ0, ProverAsm.Bus.X64.Sort.SortS Stp l (holeRt U rt σ0) S At sz n0 Sorted) (σ : RtState)
    (xs : List α) :
    ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! l) (SortPre rt S σ At sz n0 xs)
      (fun m m' => SortPost rt S σ At sz Sorted xs m m' ∧ HoleKept m m') := fun m hm =>
  sort_holeX hmap (X := fun _ _ => True) (fun _ _ h => h) rt (fun U σ0 σ m hm => h U σ0 σ xs m hm.1) σ m ⟨hm, trivial⟩

/-- **A sort without a stop leaves the hole alone.** -/
theorem sort_hole [Host] {α : Type} {l : Label} {S sz n0 : Nat} {At : DataMem → BitVec 64 → α → Prop}
    {Sorted : List α → Prop} (hmap : ProverAsm.Bus.X64.Sort.ElemMapped At sz)
    (rt : Runtime) (h : ∀ U σ0, ProverAsm.Bus.X64.Sort.SortS ProverAsm.Bus.X64.Sort.NoStop l (holeRt U rt σ0) S At sz n0 Sorted) :
    SortHoleSpec l rt S At sz n0 Sorted := fun σ xs => (sort_holeS hmap rt h σ xs).spec

/-- **`memcpy`'s contract for the runtime that also owns the hole**: its fixed bytes are at least `rt`'s. -/
theorem memcpy_holeRt [Host] {rt : Runtime} {Sc : Nat} (h : MemcpySpec rt Sc) (U : BitVec 64 → Prop) (σ0 : RtState) :
    MemcpySpec (holeRt U rt σ0) Sc := fun m ⟨h1, h2, h3⟩ =>
  h m ⟨h1, h2, h3.1, fun p b hp => h3.2 p b fun σ d hi =>
    ⟨(hp (lessU U σ0 σ) d hi.1).1.1, (hp (lessU U σ0 σ) d hi.1).2⟩⟩

/-- The blocks' `offset`s are data memory, so they stay off what the runtime owns. -/
theorem offsetsAt_withU [Kraken.Labels] {S : Nat} {ps : List Nat} {key : Nat → Nat} (σ : RtState) (m : MachineData)
    (hv : Mapped m.dmem (reg m .rdi) (8 * ps.length)) (h : OffsetsAt σ S m (reg m .rdi) ps key) :
    OffsetsAt (withU (holeOf m) σ) S m (reg m .rdi) ps key := by
  refine ⟨h.1, fun p hp => ⟨(h.2 p hp).1, fun r hr => ⟨((h.2 p hp).2.1 r hr).1, fun i hi ho => ?_,
    ((h.2 p hp).2.1 r hr).2.2⟩, (h.2 p hp).2.2⟩⟩
  rcases ho with ho | ho
  · exact ((h.2 p hp).2.1 r hr).2.1 i hi ho
  · have hs : (m.dmem.get? (off r.1 i)).isSome := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hv i hi
      · exact ProverAsm.Bus.X64.Sort.usizeAt_mapped _ _ _ (h.2 p hp).1 i hi
    rw [ho.2] at hs
    cases hs

/-- **A stable sort of pointers to blocks leaves the hole alone**, from its contract without a stop for each runtime. -/
theorem blocks_hole [Host] {l : Label} {S n0 n1 : Nat}
    (rt : Runtime) (h : ∀ U σ0 σ ps key, ps.length ≤ n1 → ProverAsm.Bus.X64.Sort.SpecS ProverAsm.Bus.X64.Sort.NoStop
      (Kraken.label! l) (fun m => SortPre (holeRt U rt σ0) S σ UsizeAt 8 n0 ps m ∧ OffsetsAt σ S m (reg m .rdi) ps key)
      (SortPost (holeRt U rt σ0) S σ UsizeAt 8 (· = ProverAsm.Model.Sort.stableSort key ps) ps)) :
    BlocksHoleSpec l rt S n0 n1 := fun σ ps key =>
  ProverAsm.Bus.X64.Sort.SpecS.spec fun m hm =>
    sort_holeX ProverAsm.Bus.X64.Sort.usizeAt_mapped
      (X := fun σ m => Mapped m.dmem (reg m .rdi) (8 * ps.length) ∧ OffsetsAt σ S m (reg m .rdi) ps key)
      (fun σ m hx => ⟨hx.1, offsetsAt_withU σ m hx.1 hx.2⟩)
      rt (fun U σ0 σ m hm' => h U σ0 σ ps key hm.2.1 m ⟨hm'.1, hm'.2.2⟩) σ m
      ⟨hm.1, ProverAsm.Bus.X64.Sort.ElemsAt.mapped ProverAsm.Bus.X64.Sort.usizeAt_mapped hm.1.2.1, hm.2.2⟩

/-- **`ipnsort` leaves the hole alone**, from its contract for each runtime, a run ending at its return or at `Stp`.
-/
theorem ipnsort_holeS [Host] {Stp : MachineState → Prop} {S : Nat}
    (h : ∀ rt, ProverAsm.Bus.X64.Sort.IpnsortS Stp rt S) (rt : Runtime) (σ : RtState) (xs : List (Nat × Nat × Nat)) :
    ProverAsm.Bus.X64.Sort.SpecS Stp (Kraken.label! ipnsortLabel) (SortPre rt S σ TripleAt 24 21 xs) (fun m m' =>
      SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs m m' ∧ HoleKept m m') :=
  sort_holeS ProverAsm.Bus.X64.Sort.tripleAt_mapped rt (fun _ _ => h _) σ xs

/-- **`ipnsort` leaves the hole alone**, from its contract for each runtime. -/
theorem ipnsort_hole [Host] {S : Nat} (h : ∀ rt, IpnsortSpec rt S) (rt : Runtime) : IpnsortHoleSpec rt S :=
  ipnsort_holeS h rt

end

#guard_axioms ipnsort_hole
#guard_axioms sort_hole
#guard_axioms blocks_hole

end ProverAsm.Contract.Sort
