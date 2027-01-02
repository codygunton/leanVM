module

public import ProverAsm.Bus.X64.Balance.ShapeKit
public import ProverAsm.Bus.X64.Balance.Stops
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Bus.X64.Balance.SamplesCall
public import ProverAsm.Bus.X64.Balance.Malloc

/-!
# `leaf::prove_balance`: `check_bus_shape`'s widest

The widest so far (`Wide`): each block a loop has read is no wider than one of the cut's maxima (`jOf`). An edge
that `maxOk` checks carries it (`wide_step`): the maxima of the cut it leaves, and the counts it reads, are leaves of
the next cut's maxima, so no larger (`maxLeaves_le`). At 429 RSI (ghost 138) bounds every block (`E429`), and
`widest <= 16` passing, every block has at most 16 coordinates (`ShQ`), at `c432` (`step429`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Statement.Bus (balanceRodata wordsLE)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- Block `i` of side `l`'s coordinate count (`0` past the side). -/
def cntOf (a : BalanceArgs) (l i : Nat) : Nat := ((sideBs a l)[i]?.map (·.coords.length)).getD 0

/-- **The widest so far**: each push block below `p0` and each pull block below `p1` no wider than one of the
ghosts `J`, none of these above 16, and R9 (ghost 78) `40 n` of the push side. -/
def Wide (a : BalanceArgs) (J : List Nat) (p0 p1 : Nat) (g : Nat → BitVec 64) : Prop :=
  (∀ l i, (l = 0 ∧ i < p0 ∨ l = 1 ∧ i < p1) → ∃ j ∈ J, cntOf a l i ≤ (g j).toNat) ∧ (∀ j ∈ J, (g j).toNat ≤ 16) ∧
    g 78 = BitVec.ofNat 64 (40 * (sideBs a 0).length)

/-- **Each block of a side has at most 16 coordinates.** -/
theorem coords_le {a : BalanceArgs} (h : LayoutBounded a.L) {l : Nat} (hl : l < 2) : ∀ b ∈ sideBs a l, b.coords.length ≤ 16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := h
  have h16 : ∀ b ∈ a.L.push ++ a.L.pull ++ a.L.count, (ProverAsm.Model.Bus.Balance.tableBlock b).coords.length ≤ 16 := fun b hb => by
    simpa [ProverAsm.Model.Bus.Balance.tableBlock, LeanVM.Protocol.Verifier.busBits] using h b hb
  have hbc : ∀ lb c, (ProverAsm.Model.Bus.Balance.bytecodeBlock lb c).coords.length ≤ 16 := fun lb c => by
    simp [ProverAsm.Model.Bus.Balance.bytecodeBlock, ProverAsm.Model.Bus.Balance.Block.full, LeanVM.Protocol.Verifier.busBits]
  intro b hb
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
  all_goals
    simp only [sideBs, sidesOf, List.mem_append, List.mem_map, ProverAsm.Model.Bus.Balance.frameworkPush,
      ProverAsm.Model.Bus.Balance.frameworkPull, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl | rfl) | ⟨b, hb, rfl⟩
    · simp [ProverAsm.Model.Bus.Balance.Block.full]
    · simp [ProverAsm.Model.Bus.Balance.Block.full]
    · exact hbc _ _
    · exact h16 b (by simp [hb])

/-- **The shapes `check_bus_shape` asserts**: the layouts' (`ShapeQ`), and every push and pull block has at most 16
coordinates; and R9 (ghost 78), which the code stores after this, is `40 n` of the push side. -/
def ShQ (a : BalanceArgs) (g : Nat → BitVec 64) : Prop :=
  ShapeQ g ∧ (∀ l < 2, ∀ b ∈ sideBs a l, b.coords.length ≤ 16) ∧ g 78 = BitVec.ofNat 64 (40 * (sideBs a 0).length)

theorem ShQ.congr {a : BalanceArgs} {g g' : Nat → BitVec 64} (he : ∀ i < 79, g' i = g i) (h : ShQ a g) :
    ShQ a g' :=
  ⟨h.1.congr fun i hi => he i (by omega), h.2.1, (he 78 (by decide)).trans h.2.2⟩

/-- What `maxOk` checks. -/
theorem maxOk_spec {A B : Cut2} {σ : List (Nat × Sym)} {os : List Nat} (h : maxOk A B σ os = true)
    (hB : (jOf B.i).isEmpty = false) :
    (∀ j ∈ jOf A.i, ∃ j' ∈ jOf B.i, Sym.var j ∈ maxLeaves (flOf A.i) 16 (sv σ j')) ∧
      (∀ o ∈ os, ∃ j' ∈ jOf B.i, Sym.load 9 o 8 ∈ maxLeaves (flOf A.i) 16 (sv σ j')) ∧
      (∀ j' ∈ jOf B.i, (∀ l ∈ maxLeaves (flOf A.i) 16 (sv σ j'), leafLe A os l = true)) ∧ sv σ 78 = .var 78 := by
  unfold maxOk at h
  simp only [hB, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

section
variable [Kraken.Labels] {a : BalanceArgs}

/-- A max tree has the value of one of its leaves. -/
theorem maxLeaves_one {bl : Bool} {env : Env} : ∀ n s, ∃ l ∈ maxLeaves bl n s, s.eval env = l.eval env
  | 0, s => ⟨s, List.mem_singleton_self _, rfl⟩
  | n + 1, s => by
    cases s
    case ite c a b =>
      simp only [maxLeaves]
      split
      · obtain ⟨la, ha, ea⟩ := maxLeaves_one (bl := bl) (env := env) n a
        obtain ⟨lb, hb, eb⟩ := maxLeaves_one (bl := bl) (env := env) n b
        by_cases hc : c.eval env = true
        · exact ⟨la, List.mem_append_left _ ha, by simp only [Sym.eval, hc, ite_true]; exact ea⟩
        · exact ⟨lb, List.mem_append_right _ hb, by simp only [Sym.eval, hc]; exact eb⟩
      · exact ⟨_, List.mem_singleton_self _, rfl⟩
    all_goals exact ⟨_, by simp only [maxLeaves]; exact List.mem_singleton_self _, rfl⟩

/-- **An edge carries the widest**: `A`'s maxima, and the counts at `os` of region 9, are leaves of `B`'s. -/
theorem wide_step {A B : Cut2} {σ : List (Nat × Sym)} {os : List Nat} {env : Env} {p0 p1 q0 q1 : Nat}
    (h : maxOk A B σ os = true) (hB : (jOf B.i).isEmpty = false)
    (hfl : flOf A.i = true → ∀ t ∈ flipT, t.eval env = BitVec.ofNat 64 (2 ^ 63))
    (hW : Wide a (jOf A.i) p0 p1 env.vars)
    (hnew : ∀ l i, (l = 0 ∧ i < q0 ∨ l = 1 ∧ i < q1) →
      (l = 0 ∧ i < p0 ∨ l = 1 ∧ i < p1) ∨ ∃ o ∈ os, cntOf a l i ≤ ((Sym.load 9 o 8).eval env).toNat)
    (h16 : ∀ o ∈ os, ((Sym.load 9 o 8).eval env).toNat ≤ 16) :
    Wide a (jOf B.i) q0 q1 (gOf σ env) := by
  obtain ⟨hc, hn, ht, h78⟩ := maxOk_spec h hB
  refine ⟨fun l i hi => ?_, fun j' hj' => ?_, (congrArg (Sym.eval env) h78).trans hW.2.2⟩
  swap
  · obtain ⟨t, hm, he⟩ := maxLeaves_one (bl := flOf A.i) (env := env) 16 (sv σ j')
    have hl := ht j' hj' t hm
    show ((sv σ j').eval env).toNat ≤ 16
    rw [he]
    unfold leafLe at hl
    split at hl
    · exact hW.2.1 _ (List.contains_iff_mem.mp hl)
    · exact h16 _ (List.contains_iff_mem.mp hl)
    · rename_i n
      have hn := Nat.le_of_ble_eq_true hl
      show (BitVec.ofNat 64 n).toNat ≤ 16
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hn
    · cases hl
  rcases hnew l i hi with hold | ⟨o, ho, hle⟩
  · obtain ⟨j, hj, hle⟩ := hW.1 l i hold
    obtain ⟨j', hj', hm⟩ := hc j hj
    exact ⟨j', hj', Nat.le_trans hle (maxLeaves_le hfl 16 _ _ hm)⟩
  · obtain ⟨j', hj', hm⟩ := hn o ho
    exact ⟨j', hj', Nat.le_trans hle (maxLeaves_le hfl 16 _ _ hm)⟩

omit [Kraken.Labels] in
/-- **Every block has at most 16 coordinates**, when RSI bounds every block and is below 17. -/
theorem wide_all {g : Nat → BitVec 64} (hW : Wide a [138] (sideBs a 0).length (sideBs a 1).length g)
    (h17 : (g 138).toNat < 17) : ∀ l < 2, ∀ b ∈ sideBs a l, b.coords.length ≤ 16 := by
  intro l hl b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hc : cntOf a l i = (sideBs a l)[i].coords.length := by
    unfold cntOf; rw [List.getElem?_eq_getElem hi]; rfl
  have hl' : l = 0 ∧ i < (sideBs a 0).length ∨ l = 1 ∧ i < (sideBs a 1).length := by
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    exacts [.inl ⟨rfl, hi⟩, .inr ⟨rfl, hi⟩]
  obtain ⟨j, hj, hle⟩ := hW.1 l i hl'
  rw [List.mem_singleton] at hj
  subst hj
  omega

end

/-! ## The walks' leaves, one by one -/

theorem walkSh_nil {A : Cut2} : walkSh A [] [] = true := rfl

theorem walkSh_some {A B : Cut2} {p : Nat} {gs : List (Nat × Sym)} {os : List Nat}
    {es : List (Option (Cut2 × Nat × List (Nat × Sym) × List Nat))} {lf : Leaf} {lv : List Leaf}
    (h : walkSh A (some (B, p, gs, os) :: es) (lf :: lv) = true) :
    edgeSh A B p gs os lf = true ∧ walkSh A es lv = true := by
  unfold walkSh at h ⊢
  simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
    beq_iff_eq] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2⟩

theorem walkSh_none {A : Cut2} {es : List (Option (Cut2 × Nat × List (Nat × Sym) × List Nat))} {lf : Leaf}
    {lv : List Leaf} (h : walkSh A (none :: es) (lf :: lv) = true) :
    leafOk A .stop lf = true ∧ walkSh A es lv = true := by
  unfold walkSh at h ⊢
  simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
    beq_iff_eq] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2⟩

theorem edgeSh_max {A B : Cut2} {p : Nat} {gs : List (Nat × Sym)} {os : List Nat} {lf : Leaf}
    (hok : edgeSh A B p gs os lf = true) : maxOk A B (sigmaOf A B lf.S) os = true := by
  unfold edgeSh at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.2

theorem edgeSh_lab {A B : Cut2} {p : Nat} {gs : List (Nat × Sym)} {os : List Nat} {lf : Leaf}
    (hok : edgeSh A B p gs os lf = true) : labOk A B (sigmaOf A B lf.S) = true ∧ winOk B (sigmaOf A B lf.S) = true := by
  unfold edgeSh at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨hok.1.2, hok.2⟩

theorem edgeSh_78 {A B : Cut2} {p : Nat} {gs : List (Nat × Sym)} {os : List Nat} {lf : Leaf}
    (hok : edgeSh A B p gs os lf = true) : keeps78 (sigmaOf A B lf.S) = true := by
  unfold edgeSh at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.1.1.2

/-- A panic leaf: its stop a panic, RSP 8 into the frame. -/
theorem stop_of_leafOk {A : Cut2} {lf : Leaf} (h : leafOk A .stop lf = true) :
    (∃ d ∈ panics, lf.stop = .at d) ∧ lf.S.reg .rsp = some (.ptr 0 8) := by
  unfold leafOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, h.2⟩
  have h1 := h.1
  split at h1
  · rename_i d hd
    exact ⟨d, List.contains_iff_mem.mp h1, hd⟩
  · cases h1

/-! ## After the check: `c432` -/

/-- The `ProverState`'s first 288 bytes: apart from the start's regions. -/
theorem ps_apart [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} (h :
    BalanceInputs rt S σ0 a m0)
    (hS : fsz ≤ S) : ∀ x ∈ startRegions m0, Apart (psOf m0) 288 x.1 x.2 := by
  obtain ⟨hoff, -, hgot⟩ := ps_region h.toBalanceEntry
  have hpw := (List.pairwise_append.mp (h.regionsRo).pw).1
  simp only [preRs, List.pairwise_cons, List.mem_cons,
    forall_eq_or_imp] at hpw
  intro x hx
  simp only [startRegions, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨l, hl, rfl⟩
  · exact frame_apart h hS (by decide) hoff.2 (apart_flip (hpw.1.2 _ List.mem_cons_self))
  · exact apart_flip (hpw.2.1 _ List.mem_cons_self)
  · have hsym : l ∈ runtimeSyms := by
      simp only [gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
    exact apart_flip (slot_apart hoff.1 (by decide) fun i hi => hgot l hsym i hi)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **The `FiatShamirState`'s region at `c432`** (7, born): outer memory, apart from the start's regions. -/
theorem fresh_ps (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g' : Nat → BitVec 64}
    {d : MachineData} (hregs : ∀ r < 7, (c432n.regions g')[r]? = (startRegions m0)[r]?)
    (hb : (c432n.regions g')[7]? = some (psOf m0, 240)) (hmap : Mapped d.dmem (psOf m0) 240) :
    Fresh2 m0 d (Quiet σ0 S a m0) c432n g' 7 := by
  obtain ⟨hoff, -, -⟩ := ps_region h.toBalanceEntry
  have hnw : NoWrap (psOf m0) 240 := by have := hoff.1; unfold NoWrap at this ⊢; omega
  have hap := ps_apart h hS
  refine fresh2_new rfl (by decide) hb hmap hnw (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
  · have hlen : c432n.rs.length = 8 := rfl
    have hr2 : r2 < 7 := by
      rcases Nat.lt_or_ge r2 8 with h8 | h8
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
        cases hb2
    rw [hregs r2 hr2] at hb2
    have := hap (b2, n2) (List.mem_of_getElem? hb2)
    simp only at this
    unfold Apart at this ⊢
    omega
  · refine .inl (.inr (.inr ⟨.inr (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi)), ?_⟩))
    rintro ⟨x, hx, hin⟩
    have hx' := (start_facts h.toBalanceEntry hS).1 x hx
    have hp : InRange (psOf m0) 288 (psOf m0 + BitVec.ofNat 64 i) :=
      ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)
    exact not_inRange_of_apart (apart_flip (hap x hx)) hx'.1 hoff.1 hp hin

/-- **`c432` from `c432n`**, given the ground's tag `0`. -/
theorem At2.c432_of {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c432n P g st (rtRel σ0.own))
    (htag : ∀ i < 8, st.data.dmem.get? (g 30 + BitVec.ofNat 64 i) = some 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) H c432 P g st (rtRel σ0.own) := by
  have hm := hA.m
  have hb7 : (c432.envAt k g st.data).base 7 = g 30 :=
    Env.base_eq (show (c432.regions g)[7]? = some (g 30, 240) by rw [Cut.regions_get]; rfl)
  exact { hA with
    m := { hm with
      known := fun w hw i hi => by
        have hw' : w ∈ c432n.words ∨ w = ⟨7, 0, 8, .lit 0⟩ := by
          have : w ∈ sampW := hw
          unfold sampW at this
          exact (List.mem_append.mp this).imp id List.mem_singleton.mp
        rcases hw' with hw | rfl
        · exact hm.known w hw i hi
        · show st.data.dmem.get? _ = _
          rw [hb7, Nat.zero_add, htag i hi]
          simp [byteOf, Sym.eval] } }

/-- **An edge to `c432`**: a leaf that `edgeSh` checks, from a cut of `check_bus_shape`, is at `c432` with every
block of at most 16 coordinates, given that. -/
theorem to432 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {EA : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (PSh rt σ0 m0 a n EA) g st (rtRel σ0.own))
    {rest : List (Nat × Nat)} (hrs : A.rs = rsF ++ rest) (hlab : A.labels = labsF) {lf : Leaf} {os : List Nat}
    (h1 : edgeSh A c432n 7 [(78, .var 78)] os lf = true) (hl : lf.Holds (A.envAt k g st.data) k st')
    (hall : ∀ l < 2, ∀ b ∈ sideBs a l, b.coords.length ≤ 16)
    (h9 : g 78 = BitVec.ofNat 64 (40 * (sideBs a 0).length)) :
    ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a (ShQ a) n) g' st' (rtRel σ0.own) := by
  obtain ⟨hP, -, -⟩ := hA.p
  -- the leaf writes nothing: the `ProverState` as at the cut
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hl.1.kept_ro hA.wf)
  set g' := gOf (sigmaOf A c432n lf.S) (A.envAt k g st.data) with hg'
  have h78 : ∀ j < 78, g' j = g j := fun j hj => gOf_78 (edgeSh_78 h1) _ hj
  have hargs : ArgsG g' m0 := fun i hi => (h78 _ (by omega)).trans (hP.choose_spec.1.2.1 i hi)
  have h30 : g' 30 = psOf m0 := g30_eq h.toBalanceEntry hargs
  have hregs : ∀ r < 7, (c432n.regions g')[r]? = (startRegions m0)[r]? := fun r hr => by
    rw [← regions_rsF hA hrs hlab hr, Cut.regions_get, Cut.regions_get]
    show (rsS[r]?).map _ = (A.rs[r]?).map _
    rw [hrs, show rsS = rsF ++ [(30, 240)] from rfl, List.getElem?_append_left (by rw [rsF_eq]; simp; omega),
      List.getElem?_append_left (by rw [rsF_eq]; simp; omega)]
    rw [rsF_eq]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
      omega
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]; rw [h78 _ (by decide)]
  have hb7 : (c432n.regions g')[7]? = some (psOf m0, 240) := by rw [Cut.regions_get, ← h30]; rfl
  have hB := shape_edge (EB := fun g => (∀ l < 2, ∀ b ∈ sideBs a l, b.coords.length ≤ 16) ∧ g 78 = BitVec.ofNat 64 (40 * (sideBs a 0).length)) hA h1 hl
    (fresh_ps h hS hregs hb7 fun i hi =>
      have hp := ps_facts h.toBalanceEntry (ps240_in (a := a) (ProverAsm.Transcript.X64Tier.inRange_add _ hi))
      hk.getRt hp.1 hp.2.2)
    (fun q hq => by
      simp only [c432n, c432, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show g' 30 = _
      rw [Env.base_eq (show (c432n.regions g')[7]? = some (g' 30, 240) by rw [Cut.regions_get]; rfl)]
      simp)
    (fun q hq => by cases hq) ⟨hall, (edgeSh_g h1 (List.mem_singleton_self _) _).trans h9⟩
  refine ⟨g', At2.c432_of ?_ fun i hi => ?_⟩
  · exact { hB with p := ⟨hB.p.1, hB.p.2.1, hB.p.2.2⟩ }
  · obtain ⟨σ, -, hpk⟩ := hB.p.1
    rw [h30, hpk.2.1 _ (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)))]
    exact ProverAsm.Transcript.X64Tier.FsAt.tag_zero (pre_ps h.toBalanceEntry).1.1 (pre_ps h.toBalanceEntry).2.1 i hi

/-- **The check** (429): at `c432` with every block of at most 16 coordinates. The panic is not reached. -/
theorem step429 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429
      (PSh rt σ0 m0 a n (Wide a [138] (sideBs a 0).length (sideBs a 1).length)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a (ShQ a) n) g' st' (rtRel σ0.own)) st := by
  have hw := w429_ok
  rw [w429] at hw
  simp only [Option.all] at hw
  obtain ⟨h0, hw⟩ := walkSh_none hw
  obtain ⟨h1, -⟩ := walkSh_some hw
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) w429 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' hl => ?_, trivial⟩
  · have hc := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits, BitVec.setWidth_eq, Bool.not_eq_true'] at hc
    have h17 : ¬ ((c429.envAt k g st.data).vars 138).toNat < 17 := by simpa [BitVec.ult] using hc
    have := hA.p.2.2.2.1 138 List.mem_cons_self
    exact absurd (Nat.lt_succ_of_le this) h17
  · have hc := hl.2.1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits, BitVec.setWidth_eq, Bool.not_eq_false'] at hc
    have h17 : ((c429.envAt k g st.data).vars 138).toNat < 17 := by simpa [BitVec.ult] using hc
    exact .done _ (to432 h hS hA (rest := []) (by simp [c429]) rfl h1 hl (wide_all hA.p.2.2 h17) hA.p.2.2.2.2)

end

/-! ## A loop's facts -/

theorem dirtyE_ok {born : List Nat} {rs : List (Nat × Nat)} :
    ∀ q ∈ dirtyE, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ born ∧ ∃ j n, rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n) := by
  intro q hq
  simp only [dirtyE, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  · exact .inl ⟨rfl, by simp⟩

/-- The constants' ghosts at a cut that carries them. -/
theorem lab_ghosts [Kraken.Labels] {A : Cut2} {env : Env} {d : MachineData} (hm : Match env A.S d)
    {w : List (Nat × Nat)} {al : List (Sym × Nat × Int)} (hrs : A.rs = rsL ++ w) (hal : A.aliases = aliL ++ al)
    (hreg : env.regions = A.rs.map fun p => (env.vars p.1, p.2)) :
    env.vars 131 = (Kraken.Labels.label! ".LCPI332_0").toBitVec ∧
      env.vars 132 = (Kraken.Labels.label! ".LCPI332_1").toBitVec := by
  have e7 : env.base 7 = env.vars 131 := Env.base_eq (n := 8) (by rw [hreg, hrs]; simp [rsL, rsF_eq])
  have e8 : env.base 8 = env.vars 132 := Env.base_eq (n := 16) (by rw [hreg, hrs]; simp [rsL, rsF_eq])
  have h7 := hm.aliases (.label ".LCPI332_0") 7 0 (by show A.aliases.lookup _ = _; rw [hal]; rfl)
  have h8 := hm.aliases (.label ".LCPI332_1") 8 0 (by show A.aliases.lookup _ = _; rw [hal]; rfl)
  simp only [Sym.eval] at h7 h8
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h7 h8
  exact ⟨e7 ▸ h7.symm, e8 ▸ h8.symm⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **A count a walk loads**: at a cut whose region 9 lies `b9` bytes into side `l`'s blocks, the word at `o` is
block `i`'s coordinate count when `b9 + o = 40 i + 16`. -/
theorem cnt_load (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {rest : List (Nat × Nat)}
    (hrs : A.rs = rsF ++ rest) (hlab : A.labels = labsF) (hd : A.dirty = dirtyE) {l : Nat} (hl : l < 2)
    {b9 o i w : Nat} (h9 : (A.regions g)[9]? = some (sideP m0 l + BitVec.ofNat 64 b9, w))
    (ho : b9 + o = 40 * i + 16) (hit : i < (sideBs a l).length) :
    cntOf a l i = ((Sym.load 9 o 8).eval (A.envAt k g st.data)).toNat := by
  have hin := side_blocks (h.stable _ fun p hp =>
    input_kept h hS hA hrs hlab (by rw [hd]; exact dirtyE_ok) hp) (show l < 3 by omega)
  obtain ⟨⟨p, ⟨cap, -, -, h16, -⟩, -⟩, -⟩ := hin i hit
  have e : sideP m0 l + BitVec.ofNat 64 b9 + BitVec.ofNat 64 o = off (off (sideP m0 l) (40 * i)) 16 := by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hv := h16.1
  show _ = ((A.envAt k g st.data).load 9 o 8).toNat
  rw [ProverAsm.Bus.X64.Coarsen.load_usize h9 (by rw [e]; exact h16), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  unfold cntOf
  rw [List.getElem?_eq_getElem hit]
  rfl

end

/-! ## An edge into a loop's head -/

/-- The constants' ghosts across an edge that `labOk` checks. -/
theorem labOk_g [Kraken.Labels] {A B : Cut2} {σ : List (Nat × Sym)} {env : Env} (h : labOk A B σ = true)
    (hB : tabOf B.i = true)
    (hA : tabOf A.i = true → env.vars 131 = (Kraken.Labels.label! ".LCPI332_0").toBitVec ∧
      env.vars 132 = (Kraken.Labels.label! ".LCPI332_1").toBitVec) :
    gOf σ env 131 = (Kraken.Labels.label! ".LCPI332_0").toBitVec ∧
      gOf σ env 132 = (Kraken.Labels.label! ".LCPI332_1").toBitVec := by
  unfold labOk at h
  simp only [hB, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rcases h1 with h1 | ⟨ht, h1⟩
    · show (sv σ 131).eval env = _; rw [h1]; rfl
    · show (sv σ 131).eval env = _; rw [h1]; exact (hA ht).1
  · rcases h2 with h2 | ⟨ht, h2⟩
    · show (sv σ 132).eval env = _; rw [h2]; rfl
    · show (sv σ 132).eval env = _; rw [h2]; exact (hA ht).2

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **An edge into a loop's head**: a leaf that `edgeSh` checks is at `B`, which carries the constants and a window
of `w` bytes of side `l`'s blocks (region 9, ghost `jw`; its aliases ghost 160 at an offset, or `jw` itself), given
where the window lies and `B`'s facts; when `A` carries the constants, given its ghosts of them (`lab_ghosts`). -/
theorem sh_edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2}
    {EA EB : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (PSh rt σ0 m0 a n EA) g st (rtRel σ0.own))
    (hlabA : tabOf A.i = true → g 131 = (Kraken.Labels.label! ".LCPI332_0").toBitVec ∧
      g 132 = (Kraken.Labels.label! ".LCPI332_1").toBitVec)
    {lf : Leaf} {p : Nat} {gs : List (Nat × Sym)} {os : List Nat}
    (hok : edgeSh A B p gs os lf = true) (hl : lf.Holds (A.envAt k g st.data) k st') (hp7 : 7 ≤ p)
    (htB : tabOf B.i = true) {win : List (Nat × Nat)} (hrsB : B.rs = rsL ++ win) {alB : List (Sym × Nat × Int)}
    (halB : B.aliases = aliL ++ alB) (hbB : B.bounds = [alignFact 8 16]) (hroB : B.ro = roF ++ [7, 8, 9])
    (hbornB : B.born = [])
    (hwin : win = [] ∧ alB = [] ∨ ∃ jw w l ow, win = [(jw, w)] ∧ 0 < w ∧ l < 2 ∧
      gOf (sigmaOf A B lf.S) (A.envAt k g st.data) jw = sideP m0 l + BitVec.ofNat 64 ow ∧
      ow + w ≤ 40 * (sideBs a l).length ∧
      ∀ q ∈ alB, (q.1 = .var 160 ∧ q.2.1 = 9 ∧ 0 ≤ q.2.2 ∧ jw = 133) ∨ q = (.var jw, 9, 0))
    (hE : EB (gOf (sigmaOf A B lf.S) (A.envAt k g st.data))) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (PSh rt σ0 m0 a n EB)
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := A.envAt k g st.data
  set g' := gOf (sigmaOf A B lf.S) env
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hl.1.kept_ro hA.wf)
  have h78 : ∀ j < 78, g' j = g j := fun j hj => gOf_78 (edgeSh_78 hok) _ hj
  obtain ⟨hlab, hwok⟩ := edgeSh_lab hok
  have hg13 := labOk_g (env := env) hlab htB hlabA
  have g131 : g' 131 = (Kraken.Labels.label! ".LCPI332_0").toBitVec := hg13.1
  have g132 : g' 132 = (Kraken.Labels.label! ".LCPI332_1").toBitVec := hg13.2
  have hroF : roF = [2, 3, 4, 5, 6] := by decide
  have hreg : ∀ r, (B.regions g')[r]? = (B.rs[r]?).map fun (q : Nat × Nat) => (g' q.1, q.2) :=
    Cut.regions_get B.toCut g'
  have hregB : ∀ r, (B.envAt k g' st'.data).regions[r]? = (B.rs[r]?).map fun (q : Nat × Nat) => (g' q.1, q.2) :=
    hreg
  have e7 : (B.envAt k g' st'.data).base 7 = g' 131 := Env.base_eq (n := 8) (by rw [hregB, hrsB]; simp [rsL, rsF_eq])
  have e8 : (B.envAt k g' st'.data).base 8 = g' 132 := Env.base_eq (n := 16) (by rw [hregB, hrsB]; simp [rsL, rsF_eq])
  have hfr : Fresh2 m0 st'.data (Quiet σ0 S a m0) B g' p := by
    refine fresh_safe ?_ ?_ (fun r hr hpr => ?_) (fun r hr hro => ?_) hbornB fun r hr b m hb => ?_
    · rw [hreg, hrsB]; simp only [rsL, rsF_eq, List.cons_append, List.getElem?_cons_zero, Option.map_some]
      rw [h78 17 (by decide), base17 hA]
    · rw [hreg, hrsB]; simp only [rsL, rsF_eq, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some]
      rw [h78 5 (by decide), show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]
    · have hwl : win.length ≤ 1 := by rcases hwin with ⟨rfl, -⟩ | ⟨jw, w, -, -, rfl, -⟩ <;> simp
      rw [hrsB] at hr; rw [hroB, hroF]; simp [rsL, rsF_eq] at hr; simp; omega
    · have hwl : win.length ≤ 1 := by rcases hwin with ⟨rfl, -⟩ | ⟨jw, w, -, -, rfl, -⟩ <;> simp
      rw [hrsB] at hr; rw [hroB, hroF] at hro; simp [rsL, rsF_eq] at hr; simp at hro; omega
    · rw [hreg, hrsB] at hb
      have hwl : win.length ≤ 1 := by rcases hwin with ⟨rfl, -⟩ | ⟨jw, w, -, -, rfl, -⟩ <;> simp
      have hr' : r = 7 ∨ r = 8 ∨ r = 9 := by
        rcases Nat.lt_or_ge r 10 with h10 | h10
        · omega
        · rw [List.getElem?_eq_none (by simp [rsL, rsF_eq]; omega)] at hb; cases hb
      rcases hr' with rfl | rfl | rfl
      · simp [rsL, rsF_eq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g131]
        exact table_safe (t := (".LCPI332_0", wordsLE [2 ^ 63])) h hS hk (by decide) (by decide)
      · simp [rsL, rsF_eq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g132]
        exact table_safe (t := (".LCPI332_1", wordsLE [2 ^ 63, 2 ^ 63])) h hS hk (by decide) (by decide)
      · rcases hwin with ⟨rfl, -⟩ | ⟨jw, w, l, ow, rfl, hw, hl2, hjw, how, -⟩
        · simp [rsL, rsF_eq] at hb
        · simp [rsL, rsF_eq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [hjw]
          exact win_safe h hS hk (by omega) hw how
  refine shape_edge hA hok hl hfr (fun q hq => ?_) (fun q hq => ?_) hE
  · rw [halB] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [aliL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show _ = _ + BitVec.ofInt 64 0
        rw [e7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, g131]; rfl
      · show _ = _ + BitVec.ofInt 64 0
        rw [e8, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, g132]; rfl
    · rcases hwin with ⟨-, rfl⟩ | ⟨jw, w, -, -, rfl, -, -, -, -, halB'⟩
      · cases hq
      have e9 : (B.envAt k g' st'.data).base 9 = g' jw :=
        Env.base_eq (n := w) (by rw [hregB, hrsB]; simp [rsL, rsF_eq])
      rcases halB' q hq with ⟨h1, h2, h3, rfl⟩ | rfl
      · obtain ⟨x, r, o⟩ := q
        simp only at h1 h2 h3
        subst h1 h2
        have hwo := List.all_eq_true.mp hwok _ (by rw [halB]; exact List.mem_append_right _ hq)
        simp only [beq_iff_eq] at hwo
        show g' 160 = _
        rw [e9]
        have e133 : g' 133 = g' 160 - BitVec.ofNat 64 o.toNat := by
          show (sv _ 133).eval env = _
          rw [hwo]; rfl
        rw [e133, show BitVec.ofInt 64 o = BitVec.ofNat 64 o.toNat by
          rw [← Int.toNat_of_nonneg h3]; rfl, BitVec.sub_add_cancel]
      · show g' jw = _ + BitVec.ofInt 64 0
        rw [e9, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [hbB] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    show ((Sym.bin .and .W64 (.ptr 8 0) (.lit 15)).eval _).toNat < 1
    have hal := (h.tables _ (show (".LCPI332_1", wordsLE [2 ^ 63, 2 ^ 63]) ∈ balanceRodata by decide)).1.2
    rw [show ProverAsm.Statement.tableAlign ".LCPI332_1" = 16 by decide] at hal
    simp only [Sym.eval, BinOp.apply]
    rw [e8, g132, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_one_iff.mpr hal

end

end

end ProverAsm.Bus.X64.Balance
