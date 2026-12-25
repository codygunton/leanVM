module

public import ProverAsm.Commit.X64.Keep.SinkSets
public import ProverAsm.Commit.X64.Keep.HeldApart

/-!
# Two calls of the Merkle sink share no plain byte

`SinkCodeStepsIn.excl` for the Merkle sink's sets (`merkleWr`, `merkleRd`, `Keep/SinkSets.lean`): of two concurrent
claims' calls, each inside its task's run, a job's byte that the first writes in its next segment, but the
`OnceLock`'s, the second neither writes nor reads (`merkle_excl`).

Such a byte is a node's. A task at a group holds it (`run_held_of_node`), and a claimed block's next step takes its
stage `0` group (`toGroup`), so once each claimed task of the two has taken that step, each holds a group, and the two
groups differ. A held group's band is apart from another group's band and nodes (`inv_held_apart`); the nodes of a held
group of stage `0`, which the claimed block hashes, are too (`group_zero_apart`): a group above that climbs from them
waits for the held group to arrive.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder
  ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Complete (Call climbBand)

@[expose] public section

/-! ## The model: the groups two tasks hold -/

/-- A batch's climbs keep the cut. -/
theorem foldl_climb_cut (π : KeccakState → KeccakState) (g : Nat → Nat) (n : Nat) (ks : List Nat) (st : Builder) :
    (ks.foldl (fun st k ↦ st.climb π 0 (g k) n st.cut) st).cut = st.cut := by
  induction ks generalizing st with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih, climb_cut]

/-- A claimed block's next place: its group of the cut's level. -/
theorem claimed_pc (π : KeccakState → KeccakState) (st : Builder) (f : Nat)
    (rows : List (List UInt8)) :
    (absorbStep π (.claimed f rows) st).2 = .node 64 st.cut (f >>> st.cut) (rows.length >>> st.cut) := by
  unfold absorbStep
  simp only [hashLeaves_cut]
  split
  · rename_i hc0
    simp only [hc0, Nat.shiftRight_zero]
  · dsimp only
    rw [foldl_climb_cut π (fun k ↦ f + k * min rows.length scratchLeaves), hashLeaves_cut]

/-- A place whose next segment writes nodes: a claimed block or a group. -/
def AtGroup : AbsorbPc → Prop
  | .claimed _ _ | .node _ _ _ _ => True
  | _ => False

/-- The group a place stands at, or takes with its next step. -/
def toGroup (cut : Nat) : AbsorbPc → AbsorbPc
  | .claimed f rows => .node 64 cut (f >>> cut) (rows.length >>> cut)
  | pc => pc

/-- A place's group is `g` of stage `s`: a claimed block's of stage `0`. -/
def PlaceAt (cx : Ctx) (s g : Nat) : AbsorbPc → Prop
  | .claimed f rows => s = 0 ∧ f >>> cx.sh.c = g * 2 ^ cx.sh.K 0 ∧ rows.length >>> cx.sh.c = 2 ^ cx.sh.K 0
  | .node _ L F n => L = cx.sh.L s ∧ F = g * 2 ^ cx.sh.K s ∧ n = 2 ^ cx.sh.K s
  | _ => False

section
variable {cx : Ctx} {B0 : Nat → Bool}

/-- **A task takes its group**: from a run with task `t` at a claimed block or a group, a run with `t` at its group and
every other task where it was. -/
theorem run_toGroup {x : MerkleConf} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ)
    {t : Nat} (h : AtGroup (x.2 t)) :
    ∃ x' C' B' φ', cx.Run x' B0 C' B' φ' ∧ x'.2 t = toGroup cx.sh.c (x.2 t) ∧ ∀ u, u ≠ t → x'.2 u = x.2 u := by
  cases hx : x.2 t with
  | claimed f rows =>
    obtain ⟨B', φ', hR'⟩ := hR.step t
    refine ⟨_, _, B', φ', hR', ?_, fun u hu ↦ ite_eq_right hu⟩
    show upd x.2 t (absorbStep cx.π (x.2 t) x.1).2 t = _
    rw [hx, claimed_pc, hR.inv.cut]
    exact ite_eq_left rfl
  | node fuel L F n => exact ⟨x, C, B, φ, hR, hx, fun _ _ ↦ rfl⟩
  | _ => rw [hx] at h; exact h.elim

/-- A task at its group's place holds it. -/
theorem place_of_run {x : MerkleConf} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ)
    {t : Nat} {pc : AbsorbPc} (hpc : AtGroup pc) (h : x.2 t = toGroup cx.sh.c pc) :
    ∃ s g, φ s g = .held t ∧ PlaceAt cx s g pc := by
  cases pc with
  | claimed f rows =>
    obtain ⟨s, g, hh, h1, -, h3, h4⟩ := run_held_of_node hR h
    obtain rfl : s = 0 := by omega
    exact ⟨0, g, hh, rfl, h3, h4⟩
  | node fuel L F n =>
    obtain ⟨s, g, hh, -, h2, h3, h4⟩ := run_held_of_node hR h
    exact ⟨s, g, hh, h2, h3, h4⟩
  | _ => exact hpc.elim

/-- **Two tasks at claimed blocks or groups hold two groups of one run**, each its place's. -/
theorem run_two_groups {x : MerkleConf} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ)
    {t t' : Nat} (hne : t ≠ t') (h : AtGroup (x.2 t)) (h' : AtGroup (x.2 t')) :
    ∃ (x' : MerkleConf) (B' : Nat → Bool) (φ' : Nat → Nat → GS) (J : Nat → Bool) (s g s' g' : Nat), cx.Inv x' B' φ' J ∧
      φ' s g = .held t ∧ φ' s' g' = .held t' ∧ PlaceAt cx s g (x.2 t) ∧ PlaceAt cx s' g' (x.2 t') := by
  obtain ⟨x1, C1, B1, φ1, hR1, h1, h1'⟩ := run_toGroup hR h
  have e : x1.2 t' = x.2 t' := h1' t' (Ne.symm hne)
  obtain ⟨x2, C2, B2, φ2, hR2, h2, h2'⟩ := run_toGroup hR1 (t := t') (by rw [e]; exact h')
  obtain ⟨s, g, hh, hp⟩ := place_of_run hR2 h ((h2' t hne).trans h1)
  obtain ⟨s', g', hh', hp'⟩ := place_of_run hR2 h' (by rw [h2, e])
  exact ⟨x2, B2, φ2, _, s, g, s', g', hR2.inv, hh, hh', hp, hp'⟩

/-- **The nodes of a held group of stage `0` are no other group's**: a group of the same level, of stage `1` when stage
`0` climbs nothing, is a unit of arrived groups, so none of them is held. -/
theorem group_zero_apart {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool} (hI : cx.Inv x B φ J)
    {g t s' g' : Nat} (hh : φ 0 g = .held t) (hne : φ s' g' ≠ .pend) (hsg : ¬ (0 = s' ∧ g = g')) {j i : Nat}
    (hG : InGroup cx 0 g j i) : ¬ InGroup cx s' g' j i := by
  rintro ⟨hj', i1', i2'⟩
  obtain ⟨hj, i1, i2⟩ := hG
  have e1 : i / 2 ^ cx.sh.K 0 = g := Nat.div_eq_of_lt_le i1 (by rw [Nat.add_mul, Nat.one_mul]; exact i2)
  obtain ⟨hs, -, -⟩ := hI.rng 0 g (by rw [hh]; exact GS.noConfusion)
  obtain ⟨hs', -, hav'⟩ := hI.rng s' g' hne
  cases s' with
  | zero =>
    exact hsg ⟨rfl, e1.symm.trans (Nat.div_eq_of_lt_le i1' (by rw [Nat.add_mul, Nat.one_mul]; exact i2'))⟩
  | succ s'' =>
    have hL1 : cx.sh.L (0 + 1) ≤ cx.sh.L (s'' + 1) := Shape.L_mono (by omega)
    rw [Shape.L_succ] at hL1
    have hH0 : cx.sh.H 0 = 0 := by omega
    obtain rfl : s'' = 0 := by
      refine Decidable.byContradiction fun hne1 ↦ ?_
      have hH := Shape.H_pos (sh := cx.sh) (s := 0) (fun s1 h1 ↦ hs' s1 (by omega)) (hs' 1 (by omega))
      have hL2 : cx.sh.L (0 + 1 + 1) ≤ cx.sh.L (s'' + 1) := Shape.L_mono (by omega)
      have e2 := Shape.L_succ (sh := cx.sh) (s := 0 + 1)
      have e1 := Shape.L_succ (sh := cx.sh) (s := 0)
      omega
    -- the group is in the unit `g'` of stage `1`
    have hK := (Shape.K_succ_ge hs (hs' 0 (by omega))).1
    have hRR : 2 ^ cx.sh.K (0 + 1) = 2 ^ cx.sh.K 0 * cx.sh.R 0 := by
      unfold Shape.R
      rw [← Nat.pow_add]
      congr 1
      omega
    have e2 : i / 2 ^ cx.sh.K (0 + 1) = g' :=
      Nat.div_eq_of_lt_le i1' (by rw [Nat.add_mul, Nat.one_mul]; exact i2')
    rw [hRR, ← Nat.div_div_eq_div_mul, e1] at e2
    have hav2 : ∀ g'' < cx.sh.R 0, φ 0 (g' * cx.sh.R 0 + g'') = .arr := hav'
    have ha := hav2 (g % cx.sh.R 0) (Nat.mod_lt _ (Shape.R_pos 0))
    rw [← e2, ← Ctx.unit_split, hh] at ha
    cases ha

/-- **What a task's next segment writes, no other task's writes or reads**: of two groups held by two tasks, a node of
the first's band, or of the first group when it is of stage `0`, is in neither the second's band nor its nodes. -/
theorem held_two_apart {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool} (hI : cx.Inv x B φ J)
    {t t' s g s' g' : Nat} (hne : t ≠ t') (hh : φ s g = .held t) (hh' : φ s' g' = .held t') {j i : Nat}
    (h : cx.inBand s g j i ∨ (s = 0 ∧ InGroup cx s g j i)) : ¬ cx.inBand s' g' j i ∧ ¬ InGroup cx s' g' j i := by
  have hsg : ¬ (s = s' ∧ g = g') := by
    rintro ⟨rfl, rfl⟩
    rw [hh] at hh'
    exact hne (GS.held.inj hh')
  have hp : φ s g ≠ .pend := by rw [hh]; exact GS.noConfusion
  have hp' : φ s' g' ≠ .pend := by rw [hh']; exact GS.noConfusion
  rcases h with h | ⟨rfl, h⟩
  · exact inv_held_apart hI hh hp' hsg h
  · exact ⟨fun hb ↦ (inv_held_apart hI hh' hp (fun e ↦ hsg ⟨e.1.symm, e.2.symm⟩) hb).2 h,
      group_zero_apart hI hh hp' hsg h⟩

end

/-! ## The sets' nodes -/

section
variable {cx : Ctx} {c : Call}

/-- The climbs of the calls on the builder of `c` are `c`'s. -/
theorem inClimb_call {np : BitVec 64} {N cut L F n : Nat} (hnp : c.np = np) (hN : c.N = N) (hcut : c.cut = cut)
    {q : BitVec 64} (h : InClimb np N cut L F n q) : climbBand c L F n q := by
  obtain ⟨C, h1, h2, h3, h⟩ := h
  rwa [climbBand_congr (h1.trans hnp.symm) (h2.trans hN.symm) (h3.trans hcut.symm)] at h

/-- The groups that the calls on the builder of `c` climb from are `c`'s. -/
theorem inClimbed_call {np : BitVec 64} {N cut L F n : Nat} (hnp : c.np = np) (hN : c.N = N) (hcut : c.cut = cut)
    {q : BitVec 64} (h : InClimbed np N cut L F n q) : InRange (c.nodeAddr L (c.climbOf L F n).1) (32 * n) q := by
  obtain ⟨C, h1, h2, h3, h⟩ := h
  unfold Call.nodeAddr Call.climbOf at h ⊢
  rwa [h1, h2, h3, ← hnp, ← hN, ← hcut] at h

/-- A byte of a stage's group's nodes is a byte of one of them. -/
theorem group_node (hN : c.N = 2 ^ cx.sh.h) (hcut : c.cut = cx.sh.c) (hnw : NoWrap c.np (32 * c.len)) {s g : Nat}
    (hs : cx.sh.IsStage s) (hg : g < cx.sh.G s) {q : BitVec 64}
    (hq : InRange (c.nodeAddr (cx.sh.L s) (g * 2 ^ cx.sh.K s)) (32 * 2 ^ cx.sh.K s) q) :
    ∃ j i, InGroup cx s g j i ∧ InTree c.N c.cut j i ∧ InRange (nodeAddr c.np c.N c.cut j i) 32 q := by
  have hcL : c.cut ≤ cx.sh.L s := by
    have := Shape.L_mono (sh := cx.sh) (Nat.zero_le s)
    rw [Shape.L_zero] at this
    omega
  have hle := Shape.le_h hs
  obtain ⟨⟨j, i⟩, hm, hT, hR⟩ := nodes_node hN hnw hcL (by omega) (group_fit hs hg) hq
  obtain ⟨h1, h2, h3⟩ := mem_levelNodes.mp hm
  exact ⟨j, i, ⟨h1, h2, h3⟩, hT, hR⟩

/-- **A byte a place's next segment writes** (`heldWr`) is a byte of a node of its group's band, or of its group when it
is a claimed block's, of stage `0`. -/
theorem heldWr_node (hN : c.N = 2 ^ cx.sh.h) (hcut : c.cut = cx.sh.c) (hnw : NoWrap c.np (32 * c.len))
    (hl : cx.sh.lanes = 4) {s g : Nat} (hs : cx.sh.IsStage s) (hg : g < cx.sh.G s) {pc : AbsorbPc}
    (hp : PlaceAt cx s g pc) {q : BitVec 64} (hq : heldWr c.np c.N c.cut (some pc) q) :
    ∃ j i, (cx.inBand s g j i ∨ (s = 0 ∧ InGroup cx s g j i)) ∧ InTree c.N c.cut j i ∧
      InRange (nodeAddr c.np c.N c.cut j i) 32 q := by
  cases pc with
  | claimed f rows =>
    obtain ⟨rfl, hf, hn⟩ := hp
    simp only [heldWr] at hq
    rw [show f >>> c.cut = g * 2 ^ cx.sh.K 0 by rw [hcut]; exact hf,
      show rows.length >>> c.cut = 2 ^ cx.sh.K 0 by rw [hcut]; exact hn] at hq
    have hL0 : cx.sh.L 0 = c.cut := by rw [Shape.L_zero, hcut]
    rcases hq with hq | hq
    · obtain ⟨j, i, h1, h2, h3⟩ := group_node hN hcut hnw hs hg (q := q) (by
        rw [hL0, c.nodeAddr_site (Nat.le_refl _)]
        unfold nodeAddr
        rw [Nat.sub_self, Nat.zero_add]
        exact hq)
      exact ⟨j, i, .inr ⟨rfl, h1⟩, h2, h3⟩
    · have hb := inClimb_call (c := c) rfl rfl rfl hq
      rw [← hL0] at hb
      obtain ⟨j, i, h1, h2, h3⟩ := band_node_stage hN hcut hnw hl hs hg hb
      exact ⟨j, i, .inl h1, h2, h3⟩
  | node fuel L F n =>
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨j, i, h1, h2, h3⟩ := band_node_stage hN hcut hnw hl hs hg (inClimb_call (c := c) rfl rfl rfl hq)
    exact ⟨j, i, .inl h1, h2, h3⟩
  | _ => exact hp.elim

/-- **A byte a place's next segment climbs from** (`heldRd`) is a byte of a node of its group. -/
theorem heldRd_node (hN : c.N = 2 ^ cx.sh.h) (hcut : c.cut = cx.sh.c) (hnw : NoWrap c.np (32 * c.len))
    (hl : cx.sh.lanes = 4) {s g : Nat} (hs : cx.sh.IsStage s) (hg : g < cx.sh.G s) {pc : AbsorbPc}
    (hp : PlaceAt cx s g pc) {q : BitVec 64} (hq : heldRd c.np c.N c.cut (some pc) q) :
    ∃ j i, InGroup cx s g j i ∧ InTree c.N c.cut j i ∧ InRange (nodeAddr c.np c.N c.cut j i) 32 q := by
  have hcl := climbOf_stage (c := c) hN hl hs hg
  cases pc with
  | claimed f rows =>
    obtain ⟨rfl, hf, hn⟩ := hp
    simp only [heldRd] at hq
    rw [show f >>> c.cut = g * 2 ^ cx.sh.K 0 by rw [hcut]; exact hf,
      show rows.length >>> c.cut = 2 ^ cx.sh.K 0 by rw [hcut]; exact hn] at hq
    have hq := inClimbed_call (c := c) rfl rfl rfl hq
    rw [show c.cut = cx.sh.L 0 by rw [Shape.L_zero, hcut], hcl] at hq
    exact group_node hN hcut hnw hs hg hq
  | node fuel L F n =>
    obtain ⟨rfl, rfl, rfl⟩ := hp
    have hq := inClimbed_call (c := c) rfl rfl rfl hq
    rw [hcl] at hq
    exact group_node hN hcut hnw hs hg hq
  | _ => exact hp.elim

/-- A place whose next segment writes a node is a claimed block or a group. -/
theorem heldWr_atGroup {np : BitVec 64} {N cut : Nat} {pc : Option AbsorbPc} {q : BitVec 64}
    (h : heldWr np N cut pc q) : ∃ p, pc = some p ∧ AtGroup p := by
  match pc, h with
  | some (.claimed _ _), _ => exact ⟨_, rfl, trivial⟩
  | some (.node _ _ _ _), _ => exact ⟨_, rfl, trivial⟩

/-- A place whose next segment climbs from nodes is a claimed block or a group. -/
theorem heldRd_atGroup {np : BitVec 64} {N cut : Nat} {pc : Option AbsorbPc} {q : BitVec 64}
    (h : heldRd np N cut pc q) : ∃ p, pc = some p ∧ AtGroup p := by
  match pc, h with
  | some (.claimed _ _), _ => exact ⟨_, rfl, trivial⟩
  | some (.node _ _ _ _), _ => exact ⟨_, rfl, trivial⟩

end

/-! ## `excl` -/

section
variable {p np units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem} {q : BitVec 64}

/-- **A node's byte is in no table and no level's slice**, by the sink's invariant (the builder's regions apart). -/
theorem node_not_ro (hI : MerkleInv p np units uptr N cut lh tabs Arena Free d)
    (hq : InRange np (32 * nodesLen N cut) q) :
    ¬ (∃ j' ≤ Nat.log2 N, InRange (units + BitVec.ofNat 64 (16 * j')) 16 q) ∧
      ¬ ∃ t ∈ tabs, InRange t.1 t.2.length q := by
  obtain ⟨-, -, -, -, hnw, hpw, hT⟩ := hI
  have hnwN : NoWrap np (32 * nodesLen N cut) := hnw (np, 32 * nodesLen N cut) (by simp [merkleRegions])
  refine ⟨fun ⟨j', hj', h⟩ ↦ ?_, fun ⟨t, ht, h⟩ ↦ ?_⟩
  · have hin : InRange units (16 * (Nat.log2 N + 1)) q := by
      have hk : (q - (units + BitVec.ofNat 64 (16 * j'))).toNat < 16 := h
      rw [eq_add_of_inRange h, add_ofNat_add]
      exact Runtime.inRange_add (by omega)
    simp only [merkleRegions, List.map_nil, List.append_nil] at hpw
    have h3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ List.mem_cons_self
    exact not_both_of_apart h3 hnwN (hnw (units, 16 * (Nat.log2 N + 1)) (by simp [merkleRegions])) hq hin
  · refine not_both_of_apart (hT (np, 32 * nodesLen N cut) (by simp [merkleRegions]) t ht) hnwN
      (hnw (t.1, t.2.length) ?_) hq h
    simp only [merkleRegions, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inr (List.mem_map.mpr ⟨t, ht, rfl⟩))))

end

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {cx : Ctx} {p np units : BitVec 64} {uptr : Nat → BitVec 64}
  {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {first0 wt : Nat}

/-- **`excl`, for the Merkle sink's sets**: two concurrent claims `c` and `c'` inside their calls on tasks `t` and `t'`,
each call's precondition at the memory of its boundary (`CallF`, at `M` and `M'`), the model's state `s` represented at
`M`. A job's byte that the first call writes in its next segment, none of the `OnceLock`'s words, the second neither
reads nor writes in its. The first call's stack must hold no byte of the model's heap (`hstk`): `SinkCallAt` keeps it
off the machine's heap, but the model may keep the flags at another address. Producer of `hstk`: the sink's `At`
(owner C4Sink), which carries the stack off `Arena`, where the model keeps the flags. At the call's entry that is open:
`SinkCodeSteps.start` does not give it, so it is a named hypothesis there until a ruling. -/
theorem merkle_excl (hL : Layout p np uptr N cut Arena Free)
    (hJr : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q ∨ MerkleRead p units N tabs q → J q) (hl : cx.sh.lanes = 4)
    {c c' : Claim} (hcc : Concurrent c c') {f f' : Nat} {xs xs' : List K} {m0 m0' : MachineData}
    {M M' : DataMem} (hc : CallF rt S sink J H j f xs m0 M) (hc' : CallF rt S sink J H j f' xs' m0' M')
    {s : DataMem × (Claim → MLoc)}
    (hrep : sinkRep cx p np units uptr N cut lh tabs Arena Free first0 wt J H M s)
    (hstk : ∀ q, scratchRet m0 S q → ¬ HeapAt H s.1 q) {t t' b b' : Nat} {q : BitVec 64}
    (hw : merkleWr S p np N cut m0 b (s.2 c t) q) (hj : JobByte J H s.1 q) (hO : ¬ InWords (merkleO p) q) :
    ¬ merkleRd S p np units N cut tabs xs'.length m0' b' (s.2 c' t') q ∧
      ¬ merkleWr S p np N cut m0' b' (s.2 c' t') q := by
  suffices h : ¬ merkleRd S p np units N cut tabs xs'.length m0' b' (s.2 c' t') q from ⟨h, fun h' ↦ h (.inl h')⟩
  obtain ⟨σ₀, hc, -⟩ := hc
  obtain ⟨σ₁, hc', -⟩ := hc'
  obtain ⟨-, -, -, -, -, -, -, hsJ, -⟩ := hc
  obtain ⟨-, -, -, -, -, -, -, hsJ', hJo', -, -, -, -, hrJ', -⟩ := hc'
  -- the byte is a node's, which the first call's task holds
  obtain ⟨hw, hnode⟩ : heldWr np N cut (s.2 c t) q ∧ InNodes np N cut q := by
    rcases hw with h | ⟨-, h⟩ | h
    · exact (hj.elim (hsJ q h) (hstk q h)).elim
    · exact absurd (merkleO_once (hdrW_once h)) hO
    · exact h
  obtain ⟨hI, d0, x, hR, -, h1⟩ := hrep.1
  obtain ⟨B0, Cc, B, φ, hrun⟩ := hR.2.2.2.2.2
  have hNh : N = 2 ^ cx.sh.h := hR.1.numLeaves_eq.symm.trans hrun.inv.numLeaves
  have hcut : cut = cx.sh.c := hR.1.cut_eq.symm.trans hrun.inv.cut
  let C : Call := ⟨0, 0, m0, { x.1 with numLeaves := N, cut := cut }, np, 0, [], none, 0, 0, 0, fun _ ↦ True⟩
  have hnw : NoWrap C.np (32 * C.len) := hI.2.2.2.2.1 (np, 32 * nodesLen N cut) (by simp [merkleRegions])
  obtain ⟨pc, hpc, hg⟩ := heldWr_atGroup hw
  have hxt : x.2 t = pc := (hR.2.2.2.2.1.1 c t _ hpc).2.1
  rw [hpc] at hw
  obtain ⟨jn, i, hT, hin⟩ := hnode
  have hb : InBuilder np uptr N cut q := .inl ⟨jn, i, hT, hin⟩
  have hJq : J q := hJr q (.inr (.inl hb))
  -- the second call's task holds another group
  have key : ∀ pc', s.2 c' t' = some pc' → AtGroup pc' → ¬ heldWr np N cut (some pc') q ∧
      ¬ heldRd np N cut (some pc') q := fun pc' hpc' hg' ↦ by
    have hxt' : x.2 t' = pc' := (hR.2.2.2.2.1.1 c' t' _ hpc').2.1
    have hne : t ≠ t' := by
      rintro rfl
      exact hcc.1 (congrArg Claim.worker (h1 c c' t (by simp [held, hpc]) (by simp [held, hpc'])))
    obtain ⟨x', B', φ', K, sg, g, sg', g', hI', hh, hh', hp, hp'⟩ :=
      run_two_groups hrun hne (by rw [hxt]; exact hg) (by rw [hxt']; exact hg')
    rw [hxt] at hp
    rw [hxt'] at hp'
    obtain ⟨hs, hgG, -⟩ := hI'.rng sg g (by rw [hh]; exact GS.noConfusion)
    obtain ⟨hs', hgG', -⟩ := hI'.rng sg' g' (by rw [hh']; exact GS.noConfusion)
    obtain ⟨j1, i1, hn1, hT1, hR1⟩ := heldWr_node (c := C) hNh hcut hnw hl hs hgG hp hw
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨j2, i2, hn2, hT2, hR2⟩ := heldWr_node (c := C) hNh hcut hnw hl hs' hgG' hp' h
      obtain ⟨rfl, rfl⟩ := site_inj (c := C) hNh hnw hT1 hT2 hR1 hR2
      have hap := held_two_apart hI' hne hh hh' hn1
      exact hn2.elim hap.1 fun h ↦ hap.2 h.2
    · obtain ⟨j2, i2, hn2, hT2, hR2⟩ := heldRd_node (c := C) hNh hcut hnw hl hs' hgG' hp' h
      obtain ⟨rfl, rfl⟩ := site_inj (c := C) hNh hnw hT1 hT2 hR1 hR2
      exact (held_two_apart hI' hne hh hh' hn1).2 hn2
  have hbuf : InRange np (32 * nodesLen N cut) q := by
    obtain ⟨h1, h2, h3⟩ := (inTree_iff (c := C) hNh).mp hT
    exact node_np (c := C) hNh hnw h1 h2 h3 (by rw [C.nodeAddr_site h1]; exact hin)
  obtain ⟨hro1, hro2⟩ := node_not_ro hI hbuf
  rintro ((h | ⟨-, h⟩ | ⟨h, -⟩) | ⟨h, -⟩ | h | h | h | h | ⟨l, hl', h⟩)
  · exact hsJ' q h hJq
  · exact hO (merkleO_once (hdrW_once h))
  · obtain ⟨pc', hpc', hg'⟩ := heldWr_atGroup h
    rw [hpc'] at h
    exact (key pc' hpc' hg').1 h
  · obtain ⟨pc', hpc', hg'⟩ := heldRd_atGroup h
    rw [hpc'] at h
    exact (key pc' hpc' hg').2 h
  · exact (hL.hdr (q - p).toNat h).1 (by rw [← eq_add_of_inRange h]; exact hb)
  · exact hro1 h
  · exact hro2 h
  · have hk : (q - reg m0' .rdx).toNat < 8 * xs'.length := h
    exact hrJ' _ hk (Eq.mp (congrArg J (eq_add_of_inRange h)) hJq)
  · have hk : (q - gotAddr l).toNat < 8 := h
    refine (hJo' q hJq).2 l ?_ _ hk (by rw [← eq_add_of_inRange h]; simp [InRange])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl <;> decide

end

end

#guard_axioms run_two_groups
#guard_axioms group_zero_apart
#guard_axioms held_two_apart
#guard_axioms merkle_excl

end ProverAsm.Commit.X64.Keep
