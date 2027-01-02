import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.CutMem
import ProverAsm.Heavy

/-!
# A state of the build's path is at a cut, from its memory

The states of `CutMem.lean` are at the cuts of `prove_execution` whose words are of the kinds of `CutOk`, started at 118 in the state of `Start.lean`, with two threads.

- `atT_of`: at a cut that says nothing of the frame (`T.AtT`: 1552 and the calls of the fills). `atB_of`: at a cut with its dirty ranges (`AtB`: 339 and 1038), where each changed byte is the library's
  at the start or in a dirty range.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off σ0
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (w)
open ProverAsm.Witness.LayoutBuild (wordAt_ws inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.WarmState (Seed)
open ProverAsm.Witness.WriterCut (still still_eval known_at staticW vecsW)
open ProverAsm.Model.Witness.Columns (carve splitStack place)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4

set_option maxRecDepth 100000

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat} {q : BitVec 64} {σ σ2 : RtState} {d d2 : DataMem} {s : Seed} {k : Nat} {X : Cont} {A : Cut2}

/-! ## The regions -/

omit [End] in
/-- The ghosts below `83` that the cuts do not set are the start's. -/
theorem gC_start {j : Nat} (h : j < 21 ∨ 56 ≤ j ∧ j < 83) : gC s d k X j = startG itC (mS s d) j := by
  unfold gC
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  split <;> first | omega | rfl

omit [End] in
theorem start17 : startG itC (mS s d) 17 = BitVec.ofNat 64 0xFFFF8 := by exact (by decide : 0x100000#64 - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8)

omit [End] in
theorem gC17 : gC s d k X 17 = BitVec.ofNat 64 0xFFFF8 := (gC_start (by decide)).trans start17

theorem prem8 (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) : BuildPreAt none (wrt 0) 8 σ 2 pE wE cellW tbP (scW C) proveBuildLoc (argsF s d) (mS s d) :=
  prem H hF hT (Nat.le_refl _) (by decide)

/-- The start at 118 is at the cut `c0`. -/
theorem startC (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) :
    At2 k (mS s d) 8 (fun _ ↦ False) (fun _ _ ↦ False) c0 (fun _ _ ↦ True) (startG itC (mS s d)) ⟨mS s d, Host.addrOf (k + c0.i)⟩ :=
  start_at (prem8 H hF hT) (Nat.le_refl _) (fun _ h ↦ h.elim) trivial

omit [Host] [End] in
/-- The cut's regions are a front part of S2's end's. -/
theorem rs_front (hA : CutOk A X.tk) {r : Nat} {p : Nat × Nat} (h : A.rs[r]? = some p) : rsE[r]? = some p ∧ r < A.rs.length := by
  have hl := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨?_, hl⟩
  rw [hA.rs.1, List.getElem?_take_of_lt hl] at h
  exact h

omit [Host] [End] in
theorem rs_low (hA : CutOk A X.tk) {r : Nat} (hr : r < A.rs.length) : A.rs[r]? = rsE[r]? :=
  (congrArg (·[r]?) hA.rs.1).trans (List.getElem?_take_of_lt hr)

section
variable (hX : X.Ok) (hA : CutOk A X.tk) (H : Grown G C σ d) (H2 : Grown2 s d σ σ2 d2 X.t) (hF : HostFacts G C) (hT : ThreadFacts C)

omit [End] in
include hA in
/-- The first 19 regions are the start's. -/
theorem low_regions {r : Nat} (hr : r < 19) : (A.regions (gC s d k X))[r]? = (c0.regions (startG itC (mS s d)))[r]? := by
  rw [Cut.regions_get, Cut.regions_get, rs_low hA (Nat.lt_of_lt_of_le hr (Nat.le_trans (by decide) hA.rs.2)), show rsE[r]? = c0.rs[r]? from (by decide +kernel : ∀ r < 19, rsE[r]? = c0.rs[r]?) r hr]
  cases hq : c0.rs[r]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [gC_start ((by decide : ∀ p ∈ c0.rs, p.1 < 21 ∨ 56 ≤ p.1 ∧ p.1 < 83) p (List.mem_of_getElem? hq))]

omit [End] in
include hA in
/-- The cut's regions: the start's, `.LCPI325_0`, the two arrays of `Vec`s, `.LCPI325_1`, the windows. -/
theorem region_cases {r : Nat} {b : BitVec 64} {n : Nat} (h : (A.regions (gC s d k X))[r]? = some (b, n)) :
    r < 19 ∧ (c0.regions (startG itC (mS s d)))[r]? = some (b, n) ∨ (r = 19 ∧ (b, n) = (addrOf ".LCPI325_0", 16) ∨ r = 22 ∧ (b, n) = (addrOf ".LCPI325_1", 16)) ∨
      (r = 20 ∧ (b, n) = (BitVec.ofNat 64 (adr 1), 864) ∨ r = 21 ∧ (b, n) = (BitVec.ofNat 64 (adr 2), 648) ∨ r = 23 ∧ (b, n) = (BitVec.ofNat 64 (adr 3), 3360)) := by
  by_cases hr : r < 19
  · exact .inl ⟨hr, low_regions hA hr ▸ h⟩
  rw [Cut.regions_get] at h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.1 h
  have hp := (rs_front hA hp).1
  have hl : r < 24 := (List.getElem?_eq_some_iff.1 hp).1
  have hc : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := Option.some.inj hp
  · exact .inr (.inl (.inl ⟨rfl, he.symm⟩))
  · exact .inr (.inr (.inl ⟨rfl, he.symm⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, he.symm⟩)))
  · exact .inr (.inl (.inr ⟨rfl, he.symm⟩))
  · exact .inr (.inr (.inr (.inr ⟨rfl, he.symm⟩)))

include H hF hT in
/-- A byte of a region of the start is none of the runtime's and data memory. -/
theorem kept_byte {x : BitVec 64 × Nat} (hx : x ∈ keptRegions itC (mS s d)) (hq : InRange x.1 x.2 q) : ¬ σ.own q ∧ ((dE s d).get? q).isSome :=
  have h := keep_off (prem8 H hF hT) (Nat.le_refl _) ⟨x, hx, hq⟩
  ⟨h.1, h.2.1⟩

omit [End] in
theorem low_kept {r : Nat} {b : BitVec 64} {n : Nat} (h : (c0.regions (startG itC (mS s d)))[r]? = some (b, n)) : (b, n) ∈ keptRegions itC (mS s d) :=
  List.mem_append_left _ (List.mem_of_getElem? (c0_regions itC (mS s d) ▸ h))

omit [End] in
theorem lcpi_kept {r : BitVec 64 × Nat} (h : r = (addrOf ".LCPI325_0", 16) ∨ r = (addrOf ".LCPI325_1", 16)) : r ∈ keptRegions itC (mS s d) :=
  List.mem_append_right _ (by simpa using h)

include H hF hT in
/-- The constants' regions do not wrap around and are apart from the frame and `IN_TASK`. -/
theorem lcpi_off (s : Seed) {r : BitVec 64 × Nat} (h : r = (addrOf ".LCPI325_0", 16) ∨ r = (addrOf ".LCPI325_1", 16)) :
    r.1.toNat + r.2 ≤ 2 ^ 64 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ (0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48) ∧ ¬ InRange itC 1 q := by
  have hl : LabOk σ 8 itC (mS s d) r.1 r.2 ∧ 0 < r.2 := by
    rcases h with rfl | rfl
    · exact ⟨lcpi0_ok (prem8 H hF hT) (Nat.le_refl _), (by decide : 0 < 16)⟩
    · exact ⟨lcpi1_ok (prem8 H hF hT) (Nat.le_refl _), (by decide : 0 < 16)⟩
  refine ⟨hl.1.1, hl.2, fun q hq ↦ ⟨fun hf ↦ ?_, fun hi ↦ ?_⟩⟩
  · refine hl.1.2.2.1 q ⟨_, List.mem_cons_self, ?_⟩ ⟨r, List.mem_cons_self, hq⟩
    show InRange (rspOf (mS s d) - BitVec.ofNat 64 8) 2896 q
    rw [rspS, show 0x100000#64 - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8 by decide]
    exact rgN' (by omega) (by decide)
  · exact hl.1.2.2.1 q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩ ⟨r, List.mem_cons_self, hq⟩

omit [End] in
include hX hA H2 in
/-- A byte that is none of the runtime's, of the frame and of `IN_TASK` is the start's. -/
theorem sameC (h0 : ¬ σ.own q) (h1 : ¬ (0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48)) (h2 : ¬ InRange itC 1 q) : (dC s d k X A d2).get? q = (dE s d).get? q := by
  by_contra hc
  rcases chgC hX hA H2 hc with h | h | h
  · exact h0 h
  · exact h1 h.2
  · exact h2 h

include hX hA H H2 hF hT in
/-- The start's regions but the frame and `IN_TASK` are unchanged. -/
theorem low_same {r : Nat} (hr : r ≠ 0) (hr4 : r ≠ 4) {b : BitVec 64} {n : Nat} (h : (c0.regions (startG itC (mS s d)))[r]? = some (b, n)) (hq : InRange b n q) :
    (dC s d k X A d2).get? q = (dE s d).get? q := by
  have hw := (startC (s := s) (k := k) H hF hT).wf
  have hb := inRange_bound rfl hq (hw.noWrap r b n h)
  refine sameC hX hA H2 (kept_byte H hF hT (low_kept h) hq).1 (fun hf ↦ ?_) fun hi ↦ ?_
  · have h0 := hw.disjointOf 0 r (rspOf (mS s d) - BitVec.ofNat 64 8) b 2896 n (by exact (by decide : 0 ∉ c0.ro)) (Ne.symm hr) rfl h
    rw [rspS, show (0x100000#64 - BitVec.ofNat 64 8).toNat = 0xFFFF8 by decide] at h0
    omega
  · have h0 := hw.disjointOf 4 r itC b 1 n (by exact (by decide : 4 ∉ c0.ro)) (Ne.symm hr4) rfl h
    obtain rfl := it_eq hi
    omega

omit [End] in
theorem low_pos {r : Nat} {b : BitVec 64} {n : Nat} (h : (c0.regions (startG itC (mS s d)))[r]? = some (b, n)) : 0 < n := by
  rw [Cut.regions_get] at h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  rw [← (Prod.mk.inj he).2]
  exact (by decide : ∀ p ∈ c0.rs, 0 < p.2) p (List.mem_of_getElem? hp)

omit [Host] [End] in
/-- The three blocks that are regions. -/
theorem three_blks {x : BitVec 64 × Nat} (h : x = (BitVec.ofNat 64 (adr 1), 864) ∨ x = (BitVec.ofNat 64 (adr 2), 648) ∨ x = (BitVec.ofNat 64 (adr 3), 3360)) (t : Nat) : x ∈ blks t := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  rcases h with rfl | rfl | rfl
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

include hX hA H H2 hF hT in
/-- A region is one of the start's or a constant's, or a block of the runtime's bytes. -/
theorem region_key {r : Nat} {b : BitVec 64} {n : Nat} (h : (A.regions (gC s d k X))[r]? = some (b, n)) : b.toNat + n ≤ 2 ^ 64 ∧ 0 < n ∧ ((r < 20 ∨ r = 22) ∧ (b, n) ∈ keptRegions itC (mS s d) ∨
    (r = 20 ∨ r = 21 ∨ r = 23) ∧ (b, n) ∈ blks X.t ∧ ∀ q, InRange b n q → σ.own q) := by
  rcases region_cases hA h with ⟨hr, h⟩ | h | h
  · exact ⟨(startC (s := s) (k := k) H hF hT).wf.noWrap r b n h, low_pos h, .inl ⟨.inl (by omega), low_kept h⟩⟩
  · have hl : (b, n) = (addrOf ".LCPI325_0", 16) ∨ (b, n) = (addrOf ".LCPI325_1", 16) := h.imp (·.2) (·.2)
    have := lcpi_off (s := s) H hF hT hl
    exact ⟨this.1, this.2.1, .inl ⟨by omega, lcpi_kept hl⟩⟩
  · have hm : (b, n) ∈ blks X.t := three_blks (h.imp (·.2) fun h ↦ h.imp (·.2) (·.2)) X.t
    have h1 := blks_at X.t hX.t _ hm
    dsimp only at h1
    exact ⟨by omega, h1.2.2, .inr ⟨by omega, hm, (blk2 hX H2 hm).2⟩⟩

include hX hA H H2 hF hT in
theorem wfC : (A.envAt k (gC s d k X) (mC s d k X A d2)).WFRo := by
  have hw := (startC (s := s) (k := k) H hF hT).wf
  have key := fun {r b n} (h : (A.regions (gC s d k X))[r]? = some (b, n)) ↦ region_key hX hA H H2 hF hT h
  refine ⟨fun r b n h ↦ (key h).1, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hro hne h h' ↦ ?_⟩
  · have hq : InRange b n (b + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rcases (key h).2.2 with ⟨-, hm⟩ | ⟨-, hm, -⟩
    · exact keptC hX hA H2 hF _ (kept_byte H hF hT hm hq).2
    · exact someCut hX hA hF (List.mem_append_left _ hm) hq
  · obtain ⟨w1, p1, k1⟩ := key h
    obtain ⟨w2, p2, k2⟩ := key h'
    have hro' : r = 0 ∨ r = 4 ∨ 20 ≤ r ∧ r ≠ 22 := by
      have : r < (A.regions (gC s d k X)).length := (List.getElem?_eq_some_iff.1 h).1
      rw [Cut.regions, List.length_map] at this
      exact hA.ro r this hro
    rcases k1 with ⟨c1, m1⟩ | ⟨c1, m1, o1⟩ <;> rcases k2 with ⟨c2, m2⟩ | ⟨c2, m2, o2⟩
    · rcases region_cases hA h with ⟨hr, h1⟩ | h1 | h1
      · rcases region_cases hA h' with ⟨-, h2⟩ | h2 | h2
        · refine hw.disjointOf r r' b b' n n' ?_ hne h1 h2
          rcases hro' with rfl | rfl | hx
          · exact (by decide : 0 ∉ c0.ro)
          · exact (by decide : 4 ∉ c0.ro)
          · omega
        · refine ProverAsm.Witness.WriterCut.apart_of w1 w2 p1 p2 fun q q1 q2 ↦ ?_
          have a2 := (lcpi_off (s := s) H hF hT (r := (b', n')) (h2.imp (·.2) (·.2))).2.2 q q2
          rcases hro' with rfl | rfl | hx
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
            have q1 : InRange (startG itC (mS s d) 17) 2896 q := q1
            rw [start17] at q1
            have := rgN q1 (by decide)
            omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
            exact a2.2 q1
          · omega
        · omega
      · omega
      · omega
    · exact ProverAsm.Witness.WriterCut.apart_of w1 w2 p1 p2 fun q q1 q2 ↦ (kept_byte H hF hT m1 q1).1 (o2 q q2)
    · exact ProverAsm.Witness.WriterCut.apart_of w1 w2 p1 p2 fun q q1 q2 ↦ (kept_byte H hF hT m2 q2).1 (o1 q q1)
    · have hp := blks_apart X.t hX.t
      have hb : ∀ {r b n}, (A.regions (gC s d k X))[r]? = some (b, n) → r = 20 ∨ r = 21 ∨ r = 23 → r = 20 ∧ (b, n) = (BitVec.ofNat 64 (adr 1), 864) ∨ r = 21 ∧ (b, n) = (BitVec.ofNat 64 (adr 2), 648) ∨
          r = 23 ∧ (b, n) = (BitVec.ofNat 64 (adr 3), 3360) := fun h hr ↦ by
        rcases region_cases hA h with h | h | h
        · omega
        · omega
        · exact h
      have ha : (BitVec.ofNat 64 (adr 1)).toNat + 864 ≤ (BitVec.ofNat 64 (adr 2)).toNat ∧ (BitVec.ofNat 64 (adr 2)).toNat + 648 ≤ (BitVec.ofNat 64 (adr 3)).toNat := by decide +kernel
      rcases hb h c1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hb h' c2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2 <;> first | exact absurd rfl hne | omega

/-! ## The words -/

omit [End] in
include hA in
theorem base_low {r : Nat} (hr : r < 19) (D : MachineData) : (A.envAt k (gC s d k X) D).base r = (c0.envAt k (startG itC (mS s d)) (mS s d)).base r := by
  show (Option.map _ ((A.regions (gC s d k X))[r]?)).getD 0 = (Option.map _ ((c0.regions (startG itC (mS s d)))[r]?)).getD 0
  rw [low_regions hA hr]

omit [End] in
include hA in
theorem base_E {r : Nat} (hr : r < A.rs.length) (D : MachineData) : (A.envAt k (gC s d k X) D).base r = (Option.map (fun p ↦ gC s d k X p.1) rsE[r]?).getD 0 := by
  show (Option.map _ ((A.regions (gC s d k X))[r]?)).getD 0 = _
  rw [Cut.regions_get, rs_low hA hr, Option.map_map]
  rfl

/-- The start's pool: `TOPOLOGY`'s counts and word, no panic. -/
theorem topoC (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) :
    (gC s d k X 84).toNat + (gC s d k X 85).toNat = 2 ∧ WordAt (dE s d) (addrOf topologyLabel) 8 (gC s d k X 84).toNat ∧ WordAt (dE s d) (addrOf topologyLabel + 8#64) 8 (gC s d k X 85).toNat ∧
      WordAt (dE s d) (addrOf topologyLabel + 16#64) 4 0 ∧ WordAt (dE s d) (addrOf globalPanicCountLabel) 8 0 := by
  have hr := (readyE (s := s) H hF hT).1
  have hp := hr.2.2.2.2.2.2.2.2
  obtain ⟨⟨p, e, h1, h2, h0, h3, -⟩, -⟩ := hr
  have e1 : (gC s d k X 84).toNat = p := by
    show (BitVec.ofNat 64 (wordOf (dE s d) (addrOf topologyLabel) 8)).toNat = p
    rw [h1.2, nat_ofNat (by omega)]
  have e2 : (gC s d k X 85).toNat = e := by
    show (BitVec.ofNat 64 (wordOf (dE s d) (addrOf topologyLabel + 8#64) 8)).toNat = e
    rw [h2.2, nat_ofNat (by omega)]
  exact ⟨by rw [e1, e2]; exact h3.symm, e1 ▸ h1, e2 ▸ h2, h0, hp⟩

include hX hA H H2 hF hT in
theorem staticC : ∀ x ∈ staticW.take 6, ∀ i < x.n,
    (dC s d k X A d2).get? ((A.envAt k (gC s d k X) (mC s d k X A d2)).base x.r + BitVec.ofNat 64 (x.off + i)) = some (Sym.byteOf (x.v.eval (A.envAt k (gC s d k X) (mC s d k X A d2))) i) := by
  obtain ⟨-, t1, t2, t3, t4⟩ := topoC (s := s) (k := k) (X := X) H hF hT
  have h9 : (A.envAt k (gC s d k X) (mC s d k X A d2)).base 9 = addrOf topologyLabel := base_low hA (by decide) _
  have h11 : (A.envAt k (gC s d k X) (mC s d k X A d2)).base 11 = addrOf globalPanicCountLabel := base_low hA (by decide) _
  have h19 : (A.envAt k (gC s d k X) (mC s d k X A d2)).base 19 = addrOf ".LCPI325_0" := base_E hA (Nat.lt_of_lt_of_le (by decide : 19 < 20) hA.rs.2) _
  have s9 : ∀ o n, o + n ≤ 20 → ∀ i < n, (dC s d k X A d2).get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = (dE s d).get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n ho i hi ↦ low_same (r := 9) (b := addrOf topologyLabel) (n := 20) hX hA H H2 hF hT (by decide) (by decide) rfl (by rw [add_ofNat_add]; exact ProverAsm.Runtime.inRange_add (by omega))
  have s11 : ∀ i < 8, (dC s d k X A d2).get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) = (dE s d).get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ low_same (r := 11) (b := addrOf globalPanicCountLabel) (n := 8) hX hA H H2 hF hT (by decide) (by decide) rfl (ProverAsm.Runtime.inRange_add hi)
  have hl : ∀ i < 16, (dC s d k X A d2).get? (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) = (dE s d).get? (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq : InRange (addrOf ".LCPI325_0") 16 (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    have h := (lcpi_off (s := s) H hF hT (r := (addrOf ".LCPI325_0", 16)) (.inl rfl)).2.2 _ hq
    exact sameC hX hA H2 (kept_byte (s := s) H hF hT (lcpi_kept (.inl rfl)) hq).1 h.1 h.2
  have ht := (lcpi0_table (prem8 (s := s) H hF hT)).1.1
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  refine List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_,
    List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩
  · rw [show (A.envAt k (gC s d k X) (mC s d k X A d2)).base (9 : Nat) = _ from h9]
    refine known_at (v := gC s d k X 84) ?_ hi
    exact WordAt.of_agree (by rw [z]; exact t1) (s9 0 8 (by decide))
  · rw [show (A.envAt k (gC s d k X) (mC s d k X A d2)).base (9 : Nat) = _ from h9]
    exact known_at (v := gC s d k X 85) (WordAt.of_agree t2 (s9 8 8 (by decide))) hi
  · rw [show (A.envAt k (gC s d k X) (mC s d k X A d2)).base (9 : Nat) = _ from h9]
    exact known_at (v := 0#64) (WordAt.of_agree t3 (s9 16 4 (by decide))) hi
  · rw [show (A.envAt k (gC s d k X) (mC s d k X A d2)).base (11 : Nat) = _ from h11]
    refine known_at (v := 0#64) ?_ hi
    rw [z]
    exact WordAt.of_agree t4 s11
  · rw [show (A.envAt k (gC s d k X) (mC s d k X A d2)).base (19 : Nat) = _ from h19]
    have hi : i < 8 := hi
    rw [show (0 : Nat) + i = i from Nat.zero_add i, hl i (by omega)]
    exact (ht i (by show i < 16; omega)).trans (congrArg some (nib_lo i hi))
  · rw [show (A.envAt k (gC s d k X) (mC s d k X A d2)).base (19 : Nat) = _ from h19]
    have hi : i < 8 := hi
    rw [hl (8 + i) (by omega)]
    exact (ht (8 + i) (by show 8 + i < 16; omega)).trans (congrArg some (nib_hi i hi))

omit [End] in
/-- The words of an array of `Vec`s in memory. -/
theorem vecsC {r j n Q : Nat} {buf : Nat → BitVec 64} {D : DataMem} {E : Sym.Env} (hb : E.base r = BitVec.ofNat 64 Q) (h96 : E.vars 96 = 512#64) (hg : ∀ i < n, E.vars (j + i) = buf i)
    (hv : ∀ i < n, VecX D (off (BitVec.ofNat 64 Q) (24 * i)) (buf i) 512) : ∀ x ∈ vecsW r j n, ∀ i < x.n, D.get? (E.base x.r + BitVec.ofNat 64 (x.off + i)) = some (Sym.byteOf (x.v.eval E) i) := by
  intro x hx i hi
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  have hc := List.mem_range.1 hc
  obtain ⟨⟨cap, -, h8, h16, -⟩, h0⟩ := hv c hc
  have w := fun {b : BitVec 64} {m : Nat} (h : UsizeAt D b m) ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [hb, show (Sym.var 96).eval E = 512#64 from h96]
    exact known_at (v := 512#64) (w h0) hi
  · rw [hb, show (Sym.var (j + c)).eval E = buf c from hg c hc]
    have h := w h8
    rw [off, off, add_ofNat_add] at h
    exact known_at h hi
  · rw [hb, show (Sym.var 96).eval E = 512#64 from h96]
    have h := w h16
    rw [off, off, add_ofNat_add] at h
    exact known_at (v := 512#64) h hi

include hX hA H H2 hF hT in
/-- **The cut's words are in memory.** -/
theorem knownC : ∀ x ∈ A.words, ∀ i < x.n,
    (dC s d k X A d2).get? ((A.envAt k (gC s d k X) (mC s d k X A d2)).base x.r + BitVec.ofNat 64 (x.off + i)) = some (Sym.byteOf (x.v.eval (A.envAt k (gC s d k X) (mC s d k X A d2))) i) := by
  intro x hx i hi
  obtain ⟨hs, hc⟩ := hA.words x hx
  rcases hc with ⟨hr, hn⟩ | ⟨h0, hr, hr0⟩ | h | rfl | ⟨he, h⟩
  · -- the frame's
    have he : (BitVec.ofNat 64 (0xFFFF8 + x.off), 8, [(x.v.eval (A.envAt k (gC s d k X) (mS s d))).toNat].flatMap w) ∈ entsC s d k X A :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using hr⟩, rfl⟩))
    have h := wordAt_ws (holdCut (d2 := d2) hX hA hF he) 0 _ (by exact Nat.zero_lt_one) (by exact (BitVec.add_zero _).symm) rfl (BitVec.isLt _)
    rw [hr, show (A.envAt k (gC s d k X) (mC s d k X A d2)).base 0 = BitVec.ofNat 64 0xFFFF8 from (base_low hA (by decide) _).trans start17,
      still_eval (e := A.envAt k (gC s d k X) (mC s d k X A d2)) (e' := A.envAt k (gC s d k X) (mS s d)) rfl rfl x.v hs]
    refine known_at (n := 8) ?_ (hn ▸ hi)
    rw [← BitVec.ofNat_add]
    exact h
  · -- the start's
    have hm := (startC (s := s) (k := k) H hF hT).m.known x h0 i hi
    have hv : x.v.eval (A.envAt k (gC s d k X) (mC s d k X A d2)) = x.v.eval (c0.envAt k (startG itC (mS s d)) (mS s d)) := by
      have hl : ∀ y ∈ c0.words, y.r ≠ 0 → (match y.v with | .lit _ | .label _ => true | _ => false) = true := by decide +kernel
      have := hl x h0 hr0
      generalize x.v = v at this ⊢
      cases v <;> first | rfl | exact absurd this Bool.false_ne_true
    rw [base_low hA hr, hv, ← hm]
    have hc : ∀ y ∈ c0.words, y.r ≠ 4 ∧ ((c0.rs[y.r]?).any fun p ↦ decide (y.off + y.n ≤ p.2)) = true := by decide +kernel
    obtain ⟨h4, hc⟩ := hc x h0
    cases hp : c0.rs[x.r]? with
    | none => rw [hp] at hc; exact absurd hc Bool.false_ne_true
    | some p =>
      rw [hp] at hc
      have hR : (c0.regions (startG itC (mS s d)))[x.r]? = some (startG itC (mS s d) p.1, p.2) := by rw [Cut.regions_get, hp]; rfl
      refine low_same hX hA H H2 hF hT hr0 h4 hR ?_
      have hbb : (c0.envAt k (startG itC (mS s d)) (mS s d)).base x.r = startG itC (mS s d) p.1 := by
        show (Option.map _ ((c0.regions (startG itC (mS s d)))[x.r]?)).getD 0 = _
        rw [hR]; rfl
      rw [hbb]
      have hc : x.off + x.n ≤ p.2 := by simpa using hc
      exact ProverAsm.Runtime.inRange_add (by omega)
  · exact staticC hX hA H H2 hF hT x h i hi
  · -- `IN_TASK`
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have h := holdCut (s := s) (d := d) (k := k) (d2 := d2) hX hA hF (e := (itC, 1, [UInt8.ofNat X.tk])) (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) 0 (by exact Nat.zero_lt_one)
    rw [show (A.envAt k (gC s d k X) (mC s d k X A d2)).base 4 = itC from base_low hA (by decide) _]
    refine h.trans (congrArg some ?_)
    have ht := hX.tk
    show UInt8.ofNat X.tk = Sym.byteOf (BitVec.ofNat 64 X.tk) 0
    obtain h | h : X.tk = 0 ∨ X.tk = 1 := by omega
    all_goals rw [h]; decide
  · have hb := bufC (k := k) (A := A) (s := s) hX hA H H2 hF hT
    have hw := fun i hi ↦ steps_eq (s := s) (d := d) ▸ hb.words i hi
    have hv := fun i hi ↦ steps_eq (s := s) (d := d) ▸ hb.inputs i hi
    rcases h with h | h
    · refine vecsC (n := 36) (Q := adr 1) (buf := baC.words) (base_E (r := 20) hA (by omega) _) rfl (fun i hi ↦ ?_) hw x h i hi
      show gC s d k X (101 + i) = _
      unfold gC
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 101 + i - 101 = i by omega]
    · refine vecsC (n := 27) (Q := adr 2) (buf := baC.inputs) (base_E (r := 21) hA (by omega) _) rfl (fun i hi ↦ ?_) hv x h i hi
      show gC s d k X (137 + i) = _
      unfold gC
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 137 + i - 137 = i by omega]

/-! ## The state at the cut -/

include hX hA H H2 hF hT in
theorem matchC : Sym.Match (A.envAt k (gC s d k X) (mC s d k X A d2)) A.S (mC s d k X A d2) := by
  refine Cut2.match_of (ret := (Host.addrOf (k + A.ret)).toBitVec) (fun p hp ↦ ?_) (knownC hX hA H H2 hF hT) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ absurd (hA.vregs ▸ h) List.not_mem_nil) ?_
  · obtain ⟨hs, hl⟩ := hA.regs p hp
    rw [mC_reg, look, hl]
    exact still_eval (e := A.envAt k (gC s d k X) (mS s d)) (e' := A.envAt k (gC s d k X) (mC s d k X A d2)) rfl rfl p.2 hs
  · rw [hA.labels] at hp
    have hl : p.2 < 19 := (by decide +kernel : ∀ p ∈ labs1, p.2 < 19) p hp
    refine (base_low hA hl (mC s d k X A d2)).trans ?_
    have hc : ∀ p ∈ labs1, (Option.map (·.1) ((c0.regions (startG itC (mS s d)))[p.2]?)).getD 0 = (Kraken.Labels.label! p.1).toBitVec := by
      repeat' first | exact fun _ h ↦ absurd h List.not_mem_nil | refine List.forall_mem_cons.2 ⟨rfl, ?_⟩
    exact hc p hp
  · rcases hA.aliases q hq with h | ⟨h, he⟩
    · simp only [aliasD, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 0) (base_E (r := 19) hA (Nat.lt_of_lt_of_le (by decide : 19 < 20) hA.rs.2) (mC s d k X A d2)).symm)
        exact (BitVec.add_zero _).symm
      · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 0) (base_low (r := 4) hA (by decide) (mC s d k X A d2)).symm)
        exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.1 h
      refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 0) (base_E (r := 22) hA (by omega) (mC s d k X A d2)).symm)
      exact (BitVec.add_zero _).symm
  · exact boundsD_at (prem8 (s := s) H hF hT) (startC (s := s) (k := k) H hF hT) ((rs_low hA (Nat.lt_of_lt_of_le (by decide) hA.rs.2)).trans rfl) ((rs_low hA (Nat.lt_of_lt_of_le (by decide : 19 < 20) hA.rs.2)).trans rfl) hA.bounds (gC17.trans start17.symm) rfl (mC s d k X A d2)

omit [End] in
theorem fixedC (h : Fixed (mS s d) 8 (startG itC (mS s d))) : Fixed (mS s d) 8 (gC s d k X) :=
  ⟨fun r ↦ (gC_start (.inl (by cases r <;> decide))).trans (h.regs r), (gC_start (by decide)).trans h.ret, by rw [gC_start (by decide)]; exact h.base⟩

/-- The state at the cut: directive `A.i` of the code placed at `k`. -/
noncomputable def stC (s : Seed) (d : DataMem) (k : Nat) (X : Cont) (A : Cut2) (d2 : DataMem) : MachineState := ⟨mC s d k X A d2, Host.addrOf (k + A.i)⟩

include hX hA H H2 hF hT in
/-- **The state is at a cut that says nothing of the frame.** -/
theorem atT_of (hb : A.born = List.range A.rs.length) {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (gC s d k X) (mC s d k X A d2)) :
    ProverAsm.Layout.X64.Build.T.AtT k (mS s d) A P (gC s d k X) (stC s d k X A d2) where
  pc := rfl
  fixed := fixedC (startC (k := k) H hF hT).fixed
  wf := wfC hX hA H H2 hF hT
  m := matchC hX hA H H2 hF hT
  kept := Kept.toRel (keptC hX hA H2 hF)
  frame := fun p hp ↦ absurd (.inr (.inr (.inl trivial))) hp
  outer := fun r b n h hn ↦ absurd (by
    rw [hb, List.mem_range]
    have : r < (A.regions (gC s d k X)).length := (List.getElem?_eq_some_iff.1 h).1
    rwa [Cut.regions, List.length_map] at this) hn
  born := fun _ _ _ _ _ _ _ ↦ .inl trivial
  p := hP

include hX hA H H2 hF hT in
/-- **The state is at a cut with its dirty ranges**: the frame's words miss the word at `480`, and the blocks' regions are born. -/
theorem atB_of {a : BuildArgs} (hb : ∀ r, r ∈ A.born ↔ r < A.rs.length ∧ (r = 20 ∨ r = 21 ∨ r = 23)) (hd : ∀ q ∈ dirtyD, q ∈ A.dirty)
    (hw : ∀ r ∈ frameLay A, r.1.toNat + r.2 ≤ 0xFFFF8 + 480 ∨ 0xFFFF8 + 488 ≤ r.1.toNat) {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (gC s d k X) (mC s d k X A d2)) :
    AtB k σ 2 (scW C) a itC (mS s d) A P (gC s d k X) (stC s d k X A d2) where
  pc := rfl
  fixed := fixedC (startC (k := k) H hF hT).fixed
  wf := wfC hX hA H H2 hF hT
  m := matchC hX hA H H2 hF hT
  kept := Kept.toRel (keptC hX hA H2 hF)
  frame := fun p hp ↦ by
    by_contra hc
    refine hp ?_
    rcases chgC hX hA H2 hc with h | ⟨⟨r, hr, hq⟩, h1, h2⟩ | h
    · exact .inr (.inr (.inl fun hk ↦ (keep_off (prem8 H hF hT) (Nat.le_refl _) hk).1 h))
    · refine .inl ?_
      have h0 : (A.regions (gC s d k X))[0]? = some (BitVec.ofNat 64 0xFFFF8, 2896) := by
        rw [low_regions hA (by decide), ← start17 (s := s) (d := d)]
        rfl
      have h3 := hw r hr
      have h4 := hA.layAt r hr
      have h5 := inRange_bound rfl hq (by omega)
      have e : (BitVec.ofNat 64 0xFFFF8).toNat = 0xFFFF8 := by decide
      rcases h3 with h3 | h3
      · exact ⟨(0, 0, 480), hd _ (by decide), _, _, h0, by dsimp only; rw [e]; omega, by dsimp only; rw [e]; omega⟩
      · exact ⟨(0, 488, 2896), hd _ (by decide), _, _, h0, by dsimp only; rw [e]; omega, by dsimp only; rw [e]; omega⟩
    · have h4 : (A.regions (gC s d k X))[4]? = some (itC, 1) := by
        rw [low_regions hA (by decide)]
        rfl
      obtain rfl := it_eq h
      exact .inl ⟨(4, 0, 1), hd _ (by decide), _, _, h4, by dsimp only; omega, by dsimp only; omega⟩
  outer := fun r b n h hn i hi ho ↦ by
    have hq : InRange b n (b + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rcases (region_key hX hA H H2 hF hT h).2.2 with ⟨-, hm⟩ | ⟨hr, -⟩
    · exact ho ⟨_, hm, hq⟩
    · rw [Cut.regions_get] at h
      obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 h
      exact hn ((hb r).2 ⟨(rs_front hA hp).2, hr⟩)
  born := fun r hr b n h i hi ↦ by
    have hq : InRange b n (b + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rcases (region_key hX hA H H2 hF hT h).2.2 with ⟨hx, -⟩ | ⟨-, -, ho⟩
    · have := ((hb r).1 hr).2
      omega
    · exact .inl fun hk ↦ (keep_off (prem8 H hF hT) (Nat.le_refl _) hk).1 (ho _ hq)
  p := hP

end

end

#guard_axioms atT_of
#guard_axioms atB_of

end ProverX64V3Clmul.Runtime.Witness.BuildRun
