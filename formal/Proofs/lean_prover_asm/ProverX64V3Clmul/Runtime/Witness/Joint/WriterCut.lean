module

public import ProverX64V3Clmul.Runtime.Witness.Joint.CutMem
import ProverAsm.Layout.X64.Build.Start
import ProverAsm.Heavy

/-!
# A state at the committed writer's start with a pool of two threads (x86-64)

**`atU`**: the state `sU` is at the cut `c1856` of `prove_execution` with the facts `S3.PD`, from the start `mK` of `WriterStart.lean`, on each host with the facts of `HostFacts` and `ThreadFacts`. So the writer of the committed `KECCAK` witness has a start with two threads and a pool that is set up.

- The trace has no `KECCAK` block: the committed witness has `2 ^ 9` rows, all of the padding block, and the padding lanes are in memory.
- The memory and the ghosts are those of `CutMem.lean`.

**What it does not show**: that a run from the start comes to this state.
-/

namespace ProverAsm.Witness.WriterCut

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp length_ws usz_ws wordAt_ws wordOf_ws inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL dL bufs own_sub HeapOk heapL dL_some dL_get)
open ProverAsm.Witness.ColdFill
open ProverAsm.Witness.WriterStart
open ProverAsm.Model.Witness.Columns
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S3

set_option maxRecDepth 100000

@[expose] public section

section
variable [Host] [End] {G C : Label → Nat} {k : Nat} {q : BitVec 64}

/-! ## The facts of the cut -/

/-- `TOPOLOGY`'s two counts add to two. -/
theorem topoU (hF : HostFacts G C) (hT : ThreadFacts C) : (gU G C k 84).toNat + (gU G C k 85).toNat = 2 := by
  obtain ⟨⟨p, e, h1, h2, -, h3, -⟩, -⟩ := (readyK hF hT).1
  show (BitVec.ofNat 64 (wordOf (dK G C) (addrOf topologyLabel) 8)).toNat + (BitVec.ofNat 64 (wordOf (dK G C) (addrOf topologyLabel + 8#64) 8)).toNat = 2
  rw [h1.2, h2.2, nat_ofNat (by omega), nat_ofNat (by omega)]
  exact h3.symm

/-- The ghosts below `83` that the cut does not set are the start's. -/
theorem gU_start {j : Nat} (h : j < 21 ∨ 56 ≤ j ∧ j < 83) : gU G C k j = startG itW (mK G C) j := by
  unfold gU
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  split <;> first | omega | rfl

theorem gU18 : gU G C k 18 = startG itW (mK G C) 18 := gU_start (by decide)

theorem pbU (hF : HostFacts G C) (hT : ThreadFacts C) : PB k itW (mK G C) (gU G C k) (mU G C k) :=
  ⟨rfl, gU18, rfl, rfl, fun _ h1 h2 ↦ ite_eq_left (h1.imp id fun h ↦ ⟨h, h2⟩), by rw [gU26 hF hT]; decide, by rw [show gU G C k 22 = BitVec.ofNat 64 (adr 0) from rfl]; decide +kernel⟩

theorem doneU (hF : HostFacts G C) (hT : ThreadFacts C) : Done (gU G C k) (mU G C k) (ProverAsm.Layout.X64.Build.nOf (gU G C k)) := fun i hi ↦ by
  have h := holdC (G := G) (C := C) (k := k) (List.mem_of_getElem? (i := 0) rfl)
  obtain rfl : i = 0 := by
    have : i < (gU G C k 26).toNat := hi
    rw [gU26 hF hT] at this
    omega
  exact wordAt_ws h 0 1 (by decide) rfl rfl (by decide)

theorem stepsU : gU G C k 96 = BitVec.ofNat 64 (stepsOf argsK) ∧ stepsOf argsK < 2 ^ 61 := ⟨rfl, by decide⟩

theorem logU : gU G C k 93 = BitVec.ofNat 64 (argsK.stackLayout.taus.getD LeanVM.Protocol.Verifier.opKeccak 0) := rfl

theorem qlenU : committedLen argsK.stackLayout.mu argsK.stackLayout.nLanes = some (gU G C k 94).toNat :=
  (by decide : committedLen 17 16 = some (32768#64).toNat)

theorem mlogU : gU G C k 100 = UnOp.apply .ctz .W64 (gU G C k 24) := rfl

theorem addrsU : ∀ j ∈ [95, 98, 99], gU G C k j ≠ 0 ∧ (gU G C k j).toNat % 8 = 0 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact (by decide +kernel : (BitVec.ofNat 64 (adr 4) ≠ 0 ∧ (BitVec.ofNat 64 (adr 4)).toNat % 8 = 0) ∧ (BitVec.ofNat 64 (adr 1) ≠ 0 ∧ (BitVec.ofNat 64 (adr 1)).toNat % 8 = 0) ∧
    BitVec.ofNat 64 (adr 2) ≠ 0 ∧ (BitVec.ofNat 64 (adr 2)).toNat % 8 = 0)

theorem baseU (hF : HostFacts G C) (hT : ThreadFacts C) : BaseK 2 k argsK tbP itW (mK G C) (gU G C k) (mU G C k) :=
  ⟨⟨pbU hF hT, rfl, topoU hF hT, rfl, rfl, stepsU, logU, qlenU, doneU hF hT, mlogU, addrsU⟩, rfl⟩

omit [Host] [End] in
theorem blk68 : ((adr 68 - 16, 204800) : Nat × Nat) ∈ blks := by decide +kernel

theorem padU (hF : HostFacts G C) (hT : ThreadFacts C) : S3.PadAt σL 2 (scW C) (mK G C) (gU G C k) σU baU bU (mU G C k) where
  live := (grants_live _ _ _ _).2 (.inr ⟨_, blk68, by show (BitVec.ofNat 64 (adr 68), 204800) = (BitVec.ofNat 64 (adr 68 - 16 + 16), 204800); rw [show adr 68 - 16 + 16 = adr 68 by decide +kernel]⟩)
  cap := ⟨(by decide : blockLanesWords 12 ≤ (25600#64).toNat), (by decide : (25600#64).toNat < 2 ^ 63)⟩
  len := rfl
  line i _ h := by
    refine WarmProve.no_line (i := i) (q := BitVec.ofNat 64 (adr 68)) ?_
    show InRange (lineBlock ((scW C).lines i)).1 (lineBlock ((scW C).lines i)).2 _
    rw [← h]
    exact ProverAsm.Runtime.inRange_self (by exact (by decide : 0 < 204800))
  loose q hq := by
    have h : InRange (BitVec.ofNat 64 (adr 68 - 16 + 16)) 204800 q := by rw [show adr 68 - 16 + 16 = adr 68 by decide +kernel]; exact hq
    have := block_at blk68 h
    exact .inl (.inl (freeL hF this.1 this.2))
  apart x hx := by
    rw [blocksU hF hT] at hx
    have h := blocks_apart
    rw [show blks = blks.take 68 ++ [(adr 68 - 16, 204800)] by decide +kernel, List.map_append, List.pairwise_append] at h
    have := h.2.2 x hx _ List.mem_cons_self
    rwa [show blkOf (adr 68 - 16, 204800) = (gU G C k 207, 8 * (gU G C k 206).toNat) by
      show (BitVec.ofNat 64 (adr 68 - 16 + 16), 204800) = (BitVec.ofNat 64 (adr 68), 204800); rw [show adr 68 - 16 + 16 = adr 68 by decide +kernel]] at this
  words i hi := by
    have hi : i < 25600 := hi
    have h := holdC (G := G) (C := C) (k := k) (List.mem_of_getElem? (i := 4) rfl)
    exact wordAt_ws h i _ (by rw [List.length_map, List.length_range]; exact hi) rfl (by rw [List.getElem_map, List.getElem_range]; rfl) (UInt64.toNat_lt _)

theorem gU29 : gU G C k 29 = 0 := by
  have h : UsizeAt (dK G C) (ProverAsm.Witness.LayoutBuild.bk + 16#64) 0 := uszAt k_bk 2 0 rfl rfl (by decide)
  exact ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (env := c0.envAt k (startG itW (mK G C)) (mK G C)) (r := 2) (off := 16) (ProverAsm.Bus.X64.wordAt_of_usizeAt h)

/-- **The facts at the cut.** -/
theorem pdU (hF : HostFacts G C) (hT : ThreadFacts C) {B S : Nat} :
    S3.PD none (wrt B) S σL 2 pE wE cellW (scW C) argsK k tbP (mK G C) (gU G C k) (mU G C k) :=
  ⟨9, ⟨by decide +kernel, by decide, by decide, by decide, by decide, gU29, rfl, rfl, rfl, rfl, by decide⟩,
    .inr ⟨⟨rfl, rfl⟩, by unfold S3.Past3; decide, baseU hF hT, bU, WriterStart.winsK, splitU, by decide +kernel, by decide +kernel, by
      show baU.q = baU.q + BitVec.ofNat 64 (8 * (WriterStart.winsK.getD 5 Win.empty).off)
      rw [show (WriterStart.winsK.getD 5 Win.empty).off = 0 by decide +kernel]; exact (BitVec.add_zero _).symm, σU, baU, pastU hF hT, bufU hF hT, padU hF hT⟩⟩

/-! ## The regions -/

theorem start17 : startG itW (mK G C) 17 = BitVec.ofNat 64 0xFFFF8 := by exact (by decide : 0x100000#64 - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8)

theorem gU17 : gU G C k 17 = BitVec.ofNat 64 0xFFFF8 := (gU_start (by decide)).trans start17

/-- The start at 118 is at the cut `c0`. -/
theorem startU (hF : HostFacts G C) (hT : ThreadFacts C) :
    At2 k (mK G C) 8 (fun _ ↦ False) (fun _ _ ↦ False) c0 (fun _ _ ↦ True) (startG itW (mK G C)) ⟨mK G C, Host.addrOf (k + c0.i)⟩ :=
  start_at (preU hF hT) (Nat.le_refl _) (fun _ h ↦ h.elim) trivial

/-- The first 19 regions are the start's. -/
theorem low_regions {r : Nat} (hr : r < 19) : (c1856.regions (gU G C k))[r]? = (c0.regions (startG itW (mK G C)))[r]? := by
  rw [Cut.regions_get, Cut.regions_get, show c1856.rs[r]? = c0.rs[r]? from (by decide +kernel : ∀ r < 19, c1856.rs[r]? = c0.rs[r]?) r hr]
  cases hq : c0.rs[r]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [gU_start ((by decide : ∀ p ∈ c0.rs, p.1 < 21 ∨ 56 ≤ p.1 ∧ p.1 < 83) p (List.mem_of_getElem? hq))]

/-- The cut's regions: the start's, `.LCPI325_0`, the two arrays of `Vec`s, `.LCPI325_1`, the windows. -/
theorem region_cases {r : Nat} {b : BitVec 64} {n : Nat} (h : (c1856.regions (gU G C k))[r]? = some (b, n)) :
    r < 19 ∧ (c0.regions (startG itW (mK G C)))[r]? = some (b, n) ∨ (r = 19 ∧ (b, n) = (addrOf ".LCPI325_0", 16) ∨ r = 22 ∧ (b, n) = (addrOf ".LCPI325_1", 16)) ∨
      (r = 20 ∧ (b, n) = (BitVec.ofNat 64 (adr 1), 864) ∨ r = 21 ∧ (b, n) = (BitVec.ofNat 64 (adr 2), 648) ∨ r = 23 ∧ (b, n) = (BitVec.ofNat 64 (adr 3), 3360)) := by
  by_cases hr : r < 19
  · exact .inl ⟨hr, low_regions hr ▸ h⟩
  have hl : r < 24 := by
    have := (List.getElem?_eq_some_iff.1 h).1
    rwa [Cut.regions, List.length_map, show c1856.rs.length = 24 by decide +kernel] at this
  have hc : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  · exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)))
  · exact .inr (.inl (.inr ⟨rfl, (Option.some.inj h).symm⟩))
  · exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)))

/-- A byte of a region of the start is none of the runtime's and data memory. -/
theorem kept_byte (hF : HostFacts G C) (hT : ThreadFacts C) {x : BitVec 64 × Nat} (hx : x ∈ keptRegions itW (mK G C)) (hq : InRange x.1 x.2 q) : ¬ σL.own q ∧ ((dK G C).get? q).isSome :=
  have h := keep_off (preU hF hT) (Nat.le_refl _) ⟨x, hx, hq⟩
  ⟨h.1, h.2.1⟩

theorem low_kept {r : Nat} {b : BitVec 64} {n : Nat} (h : (c0.regions (startG itW (mK G C)))[r]? = some (b, n)) : (b, n) ∈ keptRegions itW (mK G C) :=
  List.mem_append_left _ (List.mem_of_getElem? (c0_regions itW (mK G C) ▸ h))

theorem lcpi_kept {r : BitVec 64 × Nat} (h : r = (addrOf ".LCPI325_0", 16) ∨ r = (addrOf ".LCPI325_1", 16)) : r ∈ keptRegions itW (mK G C) :=
  List.mem_append_right _ (by simpa using h)

omit [End] in
theorem lcpi_at (hF : HostFacts G C) {r : BitVec 64 × Nat} (h : r = (addrOf ".LCPI325_0", 16) ∨ r = (addrOf ".LCPI325_1", 16)) (hq : InRange r.1 r.2 q) :
    0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 ∨ q.toNat < 4744 := by
  have hr : r ∈ proveImageAll.fixed := by
    rcases h with rfl | rfl
    · exact table_fixed (buildTs_mem (by unfold buildTs; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))))))
    · exact table_fixed (buildTs_mem (by unfold buildTs; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  exact (image_where hF (List.mem_append_left _ hr) hq).symm

omit [Host] [End] in
/-- Two ranges with no common byte are apart. -/
theorem apart_of {b b' : BitVec 64} {n n' : Nat} (h1 : b.toNat + n ≤ 2 ^ 64) (h2 : b'.toNat + n' ≤ 2 ^ 64) (h3 : 0 < n) (h4 : 0 < n')
    (h : ∀ q, InRange b n q → InRange b' n' q → False) : b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat := by
  by_contra hc
  have hm : (BitVec.ofNat 64 (max b.toNat b'.toNat)).toNat = max b.toNat b'.toNat := nat_ofNat (by have := b.isLt; have := b'.isLt; omega)
  exact h (BitVec.ofNat 64 (max b.toNat b'.toNat)) ((Sym.inRange_iff h1).2 (by omega)) ((Sym.inRange_iff h2).2 (by omega))

theorem low_same (hF : HostFacts G C) (hT : ThreadFacts C) {r : Nat} (hr : r ≠ 0) {b : BitVec 64} {n : Nat} (h : (c0.regions (startG itW (mK G C)))[r]? = some (b, n)) (hq : InRange b n q) :
    (dU G C k hU).get? q = (dK G C).get? q := by
  by_contra hc
  rcases changedU hF hc with h1 | h1
  · exact (kept_byte hF hT (low_kept h) hq).1 h1.1
  · have hw := (startU (k := k) hF hT).wf
    have h0 := hw.disjointOf 0 r (rspOf (mK G C) - BitVec.ofNat 64 8) b 2896 n (by exact (by decide : 0 ∉ c0.ro)) (Ne.symm hr) rfl h
    have hb := inRange_bound rfl hq (hw.noWrap r b n h)
    rw [rspK, show (0x100000#64 - BitVec.ofNat 64 8).toNat = 0xFFFF8 by decide] at h0
    omega

theorem low_pos {r : Nat} {b : BitVec 64} {n : Nat} (h : (c0.regions (startG itW (mK G C)))[r]? = some (b, n)) : 0 < n := by
  rw [Cut.regions_get] at h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  rw [← (Prod.mk.inj he).2]
  exact (by decide : ∀ p ∈ c0.rs, 0 < p.2) p (List.mem_of_getElem? hp)

theorem wfU (hF : HostFacts G C) (hT : ThreadFacts C) : (c1856.envAt k (gU G C k) (mU G C k)).WFRo := by
  have hw := (startU (k := k) hF hT).wf
  have hh := hU_le
  have ha : 0x10100750 ≤ adr 1 ∧ adr 1 + 864 ≤ adr 2 ∧ adr 2 + 648 ≤ adr 3 ∧ adr 3 + 3360 ≤ hU := by decide +kernel
  have n1 : (BitVec.ofNat 64 (adr 1)).toNat = adr 1 := nat_ofNat (by omega)
  have n2 : (BitVec.ofNat 64 (adr 2)).toNat = adr 2 := nat_ofNat (by omega)
  have n3 : (BitVec.ofNat 64 (adr 3)).toNat = adr 3 := nat_ofNat (by omega)
  have lc : ∀ {x : BitVec 64 × Nat}, x = (addrOf ".LCPI325_0", 16) ∨ x = (addrOf ".LCPI325_1", 16) → x.1.toNat + x.2 ≤ 2 ^ 64 := fun {x} hx ↦ by
    rcases hx with rfl | rfl
    · exact (lcpi0_ok (preU hF hT) (Nat.le_refl _)).1
    · exact (lcpi1_ok (preU hF hT) (Nat.le_refl _)).1
  -- a region is the start's or a block's
  have key : ∀ {r b n}, (c1856.regions (gU G C k))[r]? = some (b, n) → b.toNat + n ≤ 2 ^ 64 ∧ 0 < n ∧ ((r < 20 ∨ r = 22) ∧ (b, n) ∈ keptRegions itW (mK G C) ∨
      (20 ≤ r ∧ r ≠ 22) ∧ ∀ q, InRange b n q → 0x10100750 ≤ q.toNat ∧ q.toNat < hU) := fun {r b n} h ↦ by
    rcases region_cases h with ⟨hr, h⟩ | h | h
    · exact ⟨hw.noWrap r b n h, low_pos h, .inl ⟨.inl (by omega), low_kept h⟩⟩
    · have hl : (b, n) = (addrOf ".LCPI325_0", 16) ∨ (b, n) = (addrOf ".LCPI325_1", 16) := h.imp (·.2) (·.2)
      refine ⟨lc hl, ?_, .inl ⟨by omega, lcpi_kept hl⟩⟩
      rcases hl with hl | hl <;> (rw [(Prod.mk.inj hl).2]; decide)
    · rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      · exact ⟨by omega, by decide, .inr ⟨by omega, fun q hq ↦ by have := rgN hq (by omega); omega⟩⟩
      · exact ⟨by omega, by decide, .inr ⟨by omega, fun q hq ↦ by have := rgN hq (by omega); omega⟩⟩
      · exact ⟨by omega, by decide, .inr ⟨by omega, fun q hq ↦ by have := rgN hq (by omega); omega⟩⟩
  refine ⟨fun r b n h ↦ (key h).1, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hro hne h h' ↦ ?_⟩
  · have hq : InRange b n (b + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rcases (key h).2.2 with ⟨-, hm⟩ | ⟨-, hm⟩
    · exact keptU _ (kept_byte hF hT hm hq).2
    · exact someU (by have := hm _ hq; omega)
  · obtain ⟨w1, p1, k1⟩ := key h
    obtain ⟨w2, p2, k2⟩ := key h'
    have hro' : r = 0 ∨ r = 4 ∨ 20 ≤ r ∧ r ≠ 22 := by
      have hl : r < 24 := by
        have : r < (c1856.regions (gU G C k)).length := (List.getElem?_eq_some_iff.1 h).1
        rwa [Cut.regions, List.length_map, show c1856.rs.length = 24 by decide +kernel] at this
      exact (by decide +kernel : ∀ r < 24, r ∉ c1856.ro → r = 0 ∨ r = 4 ∨ 20 ≤ r ∧ r ≠ 22) r hl hro
    rcases k1 with ⟨c1, m1⟩ | ⟨c1, m1⟩ <;> rcases k2 with ⟨c2, m2⟩ | ⟨c2, m2⟩
    · rcases region_cases h with ⟨hr, h1⟩ | h1 | h1
      · rcases region_cases h' with ⟨-, h2⟩ | h2 | h2
        · refine hw.disjointOf r r' b b' n n' ?_ hne h1 h2
          rcases hro' with rfl | rfl | hx
          · exact (by decide : 0 ∉ c0.ro)
          · exact (by decide : 4 ∉ c0.ro)
          · omega
        · refine apart_of w1 w2 p1 p2 fun q q1 q2 ↦ ?_
          have a2 := lcpi_at hF (r := (b', n')) (h2.imp (·.2) (·.2)) q2
          rcases hro' with rfl | rfl | hx
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
            have q1 : InRange (startG itW (mK G C) 17) 2896 q := q1
            rw [start17] at q1
            have := rgN q1 (by decide)
            omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
            have := task_at hF q1
            omega
          · omega
        · omega
      · omega
      · omega
    · exact apart_of w1 w2 p1 p2 fun q q1 q2 ↦ (kept_byte hF hT m1 q1).1 (by have := m2 q q2; exact freeL hF this.1 this.2)
    · exact apart_of w1 w2 p1 p2 fun q q1 q2 ↦ (kept_byte hF hT m2 q2).1 (by have := m1 q q1; exact freeL hF this.1 this.2)
    · rcases region_cases h with ⟨hr, -⟩ | h1 | h1
      · omega
      · rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      · rcases region_cases h' with ⟨hr, -⟩ | h2 | h2
        · omega
        · rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
        · rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2 <;> first | exact absurd rfl hne | omega


/-! ## The words -/

/-- A symbolic value of ghosts, labels and literals: no memory, flag or register. -/
def still : NativeRustcX64.Sym → Bool
  | .lit _ | .var _ | .label _ | .ptr _ _ => true
  | .bin _ _ a b => still a && still b
  | _ => false

omit [Host] [End] in
theorem still_eval [Kraken.Labels] {e e' : Sym.Env} (hv : e.vars = e'.vars) (hr : e.regions = e'.regions) : ∀ v : NativeRustcX64.Sym, still v = true → v.eval e = v.eval e'
  | .lit _, _ => rfl
  | .var j, _ => congrFun hv j
  | .label _, _ => rfl
  | .ptr r _, _ => by
    show (Option.map _ _).getD 0 + _ = (Option.map _ _).getD 0 + _
    rw [hr]
  | .bin op w a b, h => by
    have h : still a = true ∧ still b = true := by simpa [still] using h
    show op.apply w _ _ = op.apply w _ _
    rw [still_eval hv hr a h.1, still_eval hv hr b h.2]

omit [Host] [End] in
/-- Byte `i` of a word at `off` into a region. -/
theorem known_at {d : DataMem} {a v : BitVec 64} {n o i : Nat} (h : WordAt d (a + BitVec.ofNat 64 o) n v.toNat) (hi : i < n) : d.get? (a + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) := by
  rw [← add_ofNat_add, h.byte hi, ProverAsm.Commit.X64.Keep.byteOf_digit]

/-- The words of the statics, of `.LCPI325_0` and of `IN_TASK`. -/
def staticW : List Write := [⟨9, 0, 8, .var 84⟩, ⟨9, 8, 8, .var 85⟩, ⟨9, 16, 4, .lit 0⟩, ⟨11, 0, 8, .lit 0⟩, ⟨19, 0, 8, .lit 0x415a776c2d361b00⟩, ⟨19, 8, 8, .lit 0x9982afb4f5eec3d8⟩, ⟨4, 0, 1, .lit 0⟩]

/-- The words of an array of `n` `Vec`s in region `r`, the pointers from ghost `j` on. -/
def vecsW (r j n : Nat) : List Write := (List.range n).flatMap fun i ↦ [⟨r, 24 * i, 8, .var 96⟩, ⟨r, 24 * i + 8, 8, .var (j + i)⟩, ⟨r, 24 * i + 16, 8, .var 96⟩]

omit [Host] [End] in
/-- **The cut's words**: the frame's, those of the start, the statics', the two arrays'. -/
theorem words_cases : ∀ x ∈ c1856.words, still x.v = true ∧ (x.r = 0 ∧ x.n = 8 ∨ (x ∈ c0.words ∧ x.r < 19 ∧ x.r ≠ 0) ∨ x ∈ staticW ∨ x ∈ vecsW 20 101 36 ∨ x ∈ vecsW 21 137 27) := by decide +kernel

theorem env_vars (d : MachineData) : (c1856.envAt k (gU G C k) d).vars = (c1856.envAt k (gU G C k) (mK G C)).vars := rfl

theorem topoWord (hF : HostFacts G C) (hT : ThreadFacts C) {o : Nat} (ho : o = 0 ∨ o = 8) :
    WordAt (dU G C k hU) (addrOf topologyLabel + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 (wordOf (dK G C) (addrOf topologyLabel + BitVec.ofNat 64 o) 8)).toNat := by
  obtain ⟨⟨p, e, h1, h2, -, h3, -⟩, -⟩ := (readyK hF hT).1
  obtain ⟨⟨p', e', h1', h2', -, h3', -⟩, -⟩ := (readyU (k := k) hF hT).1
  have key : ∀ i < 8, (dU G C k hU).get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = (dK G C).get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
    readsU hF hT (.inl (.inr (.inl (by
      rw [add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add (show o + i < topoBytes by show o + i < 20; omega)))))
  have hw : ∃ v < 2 ^ 64, WordAt (dK G C) (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v := by
    rcases ho with rfl | rfl
    · exact ⟨p, by omega, by rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]; exact h1⟩
    · exact ⟨e, by omega, h2⟩
  obtain ⟨v, hv, hw⟩ := hw
  rw [hw.2, nat_ofNat hv]
  exact hw.of_agree key

theorem staticU (hF : HostFacts G C) (hT : ThreadFacts C) : ∀ x ∈ staticW, ∀ i < x.n,
    (dU G C k hU).get? ((c1856.envAt k (gU G C k) (mU G C k)).base x.r + BitVec.ofNat 64 (x.off + i)) = some (Sym.byteOf (x.v.eval (c1856.envAt k (gU G C k) (mU G C k))) i) := by
  have hl : ∀ i < 16, (dU G C k hU).get? (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) = (dK G C).get? (addrOf ".LCPI325_0" + BitVec.ofNat 64 i) := fun i hi ↦ placeU (by
    have := lcpi_at hF (.inl rfl) (ProverAsm.Runtime.inRange_add (a := addrOf ".LCPI325_0") hi)
    omega)
  have ht := (lcpi0_table (preU hF hT)).1.1
  have h9 : (c1856.envAt k (gU G C k) (mU G C k)).base 9 = addrOf topologyLabel := (gU_start (G := G) (C := C) (k := k) (j := 80) (by decide))
  have h11 : (c1856.envAt k (gU G C k) (mU G C k)).base 11 = addrOf globalPanicCountLabel := (gU_start (G := G) (C := C) (k := k) (j := 82) (by decide))
  have h4 : (c1856.envAt k (gU G C k) (mU G C k)).base 4 = tbP + addrOf inTaskDtpoffLabel := (gU_start (G := G) (C := C) (k := k) (j := 56) (by decide))
  have h19 : (c1856.envAt k (gU G C k) (mU G C k)).base 19 = addrOf ".LCPI325_0" := rfl
  have hr := (readyU (k := k) hF hT).1
  refine List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_,
    List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, List.forall_mem_cons.2 ⟨fun i hi ↦ ?_, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base (9 : Nat) = _ from h9]
    have h := topoWord (k := k) hF hT (.inl rfl)
    refine known_at ?_ hi
    rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _] at h ⊢
    exact h
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base (9 : Nat) = _ from h9]
    exact known_at (topoWord (k := k) hF hT (.inr rfl)) hi
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base (9 : Nat) = _ from h9]
    obtain ⟨⟨_, _, -, -, h, -⟩, -⟩ := hr
    exact known_at (v := 0#64) h hi
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base (11 : Nat) = _ from h11]
    refine known_at (v := 0#64) ?_ hi
    rw [show addrOf globalPanicCountLabel + BitVec.ofNat 64 0 = addrOf globalPanicCountLabel from BitVec.add_zero _]
    exact hr.2.2.2.2.2.2.2.2
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base (19 : Nat) = _ from h19]
    have hi : i < 8 := hi
    have h := ht i (by show i < 16; omega)
    rw [show (0 : Nat) + i = i from Nat.zero_add i, hl i (by omega)]
    exact h.trans (congrArg some (nib_lo i hi))
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base (19 : Nat) = _ from h19]
    have hi : i < 8 := hi
    rw [hl (8 + i) (by omega)]
    exact (ht (8 + i) (by show 8 + i < 16; omega)).trans (congrArg some (nib_hi i hi))
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base (4 : Nat) = _ from h4]
    refine known_at (v := 0#64) ?_ hi
    rw [show tbP + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = tbP + addrOf inTaskDtpoffLabel from BitVec.add_zero _]
    refine (inTaskK hF hT).of_agree fun j hj ↦ placeU (.inr (.inr (.inr (task_at hF ?_))))
    exact ProverAsm.Runtime.inRange_add hj


/-- The words of an array of `Vec`s in memory. -/
theorem vecsU {r j n A : Nat} {buf : Nat → BitVec 64} (hb : (c1856.envAt k (gU G C k) (mU G C k)).base r = BitVec.ofNat 64 A) (hg : ∀ i < n, gU G C k (j + i) = buf i)
    (hv : ∀ i < n, VecX (dU G C k hU) (off (BitVec.ofNat 64 A) (24 * i)) (buf i) 512) : ∀ x ∈ vecsW r j n, ∀ i < x.n,
    (dU G C k hU).get? ((c1856.envAt k (gU G C k) (mU G C k)).base x.r + BitVec.ofNat 64 (x.off + i)) = some (Sym.byteOf (x.v.eval (c1856.envAt k (gU G C k) (mU G C k))) i) := by
  intro x hx i hi
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  have hc := List.mem_range.1 hc
  obtain ⟨⟨cap, -, h8, h16, -⟩, h0⟩ := hv c hc
  have w := fun {b : BitVec 64} {m : Nat} (h : UsizeAt (dU G C k hU) b m) ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base r = _ from hb]
    exact known_at (v := 512#64) (w h0) hi
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base r = _ from hb, show (Sym.var (j + c)).eval (c1856.envAt k (gU G C k) (mU G C k)) = buf c from hg c hc]
    have h := w h8
    rw [off, off, add_ofNat_add] at h
    exact known_at h hi
  · rw [show (c1856.envAt k (gU G C k) (mU G C k)).base r = _ from hb]
    have h := w h16
    rw [off, off, add_ofNat_add] at h
    exact known_at (v := 512#64) h hi

theorem knownU (hF : HostFacts G C) (hT : ThreadFacts C) : ∀ x ∈ c1856.words, ∀ i < x.n,
    (dU G C k hU).get? ((c1856.envAt k (gU G C k) (mU G C k)).base x.r + BitVec.ofNat 64 (x.off + i)) = some (Sym.byteOf (x.v.eval (c1856.envAt k (gU G C k) (mU G C k))) i) := by
  intro x hx i hi
  obtain ⟨hs, hc⟩ := words_cases x hx
  rcases hc with ⟨hr, hn⟩ | ⟨h0, hr, hr0⟩ | h | h | h
  · -- the frame's
    have he : (BitVec.ofNat 64 (0xFFFF8 + x.off), 8, [(x.v.eval (c1856.envAt k (gU G C k) (mK G C))).toNat].flatMap w) ∈ entsU G C k hU :=
      List.mem_append_right _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using hr⟩, rfl⟩)
    have h := wordAt_ws (holdU he) 0 _ (by exact Nat.zero_lt_one) (by exact (BitVec.add_zero _).symm) rfl (BitVec.isLt _)
    rw [hr, show (c1856.envAt k (gU G C k) (mU G C k)).base 0 = BitVec.ofNat 64 0xFFFF8 from gU17 (G := G) (C := C) (k := k), still_eval (e := c1856.envAt k (gU G C k) (mU G C k)) (e' := c1856.envAt k (gU G C k) (mK G C)) rfl rfl x.v hs]
    refine known_at (n := 8) ?_ (hn ▸ hi)
    rw [← BitVec.ofNat_add]
    exact h
  · -- the start's
    have hm := (startU (k := k) hF hT).m.known x h0 i hi
    have hb : (c1856.envAt k (gU G C k) (mU G C k)).base x.r = (c0.envAt k (startG itW (mK G C)) (mK G C)).base x.r := by
      show (Option.map _ ((c1856.regions (gU G C k))[x.r]?)).getD 0 = (Option.map _ ((c0.regions (startG itW (mK G C)))[x.r]?)).getD 0
      rw [low_regions hr]
    have hv : x.v.eval (c1856.envAt k (gU G C k) (mU G C k)) = x.v.eval (c0.envAt k (startG itW (mK G C)) (mK G C)) := by
      have hl : ∀ y ∈ c0.words, y.r ≠ 0 → (match y.v with | .lit _ | .label _ => true | _ => false) = true := by decide +kernel
      have := hl x h0 hr0
      generalize x.v = v at this ⊢
      cases v <;> first | rfl | exact absurd this Bool.false_ne_true
    rw [hb, hv, ← hm]
    have hin : ∃ b n, (c0.regions (startG itW (mK G C)))[x.r]? = some (b, n) ∧ x.off + x.n ≤ n := by
      have hc : ∀ y ∈ c0.words, ∃ p, c0.rs[y.r]? = some p ∧ y.off + y.n ≤ p.2 := by
        have : ∀ y ∈ c0.words, ((c0.rs[y.r]?).any fun p ↦ decide (y.off + y.n ≤ p.2)) = true := by decide +kernel
        intro y hy
        have h := this y hy
        cases hp : c0.rs[y.r]? with
        | none => rw [hp] at h; exact absurd h Bool.false_ne_true
        | some p => rw [hp] at h; exact ⟨p, rfl, by simpa using h⟩
      obtain ⟨p, hp, hle⟩ := hc x h0
      exact ⟨_, _, by rw [Cut.regions_get, hp]; rfl, hle⟩
    obtain ⟨b, n, hR, hle⟩ := hin
    refine low_same hF hT hr0 hR ?_
    have hbb : (c0.envAt k (startG itW (mK G C)) (mK G C)).base x.r = b := by
      show (Option.map _ ((c0.regions (startG itW (mK G C)))[x.r]?)).getD 0 = _
      rw [hR]; rfl
    rw [hbb]
    exact ProverAsm.Runtime.inRange_add (by omega)
  · exact staticU hF hT x h i hi
  · refine vecsU (A := adr 1) (buf := baU.words) rfl (fun i hi ↦ ?_) (bufU (k := k) hF hT).words x h i hi
    have hi : i < 36 := hi
    unfold gU
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 101 + i - 101 = i by omega]
  · refine vecsU (A := adr 2) (buf := baU.inputs) rfl (fun i hi ↦ ?_) (bufU (k := k) hF hT).inputs x h i hi
    have hi : i < 27 := hi
    unfold gU
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 137 + i - 137 = i by omega]

/-! ## The state at the cut -/

theorem matchU (hF : HostFacts G C) (hT : ThreadFacts C) : Sym.Match (c1856.envAt k (gU G C k) (mU G C k)) c1856.S (mU G C k) := by
  refine Cut2.match_of (ret := (Host.addrOf (k + c1856.ret)).toBitVec) ?_ (knownU hF hT) ?_ ?_ (fun _ h ↦ absurd h List.not_mem_nil) ?_
  · refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl,
      List.forall_mem_cons.2 ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩
    · show 0x100000#64 = gU G C k 17 + BitVec.ofInt 64 8
      rw [gU17]; decide
    · show 0x100130#64 = gU G C k 17 + BitVec.ofInt 64 312
      rw [gU17]; decide
  · intro p hp
    have hl : p ∈ c0.labels ∧ p.2 < 19 := (by decide +kernel : ∀ p ∈ c1856.labels, p ∈ c0.labels ∧ p.2 < 19) p hp
    show (Option.map _ ((c1856.regions (gU G C k))[p.2]?)).getD 0 = _
    rw [low_regions hl.2]
    have hc : ∀ p ∈ c0.labels, (Option.map (·.1) ((c0.regions (startG itW (mK G C)))[p.2]?)).getD 0 = (Kraken.Labels.label! p.1).toBitVec := by
      repeat' first | exact fun _ h ↦ absurd h List.not_mem_nil | refine List.forall_mem_cons.2 ⟨rfl, ?_⟩
    exact hc p hl.1
  · refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩
    · exact (BitVec.add_zero _).symm
    · show tbP + addrOf inTaskDtpoffLabel = gU G C k 56 + 0#64
      rw [gU_start (by decide), BitVec.add_zero]; rfl
    · exact (BitVec.add_zero _).symm
  · exact boundsD_at (preU hF hT) (startU (k := k) hF hT) rfl rfl (by decide +kernel) ((gU17 (k := k)).trans start17.symm) rfl (mU G C k)

/-- **The state is at the cut.** -/
theorem atU (hF : HostFacts G C) (hT : ThreadFacts C) {B S : Nat} :
    ProverAsm.Layout.X64.Build.T.AtT k (mK G C) c1856 (S3.PD none (wrt B) S σL 2 pE wE cellW (scW C) argsK k tbP (mK G C)) (gU G C k) (sU G C k) where
  pc := rfl
  fixed := by
    have h := (startU (k := k) hF hT).fixed
    exact ⟨fun r ↦ (gU_start (.inl (by cases r <;> decide))).trans (h.regs r), (gU_start (by decide)).trans h.ret, by rw [gU_start (by decide)]; exact h.base⟩
  wf := wfU hF hT
  m := matchU hF hT
  kept := Kept.toRel fun q h ↦ keptU q h
  frame := fun p hp ↦ absurd (.inr (.inr (.inl trivial))) hp
  outer := fun r b n h hb ↦ absurd ((by decide +kernel : ∀ r < 24, r ∈ c1856.born) r (by
    have : r < (c1856.regions (gU G C k)).length := (List.getElem?_eq_some_iff.1 h).1
    rwa [Cut.regions, List.length_map, show c1856.rs.length = 24 by decide +kernel] at this)) hb
  born := fun _ _ _ _ _ _ _ ↦ .inl trivial
  p := pdU hF hT


end

end

#guard_axioms atU

end ProverAsm.Witness.WriterCut
