import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Start
import ProverAsm.Contract.Prove.ColdStart
import ProverAsm.Layout.X64.Build.FirstPowersTarget
import ProverAsm.Contract.Prove.StopsNamedTarget
import ProverAsm.Witness.CallHost
import ProverAsm.Heavy

/-!
# A state at directive 118 with no pool and two threads in `TOPOLOGY`

**`cold_of_grown`**: `ColdBuildPre` holds at a state, with each of its clauses, for the run of `Args.lean` (a row in each table, a page, the lanes of one `KECCAK`). `TOPOLOGY` counts two threads and no pool is
set up, so the pool that this run sets up has two. **`cold_stops_premises`**: on the model host `host2`, where the library is code (`LibcWitness`), all premises of `coldPowersStops`
(C7.08:stopsAfter1856, part 2) hold at one state: the placed code, the library's contracts from the one model library (`BuildCalls`), the stacks, `StopFacts` and `ColdBuildPre`.

- The process is the one of `ColdFill.lean`: `TABLES` is built, `POOL` is not, and there is no second worker. A block of the caller is live before the run's.
- The frame, the arguments and their blocks are those of `Start.lean`.

**What it does not show**: that a run of the prover comes to this state, nor which end the run from it has. The model library makes no thread, so there `POOL`'s setup may stop. Nothing here says where the library's
code is.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun.Cold

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp ex pg bk fr1Ws sB length_ws usz_ws wordAt_ws wordOf_ws holds_z wordAt_z toNat_off inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.LayoutHeap
open ProverAsm.Witness.WriterStart (low_of image_where)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Contract.Transcript (piBytes piWords)
open ProverAsm.Witness.WarmState (Seed piA img_at)

set_option maxRecDepth 100000

/-- The bump value of the later call's heap. -/
local notation "hpB" => (0x10100750 : Nat)

/-- The bump value before the layout's blocks. -/
local notation "hpL" => (0x10300CF0 : Nat)

theorem cold_sub : coldObjs ⊆ setupObjs := by decide +kernel

/-- The bump value of the process's heap. -/
local notation "hp0" => (0x10100030 : Nat)

section
variable [Host] {G C : Label → Nat} {S B : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {s : Seed}

/-- A block of the caller. -/
abbrev callerB : BitVec 64 × Nat := (0x10100040, 0x710)

/-- **The runtime's state after the blocks**, over the cold process's, with the bump value `top`. -/
abbrev GrownTo (top : Nat) (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop := Granted σC σ (dC G C) d top (blocksAt hp0 (0x710 :: sizes))

/-- The same where nothing else is given out. -/
abbrev Grown (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop := GrownTo (nexts hp0 (0x710 :: sizes)) G C σ d

omit [Host] in
theorem blocks0 : blocksAt hp0 (0x710 :: sizes) = callerB :: (runR ++ (layoutH hpL LN).map toB) ∧ nexts hp0 (0x710 :: sizes) = hE := by
  have e : bumpNext hp0 0x710 = hpB := by decide
  constructor
  · show (BitVec.ofNat 64 (hp0 + 16), 0x710) :: blocksAt (bumpNext hp0 0x710) sizes = _
    rw [e, blocks_eq]
    rfl
  · show nexts (bumpNext hp0 0x710) sizes = _
    rw [e, nexts_eq]

theorem grown (hF : HostFacts G C) : ∃ σ d, Grown G C σ d := by
  obtain ⟨-, h2, h3⟩ := rtC (B := 0) hF
  refine granted _ σC (dC G C) hp0 heap_inv h2 h3 (fun n hn ↦ ?_) (by rw [blocks0.2]; have := hE_le; omega)
  rcases List.mem_cons.1 hn with rfl | hn
  · decide
  · exact sizes_pos n hn

section
variable {top : Nat} (H : GrownTo top G C σ d)
include H

theorem live_iff {b : BitVec 64 × Nat} : b ∈ σ.live ↔ (b ∈ runR ∨ b ∈ (layoutH hpL LN).map toB) ∨ (b = callerB ∨ b ∈ σC.live) := by
  rw [H.live b, blocks0.1, List.mem_cons, List.mem_append]
  tauto

theorem liveE {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (h : InRange b.1 b.2 q) : 0x10000020 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  rcases (live_iff H).1 hb with hb | rfl | hb
  · have := new_at hb h
    omega
  · have := rgN (A := 0x10100040) (n := 0x710) h (by decide)
    omega
  · have := live_at hb h
    omega

theorem ownE (h : σ.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  have := own_iff.1 (H.own q h)
  omega

/-- **Off the arguments and the runtime's bytes the memory is the process's.** -/
theorem sameE (h : q.toNat < 0x100000 ∨ (0x220018 ≤ q.toNat ∧ (q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat ∨ (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030)))) :
    (dE s d).get? q = (dC G C).get? q := by
  have hn : ¬ σC.own q := fun ho ↦ by have := own_iff.1 ho; omega
  refine (outE fun e he hx ↦ ?_).trans (H.same q hn)
  have h1 := ent_at he hx
  omega

/-- The runtime's bytes are the heap's. -/
theorem ownE_same (h : σ.own q) : (dE s d).get? q = d.get? q := by
  refine outE fun e he hx ↦ ?_
  have h1 := ownE H h
  have key : ∀ b : BitVec 64 × Nat, (b ∈ runR ∨ b ∈ (layoutH hpL LN).map toB) → ¬ InRange b.1 b.2 q := fun b hb hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact H.apart.1 b ((live_iff H).2 (.inl hb)) i hi h
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · have h2 := (entsA_at e he).2
      have := inRange_bound rfl hx (by omega)
      omega
    · exact key (e.1, e.2.1) (.inl (runE_eq ▸ List.mem_map.2 ⟨e, he, rfl⟩)) hx
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    exact key _ (.inr (List.mem_map_of_mem hb)) hx

theorem keptE : Kept (dC G C) (dE s d) := fun q hq ↦ by
  by_cases h1 : ∃ e ∈ entsE s, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdE he i (by rw [(entsE_at e he).1]; exact hi)]
    rfl
  · rw [outE fun e he hx ↦ h1 ⟨e, he, hx⟩]
    exact H.kept q hq

theorem someE (h : q.toNat < 0x40001000) : ((dE s d).get? q).isSome := keptE H q (dX_some h)

theorem liveApartE : LiveApart σ (dE s d) :=
  ⟨H.apart.1, H.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ keptD _ ((H.apart.2.2 b hb).1 i hi), (H.apart.2.2 b hb).2⟩⟩

theorem rtE (hF : HostFacts G C) (hS : S ≤ 0x40000) : RtPre (wrt B) S σ (mS s d) := by
  refine ⟨⟨show S ≤ 0x100000 by omega, show 0x100000 + 8 ≤ 2 ^ 64 by decide, fun i hi ↦ ?_⟩, ⟨_, H.inv.frame fun p hp ↦ ownE_same H hp⟩, liveApartE H, fun q hq ho ↦ ?_,
    ⟨fun l hl ↦ ⟨(H.got.1 l hl).1.of_agree fun i hi ↦ outE fun e he hx ↦ ?_, (H.got.1 l hl).2⟩, H.got.2⟩, fun l hl i hi hs ↦ ?_⟩
  · have := scrS (s := s) (d := d) hS (ProverAsm.Runtime.inRange_add hi)
    exact someE H (by omega)
  · have := scrS hS hq
    have := ownE H ho
    omega
  · have h1 := ent_at he hx
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at h1
    omega
  · have := scrS hS hs
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

/-! ## The pool -/

theorem gptE (hF : HostFacts G C) {i : Nat} (hi : i < 56) : (dE s d).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dC G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  have := static_low hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)
  dsimp only at this
  exact sameE H (.inr ⟨by omega, by omega⟩)

theorem blocksE (hF : HostFacts G C) : gPowBlocks (dE s d) = [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)] := (gPowBlocks_same fun _ hi ↦ gptE H hF hi).trans (tables_at hF).2.2

omit [Host] H in
theorem buf_at {b : BitVec 64 × Nat} (hb : b ∈ [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)]) (h : InRange b.1 b.2 q) :
    (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030) := live_at (by simpa [σC] using hb) h

theorem tablesE (hF : HostFacts G C) : GPowTablesAt σ (dE s d) ∧ TablesBuilt (dE s d) := by
  have h := gPowTables_same (tables_at hF).1 (fun _ hi ↦ gptE (s := s) H hF hi) fun q hq ↦ by
    rw [(tables_at hF).2.2] at hq
    obtain ⟨b, hb, hq⟩ := hq
    have := buf_at hb hq
    exact sameE (s := s) H (.inr ⟨by omega, by omega⟩)
  refine ⟨⟨fun i hi ho ↦ h.1 i hi (H.own _ ho), ProverX64V3Clmul.Shim.StartK.GPowTablesMem.mono h.2 fun b hb ↦ (live_iff H).2 (.inr (.inr hb))⟩, (wordOf_congr fun i hi ↦ ?_).trans (tables_at hF).2.1⟩
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact gptE H hF (by omega)

theorem fixE (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : (dE s d).get? q = (dC G C).get? q := by
  have := image_where hF (List.mem_append_left _ hr) hq
  refine sameE H ?_
  rcases this with h | h
  · exact .inl (by omega)
  · exact .inr ⟨by omega, by omega⟩

theorem topoE (hF : HostFacts G C) : TopologyAt 2 (dE s d) := by
  have key : ∀ i < 24, (dE s d).get? (addrOf topologyLabel + BitVec.ofNat 64 i) = (dC G C).get? (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := static_low hF two_statics.1 (ProverAsm.Runtime.inRange_add hi)
    dsimp only at this
    exact sameE H (.inr ⟨by omega, by omega⟩)
  obtain ⟨p, e, h1, h2, h3, h4⟩ := topology_at hF
  refine ⟨p, e, h1.of_agree fun i hi ↦ key i (by omega), h2.of_agree fun i hi ↦ ?_, h3.of_agree fun i hi ↦ ?_, h4⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact key _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact key _ (by omega)

theorem holeE : HoleUnmapped (dE s d) := fun p hp ↦ by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  rw [sameE H (.inr ⟨by omega, by omega⟩), dC, dX_get, ite_eq_right (by omega)]
  rfl

/-- **The process has no pool, at this state too.** -/
theorem coldE (hF : HostFacts G C) : ColdAt proveImage (wrt B) σ tbP (C scratchDtpoffLabel) scratchEmpty (mS s d) := by
  have h := coldC (B := B) hF
  have low : ∀ {r : BitVec 64 × Nat} {q : BitVec 64}, r ∈ imageRegions proveImage tbP → InRange r.1 r.2 q → q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := fun hr hq ↦ imageC hF (sub_regions ⟨_, hr, hq⟩)
  have place : ∀ {r : BitVec 64 × Nat}, r ∈ imageRegions proveImage tbP → ∀ q, InRange r.1 r.2 q → (dE s d).get? q = (dC G C).get? q := fun {r} hr q hq ↦ by
    have h1 : r ∈ imageList tbP := by
      rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_append_left _ (prove_sub_all.all hr)
      · exact List.mem_append_right _ (prove_sub_all.cells _ hr)
    have := img_at hF h1 hq
    exact sameE H (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := tbP) (d := dC G C) (d' := dE s d) fun o ho q hq ↦ place (Obj.region (setupObj_in setup_sub_prove (cold_sub ho))) q hq
  exact {
    run := have k := rtE (B := B) (S := 8) (s := s) H hF (by decide); ⟨k.2.1, k.2.2.1, k.2.2.2.2.1⟩
    once := v3 h.once
    std := v1 h.std
    worker := v5 h.worker
    threads := fun i hi ↦ by rw [H.threads.1]; exact h.threads i hi
    scratch := by
      have hs : Obj.at tbP (.cell (scratchDtpoffLabel, scratchCellBytes)) ∈ imageRegions proveImage tbP := Obj.region (setupObj_in setup_sub_prove scratch_obj)
      refine scratch_after h.scratch (rtC (B := 0) hF).2.1 (fun q hq ↦ place hs q (by rwa [← scratchCell_obj h.loader.scratch])) (fun q hq _ ↦ keptE H q hq)
        (fun b hb ↦ (live_iff H).2 (.inr (.inr hb))) (by rw [H.threads.1]) (fun q _ hn ho ↦ hn (H.own q ho)) fun b hb hn q hq ↦ ?_
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact .inl (H.from' b (((H.live b).1 hb).resolve_right hn) i hi)
    panic := v4 h.panic
    random := v2 h.random
    file := h.file.of_same fun r hr q hq ↦ place (List.mem_append_left _ (List.mem_append_left _ hr)) q hq
    loader := h.loader.of_same fun r hr q hq ↦ place (List.mem_append_left _ (List.mem_append_left _ hr)) q hq
    image := fun r hr ↦ ⟨fun i hi ↦ someE H (by have := low hr (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦
      ⟨fun ho ↦ by have := low hr hq; have := ownE H ho; omega, fun b hb hx ↦ by have := low hr hq; have := liveE H hb hx; omega⟩⟩
    hole := holeE H }

/-- **`ColdBuildPre` holds at this state.** -/
theorem cold_of_grown (hF : HostFacts G C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    ProverAsm.Layout.X64.Build.ColdBuildPre (wrt B) S σ tbP (C scratchDtpoffLabel) scratchEmpty progN imgN stepsN argsS 2 (mS s d) := by
  have e8 : rspOf (mS s d) - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8 := by rw [rspS]; decide
  have fr8 : ∀ {q}, InRange (rspOf (mS s d) - BitVec.ofNat 64 8) (2888 + 8) q → 0xFFFF8 ≤ q.toNat ∧ q.toNat < 0x100B48 := fun {q} h ↦ by
    rw [e8] at h
    have := rgN (A := 0xFFFF8) (n := 2896) h (by decide)
    omega
  have lo : ∀ b ∈ σ.live, 0x10000020 ≤ b.1.toNat := fun b hb ↦ (H.inv.live b hb).1
  have both : ∀ {r : BitVec 64 × Nat} {q}, r ∈ frameRegion S (mS s d) :: callerRegions argsS (mS s d) → InRange r.1 r.2 q →
      (0xC0000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000) := fun hr hq ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · have := frame_at hS hq
      omega
    · have := caller_at hr hq
      omega
  have hc := coldE (s := s) (B := B) H hF
  have hl2 : ImageLink proveImage tbP := (linkC hF).of_sub prove_sub_all
  exact {
    rows := rows_run
    counters := counters_run
    layout := layout_run
    admitted := admitted_run
    args := atE.atStart (liveApartE H) fun b hb ↦ (live_iff H).2 (.inl (.inl (taken_sub hb)))
    liveIn := by
      show wordOf (dE s d) (off rsp 112) 8 = wordOf (dE s d) (off pg 16) 8
      rw [wordOf_ws (b := off rsp 112) e_fr1 14 8 (by decide +kernel) (by decide) (by decide +kernel) (by decide), wordOf_ws (b := off pg 16) e_pg 2 8 (by decide) (by decide) (by decide) (by decide)]
    eight := h8
    frame := {
      low := by rw [rspS]; decide
      top := by rw [rspS]; unfold NoWrap; decide
      map := fun i hi ↦ someE H (by
        have := rgN (A := 0x100000) (n := 2888) (ProverAsm.Runtime.inRange_add hi) (by decide)
        exact Nat.lt_trans this.2 (by decide))
      own := fun i hi ho ↦ by
        have := fr8 (ProverAsm.Runtime.inRange_add hi)
        have := ownE H ho
        unfold off at this
        omega
      got := ProverAsm.Witness.WarmProve.got_off hF fun q hq ↦ by have := fr8 hq; omega
      live := fun b hb ↦ by
        have := lo b hb
        unfold Apart
        rw [e8, nat_ofNat (by decide)]
        omega }
    stackOffLive := fun b hb ↦ by
      have := lo b hb
      unfold Apart
      rw [show rspOf (mS s d) = BitVec.ofNat 64 0x100000 from rfl, low_of (a := 0x100000) (by omega) (by decide), nat_ofNat (by omega)]
      omega
    align := by rw [rspS]; decide
    df := rfl
    runtime := rtE H hF hS
    link := linkC hF
    buildLink := build_link hF
    file := (fileC hF).of_same fun _ hr _ hq ↦ fixE H hF hr hq
    loader := (loaded hF).loader.of_same fun _ hr _ hq ↦ (fixE H hF hr hq).trans (dC_fixed hF hr hq)
    image := fun r hr ↦ ⟨fun i hi ↦ someE H (by have := img_at hF hr (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦
      ⟨fun ho ↦ by have := img_at hF hr hq; have := ownE H ho; omega, fun b hb hx ↦ by have := img_at hF hr hq; have := liveE H hb hx; omega⟩⟩
    imageOffFrame := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      obtain rfl := List.mem_singleton.1 hr'
      have := img_at hF hr hq
      have := frame_at hS hx
      omega
    hole := holeE H
    tables := (tablesE H hF).1
    built := (tablesE H hF).2
    tablesOff := fun q hq ⟨r, hr, hx⟩ ↦ by
      have hq : InRegions (gPowBlocks (dE s d)) q := hq
      rw [blocksE H hF] at hq
      obtain ⟨b, hb, hq⟩ := hq
      have := buf_at hb hq
      have := caller_at hr hx
      omega
    owned := fun b hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact (live_iff H).2 (.inl (.inl (taken_sub hb)))
        · rw [trace_eq] at hb
          exact (live_iff H).2 (.inl (.inl (trace_sub hb)))
      · exact (live_iff H).2 (.inl (.inr (lay_sub hb)))
    layoutOffTaken := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (lay_sub hr)
      have h1 := blk_at hb
      have h2 := runR_at _ (taken_sub hr')
      have := rgN (A := b.1) (n := b.2.1) hq (by omega)
      have := inRange_bound rfl hx (by omega)
      omega
    regions := by
      rw [regions_eq]
      have hall : ∀ r ∈ readsE ++ takenA ++ traceA, NoWrap r.1 r.2 ∧ 0x200000 ≤ r.1.toNat ∧ (r ∈ readsE → r.1.toNat + r.2 ≤ 0x220018 ∨ r ∈ runR) := by unfold NoWrap; decide
      refine ⟨fun r hr ↦ ⟨⟨(hall r hr).1, ?_⟩, fun i hi ho ↦ ?_, ProverAsm.Witness.WarmProve.got_off hF fun q hq ↦ ?_⟩, ?_⟩
      · have h1 := (hall r hr).2.1
        unfold Apart
        rw [show rspOf (mS s d) = BitVec.ofNat 64 0x100000 from rfl, low_of (a := 0x100000) (by omega) (by decide), nat_ofNat (by omega)]
        omega
      · rcases List.mem_append.1 (regions_sub (s := s) (d := d) (regions_eq ▸ hr)) with hr' | hr'
        · rcases (hall r hr).2.2 hr' with h1 | h1
          swap
          · exact H.apart.1 _ ((live_iff H).2 (.inl (.inl h1))) i hi ho
          have h2 := inRange_bound rfl (ProverAsm.Runtime.inRange_add (a := r.1) hi) (by omega)
          have h3 := ownE H ho
          unfold off at h3
          omega
        · exact H.apart.1 _ ((live_iff H).2 (.inl (.inl hr'))) i hi ho
      · have := caller_at (s := s) (d := d) (List.mem_append_left _ (regions_eq ▸ hr)) hq
        omega
      · unfold Apart
        decide
    frameOff := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      obtain rfl := List.mem_singleton.1 hr
      have := rgN (A := 0x100000) (n := 2888) hq (by decide)
      have := caller_at (List.mem_append_left _ hr') hx
      omega
    readsOff := fun q hq ⟨r', hr', hx⟩ ↦ by
      obtain ⟨r, hr, hq⟩ := warmList_image hq
      have := img_at hF hr hq
      have := caller_at (List.mem_append_left _ (List.mem_append_left _ hr')) hx
      omega
    tbs := rfl
    offEq := rfl
    ready := hc.noPool hl2 (topoE H hF)
    places := fun h ↦ absurd h (by decide)
    placed := hc.placed hl2 (fun b hb ↦ by
      have hb : b ∈ gPowBlocks (dE s d) := hb
      rw [blocksE H hF] at hb
      exact (live_iff H).2 (.inr (.inr (by simpa [σC] using hb)))) fun q hq ↦ absurd hq no_line
    inTask := (taskC hF).2.2.of_agree fun i hi ↦ by
      have := ProverAsm.Witness.WriterStart.task_at hF (ProverAsm.Runtime.inRange_add hi)
      exact sameE H (.inr ⟨by omega, by omega⟩)
    scratchOff := scratchPre_cold fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      have h2 := both hr' hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have := scratchC hF (.inl hq)
        omega
      · exact no_line hq
    offPool := blocksOffPool_one
    tlsOffImage := hc.tls_fixed (linkC hF)
    thread := fun h ↦ absurd h (by decide)
    reads := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      have := img_at hF hr hq
      have := caller_at (s := s) (d := d) (List.mem_append_left _ (List.mem_append_left _ hr')) hx
      omega
    link' := hl2
    cold := hc
    threads := by decide
    lanes := (by decide : lanesA ≠ 0) }

end

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Layout.X64.Build ProverAsm.Contract.Prove.PlacedCode
open Deployment.C7.Target (BuildCalls BuildStack ProverCode)

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The offset of `SCRATCH` on the host. -/
abbrev offH : Nat := startOf cellsAt scratchDtpoffLabel

/-- **`BuildCalls` holds on the host**, with the contracts of its one library: `B` bytes of stack for a call of it. -/
theorem build_calls : ∃ B Sw, B ≤ 0x10000 ∧ BuildCalls (wrt B) Sw tbP (tbP + addrOf workerIdDtpoffLabel) offH ∧ ∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k := by
  obtain ⟨-, -, B, Sw, -, h1, h2, -, h4, -⟩ := cold_holds (Sl := 0) (lib := 0) (by decide) offH
  obtain ⟨cd, hp⟩ := execution2
  obtain ⟨ka, hka⟩ := (runCode list2 more2 hp).alloc
  obtain ⟨_, hlib⟩ := libc_in
  have hdf := ProverX64V3Clmul.DispKit.LibDf.of_contracts dfKept2 h4
  have hl := ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts h4.1 hdf.bcmp
  exact ⟨B, Sw, by omega, {
    code := ⟨list2, more2⟩
    contracts := h4
    df := hdf
    worker := h2
    link := ProverAsm.Witness.CallHost.build_run_link hostFacts2 windows2
    drain := fun Sd h3 h5 ↦ h4.2.1 Sd (by omega) h5
    rustAlloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec (Sp := B - 16) hka hl.malloc (posixMemalign_spec hlib dfKept2) (show B - 16 + 16 ≤ B by omega)
    lone := hl
    cxa := hostFacts2.cxa }, cd, hp⟩

/-- **All premises of `coldPowersStops` hold together**, with two threads in `TOPOLOGY` and no pool, for a run with a row in each table. -/
theorem cold_stops_premises : ∃ (rt : Runtime) (S Sw Si : Nat) (tb cell : BitVec 64) (off k : Nat) (σ : RtState) (line : BitVec 64 × Nat) (a : BuildArgs) (n : Nat) (m : MachineData),
    2 ≤ n ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell off ∧ BuildStack rt S ∧ rt.budget + 8 ≤ Si ∧ Si + 8 ≤ S ∧ StopFacts a ∧
      ColdBuildPre rt S σ tb off line progN imgN stepsN a n m := by
  obtain ⟨B, Sw, hB, hc, k, hk⟩ := build_calls
  obtain ⟨σ, d, H⟩ := grown hostFacts2
  have F := cold_of_grown (s := (default, default)) (B := B) (S := 0x40000) H hostFacts2 (by decide) (Nat.le_refl _)
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have e3 : (wrt B).budget = B := rfl
  exact ⟨wrt B, 0x40000, Sw, B + 8, tbP, _, offH, k, σ, scratchEmpty, argsS, 2, mS (default, default) d, Nat.le_refl 2, hk, hc, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega,
    stopFacts_of_run F.rows F.layout F.admitted (by rw [show argsS.run.span = 24 from rfl]; decide), F⟩

/-- **The theorem applies there.** -/
theorem cold_stops_apply : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 339) ∨ StageStop (coldPowersStage k) ⟨m, Host.addrOf (k + 118)⟩ st) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨rt, S, Sw, Si, tb, cell, off, k, σ, line, a, n, m, -, hk, hc, hs, h1, h2, hf, F⟩ := cold_stops_premises
  exact ⟨k, m, hk, (Deployment.C7.Target.coldPowersStops_holds hk hc hs h1 h2 hf F).mono fun _ h ↦ h.imp_left (·.1)⟩

end

#guard_axioms cold_stops_premises
#guard_axioms cold_stops_apply

end ProverX64V3Clmul.Runtime.Witness.BuildRun.Cold
