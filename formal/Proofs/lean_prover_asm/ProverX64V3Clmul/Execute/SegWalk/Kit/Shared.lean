module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Loop
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Shared

/-!
# The worker's shared reads (x86-64)

For a set of shared reads `reads`, the kit's predicates on the shared data hold *stably*: they hold
of every memory that agrees with this one on `reads` (`Stable`). A stable predicate is kept by any
write off `reads` (`Stable.frame`). This is the shared data's frame law, stated once instead of a
frame lemma per layout.

- `SharedAt`: the plan's layout and the g-power table's, the loop's laws' conclusions
  (`PlanOk`, `GOk`), each stable; and what `Jump.PlanLenLaw` asks of the program's length, which no
  layout gives;
- `gBlocksOf`: the g-power table's blocks of a stable `GOk`'s header, a function of the bytes on
  `reads` only;
- `EntriesAt`: a stream's entries' predicate `E` of its entries, and each entry a `Vec<F192>` in
  the slice (`EntryVecs`), stable.

`sharedLaws`: `SharedLaws` of any kit whose `Shared`, `gBlocks` and `reads` are these.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (PlanHdr PlanAt)
open ProverX64V3Clmul.Execute.SegWalk.Loop

@[expose] public section

variable (reads : BitVec 64 → Prop)

/-! ## Stable predicates -/

/-- Memory `d'` agrees with `d` on the shared reads. -/
def Agree (d' d : DataMem) : Prop := ∀ p, reads p → d'.get? p = d.get? p

/-- **`P` holds of every memory agreeing with `d` on the shared reads.** -/
def Stable (P : DataMem → Prop) (d : DataMem) : Prop := ∀ d', Agree reads d' d → P d'

variable {reads}

theorem Agree.trans {d d' d'' : DataMem} (h1 : Agree reads d'' d') (h2 : Agree reads d' d) :
    Agree reads d'' d := fun p hp ↦ (h1 p hp).trans (h2 p hp)

theorem Agree.symm {d d' : DataMem} (h : Agree reads d' d) : Agree reads d d' :=
  fun p hp ↦ (h p hp).symm

/-- A stable predicate holds. -/
theorem Stable.now {P : DataMem → Prop} {d : DataMem} (h : Stable reads P d) : P d :=
  h d fun _ _ ↦ rfl

/-- **A stable predicate is kept off the shared reads.** -/
theorem Stable.frame {P : DataMem → Prop} {d d' : DataMem} (h : Stable reads P d)
    (hag : Agree reads d' d) : Stable reads P d' :=
  fun _ h' ↦ h _ (h'.trans hag)

/-- Agreeing memories have the same stable predicates. -/
theorem stable_eq {P : DataMem → Prop} {d d' : DataMem} (hag : Agree reads d' d) :
    Stable reads P d' = Stable reads P d :=
  propext ⟨fun h _ h' ↦ h _ (h'.trans hag.symm), fun h ↦ h.frame hag⟩

variable (reads)

/-! ## The shared data -/

/-- **The plan at `pl` in the layout `ph`** (`PlanAt`, the loop kit's hints and ops), the ranges
the loop reads not wrapping and among the shared reads, what its hints point to (`RefsOk`):
`SharedLaws.shared_plan`'s conclusion. -/
def PlanOk (d : DataMem) (pl : BitVec 64) (ph : PlanHdr) (plan : Plan) : Prop :=
  PlanAt loopKit.HintAt loopKit.OpAt d pl ph plan ∧
    (∀ c : Ctx, c.pl = pl → c.ph = ph → c.plan = plan → c.lp = lpOf ph →
      ∀ q, PlanRange c q → NoWrap q.1 q.2 ∧ ∀ j < q.2, reads (q.1 + BitVec.ofNat 64 j)) ∧
    RefsOk reads d (lpOf ph) plan

/-- **The g-power table `g` at `ga` in the blocks `gh`**, sound, its regions pairwise apart, none
empty, among the shared reads: `SharedLaws.shared_gpow`'s conclusion. -/
def GOk (d : DataMem) (ga : BitVec 64) (g : GPow) (gh : GPowHdr) : Prop :=
  GPowAt d ga gh g ∧ g.Inv ∧ Disjoint (gpowRegions ga gh g) ∧ (∀ b ∈ gh.blocks g, 0 < b.2) ∧
    ∀ r ∈ gpowRegions ga gh g, ∀ p, InRange r.1 r.2 p → reads p

/-- **The kit's shared data**: the plan and the g-power table, each stable; the program's length at most
`MAX_INDEX`, its word apart from the g-power table (`Jump.PlanLenLaw`). -/
def SharedAt (d : DataMem) (pl ga : BitVec 64) (plan : Plan) (g : GPow) : Prop :=
  (∃ ph, Stable reads (fun d ↦ PlanOk reads d pl ph plan) d ∧
    plan.prog.size ≤ ProverAsm.Model.Hints.maxIndex ∧ Apart (ph.program + 16#64) 8 ga gpowBytes) ∧
    ∃ gh, Stable reads (fun d ↦ GOk reads d ga g gh) d

open Classical in
/-- **The g-power table's blocks**: a stable `GOk`'s header's, none without one. -/
noncomputable def gBlocksOf (d : DataMem) (ga : BitVec 64) (g : GPow) : List Region :=
  if h : ∃ gh, Stable reads (fun d ↦ GOk reads d ga g gh) d then (Classical.choose h).blocks g
  else []

/-- **Each entry of `en` is a `Vec<F192>` in the entries' slice `e`** (`EntryVecAt`, entry `j` at
`24 j`), as `Stream::pop` reads it. -/
def EntryVecs (d : DataMem) (e : BitVec 64 × Nat)
    (en : Option (Array (List LeanVM.Parameters.E))) : Prop :=
  ∀ es, en = some es → ∀ j (hj : j < es.size), EntryVecAt reads d (e.1 + BitVec.ofNat 64 (24 * j)) es[j]

/-- **A stream's entries `e` hold its entries** as `E` says, each entry a `Vec<F192>` in the slice
(`EntryVecs`), stably. -/
def EntriesAt (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop)
    (d : DataMem) (e : BitVec 64 × Nat) (st : ProverAsm.Model.Execute.Stream) : Prop :=
  Stable reads (fun d ↦ E d e st.entries ∧ EntryVecs reads d e st.entries) d

variable {reads}

/-! ## Their laws -/

theorem sharedAt_frame {d d' : DataMem} {pl ga : BitVec 64} {plan : Plan} {g : GPow}
    (h : SharedAt reads d pl ga plan g) (hag : Agree reads d' d) : SharedAt reads d' pl ga plan g :=
  ⟨h.1.imp fun _ h ↦ h.imp_left fun h ↦ h.frame hag, h.2.imp fun _ h ↦ h.frame hag⟩

theorem gBlocksOf_frame {d d' : DataMem} {ga : BitVec 64} {g : GPow} (hag : Agree reads d' d) :
    gBlocksOf reads d' ga g = gBlocksOf reads d ga g := by
  unfold gBlocksOf
  have : (fun gh ↦ Stable reads (fun d ↦ GOk reads d ga g gh) d') =
      fun gh ↦ Stable reads (fun d ↦ GOk reads d ga g gh) d :=
    funext fun _ ↦ stable_eq hag
  rw [this]

theorem entriesAt_frame {E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    {d d' : DataMem} {e : BitVec 64 × Nat} {st : ProverAsm.Model.Execute.Stream}
    (h : EntriesAt reads E d e st) (hag : Agree reads d' d) : EntriesAt reads E d' e st :=
  Stable.frame h hag

theorem entriesAt_vec {E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    {d : DataMem} {e : BitVec 64 × Nat} {st : ProverAsm.Model.Execute.Stream}
    (h : EntriesAt reads E d e st) : EntryVecs reads d e st.entries :=
  h.now.2

/-- **The shared data's laws**: a kit whose `Shared`, `gBlocks` and `reads` are these, with the
worker's loop kit. -/
theorem sharedLaws (K : WalkKit GPow) (hS : K.Shared = SharedAt K.reads)
    (hG : K.gBlocks = gBlocksOf K.reads) : SharedLaws K loopKit where
  shared_plan d pl ga plan g h := by
    rw [hS] at h
    obtain ⟨ph, hp⟩ := h.1
    exact ⟨ph, hp.1.now⟩
  shared_gpow d pl ga plan g h := by
    rw [hS] at h
    have hex := h.2
    have hc := Classical.choose_spec hex
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc.now
    refine ⟨Classical.choose hex, h1, h2, ?_, h3, h4, h5⟩
    rw [hG]
    unfold gBlocksOf
    simp only [hex, ↓reduceDIte]
  gBlocks_frame d d' ga g hag := by
    rw [hG]
    exact gBlocksOf_frame hag

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
