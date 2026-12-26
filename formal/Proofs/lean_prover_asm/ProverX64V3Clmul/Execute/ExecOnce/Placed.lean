module

public import ProverX64V3Clmul.Execute.ExecOnce.Statics
import ProverX64V3Clmul.Runtime.Common

/-!
# `segments::run`'s image facts at `execute_once`'s call

`SegRunPlaced.of_statics` derives `SegRunPlaced` at `segments::run`'s call from `m` from
`ExecOnceStatics` at the call's stack region (`S + segRunFrame` bytes below RSP and the return
address) and from facts the caller states anyway:
- the table (`DlogTableAt`; its blocks are live and do not wrap around);
- the live blocks (`LiveMapped`);
- the call's stack not wrapping around;
- each object the walk writes (the result, the `Mem`, the `Run`, the steps' `Vec`, and `bl`):
  either one of the caller's objects that does not wrap around, or a live block.

Two hypotheses stay explicit, owed by their owners: the walk kit's shared reads (`K.reads`) and the
pool's reads and writes (`E.reads`, `E.writes`), each off the image's regions.

`SegRunPre.of_statics` then gives `segments::run`'s precondition from `ExecOnceStatics`, those
facts, and the caller's state (`SegRunCaller`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

/-- A byte of a range is in no range apart from it. -/
private theorem notIn_of_apart {a b q : BitVec 64} {n n' : Nat} (ha : NoWrap a n)
    (hb : NoWrap b n') (hap : Apart a n b n') (h1 : InRange a n q) : ¬ InRange b n' q := by
  intro h2
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at h2
  clear ha hb
  unfold Apart at hap
  omega

/-- A region of a sublist of `segRunImageRegions` is one of them. -/
private theorem inRegions_sub [Kraken.Labels] {rs : List Region}
    (hs : ∀ r ∈ rs, r ∈ segRunImageRegions) {p : BitVec 64} (hp : InRegions rs p) : InRegions segRunImageRegions p := by
  obtain ⟨r, hr, hq⟩ := hp
  exact ⟨r, hs r hr, hq⟩

@[expose] public section

/-- **`SegRunPlaced` at the call**: from `ExecOnceStatics` at the call's stack region, the table,
the live blocks, the stack not wrapping around, and each object the walk writes a caller's object
(not wrapping around) or a live block; the kit's shared reads and the pool's reads and writes off
the image's regions. -/
theorem SegRunPlaced.of_statics [Host] {K : MemWalkKit} {E : DispatchEnv} {S : Nat}
    {σ : RtState} {bl : List Region} {tb : Option GPowHdr} {m : MachineData}
    {objs : List Region}
    (hS : ExecOnceStatics σ m.dmem
      (rspOf m - BitVec.ofNat 64 (S + segRunFrame), S + segRunFrame + 8) objs)
    (hstk : NoWrap (rspOf m - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8))
    (hTab : DlogTableAt σ m.dmem tb) (hLM : LiveMapped σ m.dmem)
    (hObj : ∀ o ∈ [(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
      (reg m .r8, 24)] ++ bl, (o ∈ objs ∧ NoWrap o.1 o.2) ∨ o ∈ σ.live)
    (hK : ∀ p, InRegions segRunImageRegions p → ¬ K.reads p)
    (hE : ∀ p, InRegions segRunImageRegions p → ¬ E.writes σ m p ∧ ¬ E.reads σ m p) :
    SegRunPlaced K E S σ bl tb m := by
  -- The parts of `segRunImageRegions`.
  have mRo : ∀ r ∈ roData, r ∈ segRunImageRegions := fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))
  have mCr : ∀ r ∈ constRegs, r ∈ segRunImageRegions := fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr)))
  have mEr : ∀ r ∈ errConstRegions, r ∈ segRunImageRegions := fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have mRr : ∀ r ∈ ProverAsm.Statement.tableRegions runRoData, r ∈ segRunImageRegions :=
    fun r hr ↦ by
      unfold segRunImageRegions
      exact List.mem_append_left _ (List.mem_append_right _ hr)
  have mSr : ∀ r ∈ segRunRoRegions, r ∈ segRunImageRegions := fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_right _ (List.mem_append_left _ hr)
  have mPl : ∀ r ∈ SegWalk.segPoolRegions, r ∈ segRunImageRegions := fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_right _ (List.mem_append_right _ hr)
  -- The table's blocks are live and do not wrap around; `TABLE` does not wrap around.
  have hTnw : NoWrap (addrOf tableLabel) tableBytes := by
    obtain ⟨-, h, -⟩ := hTab
    exact h
  have hblk : ∀ hb, tb = some hb → ∀ b ∈ hb.blocks babyTable, b ∈ σ.live ∧ NoWrap b.1 b.2 := by
    intro hb htb b hb'
    subst htb
    obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := hTab
    exact ⟨(hl b hb').1, (hl b hb').2.2⟩
  -- A region's table facts.
  have offT : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) → OffTable tb rs :=
    fun hs r hr ↦ ⟨hS.offTable r (hs r hr), fun hb htb b hb' ↦
      hS.offLive r (hs r hr) b (hblk hb htb b hb').1⟩
  -- A region's constant-area facts.
  have cArea : ∀ r ∈ segRunImageRegions, ConstArea σ m (S + segRunFrame) r.1 r.2 :=
    fun r hr ↦ ⟨hS.noWrap r hr, hS.offStack r hr, fun i hi ↦
      hS.notOwned _ ⟨r, hr, inRange_off0 hi⟩⟩
  -- A byte of a region is none of the walk's writes, of the table's, of the stack's.
  have offW : ∀ p, InRegions segRunImageRegions p → ¬ WalkW m bl p := by
    rintro p ⟨r, hr, hin⟩ ⟨o, ho, hin'⟩
    rcases hObj o ho with ⟨hob, hnw⟩ | hlv
    · exact notIn_of_apart (hS.noWrap r hr) hnw (hS.offObjs r hr o hob) hin hin'
    · exact notIn_of_apart (hS.noWrap r hr) (hLM o hlv).2.1 (hS.offLive r hr o hlv) hin hin'
  have offTM : ∀ p, InRegions segRunImageRegions p → ¬ TableMem tb p := by
    rintro p ⟨r, hr, hin⟩ (hin' | ⟨hb, htb, b, hb', hin'⟩)
    · exact notIn_of_apart (hS.noWrap r hr) hTnw (hS.offTable r hr) hin hin'
    · exact notIn_of_apart (hS.noWrap r hr) (hblk hb htb b hb').2
        (hS.offLive r hr b (hblk hb htb b hb').1) hin hin'
  have offS : ∀ r ∈ segRunImageRegions, ∀ i < r.2,
      ¬ scratchRet m (S + segRunFrame) (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ notIn_of_apart (hS.noWrap r hr) hstk (hS.offStack r hr) (inRange_off0 hi)
  have inR : ∀ r ∈ segRunImageRegions, ∀ i < r.2,
      InRegions segRunImageRegions (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ ⟨r, hr, inRange_off0 hi⟩
  -- The constants' regions.
  have hlk : ∀ l ∈ lookupLabels, (addrOf l, 16) ∈ segRunImageRegions :=
    fun l hl ↦ mCr _ (List.mem_append_left _ (List.mem_map_of_mem hl))
  have hfr : (addrOf Field.Inv.frobLabel, 6144) ∈ segRunImageRegions :=
    mCr _ (List.mem_append_right _ List.mem_cons_self)
  have hvt : (addrOf vtableLabel + 32#64, 8) ∈ segRunImageRegions :=
    mCr _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- A list of the regions, placed.
  have placed : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) →
      RoPlaced E S σ bl tb m rs := fun hs r hr ↦
    have hr' := hs r hr
    ⟨hS.mapped r hr', hS.noWrap r hr', hS.got r hr', fun i hi ↦
      ⟨offS r hr' i hi, hS.notOwned _ (inR r hr' i hi), offW _ (inR r hr' i hi),
        offTM _ (inR r hr' i hi), (hE _ (inR r hr' i hi)).1, (hE _ (inR r hr' i hi)).2,
        fun b hb hin ↦ notIn_of_apart (hS.noWrap r hr') (hLM b hb).2.1 (hS.offLive r hr' b hb)
          (inRange_off0 hi) hin⟩⟩
  exact {
    roTable := offT mRo
    constsTable := offT mCr
    ro := fun r hr ↦ ⟨hS.mapped r (mRo r hr), hS.noWrap r (mRo r hr), hS.offStack r (mRo r hr),
      (cArea r (mRo r hr)).2.2⟩
    lookups := fun l hl ↦ cArea _ (hlk l hl)
    frob := cArea _ hfr
    vtable := cArea _ hvt
    errArea := fun r hr ↦ cArea r (mEr r hr)
    errTable := offT mEr
    errApart := fun p hp ↦ ⟨offW p (inRegions_sub mEr hp), hK p (inRegions_sub mEr hp)⟩
    runRoBuf := fun t ht ↦
      have hr := mRr _ (List.mem_map_of_mem ht)
      ⟨hS.mapped _ hr, hS.noWrap _ hr, hS.offStack _ hr⟩
    runRoOwn := fun p hp ↦ hS.notOwned p (inRegions_sub mRr hp)
    runRoApart := fun p hp ↦
      have hp' := inRegions_sub mRr hp
      ⟨offW p hp', offTM p hp', (hE p hp').1⟩
    segRo := placed mSr
    pools := placed mPl
    roReads := hK
    poolRo := hE
    errno := ⟨⟨hS.errno.1, hS.errno.2.1, fun _ hi ↦ notIn_of_apart hS.errno.2.1 hstk hS.errno.2.2.1 (inRange_off0 hi)⟩,
      hS.errno.2.2.2⟩ }

/-- **The links' table, where empty, is at the static group**: the `Mem` at `ma`'s control pointer (`696`), with
no bucket mask (`704`), is `emptyGroupLabel`'s address. Producer: `execute_once`'s steps, which store that
label's address there (`Cuts6`: the frame's `2192`, the `Mem` at `1496`). -/
def LinksStatic [Kraken.Labels] (d : DataMem) (ma : BitVec 64) : Prop :=
  ∀ ctrl : BitVec 64, WordAt d (ma + 696#64) 8 ctrl.toNat → WordAt d (ma + 704#64) 8 0 →
    ctrl = addrOf SegRun.Args.emptyGroupLabel

/-- The static empty group is one of the image's regions. -/
theorem emptyGroup_mem [Kraken.Labels] :
    (addrOf SegRun.Args.emptyGroupLabel, 16) ∈ segRunImageRegions := by
  unfold segRunImageRegions segRunRoRegions
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr
      ⟨(SegRun.Args.emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty), List.mem_cons_self, rfl⟩))))

/-- **The links' static empty group is apart from every live block**, the objects and the stack: it is one of
the image's regions, which the statics lie apart from all of them (as `eoReads_off_ro`'s program blocks). With
`rs := σ.live` it is `SegRunPre.emptyLive`. -/
theorem emptyGroupOk_of_statics [Host] {σ : RtState} {d : DataMem} {stk : Region} {objs : List Region}
    (hS : ExecOnceStatics σ d stk objs) {ma : BitVec 64} (hL : LinksStatic d ma) {rs : List Region}
    (hrs : ∀ r ∈ rs, r ∈ σ.live ∨ r ∈ objs ∨ r = stk) : EmptyGroupOk σ d ma rs := by
  intro ctrl h1 h2
  have e := hL ctrl h1 h2
  subst e
  have hm := emptyGroup_mem
  refine ⟨hS.noWrap _ hm, (hS.image.segRo.2.2.1 _ List.mem_cons_self).1, fun p hp ho ↦ ?_, hS.got _ hm,
    fun r hr ↦ ?_⟩
  · obtain ⟨r, hr, hq⟩ := hp
    rw [List.mem_singleton] at hr
    subst hr
    exact hS.notOwned p ⟨_, hm, hq⟩ ho
  · rcases hrs r hr with h | h | rfl
    · exact hS.offLive _ hm r h
    · exact hS.offObjs _ hm r h
    · exact hS.offStack _ hm

/-- **`segments::run`'s precondition at `execute_once`'s call**: `SegRunPre.of_image` with the
image's data and their places from `ExecOnceStatics` (`SegRunPlaced.of_statics`). -/
theorem SegRunPre.of_statics [Host] {K : MemWalkKit} {E : DispatchEnv} {rt : Runtime} {S : Nat}
    {σ : RtState} {plan : Plan} {prog : LeanIsaProgram} {threads : Nat} {x : WalkState GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {tb : Option GPowHdr}
    {m : MachineData} {objs : List Region}
    (hS : ExecOnceStatics σ m.dmem
      (rspOf m - BitVec.ofNat 64 (S + segRunFrame), S + segRunFrame + 8) objs)
    (hstk : NoWrap (rspOf m - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8))
    (hLM : LiveMapped σ m.dmem)
    (hObj : ∀ o ∈ [(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
      (reg m .r8, 24)] ++ bl, (o ∈ objs ∧ NoWrap o.1 o.2) ∨ o ∈ σ.live)
    (hK : ∀ p, InRegions segRunImageRegions p → ¬ K.reads p)
    (hE : ∀ p, InRegions segRunImageRegions p → ¬ E.writes σ m p ∧ ¬ E.reads σ m p)
    (hC : SegRunCaller K E rt S σ plan prog threads x es bl tb m) :
    SegRunPre K E rt S σ plan prog threads x es bl tb m :=
  SegRunPre.of_image hS.image
    (SegRunPlaced.of_statics hS hstk hC.table.1 hLM hObj hK hE) hC

end

end ProverX64V3Clmul.Execute.ExecOnce
