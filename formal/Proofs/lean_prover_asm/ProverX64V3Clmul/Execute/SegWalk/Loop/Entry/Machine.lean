module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Held
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s prologue: the machine at its leaf (x86-64)

The prologue writes only its frame and the run (`Opened.leaf_same`), none of the runtime's memory
or a GOT slot: the run is a `Frame` of the runtime's (`Opened.leaf_frame`), and the runtime's
precondition holds at the loop's RSP for the callees' stack (`Opened.leaf_rt`). The segment's
machine is there on its segment (`Opened.leaf_segOn`): its footprint and the read-only data
are off what the prologue writes, and the stacks the machine's facts are apart from lie inside the
entry's (`apart_lower`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.LoopEntry (Kind apart_of_sep)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le not_inRange_of_apart')

public section

/-! ## Stacks -/

/-- **Apart from a stack, apart from a stack inside it.** -/
theorem apart_lower {m m' : MachineData} {S S' : Nat} {a : BitVec 64} {k : Nat}
    (h : Apart a k (rspOf m - BitVec.ofNat 64 S) (S + 8)) (hn : S ≤ (rspOf m).toNat)
    (hn' : S' ≤ (rspOf m').toNat) (h1 : (rspOf m).toNat - S ≤ (rspOf m').toNat - S')
    (h2 : (rspOf m').toNat ≤ (rspOf m).toNat) :
    Apart a k (rspOf m' - BitVec.ofNat 64 S') (S' + 8) := by
  unfold Apart at *
  rw [toNat_sub_of_le hn] at h
  rw [toNat_sub_of_le hn']
  omega

/-- **A range off a stack is apart from it.** -/
theorem apart_stack {m : MachineData} {S : Nat} (hN : S ≤ (rspOf m).toNat)
    (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) {a : BitVec 64} {k : Nat} (hnw : NoWrap a k) (hk : 0 < k)
    (h : ∀ q, InRange a k q → ¬ scratchRet m S q) :
    Apart a k (rspOf m - BitVec.ofNat 64 S) (S + 8) :=
  apart_of_sep hnw (by unfold NoWrap; rw [toNat_sub_of_le hN]; omega) hk (by omega) h fun q hq hn ↦ hn hq

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)
  {m' : MachineData}

local notation "cE" => E.c rt stop

/-- What the prologue writes: its frame and the run. -/
@[expose] def Opened.leafW (rt' : Runtime) (stop' : ProverAsm.Model.Segments.Stop) (p : BitVec 64) : Prop :=
  InRange (frameReg (E.c rt' stop').R).1 (frameReg (E.c rt' stop').R).2 p ∨
    InRange (reg m .rcx) runBytes p

include P hS in
/-- **The prologue's leaf wrote only the frame and the run.** -/
theorem Opened.leaf_same (hm : Match (E.env rt stop) wEntry.S0 m') :
    SameOutside m.dmem m'.dmem (E.leafW rt stop) := by
  have hwf := E.env_wf (rt := rt) (stop := stop) P hS
  obtain ⟨h0, -, h2, -⟩ := E.env_regions (rt := rt) (stop := stop)
  refine (hm.sameOutside_within hwf entry_regs.2.2.2.2.2).mono fun p ⟨q, hq, b, sz, hb, hlo, hhi⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · dsimp only at hb hlo hhi
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hnw := E.frame_noWrap (rt := rt) (stop := stop) P hS
    unfold NoWrap at hnw
    refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
    simp only [frameReg, frameRegBytes] at hnw ⊢; omega
  · dsimp only at hb hlo hhi
    rw [h2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hnw := (pre_objs_disj P).1 (reg m .rcx, runBytes) (by simp)
    unfold NoWrap at hnw
    exact .inr (by rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]; simp only [runBytes] at hnw ⊢; omega)

include P hS in
/-- **A byte the prologue writes**: on the entry's stack, or an object's. -/
theorem Opened.leafW_kind {p : BitVec 64} (hp : E.leafW rt stop p) :
    scratchRet m S p ∨ objByte m bl p :=
  hp.elim (fun h ↦ .inl (E.frame_scratch P hS h)) fun h ↦ .inr ⟨(reg m .rcx, runBytes), by simp, h⟩

include P hS in
/-- **The prologue's run is a runtime frame**: the frame and the run written, nothing given. -/
theorem Opened.leaf_frame (hm : Match (E.env rt stop) wEntry.S0 m') :
    ProverX64V3Clmul.KeccakGkr.Frame rt σ σ (E.leafW rt stop) (fun _ ↦ False) m m' :=
  SegWalk.Frame.of_safe P.rt.2.1 P.rt.2.2.1 P.rt.2.2.2.2.1
    (hm.kept_ro (E.env_wf (rt := rt) (stop := stop) P hS)) (E.leaf_same P hS hm)
    (fun _ hp ↦ (entryByte_ok P ((E.leafW_kind P hS hp).elim .inl (.inr ∘ .inl))).1)
    fun l hl i hi hp ↦ (entryByte_ok P ((E.leafW_kind P hS hp).elim .inl (.inr ∘ .inl))).2
      ⟨l, hl, i, hi, rfl⟩

include P hS in
/-- The loop's RSP. -/
theorem Opened.R_toNat : (cE).R.toNat = (rspOf m).toNat - walkFrame :=
  LoopEntry.entry_R (pre_stackN P).1 (by omega)

include P hS in
/-- **The runtime's precondition at the loop's RSP**, for the callees' stack. -/
theorem Opened.leaf_rt (hm : Match (E.env rt stop) wEntry.S0 m') (hrsp : rspOf m' = (cE).R) :
    RtPre rt ((cE).hS + 8) σ m' := by
  have e : S = (cE).hS + 8 + walkFrame := by
    show S = S - (walkFrame + 8) + 8 + walkFrame; omega
  have h0 : RtPre rt ((cE).hS + 8 + walkFrame) σ m := e ▸ P.rt
  exact ProverX64V3Clmul.KeccakGkr.RtPre.at_frame h0 (E.leaf_frame P hS hm) (fun _ h ↦ h.elim) hrsp

/-! ## The segment's machine -/

include P in
/-- **The segment's footprint is off what the prologue writes.** -/
theorem Opened.foot_eoff {p : BitVec 64}
    (hp : SegWalk.Foot (reg m .rdx) E.h E.s.mem pg pgt ga n E.gh E.tb p) : EOff m S p := by
  rcases hp with ⟨r, hr, hin⟩ | hp | ⟨e, he, hin⟩
  · rcases List.mem_append.1 ((segRegions_perm _ _ _ _ _ _ _ _).subset hr) with hr' | hr'
    · rcases List.mem_append.1 hr' with hr' | hr'
      · exact E.obj_eoff P (.inl hr') (fun q hq ↦ by
          rcases List.mem_cons.1 hr' with rfl | hr''
          · exact ⟨(reg m .rdx, segBytes), by simp, hq⟩
          · exact ⟨r, List.mem_append_right _ (E.h_bl hr''), hq⟩) hin
      · have hrd := E.gReads r hr' p hin
        exact eoff_of (pre_reads_ok P hrd).2.2.1 fun hw ↦ (P.wOk p hw).2.2.1 hrd
    · have hpg := (pre_pages_kind P r hr').2.2 p hin
      exact ⟨(pre_page_ok P hpg).2.2.1, fun hr ↦
        (pre_page_ok P hpg).2.2.2.2.1 ⟨(reg m .rcx, runBytes), by simp, hr⟩⟩
  · obtain ⟨hs, ho⟩ := (fun q hq ↦ (⟨pre_table_scratch P E.table.1 E.table.2.1 E.table.2.2.1 hq,
      fun hob ↦ (pre_obj_ok P hob).2.2.2.2.2 _ E.table.2.2.2.2.2 hq⟩ :
        ¬ scratchRet m S q ∧ ¬ objByte m bl q)) p hp
    exact ⟨hs, fun hr ↦ ho ⟨(reg m .rcx, runBytes), by simp, hr⟩⟩
  · rw [E.emptyCtrls_eq P e he] at hin
    obtain ⟨hs, hw, -⟩ := pre_ro_ok P emptyGroup_walkConsts hin
    exact eoff_of hs fun h ↦ hw (.inl h)

include P in
/-- **A byte the segment's calls read only is off what the prologue writes.** -/
theorem pre_ro_eoff {q : BitVec 64} (hq : SegWalk.RoByte q) : EOff m S q := by
  obtain ⟨r, hr, hin⟩ := roByte_walkConsts hq
  exact eoff_of (pre_ro_ok P hr hin).1 fun h ↦ (pre_ro_ok P hr hin).2.1 (.inl h)

include P hS in
/-- **The segment's machine at the loop's head**, on its segment for the callees' stack. -/
theorem Opened.leaf_segOn (hm : Match (E.env rt stop) wEntry.S0 m') (hrsp : rspOf m' = (cE).R) :
    SegOn rt ((cE).hS + 8) σ (reg m .rdx) E.h E.s.mem pg pgt ga n E.gh E.tb m' := by
  have hwf := E.env_wf (rt := rt) (stop := stop) P hS
  have hk := hm.kept_ro hwf
  have hag := (E.leaf_agree P hS hm).2
  have agRB : ∀ q, SegWalk.RoByte q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    hag q (pre_ro_eoff P hq)
  have C := E.consts P
  obtain ⟨hd, hsk⟩ := E.seg_kind P
  have hN := pre_stackN P
  have hR := E.R_toNat (rt := rt) (stop := stop) P hS
  have hR' : (rspOf m').toNat = (rspOf m).toNat - walkFrame := by rw [hrsp]; exact hR
  have hW : walkFrame = 2792 := rfl
  have hS' : (cE).hS = S - (walkFrame + 8) := rfl
  have hn' : (cE).hS + 8 ≤ (rspOf m').toNat := by rw [hR', hS']; omega
  have h1 : (rspOf m).toNat - S ≤ (rspOf m').toNat - ((cE).hS + 8) := by rw [hR', hS']; omega
  have h2 : (rspOf m').toNat ≤ (rspOf m).toNat := by rw [hR']; omega
  have low : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m - BitVec.ofNat 64 S) (S + 8) →
      Apart a k (rspOf m' - BitVec.ofNat 64 ((cE).hS + 8)) ((cE).hS + 8 + 8) :=
    fun h ↦ apart_lower h hN.1 hn' h1 h2
  have ca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m S a k → ConstArea σ m' ((cE).hS + 8) a k :=
    fun h ↦ h.of_stack hN.1 hn' h1 h2
  have hbytes : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs →
      (∀ i < bs.length, SegWalk.RoByte (a + BitVec.ofNat 64 i)) → BytesAt m'.dmem a bs :=
    fun hb hro ↦ BytesAt.of_agree hb fun i hi ↦ agRB _ (hro i hi)
  refine
    { rt := E.leaf_rt P hS hm hrsp
      df := (by call_rule hm.df.trans P.df)
      held := SegHeld.agree (E.segHeld P) hk fun p hp ↦ hag p (E.foot_eoff P hp)
      consts := HintsConsts.of_agree P.hints.1 (fun p hp ↦ agRB p (.inl hp)) hN.1 hn' h1 h2
      vtable := ⟨⟨P.hints.2.1.1.of_agree fun i hi ↦ agRB _ (.inr (.inl (inRange_off0 hi))),
        P.hints.2.1.2⟩, ca P.hints.2.2⟩
      constsOff := P.roOff.1
      tableOff := ⟨low E.table.2.1, fun hb e b hbb ↦ low (E.table.2.2.1 hb e b hbb)⟩
      stack := fun r hr ↦ low (apart_stack hN.1 hN.2 (hd.1 r hr) (hsk r hr).2.1 fun q hq ↦
        (E.seg_ok P ((hsk r hr).2.2 q hq)).2.1)
      emptyStack := fun e he ↦ by
        rw [E.emptyCtrls_eq P e he]; exact low P.pools.2.2.2.2.2.2.1.2.1
      pools := ?_
      cachePools := ?_
      segConsts := ?_
      poolsOff := C.poolsOff }
  · obtain ⟨hl, hu, hua, hur⟩ := C.pools
    refine ⟨fun l hlm ↦ ?_, hbytes hu fun i hi ↦ .inr (.inr (.inl
      ⟨(addrOf SegWalk.unwrittenLabel, 32),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        inRange_off0 (by simpa using hi)⟩)), ca hua, hur⟩
    obtain ⟨hb, hal, hcl, hrl⟩ := hl l hlm
    refine ⟨hbytes hb fun i hi ↦ .inr (.inr (.inl ⟨(addrOf l, 16), ?_,
      inRange_off0 (by simpa [SegWalk.poolBytes] using hi)⟩)), hal, ca hcl, hrl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
    rcases hlm with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · obtain ⟨hpa, hdj, hca⟩ := C.cachePools
    exact ⟨fun p hp ↦ ⟨hbytes (hpa p hp).1 fun i hi ↦ .inr (.inr (.inr (.inl
        ⟨_, List.mem_map_of_mem hp, inRange_off0 hi⟩))), (hpa p hp).2⟩, hdj,
      fun r hr ↦ ⟨ca (hca r hr).1, (hca r hr).2⟩⟩
  · obtain ⟨hpa, hca⟩ := C.segConsts
    exact ⟨fun p hp ↦ ⟨hbytes (hpa p hp).1 fun i hi ↦ .inr (.inr (.inr (.inr
        ⟨_, List.mem_map_of_mem hp, inRange_off0 hi⟩))), (hpa p hp).2⟩,
      fun r hr ↦ ⟨ca (hca r hr).1, (hca r hr).2⟩⟩

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
