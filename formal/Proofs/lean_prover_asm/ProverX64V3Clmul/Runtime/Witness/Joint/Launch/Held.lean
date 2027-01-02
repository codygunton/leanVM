import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Pass
import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Room
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Keep
import ProverAsm.Heavy

/-!
# What `segments::run` holds in a pass

From the state of `Pass.lean`, for the call `ec` of the loop:

- `memHeld_of`, **`objs_held`**: the objects hold the run at the iteration `u` with each cells that the pages hold;
- `saved_of`, `slots_of`: the frame's words of each cut;
- **`keep_of`**: what the merge needs (`MergeKeep`); `own_of`: the function's own blocks by name;
- `site_of`: the pool.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)
open Cells1216 (wf)

/-! ## The `Mem` in any call -/

section
variable [Host] {e : SegRun.Top.Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- The stack of the call. -/
abbrev stkR (e : SegRun.Top.Ctx) : Region := (rspOf e.m0 - BitVec.ofNat 64 (e.S + segRunFrame), e.S + segRunFrame + 8)

/-- **The links' static empty group**, in no block. -/
theorem group_of (hS : Leave.StartPre e) (so : Sofar e σ lv tb d) {gr : BitVec 64} (hgr : gr = addrOf SegRun.Args.emptyGroupLabel) (h1 : WordAt e.m0.dmem (e.ma + 696#64) 8 gr.toNat)
    (h2 : WordAt e.m0.dmem (e.ma + 704#64) 8 0) (h3 : WordAt d (e.ma + 696#64) 8 gr.toNat) : EmptyGroupOk σ d e.ma ((stkR e :: σ.live) ++ objRegions e) := by
  intro ctrl k1 _
  obtain rfl : ctrl = gr := BitVec.eq_of_toNat_eq (k1.2.symm.trans h3.2)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hS.empty.1 ctrl h1 h2
  obtain ⟨-, -, -, -, b5⟩ := hS.emptyLive ctrl h1 h2
  have hro : ∀ q, InRange ctrl 16 q → RoByte e q := fun q hq ↦ .inl ⟨(addrOf SegRun.Args.emptyGroupLabel, 16), by
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ ?_)))
    exact List.mem_cons_self, hgr ▸ hq⟩
  have a2' : BytesAt e.m0.dmem ctrl (List.replicate 16 0xFF) := a2
  refine ⟨a1, fun i hi ↦ ?_, fun q ⟨r, hr, hq⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
  · have hi' : i < 16 := by simpa using hi
    exact ((so.image _ (hro _ (inRange_off0 hi'))).2.2).trans (a2' i hi)
  · rw [List.mem_singleton.1 hr] at hq
    exact (so.ro_quiet (hro q hq)).1
  · rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact a5 _ (List.mem_append_left _ (by simp))
      · rcases so.swap.live r hr with h | h
        · exact b5 r h
        · have hla := so.apart.2.2 r hr
          refine ExecOnce.apart_of_bytes a1 hla.2.1 (by decide) hla.2.2.2.2.1 fun p hp hin ↦ ?_
          obtain ⟨⟨s1, s2, -, s4⟩, -⟩ := so.image p (hro p hp)
          obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
          rcases h i hi with h | h | h
          · exact s1 h
          · rw [Option.isNone_iff_eq_none.1 h] at s2
            cases s2
          · obtain ⟨b, hb, h⟩ := h
            exact s4 ⟨b, List.mem_append_right _ hb, h⟩
    · refine a5 r (List.mem_append_left _ ?_)
      simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))

/-- **The `Mem` held**, from its bytes, its blocks among the call's. -/
theorem memHeld_of (so : Sofar e σ lv tb d) (env : RunEnv e σ tb d) (hL : Layout e) {hm : MemHdrs} {x : Mem GPow} (hF : MemFullAt d e.ma hm x) (hb : ∀ b ∈ hm.blocks x, b ∈ lv) (hn : (hm.blocks x).Nodup)
    (hg : EmptyGroupOk σ d e.ma ((stkR e :: σ.live) ++ objRegions e)) (h0 : OffTable tb [(hm.ctrl, 16)]) : MemHeld σ d e.ma hm x tb := by
  have hma : (e.ma, memBytes) ∈ objRegions e := List.mem_cons_of_mem _ List.mem_cons_self
  have hro : ∀ r ∈ segRunImageRegions, ∀ p, InRange r.1 r.2 p → ¬ Wable e lv p := fun r hr p hp ↦ (so.ro_quiet (.inl ⟨r, hr, hp⟩)).2.2.2
  have cst : ∀ r ∈ constRegs, ∀ p, InRange r.1 r.2 p → ¬ Wable e lv p := fun r hr ↦ hro r (mem_constRegs hr)
  have hreg : ∀ x' ∈ memRegions e.ma hm x, NoWrap x'.1 x'.2 ∧ 0 < x'.2 ∧ ∀ p, InRange x'.1 x'.2 p → Wable e lv p := fun x' hx ↦ by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hL.objs_noWrap _ hma, by show 0 < memBytes; decide, fun p hp ↦ .inr ⟨_, List.mem_append_left _ hma, hp⟩⟩
    · have hla := so.apart.2.2 x' (so.live_of_lv (hb x' hx))
      exact ⟨hla.2.1, hla.2.2.2.2.1, fun p hp ↦ .inr ⟨x', List.mem_append_right _ (hb x' hx), hp⟩⟩
  have hl : ∀ b ∈ hm.blocks x, b ∈ σ.live := fun b h ↦ so.live_of_lv (hb b h)
  exact {
    full := hF
    mapped := fun i hi ↦ (so.wOk _ (.inr ⟨_, List.mem_append_left _ hma, ProverAsm.Runtime.inRange_add hi⟩)).2.2.2.2
    live := fun b h ↦ have hla := so.apart.2.2 b (hl b h); ⟨hl b h, hla.1, hla.2.1⟩
    table := env.table.1
    disj := ⟨fun x' hx ↦ (hreg x' hx).1, List.pairwise_cons.2 ⟨fun b h ↦ so.objsLive _ hma b (hl b h), apart_of_nodup so.apart hn hl⟩⟩
    notOwned := fun p ⟨x', hx, hp⟩ ↦ (so.wOk p ((hreg x' hx).2.2 p hp)).1
    got := fun x' hx l hl i hi hin ↦ (so.wOk _ ((hreg x' hx).2.2 _ hin)).2.2.2.1 l hl i hi rfl
    offTable := fun x' hx ↦ ⟨ExecOnce.apart_of_bytes (hreg x' hx).1 env.table.1.2.1 (hreg x' hx).2.1 (by decide) fun p hp ht ↦ (so.wOk p ((hreg x' hx).2.2 p hp)).2.1 (.inl ht), fun h he b hb' ↦ by
      have hlt := so.apart.2.2 b (table_live env.table.1 he hb')
      exact ExecOnce.apart_of_bytes (hreg x' hx).1 hlt.2.1 (hreg x' hx).2.1 hlt.2.2.2.2.1 fun p hp hin ↦ (so.wOk p ((hreg x' hx).2.2 p hp)).2.1 (.inr ⟨h, he, b, hb', hin⟩)⟩
    consts := fun x' hx ↦ ⟨fun l hl ↦ ExecOnce.apart_of_bytes (env.consts.1.1 l hl).2.2.1 (hreg x' hx).1 (by decide) (hreg x' hx).2.1 fun p hp hin ↦
        cst (addrOf l, 16) (List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩)) p hp ((hreg x' hx).2.2 p hin),
      ExecOnce.apart_of_bytes env.consts.1.2.2.1 (hreg x' hx).1 (by decide) (hreg x' hx).2.1 fun p hp hin ↦ cst (addrOf ProverX64V3Clmul.Field.Inv.frobLabel, 6144) (List.mem_append_right _ (by simp)) p hp ((hreg x' hx).2.2 p hin),
      ExecOnce.apart_of_bytes env.consts.1.2.1.2.1.2.1 (hreg x' hx).1 (by decide) (hreg x' hx).2.1 fun p hp hin ↦ cst (errnoSlot, 8) (List.mem_append_right _ (by simp)) p hp ((hreg x' hx).2.2 p hin)⟩
    vtable := fun x' hx ↦ ExecOnce.apart_of_bytes env.consts.2.1.2 (hreg x' hx).1 (by decide) (hreg x' hx).2.1 fun p hp hin ↦ cst (addrOf vtableLabel + 32#64, 8) (List.mem_append_right _ (by simp)) p hp ((hreg x' hx).2.2 p hin)
    pos := fun b h ↦ (so.apart.2.2 b (hl b h)).2.2.2.2.1
    liveOff := fun b h p hp hp' ↦ ProverAsm.Runtime.not_inRange_both (so.objsLive _ hma b h) (hL.objs_noWrap _ hma) (so.apart.2.2 b h).2.1 hp' hp
    empty := ⟨fun ctrl h1 h2 ↦ by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hg ctrl h1 h2
      refine ⟨a1, a2, a3, a4, fun r hr ↦ a5 r ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact List.mem_append_right _ hma
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (hl r hr)), fun _ ↦ h0⟩ }

end

/-! ## The call of the loop -/

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {σ0 σ : RtState} {xb ex : List Region} {exP : List Put} {k u : Nat} {f : Nat → UInt8} {d0 d : DataMem}

local notation "ec" => call2 c σ0 d0

section
variable (R : Real c tls off Sw)
include R

theorem ec_seg : segmentCount 22 (SegRun.Top.Ctx.threads ec) = 2 := by
  show segmentCount 22 c.threads = 2
  rw [R.threads]
  decide

theorem ec_bs : Pass.bs 22 (SegRun.Top.Ctx.threads ec) = [5, 13, 21] := by
  show ProverAsm.Model.Segments.bounds 22 (segmentCount 22 c.threads) = _
  rw [R.threads]
  exact bounds_eq

end


/-- A word of the frame. -/
theorem fr (H : PassOf ec ex exP k u f σ d) (o v : Nat) (h8 : o % 8 = 0) (hn : o + 8 ≤ 2440) (hv : (fW ec u (o / 8)).toNat = v) : WordAt d ((ec).R + BitVec.ofNat 64 o) 8 v := has_word H.frame o v h8 hn hv

theorem frp (H : PassOf ec ex exP k u f σ d) (o n v : Nat) (h8 : o % 8 + n ≤ 8) (hn : o / 8 * 8 + 8 ≤ 2440) (hv : (fW ec u (o / 8)).toNat / 256 ^ (o % 8) % 256 ^ n = v) : WordAt d ((ec).R + BitVec.ofNat 64 o) n v := by
  have := has_part (v := v) H.frame (o / 8) (o % 8) n h8 (show 8 * (o / 8) + 8 ≤ 2440 by omega) hv
  rwa [Nat.div_add_mod] at this

/-- **The frame's saved words.** -/
theorem saved_of (H : PassOf ec ex exP k u f σ d) : Saved ec d := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hi : i < 6 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr H 2392 _ rfl (by decide) rfl
    · exact fr H 2400 _ rfl (by decide) rfl
    · exact fr H 2408 _ rfl (by decide) rfl
    · exact fr H 2416 _ rfl (by decide) rfl
    · exact fr H 2424 _ rfl (by decide) rfl
    · exact fr H 2432 _ rfl (by decide) rfl
  · have e : (ec).R + 2440#64 = rspOf (ec).m0 := by
      show rspOf (ec).m0 - 2440#64 + 2440#64 = _
      bv_omega
    have h0 : WordAt (ec).m0.dmem ((ec).R + 2440#64) 8 (wordOf (ec).m0.dmem (rspOf (ec).m0) 8) := by
      refine ⟨fun i hi ↦ ?_, by rw [e]⟩
      rw [← H.ret i hi]
      refine H.so.stack_mapped (frame_stack (n := 2448) H.so.rtPre.1.1 (by decide) ?_).1
      unfold InRange
      bv_omega
    exact h0.of_agree fun i hi ↦ H.ret i hi

/-- **The words that the loop's head reads.** -/
theorem slots_of (H : PassOf ec ex exP k u f σ d) : HeadSlots ec (itOf ec) d := by
  have w : ∀ a, (BitVec.ofNat 64 (wordOf (ec).m0.dmem a 8)).toNat = wordOf (ec).m0.dmem a 8 := fun a ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (Nat.le_refl 8))]
  exact {
    ma := fr H 8 _ rfl (by decide) rfl
    ra := fr H 120 _ rfl (by decide) rfl
    la := fr H 272 _ rfl (by decide) rfl
    res := fr H 320 _ rfl (by decide) rfl
    pl := fr H 440 _ rfl (by decide) rfl
    plan8 := fr H 1016 _ rfl (by decide) (w _)
    plan16 := fr H 760 _ rfl (by decide) (w _)
    plan40 := fr H 752 _ rfl (by decide) (w _)
    plan32 := fr H 1008 _ rfl (by decide) (w _)
    links := fr H 976 _ rfl (by decide) rfl
    g := fr H 656 _ rfl (by decide) rfl
    prog := fr H 968 _ rfl (by decide) rfl
    counts := fr H 1000 _ rfl (by decide) rfl
    rows := fr H 992 _ rfl (by decide) rfl
    inTask := fr H 64 _ rfl (by decide) rfl
    zero := fr H 744 _ rfl (by decide) rfl
    mask := fr H 984 _ rfl (by decide) rfl
    anon := fr H 432 _ rfl (by decide) rfl }

/-- **The objects hold iteration `u` of the run** with the steps of five iterations and the cells `g`, where the pages hold them. For `u = 5` this is `St 5`. -/
theorem objs_held (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : PassOf ec ex exP k u f σ d) {g : Nat → Cell} (hC : ∀ i < 131072, CellAt d (cellAddr pgA i) (g i))
    (hf : ∀ i, 131072 ≤ i → g i = Cell.unwritten) (hu : u < 30) : ObjsHeld ec σ (ec).tb0 d (M g 2, runK u u 5, #[]) ((ec).es0 ++ ems 5) blV := by
  obtain ⟨hS, L⟩ := E.lib R
  have nd : blV.Nodup := (List.nodup_append.1 H.nodup).1
  have bt : ∀ x ∈ blP k u, Has d x := fun x hx ↦ H.bytes x (List.mem_append_left _ (List.mem_append_left _ hx))
  have ot : ∀ x ∈ objP ec u, Has d x := fun x hx ↦ H.bytes x (List.mem_append_right _ hx)
  have hm : Has d ((ec).ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gN (GPow.new 0) N0 2)) := ot _ (by simp [objP])
  have hr : Has d ((ec).ra, 288, wf (raW stA cnA roA 1 1 5 u u)) := ot _ (by simp [objP])
  have hv : Has d ((ec).la, 24, wf fun j ↦ if j = 1 then 8 else 0) := ot _ (by simp [objP])
  have hst : Has d (stA, 40, wf (stW (pl + 288#64) u)) := bt _ (by simp [blP])
  have hcn : Has d (cnA, 4, wf fun _ ↦ BitVec.ofNat 64 5) := bt _ (by simp [blP])
  have hro : Has d (roA, 24, wf (ckW ckA 5)) := bt _ (by simp [blP])
  have hck : Has d (ckA, 393216, wf (rowW 0)) := bt _ (by simp [blP])
  have hpt : Has d (ptA, 16, wf pgA) := bt _ (by simp [blP, pPuts])
  have hgp : ∀ e ∈ gPuts gN (GPow.new 0), Has d e := fun e he ↦ bt e (by simp only [blP, List.mem_append]; exact .inl (.inl (.inl (.inr he))))
  have hm0 : Has d0 (c.ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gH T0 N0 0)) := E.bytes _ (by simp [objPuts])
  have w1 := has_word hm0 696 (addrOf SegRun.Args.emptyGroupLabel).toNat rfl (by decide) rfl
  have w2 := has_word hm0 704 0 rfl (by decide) rfl
  have w3 := has_word hm 696 (addrOf SegRun.Args.emptyGroupLabel).toNat rfl (by decide) rfl
  have hg := group_of hS H.so rfl w1 w2 w3
  obtain ⟨g1, g2⟩ := H.env.2.consts _ List.mem_cons_self
  have hla := has_vec hv 0 ⟨0, 8⟩ 0 rfl (by decide) rfl rfl rfl (Nat.le_refl _)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hla
  have inv : (GPow.new 0).Inv := (ProverAsm.Model.Hints.GPow.Inv.new (by decide)).1
  have hsz := new0_sizes.2.2
  have hM := mem_of_cells (pg := pgA) (cells := g) hm hpt hC hgp inv (short_new (by decide)) (by decide) (by rw [hsz]; decide) (by decide) hf (by decide) (by decide) ⟨by decide, by decide⟩ g2.1 g2.2
  have hbl : (mHdr ptA (addrOf SegRun.Args.emptyGroupLabel) pgA gN).blocks ⟨g, 2, N0, 2, fun _ ↦ [], #[], GPow.new 0⟩ = [(ptA, 16), (pgA 0, 2097152), (pgA 1, 2097152)] ++ gNB := by rw [mHdr_blocks, gN_blocks]
  have sub : ([(ptA, 16), (pgA 0, 2097152), (pgA 1, 2097152)] ++ gNB).Sublist blV := by
    unfold blV
    simp only [List.append_assoc]
    exact (List.Sublist.refl _).append (List.sublist_append_left _ _)
  have MH := memHeld_of H.so H.env.1 L.layout hM (fun b hb ↦ List.mem_append_left _ (sub.subset (hbl ▸ hb))) (hbl ▸ nd.sublist sub) hg (hS.empty.2 _ w1 w2)
  obtain ⟨T1, T2⟩ := rows1_of hr hro (by decide) (by decide)
  have hth : ∀ j (hj : j < (rh1 roA ckA).length), tableHdr (rh1 roA ckA) j = (rh1 roA ckA)[j] := fun j hj ↦ List.getD_eq_getElem _ _ hj
  have RH := held_of hr hro hck (by decide) (by decide) hla
  refine ⟨mHdr ptA (addrOf SegRun.Args.emptyGroupLabel) pgA gN, ⟨1, stA⟩, fun _ ↦ (pl + 288#64, 22), ⟨1, cnA⟩, 1, rh1 roA ckA, ⟨0, 8⟩, MH, run_of hr hst hcn (by decide) hu (by omega) (by decide),
    fun i hi ↦ ?_, has_word hr 240 (2 ^ 64 - 1) rfl (by decide) rfl, ⟨T1, fun j hj ↦ ⟨_, hth j hj ▸ T2 j hj⟩⟩, hla, RH, ?_, hg, fun r hr ↦ ?_, ⟨by decide, by decide⟩, by decide, by decide⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    refine ⟨entries_of H.plan u, ?_⟩
    rw [show BitVec.ofNat 64 (40 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact name_of hst
  · show blV = (mHdr ptA (addrOf SegRun.Args.emptyGroupLabel) pgA gN).blocks ⟨g, 2, N0, 2, fun _ ↦ [], #[], GPow.new 0⟩ ++ [(stA, 40)] ++ [(cnA, 4)] ++ rowSetBlocks (rh1 roA ckA) ++ []
    rw [hbl, rh1_blocks, List.append_nil]
    rfl
  · have n8 : ((8 : BitVec 64) ≠ 0 ∧ (8 : BitVec 64).toNat % 8 = 0) := ⟨by decide, by decide⟩
    simp only [rh1, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨⟨by decide, by decide⟩, fun v hv ↦ by rw [List.mem_singleton.1 hv]; decide⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩


/-- The prediction's words. -/
theorem pred_of (H : PassOf ec ex exP k u f σ d) : SegRun.PredAt d ((ec).R + 328#64) ⟨1, cuA⟩ ⟨1, dsA⟩ pred ∧ SegRun.ArgsAt d ((ec).R + 384#64) ⟨0, 16⟩ pred.args := by
  have ot : ∀ x ∈ ownP f, Has d x := fun x hx ↦ H.bytes x (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  have hcu : Has d (cuA, 8, wf fun _ ↦ 2) := ot _ (by simp [ownP])
  have hds : Has d (dsA, 8, wf fun _ ↦ 1) := ot _ (by simp [ownP])
  have a : ∀ x y : Nat, (ec).R + BitVec.ofNat 64 x + BitVec.ofNat 64 y = (ec).R + BitVec.ofNat 64 (x + y) := fun x y ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w : ∀ y n v : Nat, (328 + y) % 8 + n ≤ 8 → (328 + y) / 8 * 8 + 8 ≤ 2440 → (fW ec u ((328 + y) / 8)).toNat / 256 ^ ((328 + y) % 8) % 256 ^ n = v → WordAt d ((ec).R + 328#64 + BitVec.ofNat 64 y) n v := fun y n v h1 h2 h3 ↦ by
    rw [show (328#64 : BitVec 64) = BitVec.ofNat 64 328 from rfl, a]
    exact frp H _ n v h1 h2 h3
  refine ⟨{
    cursors := has_vec H.frame 328 ⟨1, cuA⟩ 1 rfl (by decide) rfl rfl rfl (Nat.le_refl _)
    cursor := fun i hi ↦ ?_
    fp := w 24 4 _ (by decide) (by decide) (by show (BitVec.ofNat 64 (F 2 + N0 * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = F 2; decide)
    nextFree := w 28 4 _ (by decide) (by decide) (by show (BitVec.ofNat 64 (F 2 + N0 * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = N0; decide)
    dcurs := ?_
    dcur := fun i hi ↦ ?_
    pc := w 80 4 _ (by decide) (by decide) (by show (0 : BitVec 64).toNat / 256 ^ 0 % 256 ^ 4 = 0; decide)
    stream := w 84 4 _ (by decide) (by decide) (by show (0 : BitVec 64).toNat / 256 ^ 4 % 256 ^ 4 = 0; decide)
    stride := w 88 4 _ (by decide) (by decide) (by show (2 : BitVec 64).toNat / 256 ^ 0 % 256 ^ 4 = 2; decide)
    dnf := w 92 4 _ (by decide) (by decide) (by show (2 : BitVec 64).toNat / 256 ^ 4 % 256 ^ 4 = 0; decide) }, has_vec H.frame 384 ⟨0, 16⟩ 0 rfl (by decide) rfl rfl rfl (Nat.le_refl _), fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ absurd hi (Nat.not_lt_zero i),
    fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact has_word hcu 0 2 rfl (by decide) rfl
  · have := has_vec H.frame 360 ⟨1, dsA⟩ 1 rfl (by decide) rfl rfl rfl (Nat.le_refl _)
    rw [show (328#64 : BitVec 64) = BitVec.ofNat 64 328 from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, a]
    exact this
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact has_word hds 0 1 rfl (by decide) rfl

/-- The table that the call took into its frame. -/
theorem table_of (H : PassOf ec ex exP k u f σ d) : GPowAt d ((ec).R + 1744#64) gH T0 := by
  have hstr : T0.strides.size ≤ 1026 := by
    have := T0_inv.2.2.2
    unfold N0 at this
    omega
  exact gpow_of (j0 := 218) H.frame (by decide) (fun j hj ↦ (ite_eq_left ⟨by omega, by omega⟩).trans (by rw [Nat.add_sub_cancel_left]))
    (fun e he ↦ H.bytes e (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he))))) T0_inv.1 T0_short (by decide) hstr (by decide)

/-- **The function's own blocks by name.** `outs`: those of the outputs. -/
theorem own_of (H : PassOf ec ex exP k u f σ d) (hr : Has d ((ec).ra, 288, wf (raW stA cnA roA 1 1 5 u u))) : OwnHeld ec (St 5) (ownV ++ ex) (fun b ↦ b ∈ ex) hdV [] d := by
  have nd := (List.nodup_append.1 H.nodup).2.1
  refine ⟨table_of H, ⟨2, has_vec H.frame 776 ⟨2, pcA⟩ 2 rfl (by decide) rfl rfl rfl (Nat.le_refl _)⟩, ⟨1, (pred_of H).1.cursors⟩, ⟨1, has_vec H.frame 360 ⟨1, dsA⟩ 1 rfl (by decide) rfl rfl rfl (Nat.le_refl _)⟩,
    ⟨0, (pred_of H).2.hdr⟩, fr H 112 _ rfl (by decide) rfl, ⟨1, frp H 7 1 1 (by decide) (by decide) (by show (BitVec.ofNat 64 (2 ^ 56)).toNat / 256 ^ 7 % 256 ^ 1 = 1; decide), .inl ⟨by decide, rfl⟩⟩, has_word hr 40 1 rfl (by decide) rfl, fun b ↦ ?_, ?_, fun b hb h ↦ ?_⟩
  · show _ ↔ b ∈ hdV.all T0 [] ∨ _
    rw [hdV_all, List.mem_append]
  · show (hdV.all T0 []).Nodup
    rw [hdV_all]
    exact (List.nodup_append.1 nd).1
  · have h : b ∈ hdV.all T0 [] := h
    rw [hdV_all] at h
    exact (List.nodup_append.1 nd).2.2 b h b hb rfl

/-- **What the merge needs.** -/
theorem keep_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : PassOf ec ex exP k u f σ d) : MergeKeep ec (St 5) pred 22 obA blV (ownV ++ ex) σ (ec).tb0 d := by
  have hsg : segmentCount 22 (SegRun.Top.Ctx.threads ec) = 2 := ec_seg R
  have hbs : Pass.bs 22 (SegRun.Top.Ctx.threads ec) = [5, 13, 21] := ec_bs R
  have L := (E.lib R).2
  have hob : outBlock ec 22 obA = (obA, 1168) := by
    show (obA, SegRun.outBytes * segmentCount 22 (SegRun.Top.Ctx.threads ec)) = _
    rw [hsg]
    rfl
  have iv : ∀ {b}, b ∈ vecB → b ∈ ownV ++ ex := fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)
  have nd := (List.nodup_append.1 (List.nodup_append.1 H.nodup).2.1).1
  have hbp : Has d (bpA, 24, wf fun j ↦ BitVec.ofNat 64 (5 + 8 * j)) := H.bytes _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by simp [ownP]))))
  have hlive : ∀ b ∈ blV ++ (ownV ++ ex), b ∈ σ.live := fun b hb ↦ H.so.live_of_lv hb
  have hd := live_disjoint H.so.apart H.nodup hlive
  refine {
    env := H.env
    fit := ⟨?_, ?_⟩
    out := by rw [hob]; exact iv (by simp [vecB])
    pred := ⟨⟨1, cuA⟩, ⟨1, dsA⟩, ⟨0, 16⟩, (pred_of H).1, (pred_of H).2, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ (by cases hb), fun b hb ↦ ?_⟩
    bounds := ⟨bpA, fr H 112 _ rfl (by decide) rfl, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    segs := by rw [hsg]; exact fr H 72 _ rfl (by decide) rfl
    outVec := ⟨by rw [hsg]; exact fr H 528 _ rfl (by decide) rfl, fr H 536 _ rfl (by decide) rfl⟩
    table := ⟨gH, table_of H, fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb), fun b hb ↦ ?_⟩
    roTable := fun q hq ↦ (H.so.image q (constRead_ro (hq.elim (fun hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))) fun hq ↦ .inr (.inr (.inr (.inr (.inr (.inr hq)))))))).2.1
    disj := hd
    objs := ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩ }
  · rw [hbs]
    unfold SegRun.Top.StartsFit
    decide
  · exact ⟨List.nodup_nil, fun b _ a ha ↦ by cases ha⟩
  · rw [List.mem_singleton.1 (show b ∈ [(cuA, 8)] from hb)]
    exact iv (by simp [vecB])
  · rw [List.mem_singleton.1 (show b ∈ [(dsA, 8)] from hb)]
    exact iv (by simp [vecB])
  · rw [hob]
    have hb : b ∈ [(cuA, 8), (dsA, 8)] := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · rw [hsg]
    exact fr H 80 _ rfl (by decide) rfl
  · rw [hsg] at hi
    rw [hbs]
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact has_word hbp 0 5 rfl (by decide) rfl
    · exact has_word hbp 8 13 rfl (by decide) rfl
    · exact has_word hbp 16 21 rfl (by decide) rfl
  · rw [hsg]
    exact iv (by simp [vecB])
  · rw [hob, hsg]
    decide
  · rw [hob]
    exact fun h ↦ (List.nodup_append.1 nd).2.2 (obA, 1168) (by simp [vecB]) b hb h.symm
  · rw [List.append_assoc]
    exact Prep.wrs_disjoint L.layout H.so hd
  · refine H.so.stack_mapped ?_
    have h8 := H.so.rtPre.1.1
    have e : (ec).R = rspOf (ec).m0 - 2440#64 := rfl
    have hf : 2448 ≤ segRunFrame := by decide
    have := (rspOf (ec).m0).isLt
    unfold scratchRet InRange
    rw [e]
    bv_omega
  · exact (H.so.wOk _ (.inr ⟨((ec).ma, memBytes), List.mem_append_left _ (by simp [objRegions]), ProverAsm.Runtime.inRange_add hi⟩)).2.2.2.2
  · exact (H.so.wOk _ (.inr ⟨((ec).ra, SegRun.runBytes), List.mem_append_left _ (by simp [objRegions]), ProverAsm.Runtime.inRange_add hi⟩)).2.2.2.2

/-- **The pool.** -/
theorem site_of (H : PassOf ec ex exP k u f σ d) (S : Warm ec P l (InRange pl 2128) σ (blV ++ (ownV ++ ex)) d) : AtSite ec P σ l (ec).tb0 (blV ++ (ownV ++ ex)) d ∧ PoolHeld ec P σ l d := by
  obtain ⟨⟨S, h0, hh⟩, hcl, -⟩ := S
  have e : itOf ec = (site ec P σ l d).it := by
    show (ec).σ0.tls 0 + _ = P.tbs 0 + _
    rw [h0]
  exact ⟨⟨S, by rw [← e]; exact fr H 64 _ rfl (by decide) rfl, by rw [← e]; exact hcl⟩, hh⟩

end

#guard_axioms objs_held
#guard_axioms keep_of
#guard_axioms own_of
#guard_axioms site_of
#guard_axioms saved_of
#guard_axioms slots_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
