module

public import ProverX64V3Clmul.Hash.StepPlace

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the in-place loop, the entry moved

The steps from links' 228 (the slot's mirror; an `EMPTY` slot: the bucket's byte; a `DELETED` one: the two
entries exchanged) and 280 (an `EMPTY` slot: the bucket's mirror and the entry copied).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-- **`cmpb $-1, x`**. -/
theorem ff_eval [Kraken.Labels] {env : Env} {x : Sym} :
    (SBool.cmp .eq .W8 x (.lit 18446744073709551615)).eval env = decide ((x.eval env).toNat % 2 ^ 8 = 255) := by
  show (low .W8 (x.eval env) == low .W8 (BitVec.ofNat 64 18446744073709551615)) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
  simp [low, BitVec.toNat_setWidth, Width.bits]

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

variable (hE : c.E.Ok) (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hE hp W he

/-- **The slot elsewhere** (links' 228). -/
theorem step228 (hA : AtC k c 24 g st) : Goal k c 24 g st := by
  obtain ⟨T, h, ni, hI, hle, hs, hh, hdel, hni, hne, hHf, h41, hel, h57, h48, h58, h49, hcase⟩ :=
    (show P228 c g st.data from hA.p.1)
  have hTm := hHf.mask
  have h3 := hI.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hN := old_blkN he h0
  have hW := win_oldBlk he (alive_at hA) h0
  have hm22 := hI.base.mask
  have hml := mirror_lt c.t.mask ni
  have hniT : ni ≤ T.mask := by rw [hTm]; exact hni
  have hiT : (g 47).toNat ≤ T.mask := by rw [hTm]; exact hle
  have hmne := (hs.mirrorPos_ne hniT hiT hne).1
  rw [hTm] at hmne
  have h31 : g 31 = c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask ni) := by
    refine Eq.trans (show g 31 = _ from base16 (hA.m.aliases (.bin .add .W64 (v 21) (v 56)) 5 (-16) rfl)) ?_
    show BinOp.apply .add .W64 (g 21) (g 56) + _ = _
    rw [add64, ← hHf.mir, ← addr_add, ofNat_self, hI.base.ctrl]
  have h60 : g 60 = c.ctrl + BitVec.ofNat 64 (g 47).toNat := by
    rw [ofNat_self, ← hI.base.ctrl]
    exact (base0 (hA.m.aliases (.bin .add .W64 (v 21) (v 47)) 8 0 rfl)).trans add64
  have hbl := (T.ctrl ni).toNat_lt
  have hT1 : (T.setCtrl ni (h2 h)).Shape := hs.setCtrl hniT (.inr (.inr (h2_full hh)))
  have hmirb : ∀ {S : SState} {st' : MachineState}, Match ((node C 24).envAt k g st.data) S st'.data →
      w1Ok S 5 0 (.un .trunc .W8 (v 41)) = true →
      st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask ni)) = some (h2 h) := by
    intro S st' hm hw
    rw [← h31, byte_wr hm (b := g 31) (n := 1) rfl (by decide) hw]
    show some (byteOf (UnOp.apply .trunc .W8 (g 41)) 0) = _
    rw [byteOf_trunc8, h41]
    rfl
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w228
  simp only [Bool.and_eq_true] at hok1 hok2
  refine walkC hE hp he hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the slot `EMPTY`
    have hff := of_decide_eq_true (ff_eval.symm.trans hc.1)
    rw [show ((v 57).eval ((node C 24).envAt k g st.data)) = g 57 from rfl, h57] at hff
    have hE : T.ctrl ni = ctrlEmpty := UInt8.toNat_inj.mp (by
      rw [show ctrlEmpty.toNat = 255 from rfl]; omega)
    have hinv := (hcase.resolve_right fun h => absurd (h.1.symm.trans hE) (by decide)).2
    have hjs : ∀ j ∈ [mirrorPos c.t.mask ni, (g 47).toNat], j < c.t.mask + 17 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
    have hwb : ∀ a, InRegions ((wOf [(8, (0, 1)), (5, (0, 1))]
        [(31, 1), (48, C.esz), (58, C.esz), (60, 1)]).map fun q => (g q.1, q.2)) a →
        WB C.esz c.ctrl [mirrorPos c.t.mask ni, (g 47).toNat] [] a := fun a ⟨r, hr, hin⟩ => by
      have hr' : r = (g 60, 1) ∨ r = (g 31, 1) := by simpa [wOf] using hr
      rcases hr' with rfl | rfl
      · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (InRange.one hin).trans h60⟩
      · exact .inl ⟨_, List.mem_cons_self, (InRange.one hin).trans h31⟩
    have L : Leave k c 24 g st S0 st' Copy.σ228_280 [(8, (0, 1)), (5, (0, 1))]
        [(31, 1), (48, C.esz), (58, C.esz), (60, 1)] 25 :=
      ⟨cut228, hA, hm, hpc, hok1.1.1, fun a h => (in_blk he h0 hjs (by simp) (hwb a h)).2, fun a h => h⟩
    have hWr := (L.wr he.ok).mono hwb
    have hbi : st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 (g 47).toNat) = some ctrlEmpty := by
      rw [← h60, byte_wr hm (b := g 60) (n := 1) rfl (by decide) hok1.2]
      exact congrArg some (by decide : byteOf (BitVec.ofNat 64 255) 0 = ctrlEmpty)
    have hctrl : CtrlAt st'.data.dmem c.ctrl (set1 (T.setCtrl ni (h2 h)).ctrl (g 47).toNat ctrlEmpty)
        (c.t.mask + 16) := by
      refine hHf.ctrl.wr hWr he.frame_clean.1 hW hN (by omega) hjs (by simp) (fun x _ hx => ?_) fun x hx _ => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [show set1 (T.setCtrl ni (h2 h)).ctrl (g 47).toNat ctrlEmpty x = (T.setCtrl ni (h2 h)).ctrl x by
          simp [set1, hx.2]]
        exact set1_mir (by rw [hTm]; exact hx.1)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [hmirb hm hok1.1.2]
          have : (T.setCtrl ni (h2 h)).ctrl (mirrorPos c.t.mask ni) = h2 h := by rw [← hTm]; exact setCtrl_mir
          simp [set1, hmne, this]
        · rw [hbi]; simp [set1]
    have hel' : LiveAt st'.data.dmem c.ctrl T :=
      hel.wr he hTm hTm hWr hW hN hjs (by simp) (fun i _ _ h => ⟨h, rfl, rfl⟩) (by simp)
    have hmir := mir_eq (x := g 47) (m := g 22) (by rw [hm22]; exact he.rep.pow2)
    rw [hm22] at hmir
    have hml' := mirror_lt c.t.mask (g 47).toNat
    have hW' := win_oldBlk he (hI.wr he hWr fun a h => (in_blk he h0 hjs (by simp) h).1).alive h0
    have g31 : gN k C 24 Copy.σ228_280 g st.data 31 =
        c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask (g 47).toNat) := by
      rw [← hI.base.ctrl]; exact mir_addr hmir
    refine L.go he.ok cut280 ⟨?_, ?_, ?_, trivial⟩ ⟨⟨fun _ => ?_, fun _ => ?_, trivial⟩, ⟨fun _ => ?_, trivial⟩,
      trivial, trivial⟩ ⟨?_, alias_zero rfl, alias_zero rfl, trivial⟩ trivial
      ⟨T.setCtrl ni (h2 h), ni, hI.wr he hWr fun a h => (in_blk he h0 hjs (by simp) h).1, hle, hT1, hni, hne,
        ⟨hctrl, hmir, hTm, hHf.items⟩, fun j hj hjn hl => ?_, ?_, h48, h58, hinv⟩ ?_
    · show Win c st'.data (gN k C 24 Copy.σ228_280 g st.data 31) 1
      rw [g31]
      exact win_ctrl hW' hN (by decide) (by omega)
    · show Win c st'.data (g 48) C.esz
      rw [h48]
      exact win_bk hW' hN hle le_rfl
    · show Win c st'.data (g 58) C.esz
      rw [h58]
      exact win_bk hW' hN hni le_rfl
    · show Apart (gN k C 24 Copy.σ228_280 g st.data 31) 1 (g 48) C.esz
      rw [g31, h48]
      exact hN.ap_ctrl hle hml'
    · show Apart (gN k C 24 Copy.σ228_280 g st.data 31) 1 (g 58) C.esz
      rw [g31, h58]
      exact hN.ap_ctrl hni hml'
    · show Apart (g 48) C.esz (g 58) C.esz
      rw [h48, h58]
      have := he.ok.e1
      exact ap_of (hN.bk_noWrap hle) (hN.bk_noWrap hni) (by omega) (by omega) fun i hi => hN.bk_bk hni hle hne hi
    · show BinOp.apply .add .W64 (g 21) (gN k C 24 Copy.σ228_280 g st.data 59) =
        gN k C 24 Copy.σ228_280 g st.data 31 + BitVec.ofInt 64 (-16)
      rw [show gN k C 24 Copy.σ228_280 g st.data 31 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 21)
        (gN k C 24 Copy.σ228_280 g st.data 59)) (BitVec.ofNat 64 16) from rfl, add64 (y := BitVec.ofNat 64 16)]
      exact alias16 _
    · have hjT : j ≤ T.mask := by rw [hTm]; exact hj
      exact hel' j hjT (live_set hs hniT hjT hjn hl)
    · exact hel' _ hiT (.inr hdel)
    · show μI (g 22).toNat (g 47).toNat 0 2 < μI (g 22).toNat (g 47).toNat (cntDel g st.data) _
      unfold μI
      split <;> omega
  · -- the slot `DELETED`: the entries exchanged
    have hff := of_decide_eq_false (ff_eval.symm.trans hc.1)
    rw [show ((v 57).eval ((node C 24).envAt k g st.data)) = g 57 from rfl, h57] at hff
    have hE : T.ctrl ni ≠ ctrlEmpty := fun h => hff (by rw [h]; rfl)
    obtain ⟨hD, hinv, hdel'⟩ := hcase.resolve_left fun h => hE h.1
    have hjs : ∀ j ∈ [mirrorPos c.t.mask ni], j < c.t.mask + 17 := by
      simp only [List.mem_singleton, forall_eq]; exact hml
    have his : ∀ i ∈ [(g 47).toNat, ni], i ≤ c.t.mask := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hle, hni⟩
    have hwb : ∀ a, InRegions ((wOf [(7, (0, C.esz)), (6, (0, C.esz)), (5, (0, 1))]
        [(31, 1), (48, C.esz), (58, C.esz), (60, 1)]).map fun q => (g q.1, q.2)) a →
        WB C.esz c.ctrl [mirrorPos c.t.mask ni] [(g 47).toNat, ni] a := fun a ⟨r, hr, hin⟩ => by
      have hr' : r = (g 58, C.esz) ∨ r = (g 48, C.esz) ∨ r = (g 31, 1) := by simpa [wOf] using hr
      rcases hr' with rfl | rfl | rfl
      · exact .inr ⟨ni, List.mem_cons_of_mem _ (List.mem_singleton_self _), by rw [← h58]; exact hin⟩
      · exact .inr ⟨(g 47).toNat, List.mem_cons_self, by rw [← h48]; exact hin⟩
      · exact .inl ⟨_, List.mem_cons_self, (InRange.one hin).trans h31⟩
    have L : Leave k c 24 g st S1 st' C.σ228_193 [(7, (0, C.esz)), (6, (0, C.esz)), (5, (0, 1))]
        [(31, 1), (48, C.esz), (58, C.esz), (60, 1)] 17 :=
      ⟨cut228, hA, hm, hpc, hok2.1.1.1, fun a h => (in_blk he h0 hjs his (hwb a h)).2, fun a h => h⟩
    have hWr := (L.wr he.ok).mono hwb
    have hbi := leaf_copy hm hA.wf (r := 6) (s := 7) (b := g 48) (b2 := g 58) rfl rfl hok2.2 (he.ok.len _ _)
      (by rw [h58]; exact hel ni hniT (.inr hD))
    have hbn := leaf_copy hm hA.wf (r := 7) (s := 6) (b := g 58) (b2 := g 48) rfl rfl hok2.1.2 (he.ok.len _ _)
      (by rw [h48]; exact hel _ hiT (.inr hdel))
    rw [h48] at hbi
    rw [h58] at hbn
    have hctrl : CtrlAt st'.data.dmem c.ctrl (T.setCtrl ni (h2 h)).ctrl (c.t.mask + 16) := by
      refine hHf.ctrl.wr hWr he.frame_clean.1 hW hN (by omega) hjs his (fun x _ hx => ?_) fun x hx _ => ?_
      · simp only [List.mem_singleton] at hx
        exact set1_mir (by rw [hTm]; exact hx)
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [hmirb hm hok2.1.1.2, ← hTm, setCtrl_mir]
    have hel' : LiveAt st'.data.dmem c.ctrl ((T.setCtrl ni (h2 h)).swap (g 47).toNat ni) := by
      refine hel.wr he hTm hTm hWr hW hN hjs his (fun i hi hni' hl => ?_) fun i hi => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hni'
        refine ⟨live_set (b := h2 h) hs hniT (by rw [hTm]; exact hi) hni'.2 hl, ?_, ?_⟩ <;>
          simp [RawTable.swap, hni'.1, hni'.2]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · simpa [RawTable.swap] using hbi
        · simpa [RawTable.swap, hne] using hbn
    refine to193 he L rfl ⟨(T.setCtrl ni (h2 h)).swap (g 47).toNat ni, hI.wr he hWr fun a h => (in_blk he h0 hjs his h).1, hle,
      ⟨hctrl, hel', hinv, hTm, hHf.items⟩, hdel', h48, h49⟩ ?_
    show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 24 C.σ228_193 g st.data) st'.data) (2 ^ 66) <
      μI (g 22).toNat (g 47).toNat (cntDel g st.data) (if (g 57).toNat = ctrlDeleted.toNat then 2 ^ 70 + 3 else 3)
    rw [cnt_keep hI.base.ctrl hm22 hHf.ctrl (show gN k C 24 C.σ228_193 g st.data 21 = _ from hI.base.ctrl)
      (show (gN k C 24 C.σ228_193 g st.data 22).toNat = _ from hm22) hctrl fun j hj =>
        set1_eq hs hniT (by rw [hTm]; exact hj), h57, hD]
    simp only [↓reduceIte]
    exact μI_o (by decide)

/-- **An `EMPTY` slot** (links' 280): the bucket's mirror and the entry copied; the next bucket, or the
end. -/
theorem step280 (hA : AtC k c 25 g st) : Goal k c 25 g st := by
  obtain ⟨T, ni, hI, hle, hs, hni, hne, hHf, hel, heli, h48, h58, hinv⟩ := (show P280 c g st.data from hA.p.1)
  have hTm := hHf.mask
  have h3 := hI.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hN := old_blkN he h0
  have hW := win_oldBlk he (alive_at hA) h0
  have hm22 := hI.base.mask
  have hml := mirror_lt c.t.mask (g 47).toNat
  have hiT : (g 47).toNat ≤ T.mask := by rw [hTm]; exact hle
  have h31 : g 31 = c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask (g 47).toNat) := by
    refine Eq.trans (show g 31 = _ from base16 (hA.m.aliases (.bin .add .W64 (v 21) (v 59)) 5 (-16) rfl)) ?_
    show BinOp.apply .add .W64 (g 21) (g 59) + _ = _
    rw [add64, ← hHf.mir, ← addr_add, ofNat_self, hI.base.ctrl]
  have hjs : ∀ j ∈ [mirrorPos c.t.mask (g 47).toNat], j < c.t.mask + 17 := by
    simp only [List.mem_singleton, forall_eq]; exact hml
  have his : ∀ i ∈ [ni], i ≤ c.t.mask := by simp only [List.mem_singleton, forall_eq]; exact hni
  have hwb : ∀ a, InRegions ((wOf [(7, (0, C.esz)), (5, (0, 1))]
      [(31, 1), (48, C.esz), (58, C.esz)]).map fun q => (g q.1, q.2)) a →
      WB C.esz c.ctrl [mirrorPos c.t.mask (g 47).toNat] [ni] a := fun a ⟨r, hr, hin⟩ => by
    have hr' : r = (g 58, C.esz) ∨ r = (g 31, 1) := by simpa [wOf] using hr
    rcases hr' with rfl | rfl
    · exact .inr ⟨ni, List.mem_cons_self, by rw [← h58]; exact hin⟩
    · exact .inl ⟨_, List.mem_cons_self, (InRange.one hin).trans h31⟩
  obtain ⟨S0, hw, hok⟩ := W.w280
  simp only [Bool.and_eq_true] at hok
  have key : ∀ {st' : MachineState}, Match ((node C 25).envAt k g st.data) S0 st'.data →
      Wr c (WB C.esz c.ctrl [mirrorPos c.t.mask (g 47).toNat] [ni]) st.data st'.data →
      Ip c (g 21) (g 22) (g 23) (g 42) st'.data ∧
        Lp c ((T.setCtrl (g 47).toNat ctrlEmpty).move (g 47).toNat ni) ((g 47).toNat + 1) st'.data := by
    intro st' hm hWr
    have hb : st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask (g 47).toNat)) = some ctrlEmpty := by
      rw [← h31, byte_wr hm (b := g 31) (n := 1) rfl (by decide) hok.1.2]
      exact congrArg some (by decide : byteOf (BitVec.ofNat 64 255) 0 = ctrlEmpty)
    have hbn := leaf_copy hm hA.wf (r := 7) (s := 6) (b := g 58) (b2 := g 48) rfl rfl hok.2 (he.ok.len _ _)
      (by rw [h48]; exact heli)
    rw [h58] at hbn
    refine ⟨hI.wr he hWr fun a h => (in_blk he h0 hjs his h).1, ?_, fun j hj hl => ?_, hinv, hTm, hHf.items⟩
    · refine hHf.ctrl.wr hWr he.frame_clean.1 hW hN (by omega) hjs his (fun x _ hx => ?_) fun x hx _ => ?_
      · simp only [List.mem_singleton] at hx
        exact set1_mir (by rw [hTm]; exact hx)
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [hb, ← hTm]
        exact congrArg some setCtrl_mir.symm
    · have hjT : j ≤ T.mask := hj
      by_cases hjn : j = ni
      · subst hjn
        simpa [RawTable.move] using hbn
      · have hji : j ≠ (g 47).toNat := by
          rintro rfl
          have hc : ((T.setCtrl (g 47).toNat ctrlEmpty).move (g 47).toNat ni).ctrl (g 47).toNat = ctrlEmpty :=
            setCtrl_self _ _ _
          unfold RawTable.Live RawTable.Full at hl
          rw [hc] at hl
          rcases hl with h | h
          · exact empty_not_full h
          · exact absurd h (by decide)
        have := bytes_wr (hel j (by rw [← hTm]; exact hjT) hjn (live_set (b := ctrlEmpty) hs hiT hjT hji hl))
          (he.ok.len _ _) hWr he.frame_clean.1 hW hN (by rw [← hTm]; exact hjT) hjs his (by simpa using hjn)
        simpa [RawTable.move, RawTable.setCtrl, hjn] using this
  refine walkC hE hp he hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hi : (g 47).toNat = (g 22).toNat := of_decide_eq_true (eqv.symm.trans hc.1)
    have L : Leave k c 25 g st S0 st' [] [(7, (0, C.esz)), (5, (0, 1))]
        [(31, 1), (48, C.esz), (58, C.esz)] 26 :=
      ⟨cut280, hA, hm, hpc, hok.1.1.1, fun a h => (in_blk he h0 hjs his (hwb a h)).2, fun a h => h⟩
    obtain ⟨hI', hL'⟩ := key hm ((L.wr he.ok).mono hwb)
    rw [hi, hm22] at hL'
    refine to284 he L ⟨hI', _, hL'⟩ ?_
    show 0 < μI _ _ _ _
    unfold μI; omega
  · have hi : ¬(g 47).toNat = (g 22).toNat := of_decide_eq_false (eqv.symm.trans hc.1)
    have h47 := next_toNat (x := g 47) (m := g 22) (by omega)
    have L : Leave k c 25 g st S0 st' Copy.σnext [(7, (0, C.esz)), (5, (0, 1))]
        [(31, 1), (48, C.esz), (58, C.esz)] 16 :=
      ⟨cut280, hA, hm, hpc, hok.1.1.2, fun a h => (in_blk he h0 hjs his (hwb a h)).2, fun a h => h⟩
    obtain ⟨hI', hL'⟩ := key hm ((L.wr he.ok).mono hwb)
    have hL2 := hL'
    rw [← h47] at hL2
    refine to264 he L rfl ⟨hI', ?_, _, hL2⟩ (μI_next (show (g 47).toNat ≤ (g 22).toNat by omega) h47 (cnt_le _ _) (by decide))
    show (BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1)).toNat ≤ _
    rw [h47]; omega

end

end ProverX64V3Clmul.Hash
