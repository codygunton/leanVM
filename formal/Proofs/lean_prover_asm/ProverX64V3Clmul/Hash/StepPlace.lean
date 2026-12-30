module

public import ProverX64V3Clmul.Hash.StepFind

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the in-place loop, the entry placed

The steps from links' 210 (the slot: in the bucket's group or elsewhere), 254 and 259 (in its group:
the bucket's byte and its mirror), 228 (elsewhere: the slot's mirror; the entry moved to an `EMPTY` slot,
or swapped with a `DELETED` one's) and 280 (an `EMPTY` slot: the bucket's mirror, the entry copied).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

section
variable {C : Copy} {T : Tab C}

theorem h2_full {x : Nat} (hx : x < 2 ^ 64) : (h2 x).toNat < 0x80 := h2_lt hx

/-- A live bucket after another bucket's byte is set. -/
theorem live_set {i j : Nat} {b : UInt8} (hs : T.Shape) (hi : i ≤ T.mask) (hj : j ≤ T.mask) (hne : j ≠ i)
    (h : (T.setCtrl i b).Live j) : T.Live j := by
  unfold RawTable.Live RawTable.Full at h ⊢
  rwa [hs.setCtrl_other hi hj hne] at h

/-- The buckets' bytes after one is set: its mirror is no other bucket. -/
theorem set1_eq {i j : Nat} {b : UInt8} (hs : T.Shape) (hi : i ≤ T.mask) (hj : j ≤ T.mask) :
    (T.setCtrl i b).ctrl j = set1 T.ctrl i b j := by
  unfold set1
  by_cases h : j = i
  · subst h; rw [setCtrl_self]; simp
  · rw [hs.setCtrl_other hi hj h]; simp [h]

/-- The control bytes with one set and then its mirror. -/
theorem set1_mir {i x : Nat} {b : UInt8} (hx : x ≠ mirrorPos T.mask i) :
    (T.setCtrl i b).ctrl x = set1 T.ctrl i b x := by
  simp [RawTable.setCtrl, set1, hx]

theorem setCtrl_mir {i : Nat} {b : UInt8} : (T.setCtrl i b).ctrl (mirrorPos T.mask i) = b := by
  simp [RawTable.setCtrl]

end

section
variable [Kraken.Labels] {C : Copy} {c : Ctx C} {env : Env}

/-- The mirror's address: `ctrl + ((i - 16) & mask) + 16`. -/
theorem mir_addr {a x m : BitVec 64} {i n : Nat} (h : (BinOp.apply .and .W64 (BinOp.apply .add .W64 x
    (BitVec.ofNat 64 18446744073709551600)) m).toNat + 16 = mirrorPos n i) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 a (BinOp.apply .and .W64 (BinOp.apply .add .W64 x
      (BitVec.ofNat 64 18446744073709551600)) m)) (BitVec.ofNat 64 16) = a + BitVec.ofNat 64 (mirrorPos n i) := by
  rw [add64, add64, ← h, ← addr_add, ofNat_self]

theorem mir_eq {x m : BitVec 64} (hp : ∃ n, m.toNat + 1 = 2 ^ n) :
    (BinOp.apply .and .W64 (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551600)) m).toNat + 16 =
      mirrorPos m.toNat x.toNat := by
  rw [and64, add64]
  exact mirror_eval hp rfl

end

section
variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState} {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {S : SState}

/-- A region over the frame's cut at a region from 5 on. -/
theorem byte_wr {r : Nat} {b : BitVec 64} {n : Nat} {x : Sym} (hm : Match (A.envAt k g st.data) S st'.data)
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) (hn : 0 < n) (h : w1Ok S r 0 x = true) :
    st'.data.dmem.get? b = some (byteOf (x.eval (A.envAt k g st.data)) 0) := by
  have := leaf_byte hm hb hn (of_decide_eq_true h)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- One window of one byte, a control byte. -/
theorem wb_one {j : Nat} {b a : BitVec 64} (hb : b = c.ctrl + BitVec.ofNat 64 j)
    (h : InRegions [(b, 1)] a) : WB C.esz c.ctrl [j] [] a := by
  obtain ⟨r, hr, hin⟩ := h
  rw [List.mem_singleton] at hr
  subst hr
  exact .inl ⟨j, List.mem_singleton_self _, (InRange.one hin).trans hb⟩

theorem in_blk (he : Entry c) (h0 : c.t.mask ≠ 0) {js is : List Nat} (hjs : ∀ j ∈ js, j < c.t.mask + 17)
    (his : ∀ i ∈ is, i ≤ c.t.mask) {a : BitVec 64} (h : WB C.esz c.ctrl js is a) :
    InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a ∧ InRegions c.blk a := by
  have := h.blk (old_blkN he h0) hjs his
  exact ⟨this, _, by rw [blk_eq he h0]; exact List.mem_singleton_self _, this⟩

variable (hE : c.E.Ok) (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hE hp W he

/-- **The slot** (links' 210): in the bucket's group, its byte is set next; else the slot's byte. -/
theorem step210 (hA : AtC k c 21 g st) : Goal k c 21 g st := by
  obtain ⟨T, hB, hH, h55⟩ := (show P210 c g st.data from hA.p.1)
  have hTm := hB.lp.mask
  have h3 := hB.ip.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hN := old_blkN he h0
  have hs := hB.lp.inv.shape
  have hle := hB.le
  have hiT : (g 47).toNat ≤ T.mask := by rw [hTm]; exact hle
  have hhl : ∀ x, C.hash x < 2 ^ 64 := he.ok.hash_lt
  obtain ⟨ni, hsl, hni, hnf, n, hn, j0, hj0, hpos, hbef⟩ := hB.lp.inv.slot hiT hB.del
  have hslot : (g 55).toNat = ni := by
    rw [h55, hH.hash]; unfold slotOf; rw [hsl]; rfl
  have hniM : ni ≤ c.t.mask := by rw [← hTm]; exact hni
  have hm22 := hB.ip.base.mask
  have hsame : (sameS.eval ((node C 21).envAt k g st.data)) =
      sameGroup T.mask (C.hash (T.key (g 47).toNat) &&& T.mask) (g 47).toNat ni := by
    rw [sameS_eval]
    show sameGroup (g 22).toNat (g 51).toNat (g 47).toNat (g 55).toNat = _
    rw [hm22, hH.pos, hslot, hH.hash, hTm]
  have hb5 : ((node C 21).envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64 ni := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 21) (v 55)) 5 0 rfl), ← hslot, ofNat_self, ← hB.ip.base.ctrl]
    exact add64
  have h31 : g 31 = c.ctrl + BitVec.ofNat 64 ni := hb5
  have hbyte : (((node C 21).envAt k g st.data).mem0.get? (((node C 21).envAt k g st.data).base 5)).getD 0 =
      T.ctrl ni := by
    rw [hb5]
    exact hB.lp.ctrl.byte (by omega)
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w210
  simp only [Bool.and_eq_true] at hok2
  refine walkC hE hp he hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hsg := hsame.symm.trans hc.1
    rw [← hpos] at hsg
    obtain ⟨j1, hj1, hpos1⟩ := hs.group_of_sameGroup (by rw [hTm]; (
      have := (g 22).isLt; omega)) hiT hj0 hsg
    have L : Leave k c 21 g st S0 st' Copy.σ210_254 _ [(31, 1)] 22 :=
      ⟨cut210, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    have hB' := hB.frame he (L.fr he.ok rfl)
    refine L.go he.ok cut254 ⟨hB'.ip.at he (by decide) (show (g 47).toNat + 1 ≤ _ by omega), trivial⟩
      ⟨trivial, trivial⟩ ⟨alias_zero rfl, trivial⟩ trivial ⟨T, hB', hH, ?_⟩ ?_
    · show Inv C.hash c.mp (T.setCtrl (g 47).toNat (h2 (g 50).toNat)) ((g 47).toNat + 1)
      rw [hH.hash]
      exact hB.lp.inv.step_same hhl hiT hB.del hn hj1 hpos1 hbef
    · show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 21 Copy.σ210_254 g st.data) st'.data) 3 < _
      rw [cnt_keep hB.ip.base.ctrl hB.ip.base.mask hB.lp.ctrl
        (show gN k C 21 Copy.σ210_254 g st.data 21 = _ from hB.ip.base.ctrl)
        (show (gN k C 21 Copy.σ210_254 g st.data 22).toNat = _ from hB.ip.base.mask) hB'.lp.ctrl fun _ _ => rfl]
      exact μI_o (by decide)
  · have hsg := hsame.symm.trans hc.1
    have hne : ni ≠ (g 47).toNat := by
      rintro rfl
      rw [sameGroup_self] at hsg
      cases hsg
    have hwb : ∀ a, InRegions ((wOf [(5, (0, 1))] [(31, 1)]).map fun q => (g q.1, q.2)) a →
        WB C.esz c.ctrl [ni] [] a := fun a h => wb_one h31 (by simpa [wOf] using h)
    have hjs : ∀ j ∈ [ni], j < c.t.mask + 17 := by simp only [List.mem_singleton, forall_eq]; omega
    have L : Leave k c 21 g st S1 st' C.σ210_228 [(5, (0, 1))] [(31, 1)] 24 :=
      ⟨cut210, hA, hm, hpc, hok2.1, fun a h => (in_blk he h0 hjs (by simp) (hwb a h)).2, fun a h => h⟩
    have hWr := (L.wr he.ok).mono hwb
    have hW := win_oldBlk he (alive_at hA) h0
    have hb : st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 ni) = some (h2 (g 50).toNat) := by
      rw [← h31, byte_wr hm (b := g 31) (n := 1) rfl (by decide) hok2.2]
      show some (byteOf (UnOp.apply .trunc .W8 (BinOp.apply .shr .W64 (g 50) (BitVec.ofNat 64 57))) 0) = _
      rw [byteOf_trunc8, shr57]
      rfl
    have hctrl : CtrlAt st'.data.dmem c.ctrl (set1 T.ctrl ni (h2 (g 50).toNat)) (c.t.mask + 16) := by
      refine hB.lp.ctrl.wr hWr he.frame_clean.1 hW hN (by omega) hjs (by simp) (fun x _ hx => ?_) fun x hx _ => ?_
      · simp only [List.mem_singleton] at hx
        simp [set1, hx]
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [hb]; simp [set1]
    have hel : LiveAt st'.data.dmem c.ctrl T :=
      hB.lp.elems.wr he hTm hTm hWr hW hN hjs (by simp) (fun i _ _ h => ⟨h, rfl, rfl⟩) (by simp)
    have hpow : ∃ n, (g 22).toNat + 1 = 2 ^ n := by rw [hm22]; exact he.rep.pow2
    have hmir := mir_eq (x := g 55) hpow
    rw [hm22, hslot] at hmir
    have hml := mirror_lt c.t.mask ni
    have hmne := (hs.mirrorPos_ne hni hiT hne).1
    rw [hTm] at hmne
    have g31 : gN k C 21 C.σ210_228 g st.data 31 = c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask ni) := by
      rw [← hB.ip.base.ctrl]
      exact mir_addr hmir
    have g58 : gN k C 21 C.σ210_228 g st.data 58 = HashTable.bucketAt c.ctrl C.esz ni := by
      rw [← hB.ip.base.ctrl, ← hslot]
      exact bkS_eval he.ok (a := v 21) (x := v 55)
    have g48 : gN k C 21 C.σ210_228 g st.data 48 = HashTable.bucketAt c.ctrl C.esz (g 47).toNat := hB.di
    have g60 : gN k C 21 C.σ210_228 g st.data 60 = c.ctrl + BitVec.ofNat 64 (g 47).toNat := by
      rw [← hB.ip.base.ctrl, ofNat_self]
      exact add64
    have hW' := win_oldBlk he (hB.ip.wr he hWr fun a h => (in_blk he h0 hjs (by simp) h).1).alive h0
    have hP' : P228 c (gN k C 21 C.σ210_228 g st.data) st'.data := by
      refine ⟨T, (g 50).toNat, ni, hB.ip.wr he hWr fun a h => (in_blk he h0 hjs (by simp) h).1, hle, hs, (g 50).isLt,
        hB.del, hniM, hne, ⟨hctrl, hmir, hTm, hB.lp.items⟩, shr57 _, hel, ?_, g48, g58, hB.r8, ?_⟩
      · show ((Sym.un (.zext .W8) .W32 (.load 5 0 1)).eval ((node C 21).envAt k g st.data)).toNat = _
        rw [zext_eval, hbyte]
      · show (_ ∧ Inv C.hash c.mp (((T.setCtrl ni (h2 (g 50).toNat)).setCtrl (g 47).toNat ctrlEmpty).move
          (g 47).toNat ni) ((g 47).toNat + 1)) ∨ (_ ∧ Inv C.hash c.mp ((T.setCtrl ni (h2 (g 50).toNat)).swap
          (g 47).toNat ni) (g 47).toNat ∧ ((T.setCtrl ni (h2 (g 50).toNat)).swap (g 47).toNat ni).ctrl
          (g 47).toNat = ctrlDeleted)
        rw [hH.hash]
        rcases hs.ctrlOk ni hni with hE | hD | hF
        · exact .inl ⟨hE, hB.lp.inv.step_empty hhl hiT hB.del hni hE hn hj0 hpos hbef⟩
        · obtain ⟨h1, h2', -⟩ := hB.lp.inv.step_swap hhl hiT hB.del hni hD hne hn hj0 hpos hbef
          exact .inr ⟨hD, h1, h2'⟩
        · exact absurd hF hnf
    refine L.go he.ok cut228 ⟨?_, ?_, ?_, ?_, trivial⟩
      ⟨⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, trivial⟩, ⟨fun _ => ?_, fun _ => ?_, trivial⟩, ⟨fun _ => ?_, trivial⟩,
        trivial, trivial⟩
      ⟨?_, alias_zero rfl, alias_zero rfl, alias_zero rfl, trivial⟩ trivial hP' ?_
    · show Win c st'.data (gN k C 21 C.σ210_228 g st.data 31) 1
      rw [g31]
      exact win_ctrl hW' hN (by decide) (by omega)
    · show Win c st'.data (gN k C 21 C.σ210_228 g st.data 48) C.esz
      rw [g48]
      exact win_bk hW' hN hle le_rfl
    · show Win c st'.data (gN k C 21 C.σ210_228 g st.data 58) C.esz
      rw [g58]
      exact win_bk hW' hN hniM le_rfl
    · show Win c st'.data (gN k C 21 C.σ210_228 g st.data 60) 1
      rw [g60]
      exact win_ctrl hW' hN (by decide) (by omega)
    · show Apart (gN k C 21 C.σ210_228 g st.data 31) 1 (gN k C 21 C.σ210_228 g st.data 48) C.esz
      rw [g31, g48]
      exact hN.ap_ctrl hle hml
    · show Apart (gN k C 21 C.σ210_228 g st.data 31) 1 (gN k C 21 C.σ210_228 g st.data 58) C.esz
      rw [g31, g58]
      exact hN.ap_ctrl hniM hml
    · show Apart (gN k C 21 C.σ210_228 g st.data 31) 1 (gN k C 21 C.σ210_228 g st.data 60) 1
      rw [g31, g60]
      unfold Apart
      rw [hN.ctrlN hml, hN.ctrlN (by omega)]
      omega
    · show Apart (gN k C 21 C.σ210_228 g st.data 48) C.esz (gN k C 21 C.σ210_228 g st.data 58) C.esz
      rw [g48, g58]
      have := he.ok.e1
      exact ap_of (hN.bk_noWrap hle) (hN.bk_noWrap hniM) (by omega) (by omega) fun i hi => hN.bk_bk hniM hle hne hi
    · show Apart (gN k C 21 C.σ210_228 g st.data 48) C.esz (gN k C 21 C.σ210_228 g st.data 60) 1
      rw [g48, g60]
      exact (hN.ap_ctrl hle (by omega)).symm
    · show Apart (gN k C 21 C.σ210_228 g st.data 58) C.esz (gN k C 21 C.σ210_228 g st.data 60) 1
      rw [g58, g60]
      exact (hN.ap_ctrl hniM (by omega)).symm
    · show BinOp.apply .add .W64 (g 21) (gN k C 21 C.σ210_228 g st.data 56) =
        gN k C 21 C.σ210_228 g st.data 31 + BitVec.ofInt 64 (-16)
      rw [show gN k C 21 C.σ210_228 g st.data 31 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 21)
        (gN k C 21 C.σ210_228 g st.data 56)) (BitVec.ofNat 64 16) from rfl, add64 (y := BitVec.ofNat 64 16)]
      exact alias16 _
    · -- the slot's byte is no longer `DELETED`
      show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 21 C.σ210_228 g st.data) st'.data)
        (if ((Sym.un (.zext .W8) .W32 (.load 5 0 1)).eval ((node C 21).envAt k g st.data)).toNat =
          ctrlDeleted.toNat then 2 ^ 70 + 3 else 3) < μI (g 22).toNat (g 47).toNat (cntDel g st.data) 4
      rw [zext_eval, hbyte]
      have hcnt := count_setCtrl hs hni (h2 (g 50).toNat) (fun x ↦ x == ctrlDeleted)
      have e1 : cntDel g st.data = ((List.range (T.mask + 1)).filter fun j ↦ T.ctrl j == ctrlDeleted).length := by
        rw [hTm]; exact cnt_eq hB.ip.base.ctrl hm22 hB.lp.ctrl
      have e2 : cntDel (gN k C 21 C.σ210_228 g st.data) st'.data =
          ((List.range (T.mask + 1)).filter fun j ↦ (T.setCtrl ni (h2 (g 50).toNat)).ctrl j == ctrlDeleted).length := by
        rw [hTm, cnt_eq (show gN k C 21 C.σ210_228 g st.data 21 = _ from hB.ip.base.ctrl)
          (show (gN k C 21 C.σ210_228 g st.data 22).toNat = _ from hm22) hctrl]
        congr 1
        refine List.filter_congr fun j hj => ?_
        rw [set1_eq hs hni (by have := List.mem_range.1 hj; omega)]
      rw [← e1, ← e2] at hcnt
      have hnd : (h2 (g 50).toNat == ctrlDeleted) = false := by simp [h2_ne_deleted (g 50).isLt]
      rw [hnd] at hcnt
      by_cases hD : T.ctrl ni = ctrlDeleted
      · simp only [hD, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at hcnt ⊢
        unfold μI
        omega
      · have hD' : ¬(T.ctrl ni).toNat = ctrlDeleted.toNat := fun h => hD (UInt8.toNat_inj.mp h)
        simp only [beq_eq_false_iff_ne.mpr hD, hD', ↓reduceIte, Bool.false_eq_true] at hcnt ⊢
        unfold μI
        omega

/-- **The slot in the bucket's group** (links' 254): the bucket's own byte. -/
theorem step254 (hA : AtC k c 22 g st) : Goal k c 22 g st := by
  obtain ⟨T, hB, hH, hinv⟩ := (show P254 c g st.data from hA.p.1)
  have hTm := hB.lp.mask
  have h3 := hB.ip.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hN := old_blkN he h0
  have hle := hB.le
  have hm22 := hB.ip.base.mask
  have h31 : g 31 = c.ctrl + BitVec.ofNat 64 (g 47).toNat := by
    rw [ofNat_self, ← hB.ip.base.ctrl]
    exact (base0 (hA.m.aliases (.bin .add .W64 (v 21) (v 47)) 5 0 rfl)).trans add64
  obtain ⟨S0, hw, hok⟩ := W.w254
  simp only [Bool.and_eq_true] at hok
  refine walkC hE hp he hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hwb : ∀ a, InRegions ((wOf [(5, (0, 1))] [(31, 1)]).map fun q => (g q.1, q.2)) a →
      WB C.esz c.ctrl [(g 47).toNat] [] a := fun a h => wb_one h31 (by simpa [wOf] using h)
  have hjs : ∀ j ∈ [(g 47).toNat], j < c.t.mask + 17 := by simp only [List.mem_singleton, forall_eq]; omega
  have L : Leave k c 22 g st S0 st' Copy.σ254_259 [(5, (0, 1))] [(31, 1)] 23 :=
    ⟨cut254, hA, hm, hpc, hok.1, fun a h => (in_blk he h0 hjs (by simp) (hwb a h)).2, fun a h => h⟩
  have hWr := (L.wr he.ok).mono hwb
  have hW := win_oldBlk he (alive_at hA) h0
  have hb : st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 (g 47).toNat) = some (h2 (g 50).toNat) := by
    rw [← h31, byte_wr hm (b := g 31) (n := 1) rfl (by decide) hok.2]
    show some (byteOf (UnOp.apply .trunc .W8 (BinOp.apply .shr .W64 (g 50) (BitVec.ofNat 64 57))) 0) = _
    rw [byteOf_trunc8, shr57]
    rfl
  have hctrl : CtrlAt st'.data.dmem c.ctrl (set1 T.ctrl (g 47).toNat (h2 (g 50).toNat)) (c.t.mask + 16) := by
    refine hB.lp.ctrl.wr hWr he.frame_clean.1 hW hN (by omega) hjs (by simp) (fun x _ hx => ?_) fun x hx _ => ?_
    · simp only [List.mem_singleton] at hx
      simp [set1, hx]
    · simp only [List.mem_singleton] at hx
      subst hx
      rw [hb]; simp [set1]
  have hel : LiveAt st'.data.dmem c.ctrl T :=
    hB.lp.elems.wr he hTm hTm hWr hW hN hjs (by simp) (fun i _ _ h => ⟨h, rfl, rfl⟩) (by simp)
  have hmir := mir_eq (x := g 47) (m := g 22) (by rw [hm22]; exact he.rep.pow2)
  rw [hm22] at hmir
  have hml := mirror_lt c.t.mask (g 47).toNat
  have hP' : P259 c (gN k C 22 Copy.σ254_259 g st.data) st'.data :=
    ⟨T, (g 50).toNat, hB.ip.wr he hWr fun a h => (in_blk he h0 hjs (by simp) h).1, hle, ⟨hctrl, hmir, hTm, hB.lp.items⟩,
      shr57 _, hel, .inr hB.del, hinv⟩
  refine L.go he.ok cut259 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨?_, trivial⟩ trivial hP' ?_
  · show Win c st'.data (gN k C 22 Copy.σ254_259 g st.data 31) 1
    rw [show gN k C 22 Copy.σ254_259 g st.data 31 = g 21 + _ from mir_addr hmir, hB.ip.base.ctrl]
    exact win_ctrl (win_oldBlk he (hB.ip.wr he hWr fun a h => (in_blk he h0 hjs (by simp) h).1).alive h0) hN (by decide) (by omega)
  · show BinOp.apply .add .W64 (g 21) (gN k C 22 Copy.σ254_259 g st.data 56) =
      gN k C 22 Copy.σ254_259 g st.data 31 + BitVec.ofInt 64 (-16)
    rw [show gN k C 22 Copy.σ254_259 g st.data 31 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 21)
      (gN k C 22 Copy.σ254_259 g st.data 56)) (BitVec.ofNat 64 16) from rfl, add64 (y := BitVec.ofNat 64 16)]
    exact alias16 _
  · show μI (g 22).toNat (g 47).toNat 0 2 < μI (g 22).toNat (g 47).toNat (cntDel g st.data) 3
    unfold μI
    omega

/-- **The bucket's mirror** (links' 259): the next bucket, or the end. -/
theorem step259 (hA : AtC k c 23 g st) : Goal k c 23 g st := by
  obtain ⟨T, h, hI, hle, hHf, h41, hel, hlv, hinv⟩ := (show P259 c g st.data from hA.p.1)
  have hTm := hHf.mask
  have h3 := hI.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hN := old_blkN he h0
  have hm22 := hI.base.mask
  have hml := mirror_lt c.t.mask (g 47).toNat
  have h31 : g 31 = c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask (g 47).toNat) := by
    refine Eq.trans (show g 31 = _ from base16 (hA.m.aliases (.bin .add .W64 (v 21) (v 56)) 5 (-16) rfl)) ?_
    show BinOp.apply .add .W64 (g 21) (g 56) + _ = _
    rw [add64, ← hHf.mir, ← addr_add, ofNat_self, hI.base.ctrl]
  have hjs : ∀ j ∈ [mirrorPos c.t.mask (g 47).toNat], j < c.t.mask + 17 := by
    simp only [List.mem_singleton, forall_eq]; exact hml
  have hwb : ∀ a, InRegions ((wOf [(5, (0, 1))] [(31, 1)]).map fun q => (g q.1, q.2)) a →
      WB C.esz c.ctrl [mirrorPos c.t.mask (g 47).toNat] [] a := fun a h => wb_one h31 (by simpa [wOf] using h)
  obtain ⟨S0, hw, hok⟩ := W.w259
  simp only [Bool.and_eq_true] at hok
  have key : ∀ {st' : MachineState}, Match ((node C 23).envAt k g st.data) S0 st'.data →
      Wr c (WB C.esz c.ctrl [mirrorPos c.t.mask (g 47).toNat] []) st.data st'.data →
      Ip c (g 21) (g 22) (g 23) (g 42) st'.data ∧ Lp c (T.setCtrl (g 47).toNat (h2 h)) ((g 47).toNat + 1) st'.data := by
    intro st' hm hWr
    have hW := win_oldBlk he (alive_at hA) h0
    have hb : st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 (mirrorPos c.t.mask (g 47).toNat)) = some (h2 h) := by
      rw [← h31, byte_wr hm (b := g 31) (n := 1) rfl (by decide) hok.2]
      show some (byteOf (UnOp.apply .trunc .W8 (g 41)) 0) = _
      rw [byteOf_trunc8, h41]
      rfl
    refine ⟨hI.wr he hWr fun a h => (in_blk he h0 hjs (by simp) h).1, ?_, ?_, hinv, hTm, hHf.items⟩
    · refine hHf.ctrl.wr hWr he.frame_clean.1 hW hN (by omega) hjs (by simp) (fun x _ hx => ?_) fun x hx _ => ?_
      · simp only [List.mem_singleton] at hx
        exact set1_mir (by rw [hTm]; exact hx)
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [hb, ← hTm, setCtrl_mir]
    · refine hel.wr he hTm hTm hWr hW hN hjs (by simp) (fun i hi _ hl => ⟨?_, rfl, rfl⟩) (by simp)
      by_cases hii : i = (g 47).toNat
      · rw [hii]; exact hlv
      · have hmne := (hinv.shape.mirrorPos_ne (i := (g 47).toNat) (j := i) (by show _ ≤ T.mask; omega)
          (by show _ ≤ T.mask; omega) (Ne.symm hii)).1
        have he' : (T.setCtrl (g 47).toNat (h2 h)).ctrl i = T.ctrl i := by
          have hmne' : i ≠ mirrorPos T.mask (g 47).toNat := fun h => hmne h.symm
          simp [RawTable.setCtrl, hii, hmne']
        unfold RawTable.Live RawTable.Full at hl ⊢
        rwa [he'] at hl
  refine walkC hE hp he hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hi : (g 47).toNat = (g 22).toNat := of_decide_eq_true (eqv.symm.trans hc.1)
    have L : Leave k c 23 g st S0 st' [] [(5, (0, 1))] [(31, 1)] 26 :=
      ⟨cut259, hA, hm, hpc, hok.1.1, fun a h => (in_blk he h0 hjs (by simp) (hwb a h)).2, fun a h => h⟩
    obtain ⟨hI', hL'⟩ := key hm ((L.wr he.ok).mono hwb)
    rw [hi, hm22] at hL'
    refine to284 he L ⟨hI', _, hL'⟩ ?_
    show 0 < μI _ _ _ _
    unfold μI; omega
  · have hi : ¬(g 47).toNat = (g 22).toNat := of_decide_eq_false (eqv.symm.trans hc.1)
    have h47 := next_toNat (x := g 47) (m := g 22) (by omega)
    have L : Leave k c 23 g st S0 st' Copy.σnext [(5, (0, 1))] [(31, 1)] 16 :=
      ⟨cut259, hA, hm, hpc, hok.1.2, fun a h => (in_blk he h0 hjs (by simp) (hwb a h)).2, fun a h => h⟩
    obtain ⟨hI', hL'⟩ := key hm ((L.wr he.ok).mono hwb)
    have hL2 := hL'
    rw [← h47] at hL2
    refine to264 he L rfl ⟨hI', ?_, _, hL2⟩ (μI_next (show (g 47).toNat ≤ (g 22).toNat by omega) h47 (cnt_le _ _) (by decide))
    show (BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1)).toNat ≤ _
    rw [h47]; omega

end

end

end ProverX64V3Clmul.Hash
