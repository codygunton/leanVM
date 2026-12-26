module

public import ProverX64V3Clmul.Hash.Loop

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the in-place loop, up to the slot

The steps from links' 188 (after `memmove`), 264 (a bucket's turn), 193 (a `DELETED` bucket's hash),
199 and 239 (the probe's groups), 204 (the search's bucket), and 284 (every bucket placed: the return).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

variable (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hp W he

/-- **The table prepared** (links' 188): the first bucket. -/
theorem step188 (hA : AtC k c 15 g st) : Goal k c 15 g st := by
  have hP : P188 c g st.data := hA.p
  obtain ⟨T, hL⟩ := hP.lp
  have h3 := hP.ip.m3 he
  obtain ⟨S0, hw, hok⟩ := W.w188
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have L : Leave k c 15 g st S0 st' Copy.σ188_264 _ [] 16 :=
    ⟨cut188, hA, hm, hpc, hok, fun a h => no_win rfl h, fun a h => h⟩
  have hF := L.fr he.ok rfl
  refine to264 he L rfl ⟨hP.ip.frame he hF, Nat.zero_le _, T, hL.frame he (by omega) hA.kept hF⟩ ?_
  have h := cnt_le (gN k C 15 Copy.σ188_264 g st.data) st'.data
  show μI (g 22).toNat (BitVec.ofNat 64 0).toNat _ (2 ^ 67) < 6 * TT
  unfold μI
  have hT := TT_pos
  have hT2 := TT_big
  have := (g 22).isLt
  rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl]
  generalize TT = X at *
  omega

/-- **A bucket's turn** (links' 264). -/
theorem step264 (hA : AtC k c 16 g st) : Goal k c 16 g st := by
  have hP : P264 c g st.data := hA.p
  obtain ⟨T, hL⟩ := hP.lp
  have h3 := hP.ip.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hle := hP.le
  have hb5 : ((node C 16).envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64 (g 47).toNat := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 21) (v 47)) 5 0 rfl), ofNat_self, ← hP.ip.base.ctrl]
    exact add64
  have hbyte : (((node C 16).envAt k g st.data).mem0.get? (((node C 16).envAt k g st.data).base 5)).getD 0 =
      T.ctrl (g 47).toNat := by
    rw [hb5]
    exact hL.ctrl.byte (by omega)
  obtain ⟨S0, S1, hw, hok1, hok2, hok3⟩ := W.w264
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hnd := of_decide_eq_false (del_eval.symm.trans (not_cond hc.2.1))
    rw [hbyte] at hnd
    have hi : (g 47).toNat = (g 22).toNat := of_decide_eq_true (eqv.symm.trans hc.1)
    rw [hP.ip.base.mask] at hi
    have L : Leave k c 16 g st S0 st' [] _ [(31, 1)] 26 :=
      ⟨cut264, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    have hF := L.fr he.ok rfl
    have hL' := hL.frame he h0 hA.kept hF
    refine to284 he L ⟨hP.ip.frame he hF, T, hL'.ctrl, hL'.elems, ?_, hL'.mask, hL'.items⟩ ?_
    · rw [← hi]
      exact hL.inv.succ fun _ => hnd
    · show 0 < μI _ _ _ _
      unfold μI; omega
  · have hnd := of_decide_eq_false (del_eval.symm.trans (not_cond hc.2.1))
    rw [hbyte] at hnd
    have hi : ¬(g 47).toNat = (g 22).toNat := of_decide_eq_false (eqv.symm.trans hc.1)
    have hm22 := hP.ip.base.mask
    have h47 := next_toNat (x := g 47) (m := g 22) (by omega)
    have L : Leave k c 16 g st S0 st' Copy.σnext _ [(31, 1)] 16 :=
      ⟨cut264, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    have hF := L.fr he.ok rfl
    have hL' := hL.frame he h0 hA.kept hF
    refine to264 he L rfl ⟨hP.ip.frame he hF, ?_, T, hL'.ctrl, hL'.elems, ?_, hL'.mask, hL'.items⟩ ?_
    · show (BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1)).toNat ≤ _
      rw [h47]; omega
    · show Inv C.hash c.mp T (BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1)).toNat
      rw [h47]
      exact hL.inv.succ fun _ => hnd
    · exact μI_next (show (g 47).toNat ≤ (g 22).toNat by omega) h47 (cnt_le _ _) (by decide)
  · have hd := of_decide_eq_true (del_eval.symm.trans (not_cond hc.1))
    rw [hbyte] at hd
    have L : Leave k c 16 g st S1 st' C.σ264_193 _ [(31, 1)] 17 :=
      ⟨cut264, hA, hm, hpc, hok3, fun a h => no_win rfl h, fun a h => h⟩
    have hF := L.fr he.ok rfl
    have hL' := hL.frame he h0 hA.kept hF
    refine to193 he L rfl ⟨T, hP.ip.frame he hF, hle, hL', hd, ?_, ?_⟩ ?_
    · rw [← hP.ip.base.ctrl]
      exact bkS_eval he.ok (a := v 21) (x := v 47)
    · show (C.endS (v 47)).eval ((node C 16).envAt k g st.data) = _
      rw [he.ok.endS, mul_ofNat, ← hP.ip.base.ctrl]
      exact bucket_end _ _ _
    · show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 16 C.σ264_193 g st.data) st'.data) (2 ^ 66) < _
      rw [cnt_keep hP.ip.base.ctrl hP.ip.base.mask hL.ctrl
        (show gN k C 16 C.σ264_193 g st.data 21 = _ from hP.ip.base.ctrl)
        (show (gN k C 16 C.σ264_193 g st.data 22).toNat = _ from hP.ip.base.mask) hL'.ctrl fun _ _ => rfl]
      exact μI_o (by decide)

/-- **A `DELETED` bucket's entry** (links' 193): its key's hash and the probe's first group. -/
theorem step193 (hA : AtC k c 17 g st) : Goal k c 17 g st := by
  obtain ⟨T, hB⟩ := (show P193 c g st.data from hA.p)
  have h0 : c.t.mask ≠ 0 := by have := hB.ip.m3 he; omega
  have hb5 : ((node C 17).envAt k g st.data).base 5 = HashTable.bucketAt c.ctrl C.esz (g 47).toNat :=
    base_of_end (hA.m.aliases (v 49) 5 C.esz rfl) hB.r8
  have hhash := he.ok.hashE ((node C 17).envAt k g st.data) _ _
    (by rw [hb5]; exact hB.lp.elems _ (by rw [hB.lp.mask]; exact hB.le) (.inr hB.del))
  obtain ⟨S0, hw, hok⟩ := W.w193
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have L : Leave k c 17 g st S0 st' C.σ193_199 _ [(31, C.ksz)] 18 :=
    ⟨cut193, hA, hm, hpc, hok, fun a h => no_win rfl h, fun a h => h⟩
  have hB' := hB.frame he hA.kept (L.fr he.ok rfl)
  have hP' : P199 c (gN k C 17 C.σ193_199 g st.data) st'.data := by
    refine ⟨T, hB', hhash, ?_⟩
    show (BinOp.apply .and .W64 (g 22) (C.hashS.eval ((node C 17).envAt k g st.data))).toNat = _
    rw [and64, BitVec.toNat_and, Nat.land_comm, hB.ip.base.mask]
    rfl
  obtain ⟨_, hBx, hHx⟩ := hP'
  refine L.go he.ok cut199 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero rfl, trivial⟩ trivial ⟨_, hBx, hHx⟩ ?_
  · show Win c st'.data (BinOp.apply .add .W64 (g 21) (gN k C 17 C.σ193_199 g st.data 51)) 16
    refine hB'.ip.at he (L.kept he.ok) (by decide) ?_
    rw [hHx.pos]
    have := Nat.and_le_right (n := (gN k C 17 C.σ193_199 g st.data 50).toNat) (m := c.t.mask)
    omega
  · show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 17 C.σ193_199 g st.data) st'.data) (2 ^ 66 - 1) < _
    rw [cnt_keep hB.ip.base.ctrl hB.ip.base.mask hB.lp.ctrl
      (show gN k C 17 C.σ193_199 g st.data 21 = _ from hB.ip.base.ctrl)
      (show (gN k C 17 C.σ193_199 g st.data 22).toNat = _ from hB.ip.base.mask) hB'.lp.ctrl fun _ _ => rfl]
    exact μI_o (by decide)

/-- **The probe's first group** (links' 199). -/
theorem step199 (hA : AtC k c 18 g st) : Goal k c 18 g st := by
  obtain ⟨T, hB, hH⟩ := (show P199 c g st.data from hA.p)
  have hTm := hB.lp.mask
  have hpm : (g 51).toNat ≤ c.t.mask := by rw [hH.pos]; exact Nat.and_le_right
  have hb5 : ((node C 18).envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64 (g 51).toNat := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 21) (v 51)) 5 0 rfl), ofNat_self, ← hB.ip.base.ctrl]
    exact add64
  have hbits := hB.lp.bits (env := (node C 18).envAt k g st.data) rfl hpm hb5
  have hnx := probe_next (t := T) (h := (g 50).toNat) (pos := (g 51).toNat) (st := 0) (F := c.t.mask)
    (by rw [hTm]; exact hpm) rfl (by rw [hTm]) (by unfold Look; rw [hTm, hH.pos]) hbits (msk_lt 5)
  have hμ : ∀ {j' : Nat} {σ : List (Nat × Sym)} {st' : MachineState}, Bk c (g 21) (g 22) (g 23) (g 42) (g 47)
      (g 48) (g 49) T st'.data → gN k C 18 σ g st.data 21 = g 21 → gN k C 18 σ g st.data 22 = g 22 →
      cntDel (gN k C 18 σ g st.data) st'.data = cntDel g st.data := fun hB' h1 h2 =>
    cnt_keep hB.ip.base.ctrl hB.ip.base.mask hB.lp.ctrl (h1.trans hB.ip.base.ctrl)
      ((congrArg BitVec.toNat h2).trans hB.ip.base.mask) hB'.lp.ctrl fun _ _ => rfl
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w199
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h0 : _ = 0 := of_decide_eq_true ((eval_test32 5).symm.trans hc.1)
    have L : Leave k c 18 g st S0 st' Copy.σ199_239 _ [(31, 16)] 19 :=
      ⟨cut199, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    have hB' := hB.frame he hA.kept (L.fr he.ok rfl)
    refine to239 he L rfl ⟨T, hB', hH, hnx.1 h0⟩ ?_
    show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 18 Copy.σ199_239 g st.data) st'.data)
      (2 ^ 65 + (2 ^ 64 - (BitVec.ofNat 64 16).toNat)) < _
    rw [hμ (j' := 19) hB' rfl rfl]
    exact μI_o (by decide)
  · have h0 : ¬_ = 0 := of_decide_eq_false ((eval_test32 5).symm.trans hc.1)
    have L : Leave k c 18 g st S1 st' Copy.σ199_204 _ [(31, 16)] 20 :=
      ⟨cut199, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    have hB' := hB.frame he hA.kept (L.fr he.ok rfl)
    refine to204 he L rfl ⟨T, hB', hH, hnx.2 h0⟩ ?_
    show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 18 Copy.σ199_204 g st.data) st'.data) 5 < _
    rw [hμ (j' := 20) hB' rfl rfl]
    exact μI_o (by decide)

/-- **The probe's next group** (links' 239). -/
theorem step239 (hA : AtC k c 19 g st) : Goal k c 19 g st := by
  obtain ⟨T, hB, hH, hpr⟩ := (show P239 c g st.data from hA.p)
  have hTm := hB.lp.mask
  have h0 : c.t.mask ≠ 0 := by have := hB.ip.m3 he; omega
  have hsz := (old_blkN he h0).sz
  obtain ⟨hst, F, hF, hl⟩ := hpr.fuel (look_ne_none hB.lp.inv.shape hB.free _)
  have h16 := hpr.2.1
  have hpm := hpr.1
  rw [hTm] at hst hpm
  have hal := and_le (BinOp.apply .add .W64 (g 52) (g 53)) (g 22)
  rw [hB.ip.base.mask] at hal
  have hpos : (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 52) (g 53)) (g 22)).toNat =
      ((g 53).toNat + (g 52).toNat) &&& T.mask := by
    rw [hTm, and64, add64, BitVec.toNat_and, toNat_add_of (by omega), hB.ip.base.mask, Nat.add_comm]
  have hb5 : ((node C 19).envAt k g st.data).base 5 = c.ctrl +
      BitVec.ofNat 64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 52) (g 53)) (g 22)).toNat := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 52) (v 53)) (v 22))) 5 0 rfl),
      ofNat_self, ← hB.ip.base.ctrl]
    exact add64
  have hbits := hB.lp.bits (env := (node C 19).envAt k g st.data) rfl hal hb5
  have hnx := probe_next (t := T) (h := (g 50).toNat) (st := (g 52).toNat) (F := F)
    (by rw [hTm]; exact hal) h16 hF (by rw [hpos]; exact hl) hbits (msk_lt 5)
  have h52 : (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 52)).toNat = (g 52).toNat + 16 := by
    rw [add64, toNat_add_of (by rw [toNat_lt64 (by decide)]; omega), toNat_lt64 (by decide), Nat.add_comm]
  have hμ : ∀ {σ : List (Nat × Sym)} {st' : MachineState}, Bk c (g 21) (g 22) (g 23) (g 42) (g 47)
      (g 48) (g 49) T st'.data → gN k C 19 σ g st.data 21 = g 21 → gN k C 19 σ g st.data 22 = g 22 →
      cntDel (gN k C 19 σ g st.data) st'.data = cntDel g st.data := fun hB' h1 h2 =>
    cnt_keep hB.ip.base.ctrl hB.ip.base.mask hB.lp.ctrl (h1.trans hB.ip.base.ctrl)
      ((congrArg BitVec.toNat h2).trans hB.ip.base.mask) hB'.lp.ctrl fun _ _ => rfl
  obtain ⟨S0, hw, hok1, hok2⟩ := W.w239
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hM : ¬_ = 0 := of_decide_eq_false ((eval_test32 5).symm.trans (not_cond hc.1))
    have L : Leave k c 19 g st S0 st' Copy.σ239_204 _ [(31, 16)] 20 :=
      ⟨cut239, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    have hB' := hB.frame he hA.kept (L.fr he.ok rfl)
    refine to204 he L rfl ⟨T, hB', hH, hnx.2 hM⟩ ?_
    show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 19 Copy.σ239_204 g st.data) st'.data) 5 < _
    rw [hμ hB' rfl rfl]
    exact μI_o (by omega)
  · have hM : _ = 0 := of_decide_eq_true ((eval_test32 5).symm.trans (not_cond hc.1))
    have L : Leave k c 19 g st S0 st' Copy.σ239_239 _ [(31, 16)] 19 :=
      ⟨cut239, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    have hB' := hB.frame he hA.kept (L.fr he.ok rfl)
    refine to239 he L rfl ⟨T, hB', hH, ?_⟩ ?_
    · show Probing _ _ _ (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 52)).toNat
      rw [h52]
      exact hnx.1 hM
    · show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 19 Copy.σ239_239 g st.data) st'.data)
        (2 ^ 65 + (2 ^ 64 - (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 52)).toNat)) < _
      rw [hμ hB' rfl rfl, h52]
      exact μI_o (by omega)

/-- **The search's bucket** (links' 204): the slot when it is not full, else the first special byte
of the first group. -/
theorem step204 (hA : AtC k c 20 g st) : Goal k c 20 g st := by
  obtain ⟨T, hB, hH, hit⟩ := (show P204 c g st.data from hA.p)
  have hTm := hB.lp.mask
  have h0 : c.t.mask ≠ 0 := by have := hB.ip.m3 he; omega
  have hsz := (old_blkN he h0).sz
  have hpm := hit.1
  rw [hTm] at hpm
  have h16 := (ctz16 (x := g 54) (by have := hit.2.1; have := hit.2.2.1; omega)).2.2
  have hsm := and_le (BinOp.apply .add .W64 (g 53) (UnOp.apply .ctz .W32 (g 54))) (g 22)
  rw [hB.ip.base.mask] at hsm
  have hsl : (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 53) (UnOp.apply .ctz .W32 (g 54))) (g 22)).toNat =
      ((g 53).toNat + low1 (g 54)) &&& T.mask := by
    have := scanB_toNat (x := g 53) (y := g 54) (by omega)
    rw [hTm, and64, add64, ctz32, BitVec.toNat_and, hB.ip.base.mask]
    unfold scanB at this
    rw [this]
  have hb5 : ((node C 20).envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64
      (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 53) (UnOp.apply .ctz .W32 (g 54))) (g 22)).toNat := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 53) (.un .ctz .W32 (v 54)))
      (v 22))) 5 0 rfl), ofNat_self, ← hB.ip.base.ctrl]
    exact add64
  have hb6 : ((node C 20).envAt k g st.data).base 6 = c.ctrl + BitVec.ofNat 64 0 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hB.ip.base.ctrl
  have hbits := hB.lp.bits (env := (node C 20).envAt k g st.data) rfl (Nat.zero_le _) hb6
  have hbyte : (((node C 20).envAt k g st.data).mem0.get? (((node C 20).envAt k g st.data).base 5)).getD 0 =
      T.ctrl (((g 53).toNat + low1 (g 54)) &&& T.mask) := by
    rw [hb5, ← hsl]
    exact hB.lp.ctrl.byte (by omega)
  have hμ : ∀ {σ : List (Nat × Sym)} {st' : MachineState}, Bk c (g 21) (g 22) (g 23) (g 42) (g 47)
      (g 48) (g 49) T st'.data → gN k C 20 σ g st.data 21 = g 21 → gN k C 20 σ g st.data 22 = g 22 →
      cntDel (gN k C 20 σ g st.data) st'.data = cntDel g st.data := fun hB' h1 h2 =>
    cnt_keep hB.ip.base.ctrl hB.ip.base.mask hB.lp.ctrl (h1.trans hB.ip.base.ctrl)
      ((congrArg BitVec.toNat h2).trans hB.ip.base.mask) hB'.lp.ctrl fun _ _ => rfl
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w204
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hf := of_decide_eq_true (fullS_eval.symm.trans hc.1)
    rw [hbyte] at hf
    have L : Leave k c 20 g st S0 st' Copy.σ204_210f _ [(31, 1), (21, 16)] 21 :=
      ⟨cut204, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    have hB' := hB.frame he hA.kept (L.fr he.ok rfl)
    refine to210 he L rfl ⟨T, hB', hH, ?_⟩ ?_
    · show (UnOp.apply .ctz .W32 ((msk 6).eval ((node C 20).envAt k g st.data))).toNat = _
      rw [ctz32, ctz32_toNat]
      exact slot_fix hit hB.lp.inv.shape hB.free hf hbits (msk_lt 6)
    · show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 20 Copy.σ204_210f g st.data) st'.data) 4 < _
      rw [hμ hB' rfl rfl]
      exact μI_o (by decide)
  · have hf := of_decide_eq_false (fullS_eval.symm.trans hc.1)
    rw [hbyte] at hf
    have L : Leave k c 20 g st S1 st' Copy.σ204_210 _ [(31, 1), (21, 16)] 21 :=
      ⟨cut204, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    have hB' := hB.frame he hA.kept (L.fr he.ok rfl)
    refine to210 he L rfl ⟨T, hB', hH, hsl.trans (slot_free hit hf)⟩ ?_
    show μI (g 22).toNat (g 47).toNat (cntDel (gN k C 20 Copy.σ204_210 g st.data) st'.data) 4 < _
    rw [hμ hB' rfl rfl]
    exact μI_o (by decide)

/-- **Every bucket placed** (links' 284): `growth_left`, and the return. -/
theorem step284 (hA : AtC k c 26 g st) : Goal k c 26 g st := by
  have hP : P284 c g st.data := hA.p
  obtain ⟨T, hL⟩ := hP.lp
  have h3 := hP.ip.m3 he
  have hpath := hP.ip.path
  have hbl := blk_eq he (by omega : c.t.mask ≠ 0)
  obtain ⟨S0, hw, hok⟩ := W.w284
  simp only [Bool.and_eq_true] at hok
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hww : writesWithin S0 [(1, (16, 24))] = true := by
    have h := hok.1
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hwr := wr_hdr he cut284 hA hm hww (by simp [BaseLim])
  have hhne : ∀ i < 32, ¬heap c 26 g (c.hdr + BitVec.ofNat 64 i) := fun i hi h => he.hdr_clean.2.2 i hi (.inr (.inr h))
  have hhs : ∀ i < 32, i < 16 ∨ 24 ≤ i →
      st'.data.dmem.get? (c.hdr + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.hdr + BitVec.ofNat 64 i) := fun i hi h => by
    rw [hdr_keep he cut284 hA hm hww hi (by simpa using h)]
    exact hdr_same he cut284 hA hhne hi
  have hblk : ∀ a, InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hwr.win he.frame_clean.1 (win_oldBlk he hA.kept (by omega)) ha fun h => by
      obtain ⟨i, hi, rfl⟩ := inRange_off h
      exact he.hdr_clean.2.2 i hi (.inr (.inr ⟨_, by rw [hbl]; exact List.mem_singleton_self _, ha⟩))
  have hN := old_blkN he (by omega : c.t.mask ≠ 0)
  have ht := TabAt.same (d' := st'.data) (t := T) he.ok ⟨by rw [hL.mask]; exact hL.ctrl, fun i hi hf => hL.elems i hi (.inl hf)⟩
    (by rw [hL.mask]; exact hN) (by rw [hL.mask]; exact hblk)
  have hrt := hP.ip.rt.keep hwr.same hwr.kept fun a ha => by
    rcases ha with h | h
    · obtain ⟨i, hi, rfl⟩ := inRange_off h
      exact he.safe_frame hP.ip.rt.own hi
    · obtain ⟨i, hi, rfl⟩ := inRange_off h
      exact he.safe_hdr hP.ip.rt.own hi
  have hcap : c.t.items + 1 ≤ capOf c.t.mask := by omega
  have hgrow : WordAt st'.data.dmem (c.hdr + BitVec.ofNat 64 16) 8 (capOf c.t.mask - c.t.items) := by
    have hcv : ((Sym.ite (.cmp .ult .W64 (v 22) (.lit 8)) (v 22) (v 42)).eval ((node C 26).envAt k g st.data)).toNat =
        capOf c.t.mask := by
      show (if CmpOp.apply .ult .W64 (g 22) (BitVec.ofNat 64 8) = true then g 22 else g 42).toNat = _
      have hu : CmpOp.apply .ult .W64 (g 22) (BitVec.ofNat 64 8) = decide (c.t.mask < 8) := by
        simp only [CmpOp.apply, low_W64, BitVec.ult]
        rw [hP.ip.base.mask]; rfl
      rw [hu]
      unfold capOf
      by_cases h8 : c.t.mask < 8
      · simp only [h8, decide_true, ↓reduceIte]; exact hP.ip.base.mask
      · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hP.ip.cap
    have := leaf_word he cut284 hA hm (o := 16) (by decide) hok.2
    rwa [show (Sym.bin .sub .W64 (.ite (.cmp .ult .W64 (v 22) (.lit 8)) (v 22) (v 42)) (v 23)).eval
      ((node C 26).envAt k g st.data) = (Sym.ite (.cmp .ult .W64 (v 22) (.lit 8)) (v 22) (v 42)).eval
      ((node C 26).envAt k g st.data) - g 23 from sub64, toNat_sub_le (by rw [hcv, hP.ip.base.items]; omega),
      hcv, hP.ip.base.items] at this
  refine finish he ⟨[], rfl⟩ hA hm hpc hok.1 (fun q hq => ?_) (fun a h => .inr (.inr h)) (hwr.df.trans hP.ip.base.df)
    (hP.ip.base.hole.trans hwr.hole) (ctrl' := c.ctrl) (t' := { T with growth := capOf T.mask - T.items })
    ⟨hrt, ?_, ⟨?_, ?_, ?_, ?_, he.tab.align, ht.1, ht.2⟩, (show Inv C.hash c.mp T (T.mask + 1) by rw [hL.mask]; exact hL.inv).rep (by rw [hL.mask]; exact h3) (by rw [hL.mask, hL.items]; omega), ?_, .inl ?_, ?_, ?_⟩
  · simp only [node, Copy.c284, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp
  · show c.σ.live.Perm (block C.esz c.ctrl T.mask ++ c.blk.foldl List.erase c.σ.live)
    rw [hL.mask]
    show c.σ.live.Perm (c.blk ++ _)
    rw [hbl]
    exact List.perm_cons_erase (he.live _ (by rw [hbl]; exact List.mem_singleton_self _)).1
  · exact he.tab.ptr.of_agree fun i hi => hhs i (by omega) (by omega)
  · show WordAt _ _ 8 T.mask
    rw [hL.mask]
    exact word_same (o := 8) (d := c.m0) he.tab.mask fun i hi => hhs _ (by omega) (by omega)
  · show WordAt _ _ 8 (capOf T.mask - T.items)
    rw [hL.mask, hL.items]
    exact hgrow
  · show WordAt _ _ 8 T.items
    rw [hL.items]
    exact word_same (o := 24) (d := c.m0) he.tab.items fun i hi => hhs _ (by omega) (by omega)
  · show 1 ≤ capOf T.mask - T.items
    rw [hL.mask, hL.items]
    omega
  · show block C.esz c.ctrl T.mask = c.blk
    rw [hL.mask]
  · show Disjoint ((c.hdr, 32) :: stackRegion c.m0 c.n :: regions C.esz c.ctrl T.mask)
    rw [hL.mask]
    exact ⟨fun x hx => he.disj.1 x (List.mem_append_left _ hx), he.disj.2.sublist (List.sublist_append_left _ _)⟩
  · show BlocksLive c.σ st'.data.dmem (block C.esz c.ctrl T.mask)
    rw [hL.mask]
    exact fun b hb => ⟨(he.live b hb).1, mapped_kept (hA.kept.trans hwr.kept) (he.live b hb).2.1, (he.live b hb).2.2⟩

end

end ProverX64V3Clmul.Hash
