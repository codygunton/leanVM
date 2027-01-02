module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stops
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.OkRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Pred
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.KitCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): `p.start(k).cursors`, from 1251

`bm_step`: the loop that the count `m` chooses after `malloc`'s return (1274); `pred_walk`: from 1251 to 1339, with no
block for no cursor.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Trace (add_apply)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.Ends (cT_eval ofNat_eq_zero)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64 ult64)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (cond_nz cond_ge vecEnd_eq oneEnd_eq)

public section

/-! ## The ghosts -/

section
variable [Host] {E : Env} {b pa pd : BitVec 64} {m lc ld : Nat}

/-- **The count** `min(at2.cursors.len(), dcur.len())`. -/
theorem min_eval (h1 : E.vars 209 = BitVec.ofNat 64 lc) (h2 : E.vars 213 = BitVec.ofNat 64 ld) (l1 : lc < 2 ^ 64)
    (l2 : ld < 2 ^ 64) (hm : m = min lc ld) : minS.eval E = BitVec.ofNat 64 m := by
  show (if CmpOp.apply .ult .W64 (E.vars 213) (E.vars 209) = true then E.vars 213 else E.vars 209) = _
  rw [h1, h2, ult64 l2 l1, hm]
  by_cases h : ld < lc
  · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_right (Nat.le_of_lt h)]
  · rw [decide_eq_false h, ite_eq_right (by decide), Nat.min_eq_left (Nat.le_of_not_lt h)]

/-- The count is below a `Vec`'s limit. -/
theorem cap_ok {x : Sym} (h : x.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 60) :
    (SBool.and (.not (.cmp .ult .W64 x (.lit 1152921504606846975)))
      (.not (.cmp .eq .W64 x (.lit 1152921504606846975)))).eval E = false := by
  show ((!CmpOp.apply .ult .W64 (x.eval E) (BitVec.ofNat 64 1152921504606846975)) &&
    (!CmpOp.apply .eq .W64 (x.eval E) (BitVec.ofNat 64 1152921504606846975))) = false
  rw [h, ult64 (by omega) (by decide), eq64 (by omega) (by decide)]
  by_cases h' : m < 1152921504606846975
  · rw [decide_eq_true h']
    rfl
  · rw [decide_eq_true (show m = 1152921504606846975 by omega), Bool.not_true, Bool.and_false]

/-- From 1274 to 1299. -/
theorem bm_g1 (h208 : E.vars 208 = pa) (h212 : E.vars 212 = pd) (h243 : E.vars 243 = b) :
    BvP b pa pd 0 (gOf σBm1 E) := by
  have e2 : ∀ {a a' : BitVec 64}, a = a' → BinOp.apply .add .W64 a (BitVec.ofNat 64 0) =
      a' + BitVec.ofNat 64 (8 * 0) := fun h ↦ by rw [add_apply, h]
  exact ⟨rfl, e2 h208, e2 h212, e2 h243⟩

/-- From 1274 to 1328. -/
theorem bm_g2 (h208 : E.vars 208 = pa) (h212 : E.vars 212 = pd) (h243 : E.vars 243 = b) :
    BoP b pa pd 0 (gOf σBm2 E) := by
  have e2 : ∀ {a a' : BitVec 64}, a = a' → BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 8)) = a' + BitVec.ofNat 64 (8 * 0) := fun h ↦ by rw [off_word, h]
  exact ⟨rfl, e2 h208, e2 h212, e2 h243⟩

/-- The registers of the loop of eight at its start. -/
theorem bm_regs (h : E.vars 316 = BitVec.ofNat 64 m) (hm : m < 2 ^ 60) :
    (Sym.bin .and .W64 (.bin .mul .W64 (.var 316) (.lit 8)) (.lit 9223372036854775744)).eval E =
        BitVec.ofNat 64 (8 * (8 * (m / 8))) ∧
      (Sym.bin .and .W64 (.lit 1152921504606846968) (.var 316)).eval E = BitVec.ofNat 64 (8 * (m / 8)) := by
  have ha : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 →
      BinOp.apply .and .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x &&& y) := fun hx hy ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
  constructor
  · show BinOp.apply .and .W64 (BinOp.apply .mul .W64 (E.vars 316) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 _) = _
    rw [mul8_of h, ha (by omega) (by decide), vecEnd_eq hm]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · show BinOp.apply .and .W64 (BitVec.ofNat 64 _) (E.vars 316) = _
    rw [h, ha (by decide) (by omega), Nat.and_comm, oneEnd_eq hm]

end

variable [Host] {X : Px a2Fx} {g : Nat → BitVec 64} {st : MachineState} {b b1 w pa pd : BitVec 64}
  {N m k lc ld : Nat} {v cu dc : Nat → Nat} {R : MachineState → Prop} {xb : List Region}

omit [Host] in
/-- The error's layout alignment. -/
theorem bm_rdi : wBm.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

/-- **The loop that the count chooses** (1274): the run stops without a block. -/
theorem bm_step (hX : X.Ok) (hR : ∀ st', AllocAbort st' → R st') (hcause : g 243 = 0#64 → Host.refuses) (hb1 : (b1, 8 * N) ∈ xb)
    (C : g 243 ≠ 0#64 → Pd X (g 243) pa pd m k cu dc xb ∧ (b1, 8 * N) ≠ (g 243, 8 * m))
    (hA : X.At bm xb (PdK (g 243) b1 w N m v) g st)
    (kC : g 243 ≠ 0#64 → ∀ g' st', X.At cmp xb (PdQ (g 243) b1 w N m v (pv k cu dc) m fun _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA free_Bm 5036
  obtain ⟨hgs, -, -, hK⟩ := hA.p
  have hnz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 243) (.var 243)) (.lit 0)).eval
      ((bm.withRet 5036).envAt X.c.k g st.data) = c → c = false → g 243 ≠ 0#64 := fun hc hb h0 ↦
    absurd ((cond_nz hc).1 h0) (by rw [hb]; decide)
  have hge : ∀ {c : Bool}, m < 2 ^ 60 → (SBool.not (.cmp .ult .W64 (.var 316) (.lit 8))).eval
      ((bm.withRet 5036).envAt X.c.k g st.data) = c → (8 ≤ m ↔ c = true) := fun hm hc ↦ by
    have h : 8 ≤ (g 316).toNat ↔ _ := cond_ge (E := (bm.withRet 5036).envAt X.c.k g st.data) (x := .var 316) (by decide) hc
    rwa [hK.cnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  refine At2.walkRetB hX.placed hA free_Bm wBm 5036 ⟨fun _ ↦ rfl, fun _ ↦ trivial, fun _ ↦ trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (hR _ (.of_raw hpc.1 (by
        rw [show reg st'.data .rdi = _ from hm.regs .rdi _ bm_rdi]
        exact (by decide : BitVec.ofNat 64 8 ≠ 0)) (hcause ((cond_nz hc.1).2 rfl)))), fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz := hnz hc.2.1 rfl
    obtain ⟨C, hne⟩ := C hz
    have h8 := (hge C.lt hc.1).2 rfl
    have hF1 : Fill b1 v N st'.data.dmem := by
      rw [hm.dmem_eq_ro hA'.wf (writes_nil (edgeOk2_writes ok_Bm.1))]
      exact hK.fill
    have G' := bm_g1 (E := (bm.withRet 5036).envAt X.c.k g st.data) ((hgs 208 rfl).trans C.gA)
      ((hgs 212 rfl).trans C.gD) hK.blk
    have hr := bm_regs (E := (bm.withRet 5036).envAt X.c.k g st.data) hK.cnt C.lt
    exact bv_walk hX C hb1 hne (e := 8 * (m / 8)) (by omega) (kC hz) (m / 8 - 1) 0 _ st' (by omega)
      (C.next hX hA' (ws0 := []) rfl bv_w3 hm hpc free_pred.1.1 ok_Bm_5036.1 ok_Bm_5036.2.1
        (fun q hq ↦ absurd hq List.not_mem_nil) G'.2 G'.1 Fill.zero ⟨hK.blk, hK.fst, hK.start, hK.cnt, hF1⟩ G'
        (by decide) (by omega)) ⟨(hm.regs _ _ bv_regs.1.1).trans hr.1, (hm.regs _ _ bv_regs.1.2).trans hr.2⟩
  · have hz := hnz hc.2.1 rfl
    obtain ⟨C, hne⟩ := C hz
    have h0 := C.pos
    have hF1 : Fill b1 v N st'.data.dmem := by
      rw [hm.dmem_eq_ro hA'.wf (writes_nil (edgeOk2_writes ok_Bm.2.2.1))]
      exact hK.fill
    have G' := bm_g2 (E := (bm.withRet 5036).envAt X.c.k g st.data) ((hgs 208 rfl).trans C.gA)
      ((hgs 212 rfl).trans C.gD) hK.blk
    exact bo_walk hX C hb1 hne (kC hz) (m - 1) 0 _ st' (by omega)
      (C.next hX hA' (ws0 := []) rfl bo_w3 hm hpc free_pred.1.2 ok_Bm_5036.2.2.1 ok_Bm_5036.2.2.2
        (fun q hq ↦ absurd hq List.not_mem_nil) G'.2 (mul8_of G'.1) Fill.zero
        ⟨hK.blk, hK.fst, hK.start, hK.cnt, hF1⟩ G' (by decide) (by omega))

/-- **The second block** at 1339: `m` cursors at `b`, or none. -/
@[expose] def Snd (b : BitVec 64) (m : Nat) (nb : List Region) : Prop :=
  (m = 0 ∧ nb = []) ∨ (0 < m ∧ nb = [(b, 8 * m)])

/-- **`p.start(k).cursors`** (1251 to 1339), with the block of `start_of`'s cursors taken. -/
theorem pred_walk (hX : X.Ok) (hR : ∀ st', AllocAbort st' → R st') (hmal : MallocSpec X.c.rt (X.c.S + walkFrame))
    (h209 : X.g0 209 = BitVec.ofNat 64 lc) (h213 : X.g0 213 = BitVec.ofNat 64 ld) (l1 : lc < 2 ^ 64) (l2 : ld < 2 ^ 64)
    (hm : m = min lc ld) (h60 : m < 2 ^ 60) (hC : ∀ b xb', 0 < m → (b, 8 * m) ∈ xb' → Pd X b pa pd m k cu dc xb')
    (hA : X.At bj [(b1, 8 * N)] (CpQ b1 v N (BjP b1 w)) g st)
    (kC : ∀ b nb g' st', Snd b m nb → X.At cmp (nb ++ [(b1, 8 * N)]) (PdQ b b1 w N m v (pv k cu dc) m fun _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA free_Bj 1274
  obtain ⟨hgs, -, -, hF, hb1, hw⟩ := hA.p
  have eM := min_eval (E := (bj.withRet 1274).envAt X.c.k g st.data) ((hgs 209 rfl).trans h209)
    ((hgs 213 rfl).trans h213) l1 l2 hm
  have hov := cap_ok eM h60
  have hz := cT_eval ((bj.withRet 1274).envAt X.c.k g st.data) minS
  refine At2.walkRetB hX.placed hA free_Bj wBj 1274
    ⟨fun hc ↦ absurd (hc.1.symm.trans hov) (by decide), fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st' ⟨hm', hc, hpc⟩ ↦ absurd (hc.1.symm.trans hov) (by decide), fun st' ⟨hm', hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : m = 0 := by
      have h := of_decide_eq_true (hz.symm.trans hc.1)
      rw [eM] at h
      exact (ofNat_eq_zero (by omega)).1 h
    have hF1 : Fill b1 v N st'.data.dmem := by
      rw [hm'.dmem_eq_ro hA'.wf (writes_nil (edgeOk2_writes ok_Bj.1))]
      exact hF
    exact kC 8#64 [] _ st' (.inl ⟨h0, rfl⟩) (Px.next0 (B := cmp) hX hA' (ws0 := []) rfl rfl rfl rfl (bd := []) rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm' hpc free_bj.1 ok_Bj_1274.1 ok_Bj_1274.2.1
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      fun _ _ _ _ ↦ ⟨h0 ▸ Fill.zero, ⟨rfl, hb1, hw, eM, hF1⟩, trivial⟩)
  · have h0 : 0 < m := by
      have h := of_decide_eq_false (hz.symm.trans hc.1)
      rw [eM] at h
      exact Nat.pos_of_ne_zero fun h' ↦ h ((ofNat_eq_zero (by omega)).2 h')
    have hrdi : (reg st1.data .rdi).toNat = 8 * m := by
      rw [show reg st1.data .rdi = _ from hm'.regs _ _ bj_rdi]
      show (BinOp.apply .mul .W64 (minS.eval _) (BitVec.ofNat 64 8)).toNat = _
      rw [mul8_of eM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine (Px.alloc (B := bm) hX hA' (ws0 := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) rfl rfl (bd := a2Aligned) rfl
      a2Aligned_fr hm' ok_Bj_1274.2.2.2.2 hpc free_bj.2.1 free_bj.2.2 ok_Bj_1274.2.2.1 ok_Bj_1274.2.2.2.1 (by decide)
      (n := 8 * m) (al := MallocAligned (8 * m)) (Z := fun _ ↦ True) (fun σ hrt hdf ↦ ?_)
      (Q' := fun nb g d ↦ Got (g 243) (8 * m) nb ∧ PdK (g 243) b1 w N m v g d)
      fun σ' m2 nb hg _ _ hS hk ej ↦ ⟨ej ▸ hg, ⟨rfl, hb1, hw, eM, hF.keep fun q hq ↦
        hk _ List.mem_cons_self q hq⟩⟩).bind fun st2 ⟨nb, hB⟩ ↦ ?_
    · refine (hmal σ st1.data ⟨hrt, by omega, hdf⟩).mono fun s h ↦ ?_
      dsimp only at h
      rw [hrdi] at h
      exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2⟩
    · obtain ⟨hgs2, -, ⟨σ2, hS2⟩, hgot, hK⟩ := hB.p
      have hnb : (gC σBj2 [(.rax, 243)] [] ((bj.withRet 1274).envAt X.c.k g st.data) st2.data) 243 ≠ 0#64 →
          nb = [((gC σBj2 [(.rax, 243)] [] ((bj.withRet 1274).envAt X.c.k g st.data) st2.data) 243, 8 * m)] := fun h ↦
        hgot.elim (fun h' ↦ absurd h'.1 h) fun h' ↦ h'.2
      refine bm_step hX hR (fun h0' ↦ hgot.elim (·.2.2) fun h ↦ absurd h0' h.1) (List.mem_append_right _ List.mem_cons_self) (fun h ↦ ⟨hC _ _ h0 (by
        rw [hnb h]
        exact List.mem_cons_self), fun e ↦ ?_⟩) (hB.imp fun _ h ↦ h.2) fun h g' st' hC' ↦
          kC _ nb g' st' (.inr ⟨h0, hnb h⟩) hC'
      have hnd := hS2.nodup
      rw [hnb h, e] at hnd
      simp at hnd

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
