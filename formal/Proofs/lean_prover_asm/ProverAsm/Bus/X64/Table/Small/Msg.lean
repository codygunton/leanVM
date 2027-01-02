module

public import ProverAsm.Bus.X64.Table.Small.Vecs
public import ProverAsm.Bus.X64.Table.Small.TailStep
import ProverAsm.Heavy

/-!
# `message_small`: its message

`st_eq`: the call that pads `eqr`. `st_sums`: the two sums over the groups. `st_msg`: from the three blocks to the frees, the message's two scalars at the result.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Bus.X64 (messageSmallCVtableLabel)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den limb limbN half coef)
open ProverAsm.Bus.X64.Table.Fold (accU endT slopeT SumF Hi Vs rdF frOk at_rdF fL elOf ev_add ev_sub ev_lit ev_not ev_ite eval_ult den_nm)
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- The frame's words that the message leaves. -/
def ws2 (m0 : MachineData) (y : Dt) : List (Nat × BitVec 64) := (768, y.F) :: svd m0
def os2 : List Nat := [768, 1392, 1400, 1408, 1416, 1424, 1432]

/-- `eqr`'s first `half` elements, padded. -/
def eqF (y : Dt) : Nat → F192 := padF y.half y.eF

/-- The message's two scalars, each a sum over the eight lanes. -/
def msgA (y : Dt) : F192 :=
  y.kc.add (sumU fun l ↦ mulUnreduced (((if y.one then hiF y else loF y) 0 l).add (accU (endT y.one (loF y) (hiF y)) y.m l).reduce) (eqF y l)).reduce
def msgB (y : Dt) : F192 := (sumU fun l ↦ mulUnreduced (accU (slopeT (loF y) (hiF y)) y.m l).reduce (eqF y l)).reduce

end

public section

theorem ok2 {m0 : MachineData} {y : Dt} {L : List (Nat × Nat)} (h : offsOk L os2 = true) : offsOk L ((ws2 m0 y).map (·.1)) = true := h

theorem lift_all [Host] {Rd Wr : BitVec 64 → Prop} : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually (step1 Host.exe) P s := fun _ _ h ↦ .one (Kraken.Effects.AllAcc.all h)

section
variable [Host] {env : Env}

/-- `at_one`'s byte, tested. -/
theorem ev_one {r o : Nat} {b : BitVec 64} {one : Bool} (hb : env.base r = b) (h : env.mem0.get? (b + BitVec.ofNat 64 o) = some (if one then 1 else 0)) :
    (SBool.cmp .eq .W8 (.load r o 1) (.lit 0)).eval env = !one := by
  have hl := byteOf_load (env := env) (r := r) (off := o) (n := 1) (t := 0) (by decide) (by decide)
  rw [Nat.add_zero, hb, h, Option.getD_some] at hl
  have hn := congrArg UInt8.toNat hl
  rw [byteOf_mod, UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_mod] at hn
  simp only [SBool.eval, CmpOp.apply, Sym.eval]
  cases one
  · have : low .W8 (env.load r o 1) = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa [low, Width.bits] using hn
    rw [this]; rfl
  · have : low .W8 (env.load r o 1) ≠ low .W8 (BitVec.ofNat 64 0) := fun he ↦ by
      have := congrArg BitVec.toNat he
      simp [low, Width.bits] at this hn
      omega
    simpa using this

theorem ev_shr1 {s : Sym} {a : Nat} (hs : s.eval env = BitVec.ofNat 64 (2 * a)) (ha : 2 * a < 2 ^ 64) : (Sym.bin .shr .W64 s (.lit 1)).eval env = BitVec.ofNat 64 a := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, shiftCount_lit .W64 1 (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem ev_even {s : Sym} {a : Nat} (hs : s.eval env = BitVec.ofNat 64 (2 * a)) : (Sym.bin .and .W32 s (.lit 1)).eval env = BitVec.ofNat 64 0 := by
  simp only [Sym.eval, BinOp.apply, hs, low, ext, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 64 % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
  omega

/-- The number of groups, as the code computes it. -/
theorem grpS_ev {m : Nat} (h : env.regs .r14 = BitVec.ofNat 64 (1 + 2 * m)) (hm : 1 + 2 * m < 2 ^ 64) : grpS.eval env = BitVec.ofNat 64 m := by
  have hp : (Sym.ite (.not (.cmp .ult .W64 (.reg .r14) (.lit 1))) (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0)).eval env = BitVec.ofNat 64 (2 * m) := by
    have h1 : (Sym.reg Reg64.r14).eval env = _ := h
    rw [ev_ite, ev_not, eval_ult h1 (ev_lit 1) hm (by decide), ev_sub h1 (ev_lit 1) (by omega), show 1 + 2 * m - 1 = 2 * m by omega]
    simp
  have := ev_add (ev_shr1 hp (by omega)) (ev_even hp)
  rwa [Nat.add_zero] at this

end

/-! ## The places of `eqr` and of the two sums -/

theorem eqFr4 : ∀ e ∈ eqFr, e.2.length = 4 := by decide

theorem eqT_mem {e : Nat × List (Option Nat)} (he : e ∈ eqFr) {j : Nat} (hj : j < 4) : (fL e.1 j, eqT 0 (e.2.getD j none)) ∈ eqTab 0 := by
  have h4 := eqFr4 e he
  refine List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨(e.2.getD j none, j), ?_, rfl⟩⟩
  refine List.mk_mem_zipIdx_iff_getElem?.2 ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem zA_mem {l c : Nat} (hl : l < 8) (hc : c < 3) (h : Bool) : (locA l c h, ([] : List Term)) ∈ zeroT :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨h, by cases h <;> simp, rfl⟩⟩⟩))

theorem zB_mem {l c : Nat} (hl : l < 8) (hc : c < 3) (h : Bool) : (locB l c h, ([] : List Term)) ∈ zeroT :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨h, by cases h <;> simp, rfl⟩⟩⟩))

theorem zV_mem {r : RegMm} (hr : r ∈ grpV) {j : Nat} (hj : j < 8) : (Loc.vr r j, ([] : List Term)) ∈ zeroT :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)

theorem eqFr_off : ∀ e ∈ eqFr, ∀ j < 4, 8 + e.1 + 8 * j + 8 ≤ 1448 ∧ ∀ l ∈ grpL, 8 + e.1 + 8 * j + 8 ≤ l.1 ∨ l.2 ≤ 8 + e.1 + 8 * j := by decide

theorem loc_ok : (∀ l < 8, ∀ c < 3, ∀ h, frOk 1440 (locA l c h) = true) ∧ ∀ l < 8, ∀ c < 3, ∀ h, frOk 1440 (locB l c h) = true := by decide

theorem eq_ok' : ∀ e ∈ eqFr, ∀ j < 4, frOk 1440 (fL e.1 j) = true := by decide

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {y : Dt} {k kf ka kb kc : Nat} {bs : List (BitVec 64 × Nat)} {ws : List (Nat × BitVec 64)} {st : MachineState}
  {R : MachineState → Prop} {q1 q2 q3 : BitVec 64}

/-- The three blocks. -/
abbrev bs3 (y : Dt) (q1 q2 q3 : BitVec 64) : List (BitVec 64 × Nat) := [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)]

/-- **At the message's computation**: the two blocks of vectors, and what the frees need. -/
structure MgSt (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) (σ : RtState) (q1 q2 q3 : BitVec 64) (ws : List (Nat × BitVec 64)) (st : MachineState) : Prop where
  P : Pt rt S σ0 m0 Q σ (bs3 y q1 q2 q3) 8 ws st.data
  a2 : q2.toNat % 64 = 0
  a3 : q3.toNat % 64 = 0
  rbx : reg st.data .rbx = Q
  r13 : reg st.data .r13 = q2
  rbp : reg st.data .rbp = q3
  r15 : reg st.data .r15 = q1
  r12 : reg st.data .r12 = BitVec.ofNat 64 y.w
  r14 : reg st.data .r14 = BitVec.ofNat 64 y.w
  lo : Vs st.data.dmem q2 y.w (loF y)
  hi : Vs st.data.dmem q3 y.w (hiF y)

/-- **The call that pads `eqr`.** -/
theorem st_eq (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (P : Pt rt S σ0 m0 Q σ (bs3 y q1 q2 q3) 8 (ws1 m0 Q y q1) st.data) (hpc : st.pc = Host.addrOf (k + 249)) (a2 : q2.toNat % 64 = 0)
    (a3 : q3.toNat % 64 = 0) (hbx : reg st.data .rbx = Q) (h13 : reg st.data .r13 = q2) (hbp : reg st.data .rbp = q3) (lo : Vs st.data.dmem q2 y.w (loF y)) (hi : Vs st.data.dmem q3 y.w (hiF y))
    (cont : ∀ st', MgSt rt S σ0 m0 Q y σ q1 q2 q3 (ws2 m0 y) st' → st'.pc = Host.addrOf (k + 267) → EsW st'.data.dmem (fB m0 + 248#64) (eqF y) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have E := X.E
  have hq2 : (q2, 192 * y.w) ∈ bs3 y q1 q2 q3 := by simp
  have hq3 : (q3, 192 * y.w) ∈ bs3 y q1 q2 q3 := by simp
  have i936 : (936, y.EQ) ∈ ws1 m0 Q y q1 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have i184 : (184, BitVec.ofNat 64 y.nE) ∈ ws1 m0 Q y q1 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have i120 : (120, BitVec.ofNat 64 y.w) ∈ ws1 m0 Q y q1 := List.mem_cons_of_mem _ List.mem_cons_self
  have sub2 : ∀ q ∈ ws2 m0 y, q ∈ ws1 m0 Q y q1 := fun q hq ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))))
  refine P.to (sp' := 0) (ws' := ws2 m0 y) E X.hp hpc c249 free_mem (by decide) (fun _ _ ↦ no_bad) (by simp [fnRg]) (by decide) (ok2 (by decide)) sub2 fun s1 env ev P1 D1 hs1 g1 m1 ↦ ?_
  have w48 : fw m0 s1.data 48 = y.EQ := (m1 (48, .load 0 936 8) (by simp)).trans ((ev.load 936 (by omega)).trans (P.wds (936, y.EQ) i936))
  have w56 : fw m0 s1.data 56 = BitVec.ofNat 64 y.nE := (m1 (56, .load 0 184 8) (by simp)).trans ((ev.load 184 (by decide)).trans (P.wds (184, BitVec.ofNat 64 y.nE) i184))
  have w64 : fw m0 s1.data 64 = argA m0 := (m1 (64, .ptr 0 1448) (by simp)).trans ((ev.ptr 1448).trans (argA_eq m0))
  have w72 : fw m0 s1.data 72 = fB m0 + 48#64 := (m1 (72, .ptr 0 48) (by simp)).trans (ev.ptr 48)
  have w80 : fw m0 s1.data 80 = (Kraken.label! messageSmallCVtableLabel).toBitVec := m1 (80, .label messageSmallCVtableLabel) (by simp)
  have eo : RowAt (yc S m0 s1.data) y.EQ y.nE y.eF := P1.yRow E X.hS X.I.eW (fun i hi c hc ↦ (X.I.vE i hi c hc).of_agree fun t ht ↦ by
      have h := X.I.eS (24 * i + 8 * c + t) (by omega)
      exact P1.run.same _ h.1 (fun hs ↦ h.2.1 (ProverAsm.Runtime.BarFix.toRet hs)) h.2.2) fun i hi ↦ (X.I.eS i hi).2.1
  refine row_call X.hf E X.hS P1 (hs1.1.trans (fnL_pc X.hf)) ((g1 (.rdi, .ptr 0 248) (by simp [fnRg])).trans (ev.ptr 248)) ((g1 (.rsi, .ptr 0 64) (by simp [fnRg])).trans (ev.ptr 64)) w64 w72 w80
    X.oH X.I.vH X.I.vC.1 X.I.vC.2 X.I.h4 (eq_clo X.hc (X.hc.label (j := 0) rfl) (P1.yGood E X.hS) rfl (P1.yFr E X.hS (o := 48) (by decide) (by decide) (by decide)) (P1.ySt E X.hS X.oH)
      (P1.wAt E (o := 48) (o' := 0) w48 (by decide)) (P1.wAt E (o := 48) (o' := 8) w56 (by decide)) X.I.nLt X.I.hE eo) (ok2 (by decide)) (fun _ h ↦ h) fun s2 P2 pc2 g2 b2 v2 ↦ ?_
  have bb : ∀ a, InRegions (bs3 y q1 q2 q3) a → s2.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ (b2 a ha).trans (blk_did E P.run D1 (by decide) ha id)
  exact cont s2 { P := P2, a2 := a2, a3 := a3
                  rbx := (g2 .rbx rfl).trans ((D1.regs .rbx (by simp)).trans hbx)
                  r13 := (g2 .r13 rfl).trans ((D1.regs .r13 (by simp)).trans h13)
                  rbp := (g2 .rbp rfl).trans ((D1.regs .rbp (by simp)).trans hbp)
                  r15 := (g2 .r15 rfl).trans ((g1 (.r15, .load 0 8 8) (by simp)).trans ((ev.load 8 (by decide)).trans (P.wds (8, q1) List.mem_cons_self)))
                  r12 := (g2 .r12 rfl).trans ((g1 (.r12, .load 0 120 8) (by simp)).trans ((ev.load 120 (by decide)).trans (P.wds (120, BitVec.ofNat 64 y.w) i120)))
                  r14 := (g2 .r14 rfl).trans ((g1 (.r14, .load 0 120 8) (by simp)).trans ((ev.load 120 (by decide)).trans (P.wds (120, BitVec.ofNat 64 y.w) i120)))
                  lo := vecs_same (P.run.nw hq2) (Nat.le_refl _) (fun a ha ↦ bb a ⟨_, hq2, ha⟩) lo
                  hi := vecs_same (P.run.nw hq3) (Nat.le_refl _) (fun a ha ↦ bb a ⟨_, hq3, ha⟩) hi } (pc2.trans hs1.2) v2

/-- The block that the first scalar reads. -/
def endP (y : Dt) (q2 q3 : BitVec 64) : BitVec 64 := if y.one then q3 else q2

/-- The state from which both sums are zero, over its own memory. -/
structure ZrSt (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) (k i : Nat) (σ : RtState) (q1 q2 q3 : BitVec 64) (x : Cx) (st : MachineState) : Prop extends
    MgSt rt S σ0 m0 Q y σ q1 q2 q3 (ws2 m0 y) st where
  at' : AtS x k i st
  rcx : reg st.data .rcx = endP y q2 q3
  hv : Hi st.data grpV
  eq : EqS x st.data (eqF y)

/-- **The padded `eqr` arranged, and the sums at zero**: to the groups' loop, or past it. -/
theorem st_zero (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (h : MgSt rt S σ0 m0 Q y σ q1 q2 q3 (ws2 m0 y) st) (hpc : st.pc = Host.addrOf (k + 267)) (v : EsW st.data.dmem (fB m0 + 248#64) (eqF y))
    (cont : ∀ st', let x := cx S σ0 m0 Q (bs3 y q1 q2 q3) st'.data.dmem; (0 < y.m → ZrSt rt S σ0 m0 Q y k 337 σ q1 q2 q3 x st' ∧ reg st'.data .rdi = 1#64 ∧ reg st'.data .rsi = 272#64 ∧
        reg st'.data .rdx = BitVec.ofNat 64 (2 ^ 64 - y.m)) → (y.m = 0 → ZrSt rt S σ0 m0 Q y k 578 σ q1 q2 q3 x st') → SumF x st'.data locA (fun _ ↦ ⟨0, 0, 0⟩) → SumF x st'.data locB (fun _ ↦ ⟨0, 0, 0⟩) →
          Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have E := X.E
  have P := h.P
  have h0 := X.w0
  have hw := X.I.hw
  have hg := P.run.good E
  have hq2 : (q2, 192 * y.w) ∈ bs3 y q1 q2 q3 := by simp
  have hq3 : (q3, 192 * y.w) ∈ bs3 y q1 q2 q3 := by simp
  have oA : Obj (cx S σ0 m0 Q (bs3 y q1 q2 q3) st.data.dmem) (argA m0) 16 := X.I.args
  have hr : Rgs (cx S σ0 m0 Q (bs3 y q1 q2 q3) st.data.dmem) (argP L267) ((fB m0, 1448) :: [(argA m0, 16)]) := by
    refine ⟨rfl, by simp [argP], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i
      cases hb
      exact oA
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i
      exact absurd (by simp [argP]) hro
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 2 := (List.getElem?_eq_some_iff.1 hb').1
      omega
  have hwf : ((argP L267).env ((fB m0, 1448) :: [(argA m0, 16)]) st.data).WFRo := hr.wf hg (Kept.refl _)
  have ev := P.ev (k := k) E hr 0
  have hS : PSt (argP L267) ((fB m0, 1448) :: [(argA m0, 16)]) k 267 st.data [] (limbN (eqF y)) (esTab 0 248) st := by
    refine hr.start hg (Kept.refl _) hpc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) fun e he ↦ ?_
    · simp only [argP, List.mem_singleton, forall_eq]
      exact P.rsp
    · simp only [argP, List.mem_singleton, forall_eq]
      show fB m0 + 1456#64 = argA m0 + 8#64
      rw [← argA_eq, BitVec.add_assoc]
      rfl
    · obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 he
      have hl := List.mem_range.1 hl
      have hc' := List.mem_range.1 hc'
      rw [den_nm _ _ hc', Ph.at_mem (n := 1448) (a := fB m0) hwf rfl (by omega), ← (v l hl c' hc').word, BitVec.add_assoc, show (248#64 : BitVec 64) = BitVec.ofNat 64 248 from rfl, ← BitVec.ofNat_add,
        ← Nat.add_assoc]
  let env := (argP L267).envR ((fB m0, 1448) :: [(argA m0, 16)]) st.data k 0
  have r14 : env.regs .r14 = BitVec.ofNat 64 (1 + 2 * y.m) := by rw [← hw]; exact h.r14
  have gs := grpS_ev r14 (by omega)
  have one : oneS.eval env = endP y q2 q3 := by
    have ho : env.mem0.get? (argA m0 + BitVec.ofNat 64 8) = some (if y.one then 1 else 0) := (P.run.stat X.I.args (by decide)).trans X.I.vO
    rw [oneS, ev_ite, ev_not, ev_one (r := 1) (o := 8) (b := argA m0) rfl ho, show (Sym.reg Reg64.rbp).eval env = _ from h.rbp, show (Sym.reg Reg64.r13).eval env = _ from h.r13, endP]
    cases y.one <;> rfl
  have nog : noGrpB.eval env = decide (y.m = 0) := by
    show (grpS.eval env == 0#64) = _
    rw [gs]
    by_cases hm : y.m = 0
    · rw [hm]; rfl
    · rw [ofNat_ne (by omega) (by omega), decide_eq_false hm]
  have hL : ∀ q ∈ (argP L267).lim, q.1 = 0 → q.2 ∈ [(8, 40), (88, 248), (440, 760), (776, 1384)] := by decide
  have hWf : ∀ q ∈ (argP L267).lim, 0 < q.1 → ∀ a n, ((fB m0, 1448) :: [(argA m0, 16)])[q.1]? = some (a, n) → ∀ u : BitVec 64, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → False := fun q hq h0 ↦ by
    have : ∀ q ∈ (argP L267).lim, q.1 = 0 := by decide
    have := this q hq
    omega
  have fin : ∀ {i : Nat} {st' : MachineState}, Did (cx S σ0 m0 Q (bs3 y q1 q2 q3) st.data.dmem) st'.pc [.rax, .rcx, .rdx, .rsi, .rdi] [(8, 40), (88, 248), (440, 760), (776, 1384)] (fun _ ↦ False) st st' →
      st'.pc = Host.addrOf (k + i) → reg st'.data .rsp = (Sym.ptr 0 8).eval env → reg st'.data .rcx = oneS.eval env →
      (∀ e ∈ eqTab 0 ++ zeroT, (argP L267).at ((fB m0, 1448) :: [(argA m0, 16)]) st'.data e.1 = den (limbN (eqF y)) e.2) → ((argP L267).env ((fB m0, 1448) :: [(argA m0, 16)]) st'.data).WFRo →
      ZrSt rt S σ0 m0 Q y k i σ q1 q2 q3 (cx S σ0 m0 Q (bs3 y q1 q2 q3) st'.data.dmem) st' ∧ SumF (cx S σ0 m0 Q (bs3 y q1 q2 q3) st'.data.dmem) st'.data locA (fun _ ↦ ⟨0, 0, 0⟩) ∧
        SumF (cx S σ0 m0 Q (bs3 y q1 q2 q3) st'.data.dmem) st'.data locB (fun _ ↦ ⟨0, 0, 0⟩) := by
    intro i st' D hs hsp hcx h3 hwf'
    have P' := P.did E D (by decide) (fun _ h ↦ h.elim) (hsp.trans (ev.ptr 8)) (ok2 (by decide)) (fun _ h ↦ h)
    have bb : ∀ a, InRegions (bs3 y q1 q2 q3) a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ blk_did E P.run D (by decide) ha id
    have rd : ∀ {l : Loc}, frOk 1440 l = true → (argP L267).at ((fB m0, 1448) :: [(argA m0, 16)]) st'.data l = rdF (cx S σ0 m0 Q (bs3 y q1 q2 q3) st'.data.dmem) st'.data l := fun hl ↦ at_rdF hr hwf' hl
    have sz : ∀ (loc : Nat → Nat → Bool → Loc), (∀ l < 8, ∀ c < 3, ∀ h, frOk 1440 (loc l c h) = true) → (∀ l < 8, ∀ c < 3, ∀ h, (loc l c h, ([] : List Term)) ∈ zeroT) →
        SumF (cx S σ0 m0 Q (bs3 y q1 q2 q3) st'.data.dmem) st'.data loc (fun _ ↦ ⟨0, 0, 0⟩) := fun loc h1 h2 l hl c hc g ↦ by
      rw [← rd (h1 l hl c hc g), h3 _ (List.mem_append_right _ (h2 l hl c hc g)), coef_zero]
      rfl
    refine ⟨{ P := P', a2 := h.a2, a3 := h.a3
              rbx := (D.regs .rbx (by simp)).trans h.rbx
              r13 := (D.regs .r13 (by simp)).trans h.r13
              rbp := (D.regs .rbp (by simp)).trans h.rbp
              r15 := (D.regs .r15 (by simp)).trans h.r15
              r12 := (D.regs .r12 (by simp)).trans h.r12
              r14 := (D.regs .r14 (by simp)).trans h.r14
              lo := vecs_same (P.run.nw hq2) (Nat.le_refl _) (fun a ha ↦ bb a ⟨_, hq2, ha⟩) h.lo
              hi := vecs_same (P.run.nw hq3) (Nat.le_refl _) (fun a ha ↦ bb a ⟨_, hq3, ha⟩) h.hi
              at' := ⟨P'.run.good E, rfl, Kept.refl _, hs, P'.rsp.trans ?_⟩
              rcx := hcx.trans one
              hv := fun r hr j _ hj ↦ h3 _ (List.mem_append_right _ (zV_mem hr hj))
              eq := fun e he j hj ↦ ?_ }, sz _ loc_ok.1 fun l hl c hc g ↦ zA_mem hl hc g, sz _ loc_ok.2 fun l hl c hc g ↦ zB_mem hl hc g⟩
    · show rspOf m0 - 1440#64 + 8#64 = rspOf m0 - 1432#64
      bv_omega
    · rw [← rd (eq_ok' e he j hj), h3 _ (List.mem_append_left _ (eqT_mem he hj))]
      cases e.2.getD j none with
      | none => rfl
      | some i => exact (den_nmT _ _).trans (by rw [Nat.mul_zero, Nat.zero_add]; rfl)
  by_cases hm : y.m = 0
  · refine hS.toS (L := [(8, 40), (88, 248), (440, 760), (776, 1384)]) (W := fun _ ↦ False) X.hp hr hg c267' (fun q hq ↦ ?_) hL hWf fun st' D hs h1 _ h3 hwf' ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show noGrpB.eval env ≠ false
        rw [nog, decide_eq_true hm]
        decide
      · show (isZ (.reg .r14)).eval env ≠ true
        rw [isZ_ev, show (Sym.reg Reg64.r14).eval env = _ from r14, ofNat_ne (by omega) (by omega)]
        decide
    · obtain ⟨a, b, c⟩ := fin D hs (h1 (.rsp, .ptr 0 8) (by simp)) (h1 (.rcx, oneS) (by simp)) h3 hwf'
      exact cont st' (fun h ↦ absurd h (by omega)) (fun _ ↦ a) b c
  · refine hS.toS (L := [(8, 40), (88, 248), (440, 760), (776, 1384)]) (W := fun _ ↦ False) X.hp hr hg c267 (bad1 ?_) hL hWf fun st' D hs h1 _ h3 hwf' ↦ ?_
    · rw [show noGrpB.eval _ = _ from nog, decide_eq_false hm]; rfl
    · obtain ⟨a, b, c⟩ := fin D hs (h1 (.rsp, .ptr 0 8) (by simp)) (h1 (.rcx, oneS) (by simp)) h3 hwf'
      refine cont st' (fun _ ↦ ⟨a, h1 (.rdi, .lit 1) (by simp), h1 (.rsi, .lit 272) (by simp), (h1 (.rdx, .un .neg .W64 grpS) (by simp)).trans ?_⟩) (fun h ↦ absurd h hm) b c
      show UnOp.apply .neg .W64 (grpS.eval env) = _
      rw [gs]
      simp only [UnOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show y.m < 2 ^ 64 by omega)]

/-- **The two sums over the groups**, at the message's stretch. -/
theorem st_sums (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (h : MgSt rt S σ0 m0 Q y σ q1 q2 q3 (ws2 m0 y) st) (hpc : st.pc = Host.addrOf (k + 267)) (v : EsW st.data.dmem (fB m0 + 248#64) (eqF y))
    (cont : ∀ x st', Good x → x = cx S σ0 m0 Q (bs3 y q1 q2 q3) x.m0.dmem → ZrSt rt S σ0 m0 Q y k 578 σ q1 q2 q3 x st' → (∀ a, x.R a → st'.data.dmem.get? a = x.m0.dmem.get? a) → Run rt S σ0 m0 Q σ (bs3 y q1 q2 q3) x.m0 →
      SumF x st'.data locA (accU (endT y.one (loF y) (hiF y)) y.m) → SumF x st'.data locB (accU (slopeT (loF y) (hiF y)) y.m) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have E := X.E
  have h0 := X.w0
  have hw := X.I.hw
  refine st_zero X h hpc v fun s1 pos zer sA sB ↦ ?_
  have run0 : ∀ {d : MachineData}, Run rt S σ0 m0 Q σ (bs3 y q1 q2 q3) d → Run rt S σ0 m0 Q σ (bs3 y q1 q2 q3) { m0 with dmem := d.dmem } := fun r ↦ ⟨⟨r.rt.rtAt, r.rt.own, r.rt.hole, r.rt.threads⟩, r.live, r.kept, r.same, r.new, E.rule.2⟩
  by_cases hm : y.m = 0
  · have z := zer hm
    refine cont _ s1 (z.P.run.good E) rfl z (fun _ _ ↦ rfl) (run0 z.P.run) ?_ ?_
    · rw [hm]; exact sA
    · rw [hm]; exact sB
  obtain ⟨z, di, si, dx⟩ := pos (by omega)
  have P := z.P
  have hq2 : (q2, 192 * y.w) ∈ bs3 y q1 q2 q3 := by simp
  have hq3 : (q3, 192 * y.w) ∈ bs3 y q1 q2 q3 := by simp
  have oL : WObj (cx S σ0 m0 Q (bs3 y q1 q2 q3) s1.data.dmem) q2 (192 * y.w) := P.run.wobj hq2 (by omega)
  have oH : WObj (cx S σ0 m0 Q (bs3 y q1 q2 q3) s1.data.dmem) q3 (192 * y.w) := P.run.wobj hq3 (by omega)
  have ap : Apart q2 (192 * y.w) q3 (192 * y.w) := ProverAsm.Commit.X64.Apart.symm (P.run.apart (b' := (q2, 192 * y.w)) rfl (by simp))
  have G : GrpSt (cx S σ0 m0 Q (bs3 y q1 q2 q3) s1.data.dmem) k y.w y.m 0 y.one q2 q3 (loF y) (hiF y) s1 :=
    ⟨z.at', z.r14, di, si, dx, z.rcx, z.r13, z.rbp, z.hv, sA, sB, z.lo, z.hi⟩
  refine Eventually.of_lift (fun _ _ h ↦ h) <| grp_loop (tr := fun s Q ↦ Eventually (step1 Host.exe) Q s) lift_all X.hp hw oL oH ap (by have := z.a2; omega) (by have := z.a3; omega) (y.m - 1) 0 s1 (by omega) G fun s2 D hv2 sA2 sB2 ↦ .step _ _ ?_ fun _ h ↦ .done _ h
  have bb : ∀ a, InRegions (bs3 y q1 q2 q3) a → s2.data.dmem.get? a = s1.data.dmem.get? a := fun a ha ↦ blk_did E P.run D (by decide) ha id
  refine cont _ s2 (P.run.good E) rfl ?_ (fun a ha ↦ D.read (P.run.good E) (show ∀ q ∈ grpL, q.2 ≤ 1448 by decide) (fun _ h ↦ h.elim) ha) (run0 P.run) sA2 sB2
  exact { P := P.did E D (by decide) (fun _ h ↦ h.elim) ((D.regs .rsp (by simp [grpCh])).trans P.rsp) (ok2 (by decide)) (fun _ h ↦ h), a2 := z.a2, a3 := z.a3
          rbx := (D.regs .rbx (by simp [grpCh])).trans z.rbx
          r13 := (D.regs .r13 (by simp [grpCh])).trans z.r13
          rbp := (D.regs .rbp (by simp [grpCh])).trans z.rbp
          r15 := (D.regs .r15 (by simp [grpCh])).trans z.r15
          r12 := (D.regs .r12 (by simp [grpCh])).trans z.r12
          r14 := (D.regs .r14 (by simp [grpCh])).trans z.r14
          lo := vecs_same (P.run.nw hq2) (Nat.le_refl _) (fun a ha ↦ bb a ⟨_, hq2, ha⟩) z.lo
          hi := vecs_same (P.run.nw hq3) (Nat.le_refl _) (fun a ha ↦ bb a ⟨_, hq3, ha⟩) z.hi
          at' := z.at'.next D (by simp [grpCh])
          rcx := (D.regs .rcx (by simp [grpCh])).trans z.rcx
          hv := hv2
          eq := fun e he j hj ↦ (fw_did E P.run D (fun _ h ↦ h.elim) (eqFr_off e he j hj).1 (eqFr_off e he j hj).2).trans (z.eq e he j hj) }

/-- **The message**, at the frees: its two scalars are at the result. -/
theorem st_msg (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (h : MgSt rt S σ0 m0 Q y σ q1 q2 q3 (ws2 m0 y) st) (hpc : st.pc = Host.addrOf (k + 267)) (v : EsW st.data.dmem (fB m0 + 248#64) (eqF y))
    (cont : ∀ st', Pt rt S σ0 m0 Q σ (bs3 y q1 q2 q3) 8 (svd m0) st'.data → st'.pc = Host.addrOf (k + 1017) → reg st'.data .rbp = q3 → reg st'.data .r13 = q2 → reg st'.data .r15 = q1 →
      reg st'.data .r12 = BitVec.ofNat 64 y.w → (∀ c < 3, WAt st'.data.dmem Q (8 * c) (limb (msgA y) c)) → (∀ c < 3, WAt st'.data.dmem Q (24 + 8 * c) (limb (msgB y) c)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have E := X.E
  have h0 := X.w0
  refine st_sums X h hpc v fun x s1 hg hx z hR r0 sA sB ↦ ?_
  have P := z.P
  have hqE : (endP y q2 q3, 192 * y.w) ∈ bs3 y q1 q2 q3 := by unfold endP; cases y.one <;> simp
  have hqa : (endP y q2 q3).toNat % 64 = 0 := by unfold endP; cases y.one <;> [exact z.a2; exact z.a3]
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  have oE : WObj x (endP y q2 q3) 192 := by
    have : WObj x (off (endP y q2 q3) 0) 192 := (show WObj x (endP y q2 q3) (192 * y.w) from hx ▸ P.run.wobj hqE (by omega)).part (by decide) (by omega)
    rwa [o0] at this
  have oQ : WObj x Q 48 := hx ▸ (⟨E.wrap, by decide, fun i hi ↦ .inl (ProverAsm.Runtime.inRange_add hi)⟩ : WObj (cx S σ0 m0 Q (bs3 y q1 q2 q3) x.m0.dmem) Q 48)
  have oF : Obj x y.F 96 := hx ▸ (show Obj (cx S σ0 m0 Q (bs3 y q1 q2 q3) x.m0.dmem) y.F 96 from X.I.fm)
  have tb : TblAt smallTbl x := by
    have t := X.I.tb
    refine ⟨hx ▸ (show Obj (cx S σ0 m0 Q (bs3 y q1 q2 q3) x.m0.dmem) _ 32 from t.obj), t.al, fun i hi ↦ ?_⟩
    have hl : i < 32 := by
      have : (Statement.Bus.reduceNibbles ++ Statement.Bus.reduceNibbles).length = 32 := by decide
      omega
    exact (r0.stat t.obj hl).trans (t.bytes i hi)
  have ap : Apart (endP y q2 q3) 192 Q 48 := by
    refine apart_of_disj oE.1 oQ.1 (by decide) (by decide) fun a ha hq ↦ ?_
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
    exact P.run.new _ ⟨_, hqE, ProverAsm.Runtime.inRange_add (by omega)⟩ (E.res _ hq).1
  have v0 : VecW s1.data.dmem (endP y q2 q3) ((if y.one then hiF y else loF y) 0) := by
    have h1 := z.lo 0 h0.1
    have h2 := z.hi 0 h0.1
    rw [Nat.mul_zero, o0] at h1 h2
    unfold endP
    cases y.one <;> [exact h1; exact h2]
  have hk : ∀ c < 3, WAt s1.data.dmem (off y.F 72) (8 * c) (limb y.kc c) := fun c hc ↦ WAt.off.2 (P.run.statW X.I.fm (by omega) (WAt.off.1 (X.I.vK c hc)))
  have hF : rdF x s1.data (fL 760 0) = y.F := by
    rw [hx]
    exact P.wds (768, y.F) List.mem_cons_self
  refine tail_step lift_all X.hp z.at' tb hR oE (by omega) z.rcx oF hF oQ z.rbx ap v0 z.eq hk sA sB z.hv fun s2 D vA vB ↦ ?_
  have D' : Did (cx S σ0 m0 Q (bs3 y q1 q2 q3) x.m0.dmem) (Host.addrOf (k + 1017)) tailCh tailL (InRange Q 48) s1 s2 := hx ▸ D
  exact cont s2 (P.did E D' (by decide) (fun _ h ↦ .inl h) ((D.regs .rsp (by simp [tailCh])).trans P.rsp) (show offsOk tailL [1392, 1400, 1408, 1416, 1424, 1432] = true by decide) fun _ h ↦ List.mem_cons_of_mem _ h) D.pc
    ((D.regs .rbp (by simp [tailCh])).trans z.rbp) ((D.regs .r13 (by simp [tailCh])).trans z.r13) ((D.regs .r15 (by simp [tailCh])).trans z.r15) ((D.regs .r12 (by simp [tailCh])).trans z.r12) vA vB

end

end

end ProverAsm.Bus.X64.Table.Small
