module

public import ProverAsm.Bus.X64.Table.Jobs.FrontSlot
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1
public meta import ProverAsm.Bus.X64.Table.Jobs.Front
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: one turn of the worker's loop

The accumulators are loaded from the slot (`load_slot`); a task is folded and its terms are added to them, in the frame and in the slot (`task_turn`); after the last task
the code returns (`leave_step`). `TaskSt` is the machine between two tasks.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- **Between two tasks**: the next is `t`, the accumulators are in the frame too. After the last the code is at its end. -/
structure TaskSt [Host] (x : Cx) (k : Nat) (h : Hd) (t stop : Nat) (uA uB : Nat → F192Unreduced) (W : BitVec 64 → Prop) (st : MachineState) : Prop
    extends SlotSt x k h (if t = stop then 1329 else 95) t stop uA uB W st where
  mrc : FW x st.data 208 h.mrc
  sA : SumF x st.data accA uA
  sB : SumF x st.data accB uB

/-- The frame words of the whole run are off `L`. -/
def keepsL (L : List (Nat × Nat)) : Bool := offL L 24 && savedO.all (fun q ↦ offL L q.2) && offL L 2080

end

sym_walk w1329 := run code (jumpTable code) [0] 1329 (cp.S [])

theorem w1329_regs : (∀ q ∈ savedO, w1329.S0.reg q.1 = some (.load 0 q.2 8)) ∧ w1329.S0.reg .rsp = some (.ptr 0 2088) ∧ writesWithin w1329.S0 [] = true := by decide +kernel

public section

theorem ProdW.agree {d d' : DataMem} {a : BitVec 64} {u : Nat → F192Unreduced} (h : ProdW d a u) (hd : ∀ i < 384, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : ProdW d' a u :=
  fun l hl c hc g ↦ (h l hl c hc g).of_agree fun t ht ↦ hd _ (by have := prodO_le l hl c hc g; omega)

theorem acc_ok : (∀ l < 8, ∀ c < 3, ∀ g, frOk 2080 (accA l c g) = true) ∧ (∀ l < 8, ∀ c < 3, ∀ g, frOk 2080 (accB l c g) = true) := by decide +kernel

/-- Two numbers compared as words. -/
theorem ev_eq [Kraken.Labels] {env : Env} {s t : Sym} {a b : Nat} (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 s t).eval env = decide (a = b) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hs, ht]
  by_cases h : a = b
  · subst h
    simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    rw [decide_eq_false h]
    simpa using this

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {h : Hd} {W : BitVec 64 → Prop} {uA uB : Nat → F192Unreduced}

omit [Host] in
theorem Saves.did {st' : MachineState} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} (s : Saves x st.data) (hD : Did x pc ch L W st st') (hg : Good x) (hf : x.fsz = 2080)
    (hW : ∀ a, W a → x.O a) (hL : keepsL L = true) : Saves x st'.data := by
  unfold keepsL at hL
  simp only [Bool.and_eq_true] at hL
  exact ⟨fun q hq ↦ (rdF_did hD hg hW (List.all_eq_true.1 hL.1.2 q hq) (by rw [hf]; exact (show ∀ q ∈ savedO, q.2 + 8 ≤ 2080 + 8 by decide) q hq)).trans (s.regs q hq),
    (rdF_did hD hg hW hL.2 (by rw [hf])).trans s.ret⟩

omit [Host] in
/-- What a stretch writes, in the run's terms. -/
theorem Did.outer {st' : MachineState} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {V : BitVec 64 → Prop} (hD : Did x pc ch L V st st') (hg : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz)
    {d : DataMem} {U : BitVec 64 → Prop} (hs : SameOutside d st.data.dmem U) (hU : ∀ a, scratch x.m0 x.S a → U a) (hV : ∀ a, V a → U a) : SameOutside d st'.data.dmem U := fun a ha ↦
  (hD.same a fun hn ↦ hn.elim (fun h ↦ ha (hV a h)) fun ⟨q, hq, hn⟩ ↦ ha (hU a ((hg.scr a).2 (by have := hg.rsp; have := hg.room; have := hL q hq; unfold FrR at hn; omega)))).trans (hs a ha)

/-- **The accumulators are loaded.** -/
theorem load_slot (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (oS : WObj x h.sl 800) (aS : h.sl.toNat % 32 = 0) {start stop : Nat} (hlt : start < stop) (h64 : stop < 2 ^ 64)
    (A : SlotSt x k h 36 start stop uA uB W st) {R : MachineState → Prop} (cont : ∀ st', TaskSt x k h start stop uA uB W st' → (∀ a, x.O a → st'.data.dmem.get? a = st.data.dmem.get? a) → Kept st.data.dmem st'.data.dmem → Eventually tr R st') :
    Eventually tr R st := by
  have hg := A.at'.good
  have hf := A.at'.fsz
  have hr : Rgs x lp (bs1 x h.sl 800) := A.at'.rgs1 (b := false) rfl (fun h ↦ by cases h) (fun _ ↦ oS)
  have hwf := hr.wf hg A.at'.kept
  have s0 : PSt lp (bs1 x h.sl 800) k 36 st.data [] (fun _ ↦ 0) [] st := hr.start hg A.at'.kept A.at'.pc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) (by
      simp only [lp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.at'.rsp.trans (rsp_ptr x), A.r15.trans (BitVec.add_zero _).symm⟩) (by
      simp only [lp, List.mem_singleton, forall_eq]
      exact align32 rfl aS) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
  have ok : loadOk = true := by
    have := front_ok
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  refine PSt.to (L := [(216, 224), (872, 1384), (1544, 1800)]) (W := fun _ ↦ False) hlift hpl hr hg s0 ok ?_ (by simp [lp]) (by simp [lp]) fun s1 d1 _ m1 ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [show SBool.eval _ _ = _ from ev_not _, eval_ult (env := lp.env (bs1 x h.sl 800) st.data) (s := .reg .r14) A.r14 (fw_eval (o := 16) A.at' hr A.stop' (by decide)) (by omega) h64, decide_eq_true hlt]
    decide
  · have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
    have A1 := A.at'.next d1 (by simp)
    have wf1 := hr.wf hg A1.kept
    have hL : ∀ q ∈ [(216, 224), (872, 1384), (1544, 1800)], q.2 ≤ x.fsz + 8 := by rw [hf]; decide
    have ow : ∀ a, x.O a → s1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ d1.own hg hL ha (fun h ↦ h)
    have w : ∀ (q : Nat) (u : Nat → F192Unreduced) (loc : Nat → Nat → Bool → Loc), ProdW st.data.dmem (off h.sl q) u → q + 384 ≤ 800 → (∀ l < 8, ∀ c < 3, ∀ g, frOk 2080 (loc l c g) = true) →
        (∀ e ∈ slTab loc q, lp.at (bs1 x h.sl 800) s1.data e.1 = e.2.eval (lp.env (bs1 x h.sl 800) st.data)) → SumF x s1.data loc u := fun q u loc hu hq hk ht l hl c hc g ↦ by
      have hm : ((loc l c g), Sym.load 1 (q + prodO l c g) 8) ∈ slTab loc q :=
        List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨g, by cases g <;> simp, rfl⟩⟩⟩
      rw [← at_rdF hr wf1 (by rw [hf]; exact hk l hl c hc g), ht _ hm]
      exact at_of_wAt hwf rfl (hu l hl c hc g) (by have := prodO_le l hl c hc g; omega)
    have pr : ∀ (q : Nat) (u : Nat → F192Unreduced), ProdW st.data.dmem (off h.sl q) u → q + 384 ≤ 800 → ProdW s1.data.dmem (off h.sl q) u := fun q u hu hq ↦ ProdW.agree hu fun i hi ↦ ow _ (by
      have := oS.2.2 (q + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
    refine cont s1 ⟨⟨by rw [ite_eq_right (by omega)]; exact A1, d1.df.trans A.df, (d1.regs _ (by simp)).trans A.r14, (d1.regs _ (by simp)).trans A.r15, (d1.regs _ (by simp)).trans A.rbx, A.saves.did d1 hg hf hF (by decide),
      A.stop'.did d1 hg hF (by decide) (by rw [hf]; decide), pr 32 _ A.pA (by decide), pr 416 _ A.pB (by decide), (ow _ ?_).trans A.tag, fun a ha ↦ (d1.read hg hL hF ha).trans (A.reads a ha),
      Did.outer d1 hg (by rw [hf]; decide) A.same (fun a ha ↦ .inl (.inr ha)) fun _ h ↦ h.elim⟩, ?_, ?_, ?_⟩ ow d1.kept
    · have := oS.2.2 0 (by decide)
      rwa [show h.sl + BitVec.ofNat 64 0 = h.sl from BitVec.add_zero _] at this
    · exact ((at_rdF hr wf1 (l := .mem 0 216) (by rw [hf]; decide)).symm.trans (m1 (.mem 0 216, .reg .rbx) (by simp))).trans A.rbx
    · exact w 32 uA accA A.pA (by decide) acc_ok.1 fun e he ↦ m1 e (by simp [he])
    · exact w 416 uB accB A.pB (by decide) acc_ok.2 fun e he ↦ m1 e (by simp [he])

/-- **From a task's end to the next one.** -/
theorem next_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (A : AtF x k 89 st) {t stop : Nat} (hlt : t < stop) (h64 : stop < 2 ^ 64)
    (f16 : FW x st.data 16 (BitVec.ofNat 64 stop)) (f208 : FW x st.data 208 h.mrc) (f216 : FW x st.data 216 (BitVec.ofNat 64 t)) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if t + 1 = stop then 1329 else 95)) [.rbx, .r14] [] (fun _ ↦ False) st st' → reg st'.data .rbx = h.mrc → reg st'.data .r14 = BitVec.ofNat 64 (t + 1) → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨hr, s0⟩ := A.ctl (vl := []) fun _ hm ↦ by cases hm
  have ok : nextOk = true := by
    have := front_ok
    simp only [Bool.and_eq_true] at this
    exact this.2
  unfold nextOk at ok
  rw [Bool.and_eq_true] at ok
  have e14 : (Sym.bin .add .W64 (.load 0 224 8) (.lit 1)).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = BitVec.ofNat 64 (t + 1) := ev_add (fw_eval (o := 216) A hr f216 (by decide)) (ev_lit 1)
  have cz : nextB.eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = decide (t + 1 = stop) := ev_eq e14 (fw_eval (o := 16) A hr f16 (by decide)) (by omega) h64
  have hlim : ∀ q ∈ cp.lim, q.1 = 0 ∧ False := by decide
  have fin : ∀ s1 j, (j = if t + 1 = stop then 1329 else 95) → Did x (Host.addrOf (k + j)) [.rbx, .r14] [] (fun _ ↦ False) st s1 →
      (∀ q ∈ [(Reg64.rbx, Sym.load 0 216 8), (.r14, .bin .add .W64 (.load 0 224 8) (.lit 1))], reg s1.data q.1 = q.2.eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data)) → Eventually tr R s1 := by
    rintro s1 _ rfl d1 r1
    exact cont s1 d1 ((r1 (.rbx, .load 0 216 8) (by simp)).trans (fw_eval (o := 208) A hr f208 (by decide))) ((r1 (.r14, .bin .add .W64 (.load 0 224 8) (.lit 1)) (by simp)).trans e14)
  by_cases he : t + 1 = stop
  · refine PSt.to (L := []) (W := fun _ ↦ False) hlift hpl hr A.good s0 ok.2 ?_ (fun q hq _ ↦ (hlim q hq).2.elim) (fun q hq _ ↦ (hlim q hq).2.elim) fun s1 d1 r1 _ ↦ fin s1 1329 (by rw [ite_eq_left he]) d1 r1
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [show SBool.eval _ _ = _ from cz, decide_eq_true he]
    decide
  · refine PSt.to (L := []) (W := fun _ ↦ False) hlift hpl hr A.good s0 ok.1 ?_ (fun q hq _ ↦ (hlim q hq).2.elim) (fun q hq _ ↦ (hlim q hq).2.elim) fun s1 d1 r1 _ ↦ fin s1 95 (by rw [ite_eq_right he]) d1 r1
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [show SBool.eval _ _ = _ from cz, decide_eq_false he]
    decide

/-- **One task.** -/
theorem task_turn (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (H : HdMem x h) {t stop : Nat} (ht : 32 * t < h.blocks) (hb : h.blocks < 2 ^ 63) (hlt : t < stop) (h64 : stop < 2 ^ 64)
    (A : TaskSt x k h t stop uA uB W st) {fa fb ga gb : Nat → Nat → F192} {fr : Nat → F192} {fq : Nat → Nat → F192} (M : TkMem x (h.tk t) ga gb fr fq) (hsl : (h.tk t).sl = h.sl)
    (va : Vs st.data.dmem (h.tk t).lo ((h.tk t).nb * (h.tk t).w) fa) (vb : Vs st.data.dmem (h.tk t).hi ((h.tk t).nb * (h.tk t).w) fb) (n0 : 0 < (h.tk t).nb) {R : MachineState → Prop}
    (cont : ∀ st', TaskSt x k h (t + 1) stop (accF uA ((h.tk t).tA fa fb ga gb fr fq) (h.tk t).nb) (accF uB ((h.tk t).tB fa fb ga gb fr fq) (h.tk t).nb)
        (fun a ↦ W a ∨ InRange (h.tk t).lo (192 * ((h.tk t).nb * (h.tk t).w)) a ∨ InRange (h.tk t).hi (192 * ((h.tk t).nb * (h.tk t).w)) a) st' →
      Kept st.data.dmem st'.data.dmem → SameOutside st.data.dmem st'.data.dmem (fun a ↦ (h.tk t).WT a ∨ scratch x.m0 x.S a) →
      Vs st'.data.dmem (h.tk t).lo ((h.tk t).nb * (h.tk t).w) (fun v ↦ foldE (fa v) (ga v) fr) → Vs st'.data.dmem (h.tk t).hi ((h.tk t).nb * (h.tk t).w) (fun v ↦ foldE (fb v) (gb v) fr) → Eventually tr R st') : Eventually tr R st := by
  have A0 := A.at'
  rw [ite_eq_right (show ¬ t = stop by omega)] at A0
  have hg := A0.good
  have hf := A0.fsz
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have l1 : ∀ q ∈ hdL, q.2 ≤ x.fsz + 8 := by rw [hf]; decide
  have l2 : ∀ q ∈ blkL, q.2 ≤ x.fsz + 8 := by rw [hf]; decide
  have oT : ∀ a, (h.tk t).WT a → x.O a := fun a ha ↦ by
    rcases ha with ha | ha | ha
    · exact obj_in M.oLo ha
    · exact obj_in M.oHi ha
    · exact obj_in M.oS (in_sub (o := 32) M.oS.1 (by decide) (by decide) ha)
  refine head_task hlift hpl H A0 ht hb A.rbx A.r14 A.reads fun s1 d1 rs r8 r9 r10 r13 f216 fw ↦ ?_
  have A1 := A0.next d1 (nin rfl)
  have ow : ∀ a, x.O a → s1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ d1.own hg l1 ha (fun h ↦ h)
  have pr : ∀ (q : Nat) (u : Nat → F192Unreduced), ProdW st.data.dmem (off h.sl q) u → q + 384 ≤ 800 → ProdW s1.data.dmem (off (h.tk t).sl q) u := fun q u hu hq ↦ by
    rw [hsl]
    exact ProdW.agree hu fun i hi ↦ ow _ (by
      have := M.oS.2.2 (q + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hsl] at this)
  have vs1 : ∀ {a : BitVec 64} {n : Nat} {f : Nat → Nat → F192}, WObj x a (192 * n) → Vs st.data.dmem a n f → Vs s1.data.dmem a n f := fun {a n f} oA hv v hv' ↦ VecW.of_agree (hv v hv') fun i hi ↦ ow _ (by
      have := oA.2.2 (192 * v + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  have z : ∀ a : BitVec 64, off (off a (192 * (0 * (h.tk t).w))) 544 = off a 544 := fun a ↦ by rw [Nat.zero_mul]; congr 1; exact BitVec.add_zero a
  have B : BlkSt x k 835 (h.tk t) fa fb ga gb fr 0 uA uB s1 := by
    refine ⟨A1, rs, r9, (d1.regs .r15 (nin rfl)).trans (A.r15.trans hsl.symm), r8, r10.trans (z _).symm, r13.trans (z _).symm, fw, fun a ha ↦ (d1.read hg l1 hF ha).trans (A.reads a ha), ?_, ?_, ?_, ?_, pr 32 _ A.pA (by decide), pr 416 _ A.pB (by decide)⟩
    · simp only [Nat.zero_mul, Nat.not_lt_zero, ite_false]
      exact vs1 M.oLo va
    · simp only [Nat.zero_mul, Nat.not_lt_zero, ite_false]
      exact vs1 M.oHi vb
    · exact A.sA.did d1 hg hF (by rw [hf]; decide +kernel)
    · exact A.sB.did d1 hg hF (by rw [hf]; decide +kernel)
  refine block_loop hlift hpl M ((h.tk t).nb - 1) 0 s1 (by omega) B fun s2 d2 B2 ↦ ?_
  have A2 := B2.at'
  refine next_step (h := h) hlift hpl A2 hlt h64 ((A.stop'.did d1 hg hF (by decide) (by rw [hf]; decide)).did d2 hg oT (by decide) (by rw [hf]; decide))
    ((A.mrc.did d1 hg hF (by decide) (by rw [hf]; decide)).did d2 hg oT (by decide) (by rw [hf]; decide)) (f216.did d2 hg oT (by decide) (by rw [hf]; decide)) fun s3 d3 rb r14 ↦ ?_
  have ow3 : ∀ a, x.O a → s3.data.dmem.get? a = s2.data.dmem.get? a := fun a ha ↦ d3.own hg (by simp) ha (fun h ↦ h)
  have pr3 : ∀ (q : Nat) (u : Nat → F192Unreduced), ProdW s2.data.dmem (off (h.tk t).sl q) u → q + 384 ≤ 800 → ProdW s3.data.dmem (off h.sl q) u := fun q u hu hq ↦ by
    rw [← hsl]
    exact ProdW.agree hu fun i hi ↦ ow3 _ (by
      have := M.oS.2.2 (q + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  have vs3 : ∀ {a : BitVec 64} {n : Nat} {f g : Nat → Nat → F192}, WObj x a (192 * n) → Vs s2.data.dmem a n f → (∀ v < n, f v = g v) → Vs s3.data.dmem a n g := fun {a n f g} oA hv he v hv' ↦ by
    rw [← he v hv']
    exact VecW.of_agree (hv v hv') fun i hi ↦ ow3 _ (by
      have := oA.2.2 (192 * v + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  have slNot : ¬ (h.tk t).WT h.sl := by
    have nS := M.oS.1
    have e32 : (off (h.tk t).sl 32).toNat = (h.tk t).sl.toNat + 32 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off nS (by decide)
    rw [← hsl]
    unfold NoWrap at nS
    rintro (ha | ha | ha)
    · have := (Sym.inRange_iff M.oLo.1).1 ha
      have := M.apL
      unfold Apart at this
      omega
    · have := (Sym.inRange_iff M.oHi.1).1 ha
      have := M.apH
      unfold Apart at this
      omega
    · have := (Sym.inRange_iff (by omega)).1 ha
      omega
  have oSl : x.O h.sl := by
    have := M.oS.2.2 0 (by decide)
    rwa [show (h.tk t).sl + BitVec.ofNat 64 0 = h.sl by rw [hsl]; exact BitVec.add_zero _] at this
  have U : ∀ a, (h.tk t).WT a → (InRange h.sl 800 a ∨ scratch x.m0 x.S a) ∨ W a ∨ InRange (h.tk t).lo (192 * ((h.tk t).nb * (h.tk t).w)) a ∨ InRange (h.tk t).hi (192 * ((h.tk t).nb * (h.tk t).w)) a := fun a ha ↦ by
    rcases ha with ha | ha | ha
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
    · exact .inl (.inl (by rw [← hsl]; exact in_sub (o := 32) M.oS.1 (by decide) (by decide) ha))
  have l0 : ∀ q ∈ ([] : List (Nat × Nat)), q.2 ≤ x.fsz + 8 := by simp
  have l0' : ∀ q ∈ ([] : List (Nat × Nat)), q.2 ≤ x.fsz := by simp
  have l1' : ∀ q ∈ hdL, q.2 ≤ x.fsz := by rw [hf]; decide
  have l2' : ∀ q ∈ blkL, q.2 ≤ x.fsz := by rw [hf]; decide
  refine cont s3 ⟨⟨A2.next d3 (by simp), (d3.df.trans d2.df).trans (d1.df.trans A.df), r14, ?_, rb, ((A.saves.did d1 hg hf hF (by decide)).did d2 hg hf oT (by decide)).did d3 hg hf hF (by decide),
      ((A.stop'.did d1 hg hF (by decide) (by rw [hf]; decide)).did d2 hg oT (by decide) (by rw [hf]; decide)).did d3 hg hF (by decide) (by rw [hf]; decide), pr3 32 _ B2.pA (by decide), pr3 416 _ B2.pB (by decide), ?_,
      fun a ha ↦ (d3.read hg l0 hF ha).trans (B2.reads a ha), ?_⟩, ((A.mrc.did d1 hg hF (by decide) (by rw [hf]; decide)).did d2 hg oT (by decide) (by rw [hf]; decide)).did d3 hg hF (by decide) (by rw [hf]; decide),
      B2.sA.did d3 hg hF (by rw [hf]; decide +kernel), B2.sB.did d3 hg hF (by rw [hf]; decide +kernel)⟩ ((d1.kept.trans d2.kept).trans d3.kept) ?_ ?_ ?_
  · exact (d3.regs _ (by simp)).trans (B2.r15.trans hsl)
  · exact (ow3 _ oSl).trans ((d2.own hg l2 oSl slNot).trans ((ow _ oSl).trans A.tag))
  · have s0 : SameOutside x.m0.dmem st.data.dmem fun a ↦ (InRange h.sl 800 a ∨ scratch x.m0 x.S a) ∨ W a ∨ InRange (h.tk t).lo (192 * ((h.tk t).nb * (h.tk t).w)) a ∨ InRange (h.tk t).hi (192 * ((h.tk t).nb * (h.tk t).w)) a :=
      A.same.mono fun a ha ↦ ha.imp_right .inl
    have u0 : ∀ a, scratch x.m0 x.S a → (InRange h.sl 800 a ∨ scratch x.m0 x.S a) ∨ W a ∨ InRange (h.tk t).lo (192 * ((h.tk t).nb * (h.tk t).w)) a ∨ InRange (h.tk t).hi (192 * ((h.tk t).nb * (h.tk t).w)) a := fun a ha ↦ .inl (.inr ha)
    exact Did.outer d3 hg l0' (Did.outer d2 hg l2' (Did.outer d1 hg l1' s0 u0 fun _ h ↦ h.elim) u0 U) u0 fun _ h ↦ h.elim
  · have u0 : ∀ a, scratch x.m0 x.S a → (h.tk t).WT a ∨ scratch x.m0 x.S a := fun a ha ↦ .inr ha
    exact Did.outer d3 hg l0' (Did.outer d2 hg l2' (Did.outer d1 hg l1' (SameOutside.refl _ _) u0 fun _ h ↦ h.elim) u0 fun a ha ↦ .inl ha) u0 fun _ h ↦ h.elim
  · exact vs3 M.oLo B2.vA fun v hv ↦ ite_eq_left hv
  · exact vs3 M.oHi B2.vB fun v hv ↦ ite_eq_left hv

/-- **The return.** -/
theorem leave_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {stop : Nat} (A : TaskSt x k h stop stop uA uB W st) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf x.m0 → rspOf st'.data = rspOf x.m0 + 8#64 → (∀ r, calleeSaved r = true → reg st'.data r = reg x.m0 r) → st'.data.df = false → (∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) →
      Eventually tr R st') : Eventually tr R st := by
  have A0 := A.at'
  rw [ite_eq_left rfl] at A0
  obtain ⟨hr, s0⟩ := A0.ctl (vl := []) fun _ hm ↦ by cases hm
  have hg := A0.good
  have hwf := hr.wf hg A0.kept
  have rd : ∀ o, o + 8 ≤ 2088 → (Sym.load 0 o 8).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = rdF x st.data (.mem 0 o) := fun o ho ↦
    at_rdF hr hwf (l := .mem 0 o) (by simp [frOk, A0.fsz]; omega)
  refine s0.walk hlift hpl (hr.inB hg) w1329 ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hp⟩ ↦ ?_, trivial⟩
  refine cont s1 (hp.trans ?_) ((hm.regs .rsp _ w1329_regs.2.1).trans ?_) (fun r hr' ↦ ?_) (hm.df.trans A.df) fun a ↦ hm.sameOutside_within s0.wf (lim := []) w1329_regs.2.2 a (by rintro ⟨q, hq, -⟩; cases hq)
  · rw [retOf_eq_word]
    exact congrArg Int64.ofBitVec ((rd 2080 (by decide)).trans A.saves.ret)
  · show rspOf x.m0 - 2080#64 + 2088#64 = _
    bv_omega
  · have hq : ∃ q ∈ savedO, q.1 = r := by
      have := calleeSaved_mem hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [savedO]
    obtain ⟨q, hq, rfl⟩ := hq
    exact (hm.regs _ _ (w1329_regs.1 q hq)).trans ((rd q.2 ((show ∀ q ∈ savedO, q.2 + 8 ≤ 2088 by decide) q hq)).trans (A.saves.regs q hq))

end

end ProverAsm.Bus.X64.Table.Fold
