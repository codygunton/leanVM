module

public import ProverAsm.Bus.X64.Table.Jobs.Front
public meta import ProverAsm.Bus.X64.Table.Jobs.Front
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: the worker's slot

From the thread's number to the slot (`find_slot`), its zeros (`zero_slot`), both in one (`front_slot`), and the accumulators' way into the frame (`load_slot`).
`SlotSt` is the machine with its slot, before the first task and after every one.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (MemsetR)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- **The machine with its slot**: the next task, the addresses of the slot and the closure, the caller's registers, the accumulators `uA` and `uB` in the slot. Since the
claim's entry it wrote its stack, the slot and `W`. -/
structure SlotSt [Host] (x : Cx) (k : Nat) (h : Hd) (i start stop : Nat) (uA uB : Nat → F192Unreduced) (W : BitVec 64 → Prop) (st : MachineState) : Prop where
  at' : AtF x k i st
  df : st.data.df = false
  r14 : reg st.data .r14 = BitVec.ofNat 64 start
  r15 : reg st.data .r15 = h.sl
  rbx : reg st.data .rbx = h.mrc
  saves : Saves x st.data
  stop' : FW x st.data 16 (BitVec.ofNat 64 stop)
  pA : ProdW st.data.dmem (off h.sl 32) uA
  pB : ProdW st.data.dmem (off h.sl 416) uB
  tag : st.data.dmem.get? h.sl = some 1
  reads : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a
  same : SameOutside x.m0.dmem st.data.dmem fun a ↦ (InRange h.sl 800 a ∨ scratch x.m0 x.S a) ∨ W a

/-- The caller's registers that a call may change. -/
def callerCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

end

sym_walk w30 := run code (jumpTable code) [36] 30 (zp.S [])
sym_walk w35 := run code (jumpTable code) [36] 35 (cp.S [])

public section

theorem prodO_le : ∀ l < 8, ∀ c < 3, ∀ g, prodO l c g + 8 ≤ 384 := by decide
theorem callee_of {r : Reg64} (h : r ∉ callerCh) (hr : r ≠ .rsp) : calleeSaved r = true := by
  cases r <;> first | rfl | exact absurd rfl hr | exact absurd (by simp [callerCh]) h

theorem rest_of {r : Reg64} (h : r ∉ callerCh) (hr : r ≠ .rsp) : r = .r15 ∨ r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 := by
  cases r <;> simp [callerCh] at h hr ⊢

/-- A byte of `0` or `1`, tested. -/
theorem ev_tag [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {one : Bool} (hb : env.base r = b) (h : env.mem0.get? b = some (if one then 1 else 0)) :
    (SBool.cmp .eq .W8 (.load r 0 1) (.lit 0)).eval env = !one := by
  have hl := byteOf_load (env := env) (r := r) (off := 0) (n := 1) (t := 0) (by decide) (by decide)
  have hg : env.mem0.get? (env.base r + BitVec.ofNat 64 (0 + 0)) = some (if one then 1 else 0) := by
    rw [hb]
    show env.mem0.get? (b + 0#64) = _
    rw [BitVec.add_zero]
    exact h
  rw [hg, Option.getD_some] at hl
  have hn := congrArg UInt8.toNat hl
  rw [byteOf_mod, UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_mod] at hn
  simp only [SBool.eval, CmpOp.apply, Sym.eval]
  cases one
  · have : low .W8 (env.load r 0 1) = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa [low, Width.bits] using hn
    rw [this]; rfl
  · have : low .W8 (env.load r 0 1) ≠ low .W8 (BitVec.ofNat 64 0) := fun he ↦ by
      have := congrArg BitVec.toNat he
      simp [low, Width.bits] at this hn
      omega
    simpa using this

/-- The frame's bytes, as numbers. -/
theorem frame_at {x : Cx} (hg : Good x) (hf : x.fsz = 2080) {o : Nat} (ho : o < 2088) : (rspOf x.m0 - 2080#64 + BitVec.ofNat 64 o).toNat = (rspOf x.m0).toNat - 2080 + o := by
  have h1 := hg.rsp; have h2 := hg.room
  have e : (rspOf x.m0 - 2080#64).toNat = (rspOf x.m0).toNat - 2080 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e]

/-- The stack is mapped. -/
theorem stk_map {x : Cx} (hg : Good x) {q : BitVec 64} (h : scratchRet x.m0 x.S q) : (x.m0.dmem.get? q).isSome := by
  have := hg.stk.2.2 _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- A word of the frame that two memories have alike. -/
theorem rdF_congr {x : Cx} (hg : Good x) (hf : x.fsz = 2080) {d d' : MachineData} {lo o : Nat} (hlo : lo ≤ o) (ho : o + 8 ≤ 2088)
    (h : ∀ a : BitVec 64, (rspOf x.m0).toNat - 2080 + lo ≤ a.toNat → a.toNat < (rspOf x.m0).toNat + 8 → d'.dmem.get? a = d.dmem.get? a) : rdF x d' (.mem 0 o) = rdF x d (.mem 0 o) := by
  have h1 := hg.rsp; have h2 := hg.room
  show word _ (rspOf x.m0 - BitVec.ofNat 64 x.fsz + _) = word _ (rspOf x.m0 - BitVec.ofNat 64 x.fsz + _)
  rw [hf]
  unfold word
  rw [loadInt_congr fun i hi ↦ ?_]
  have e := frame_at hg hf (o := o + i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by rw [e]; omega) (by rw [e]; omega)

theorem Saves.congr {x : Cx} (hg : Good x) (hf : x.fsz = 2080) {d d' : MachineData} (s : Saves x d)
    (h : ∀ a : BitVec 64, (rspOf x.m0).toNat - 2080 + 8 ≤ a.toNat → a.toNat < (rspOf x.m0).toNat + 8 → d'.dmem.get? a = d.dmem.get? a) : Saves x d' := by
  have hm : ∀ q ∈ savedO, 8 ≤ q.2 ∧ q.2 + 8 ≤ 2088 := by decide
  exact ⟨fun q hq ↦ (rdF_congr hg hf (hm q hq).1 (hm q hq).2 h).trans (s.regs q hq), (rdF_congr hg hf (by decide) (by decide) h).trans s.ret⟩

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {h : Hd} {f : Ft}

/-- **From the thread's number to the slot.** -/
theorem find_slot (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (H : FtMem x h f) (A : AtF x k 14 st) (hax : reg st.data .rax + addrOf workerIdDtpoffLabel = f.num)
    (hbx : reg st.data .rbx = f.view) (h15 : reg st.data .r15 = f.data) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {one : Bool}
    (tg : st.data.dmem.get? h.sl = some (if one then 1 else 0)) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + (if one then 36 else 30))) [.rax, .rbx, .rcx, .rdx, .r15] [] (fun _ ↦ False) st st' → reg st'.data .r15 = h.sl → reg st'.data .rbx = h.mrc → Eventually tr R st') :
    Eventually tr R st := by
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (f.data, 16), (f.view, 24), (off f.run 16, 8), (f.num, 8), (h.sl, 800)]
  have h5 : ∀ i < 6, 0 < i → i ∉ bp.ro → i = 5 := by decide
  have hr : Rgs x bp bs := by
    refine ⟨by rw [A.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    all_goals have hi : i < 6 := (List.getElem?_eq_some_iff.1 hb).1
    · interval_cases i <;> cases hb
      exacts [H.oD, H.oV, H.oR, H.oN, absurd hro (by decide)]
    · obtain rfl := h5 i hi h0 hro
      cases hb
      exact H.oS
    · have hi' : i' < 6 := (List.getElem?_eq_some_iff.1 hb').1
      exact absurd ((h5 i hi h0 hro).trans (h5 i' hi' h0' hro').symm) hne
  have hwf := hr.wf A.good A.kept
  let env := bp.env bs st.data
  have wl := H.wkLt; have tl := H.tLt
  have d8 : (Sym.load 1 8 8).eval env = f.run := rd_load hwf (r := 1) (n := 16) rfl H.oD hR H.d8 (by decide)
  have v0 : (Sym.load 2 0 8).eval env = f.slots := rd_load hwf (r := 2) (n := 24) rfl H.oV hR H.v0 (by decide)
  have v8 : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 1 := rd_load hwf (r := 2) (n := 24) rfl H.oV hR H.v8 (by decide)
  have v16 : (Sym.load 2 16 8).eval env = BitVec.ofNat 64 f.T := rd_load hwf (r := 2) (n := 24) rfl H.oV hR H.v16 (by decide)
  have n0 : (Sym.load 4 0 8).eval env = BitVec.ofNat 64 f.wk := rd_load hwf (r := 4) (n := 8) rfl H.oN hR H.n0 (by decide)
  have r0 : (Sym.load 3 0 8).eval env = h.mrc := rd_load hwf (r := 3) (n := 8) rfl H.oR hR H.r0 (by decide)
  have em := ev_mul n0 v8
  have esl : slS.eval env = h.sl := by
    have e2 := ev_mul em (ev_lit (env := env) 896)
    show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval env) ((Sym.bin .mul .W64 (.bin .mul .W64 (.load 4 0 8) (.load 2 8 8)) (.lit 896)).eval env) = _
    rw [v0, e2, H.sl, show f.wk * 1 * 896 = 896 * f.wk by omega]
    simp only [BinOp.apply, low_W64, ext_W64]
  have esub : subS.eval env = BitVec.ofNat 64 (f.T - f.wk) := (ev_sub v16 em (by omega)).trans (by rw [Nat.mul_one])
  have elft : leftS.eval env = BitVec.ofNat 64 1 := by
    rw [leftS, ev_ite, ev_not, eval_ult esub v8 (by omega) (by decide), show decide (f.T - f.wk < 1) = false from decide_eq_false (by omega)]
    exact v8
  have s0 : PSt bp bs k 14 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start A.good A.kept A.pc ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [bp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_ptr x), h15.trans (BitVec.add_zero _).symm, hbx.trans (BitVec.add_zero _).symm⟩
    · simp only [bp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨d8.trans ?_, ?_, esl.trans (BitVec.add_zero _).symm⟩
      · show f.run = f.run + 16#64 + BitVec.ofInt 64 (-16)
        rw [BitVec.add_assoc]
        exact (BitVec.add_zero _).symm
      · show BinOp.apply .add .W64 (reg st.data .rax) (addrOf workerIdDtpoffLabel) = f.num + 0#64
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hax, BitVec.add_zero]
  have hg : slotOk (if one then 36 else 30) (!one) = true := by
    have := front_ok
    simp only [Bool.and_eq_true] at this
    cases one
    exacts [this.1.1.2, this.1.1.1]
  refine PSt.to (L := []) (W := fun _ ↦ False) hlift hpl hr A.good s0 hg ?_ (by simp [bp]) (by simp [bp]) fun s1 d1 r1 _ ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show SBool.eval _ _ = _ from ev_zero elft (by decide) (by decide)]
      exact Bool.false_ne_true
    · rw [show SBool.eval _ _ = _ from ev_not _, show tagB.eval _ = _ from ev_tag (env := env) (r := 5) (b := h.sl) rfl tg]
      cases one <;> decide
  · exact cont s1 d1 ((r1 (.r15, slS) (by simp)).trans esl) ((r1 (.rbx, .load 3 0 8) (by simp)).trans r0)

/-- **The slot filled with zeros.** -/
theorem zero_slot (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {Sm : Nat} (hms : MemsetR tr x.Rd x.Wr Sm) (hSm : Sm + 2080 ≤ x.S) (H : FtMem x h f) (A : AtF x k 30 st)
    (hdf : st.data.df = false) (h15 : reg st.data .r15 = h.sl) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + 36) → rspOf st'.data = rspOf x.m0 - 2072#64 → (∀ r, r ∉ callerCh → r ≠ .rsp → reg st'.data r = reg st.data r) → st'.data.df = false → Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (fun a ↦ InRange h.sl 800 a ∨ ((rspOf x.m0).toNat - x.S ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - 2072)) →
      ProdW st'.data.dmem (off h.sl 32) zeroU → ProdW st'.data.dmem (off h.sl 416) zeroU → st'.data.dmem.get? h.sl = some 1 → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hf := A.fsz
  have hrs := hg.rsp; have hrm := hg.room
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (gotAddr "memset", 8), (h.sl, 800)]
  have h5 : ∀ i < 3, 0 < i → i ∉ zp.ro → i = 2 := by decide
  have hr : Rgs x zp bs := by
    refine ⟨by rw [A.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    all_goals have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
    · interval_cases i <;> cases hb
      exacts [H.oG, absurd hro (by decide)]
    · obtain rfl := h5 i hi h0 hro
      cases hb
      exact H.oS
    · have hi' : i' < 3 := (List.getElem?_eq_some_iff.1 hb').1
      exact absurd ((h5 i hi h0 hro).trans (h5 i' hi' h0' hro').symm) hne
  have hwf := hr.wf hg A.kept
  have s0 : PSt zp bs k 30 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg A.kept A.pc ⟨rfl, rfl, rfl, trivial⟩ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [zp, List.mem_singleton, forall_eq]
      rfl
    · simp only [zp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_ptr x), h15.trans (BitVec.add_zero _).symm⟩
    · simp only [zp, List.mem_singleton, forall_eq]
      intro i hi
      exact (hR _ (by have := H.oG.2.2 (0 + i) (by omega); exact this)).trans (H.g0 i hi)
  let env : Env := { zp.env bs st.data with ret := (Host.addrOf (k + 35)).toBitVec }
  have hwf' : env.WFRo := ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩
  refine walk_thenR (env := env) (fun s P h ↦ .single (hlift s P h)) hpl w30 hwf' ⟨rfl, trivial⟩ (fun r a n hb i hi ↦ ((hr.inB hg) r a n hb i hi).1) (fun r a n hb hro i hi ↦ ((hr.inB hg) r a n hb i hi).2 hro) A.pc
    (Match.ret s0.m (by decide)) ⟨fun s1 ⟨hm, _, hp1, hp2⟩ ↦ ?_, trivial⟩
  have sp : rspOf s1.data = rspOf x.m0 - 2080#64 := (hm.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have esp : (rspOf s1.data).toNat = (rspOf x.m0).toNat - 2080 := by rw [sp]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  have rdi : reg s1.data .rdi = off h.sl 32 := hm.regs .rdi _ rfl
  have rdx : (reg s1.data .rdx).toNat = 768 := by rw [show reg s1.data .rdx = _ from hm.regs .rdx _ rfl]; rfl
  have rsi : reg s1.data .rsi = 0 := hm.regs .rsi _ rfl
  have k1 : Kept st.data.dmem s1.data.dmem := fun a ha ↦ hm.kept_ro hwf' a ha
  have nS := H.oS.1
  have eS : ∀ i < 800, (h.sl + BitVec.ofNat 64 i).toNat = h.sl.toNat + i := fun i hi ↦ ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold NoWrap at nS; omega)
  have eS32 : (off h.sl 32).toNat = h.sl.toNat + 32 := eS 32 (by decide)
  have inS : ∀ {a : BitVec 64}, InRange h.sl 800 a ↔ h.sl.toNat ≤ a.toNat ∧ a.toNat < h.sl.toNat + 800 := fun {a} ↦ Sym.inRange_iff nS
  have n32 : NoWrap (off h.sl 32) 768 := by unfold NoWrap at nS ⊢; omega
  have in32 : ∀ {a : BitVec 64}, InRange (off h.sl 32) 768 a ↔ h.sl.toNat + 32 ≤ a.toNat ∧ a.toNat < h.sl.toNat + 800 := fun {a} ↦
    (Sym.inRange_iff n32).trans (by omega)
  have sm1 : Sm ≤ (rspOf s1.data).toNat := by omega
  have sc1 : ∀ {a : BitVec 64}, scratchRet s1.data Sm a ↔ (rspOf x.m0).toNat - 2080 - Sm ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - 2072 := fun {a} ↦
    (ProverX64V3Clmul.KeccakGkr.scratchRet_iff sm1 (by omega)).trans (by omega)
  have sc : ∀ {a : BitVec 64}, scratch s1.data Sm a ↔ (rspOf x.m0).toNat - 2080 - Sm ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - 2080 := fun {a} ↦
    (ProverX64V3Clmul.KeccakGkr.scratch_iff sm1).trans (by omega)
  have offStk : ∀ {a : BitVec 64}, InRange h.sl 800 a → ¬ ((rspOf x.m0).toNat - x.S ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat + 8) := fun ha hn ↦
    (hg.owns _ (obj_in H.oS ha)).2 ((hg.scrR _).2 hn)
  have mapS : ∀ n ≤ x.S, ∀ i < n + 8, n ≤ x.S → (rspOf x.m0).toNat - x.S ≤ (rspOf s1.data - BitVec.ofNat 64 Sm + BitVec.ofNat 64 i).toNat → (rspOf s1.data - BitVec.ofNat 64 Sm + BitVec.ofNat 64 i).toNat < (rspOf x.m0).toNat + 8 →
      (s1.data.dmem.get? (rspOf s1.data - BitVec.ofNat 64 Sm + BitVec.ofNat 64 i)).isSome := fun n _ i _ _ h1 h2 ↦
    k1 _ (A.kept _ (stk_map hg ((hg.scrR _).2 ⟨h1, h2⟩)))
  have pre : MemsetPre s1.data := by
    unfold MemsetPre
    simp only []
    rw [rdi, rdx]
    refine ⟨⟨Nat.zero_le _, by omega, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, n32, ?_⟩
    · have e0 : rspOf s1.data - BitVec.ofNat 64 0 + BitVec.ofNat 64 i = rspOf x.m0 - 2080#64 + BitVec.ofNat 64 i := by rw [sp]; congr 1; exact BitVec.sub_zero _
      have e1 := frame_at hg hf (o := i) (by omega)
      rw [e0]
      exact k1 _ (A.kept _ (stk_map hg ((hg.scrR _).2 ⟨by rw [e1]; omega, by rw [e1]; omega⟩)))
    · refine k1 _ (A.kept _ (hg.owns _ (obj_in H.oS (inS.2 ?_))).1)
      have : (off h.sl 32 + BitVec.ofNat 64 i).toNat = h.sl.toNat + 32 + i := by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold NoWrap at n32; omega), eS32]
      omega
    · have a1 := offStk (a := h.sl + BitVec.ofNat 64 32) (inS.2 (by rw [eS 32 (by decide)]; omega))
      unfold Apart
      by_contra hn
      rw [eS32, esp] at hn
      by_cases hc : h.sl.toNat + 32 ≤ (rspOf x.m0).toNat - 2080
      · have := offStk (a := h.sl + BitVec.ofNat 64 ((rspOf x.m0).toNat - 2080 - h.sl.toNat)) (inS.2 (by rw [eS _ (by omega)]; omega))
        rw [eS _ (by omega)] at this
        omega
      · rw [eS 32 (by decide)] at a1
        omega
  have hstk1 : StackOk s1.data Sm := by
    refine ⟨sm1, by omega, fun i hi ↦ ?_⟩
    have e : (rspOf s1.data - BitVec.ofNat 64 Sm + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 2080 - Sm + i := by
      have e1 : (rspOf s1.data - BitVec.ofNat 64 Sm).toNat = (rspOf s1.data).toNat - Sm := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e1]
      omega
    exact mapS Sm (by omega) i hi (by omega) (by omega) (by omega)
  have hcall := hms s1.data ⟨⟨pre, hstk1, ⟨by have := hg.al; omega, hm.df.trans hdf⟩⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  rotate_left
  · have hq' : scratchRet x.m0 x.S q := (hg.scrR q).2 (by have := sc1.1 hq; omega)
    exact ⟨.inr (.inr hq'), .inr hq'⟩
  · rw [rdi, rdx] at hq
    exact .inl (obj_in H.oS (inS.2 (by have := in32.1 hq; omega)))
  have e1 : s1 = ⟨s1.data, Kraken.label! "memset"⟩ := by rw [← show s1.pc = Kraken.label! "memset" from hp1]
  rw [e1]
  refine Eventually.bindR hcall fun s2 ⟨q1, q2, ⟨⟨d, ⟨_, hby, hso, hsv⟩, hsc⟩, hkp⟩, hdf2⟩ ↦ ?_
  have q1 : s2.pc = Host.addrOf (k + 35) := q1.trans hp2
  rw [rdi, rdx] at hso hby
  rw [rsi] at hby
  have sp2 : rspOf s2.data = rspOf x.m0 - 2072#64 := by rw [q2, sp]; exact (rsp_ptr x).symm
  have A2 : AtF x k 35 s2 := ⟨hg, hf, (A.kept.trans k1).trans hkp, q1, sp2⟩
  obtain ⟨hr3, s3⟩ : ∃ hr3 : Rgs x cp [(rspOf x.m0 - 2080#64, 2088)], PSt cp [(rspOf x.m0 - 2080#64, 2088)] k 35 s2.data [] (fun _ ↦ 0) [] s2 := by
    have hr3 : Rgs x cp [(rspOf x.m0 - 2080#64, 2088)] := by
      refine ⟨by rw [hf]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
      all_goals have hi : i < 1 := (List.getElem?_eq_some_iff.1 hb).1
      all_goals omega
    refine ⟨hr3, hr3.start hg A2.kept q1 ⟨rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)⟩
    simp only [cp, List.mem_singleton, forall_eq]
    exact sp2.trans (rsp_ptr x)
  refine s3.walk hlift hpl (hr3.inB hg) w35 ⟨trivial, trivial⟩ ⟨fun s4 ⟨hm4, _, hp4⟩ ↦ ?_, trivial⟩
  have D := leaf_did (ch := []) (L := cp.lim.map (·.2)) (W := fun _ ↦ False) hr3 hg s3 hm4 (by decide) (by decide) (by decide) fun q hq h0 ↦ absurd h0 ((show ∀ q ∈ cp.lim, ¬ 0 < q.1 by decide) q hq)
  have sm4 : ∀ a, s4.data.dmem.get? a = s2.data.dmem.get? a := fun a ↦ hm4.sameOutside_within s3.wf (lim := []) (by decide) a (by rintro ⟨q, hq, -⟩; cases hq)
  have slot : ∀ {a : BitVec 64}, InRange h.sl 800 a → s4.data.dmem.get? a = d.get? a := fun ha ↦ (sm4 _).trans (hsc _ fun hn ↦ offStk ha (by have := sc.1 hn; omega))
  have zer : ∀ i < 768, s4.data.dmem.get? (off h.sl 32 + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    have e : (off h.sl 32 + BitVec.ofNat 64 i).toNat = h.sl.toNat + 32 + i := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold NoWrap at n32; omega), eS32]
    rw [slot (inS.2 (by omega)), hby i (by rw [List.length_replicate]; exact hi), List.getElem_replicate]
    rfl
  have prod : ∀ o, o + 384 ≤ 768 → ProdW s4.data.dmem (off (off h.sl 32) o) zeroU := fun o ho l hl c hc g t ht ↦ by
    have := prodO_le l hl c hc g
    have e : off (off h.sl 32) o + BitVec.ofNat 64 (prodO l c g + t) = off h.sl 32 + BitVec.ofNat 64 (o + (prodO l c g + t)) := by
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rw [e, zer _ (by omega), zeroU_half]
    exact congrArg some (show (0 : UInt8) = Sym.byteOf 0 t by unfold Sym.byteOf; simp)
  refine cont s4 hp4 ((D.regs .rsp (by simp)).trans sp2) (fun r hr hsr ↦ ?_) (D.df.trans hdf2) ((k1.trans hkp).trans D.kept) (fun a ha ↦ ?_) ?_ ?_ ?_
  · refine (D.regs r (by simp)).trans ((hsv.1 r (callee_of hr hsr)).trans ?_)
    rcases rest_of hr hsr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(hm.regs .r15 _ rfl).trans ((BitVec.add_zero _).trans h15.symm), hm.regs .rbx _ rfl, hm.regs .rbp _ rfl, hm.regs .r12 _ rfl, hm.regs .r13 _ rfl, hm.regs .r14 _ rfl]
  · refine (sm4 a).trans ((hsc a fun hn ↦ ha (.inr (by have := sc.1 hn; omega))).trans ((hso a fun hn ↦ ha (.inl (inS.2 (by have := in32.1 hn; omega)))).trans ?_))
    refine hm.sameOutside_within hwf' (lim := zp.lim) (by decide) a ?_
    rintro ⟨q, hq, b, n, hb, h1, h2⟩
    simp only [zp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases hb
      have e := frame_at hg hf (o := 0) (by decide)
      rw [show rspOf x.m0 - 2080#64 + BitVec.ofNat 64 0 = rspOf x.m0 - 2080#64 from BitVec.add_zero _] at e
      dsimp only at h1 h2
      exact ha (.inr (by omega))
    · cases hb
      dsimp only at h1 h2
      exact ha (.inl (inS.2 (by omega)))
  · have := prod 0 (by decide)
    rwa [show off (off h.sl 32) 0 = off h.sl 32 from BitVec.add_zero _] at this
  · have := prod 384 (by decide)
    rwa [show off (off h.sl 32) 384 = off h.sl 416 by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  · rw [slot (inS.2 (by omega)), hso _ fun hn ↦ by have := in32.1 hn; omega]
    have := hm.mem 2 h.sl 800 rfl 0 (by decide)
    rw [show h.sl + BitVec.ofNat 64 0 = h.sl from BitVec.add_zero _] at this
    have e : findWrite 2 0 w30.S0.mem = some (.lit 1, 0) := by decide +kernel
    refine this.trans ?_
    unfold memByte
    rw [e]
    exact congrArg some (show Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide +kernel)

/-- **From the thread's number to the worker's slot, ready.** A worker's first claim finds its tag `0`. -/
theorem front_slot (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {Sm : Nat} (hms : MemsetR tr x.Rd x.Wr Sm) (hSm : Sm + 2080 ≤ x.S) (H : FtMem x h f) (A : AtF x k 14 st)
    (hdf : st.data.df = false) (hax : reg st.data .rax + addrOf workerIdDtpoffLabel = f.num) (hbx : reg st.data .rbx = f.view) (h15 : reg st.data .r15 = f.data) {start stop : Nat}
    (h14 : reg st.data .r14 = BitVec.ofNat 64 start) (hs : Saves x st.data) (hstop : FW x st.data 16 (BitVec.ofNat 64 stop)) (same : SameOutside x.m0.dmem st.data.dmem (scratch x.m0 x.S)) {uA uB : Nat → F192Unreduced}
    (hsl : (x.m0.dmem.get? h.sl = some 1 ∧ ProdW x.m0.dmem (off h.sl 32) uA ∧ ProdW x.m0.dmem (off h.sl 416) uB) ∨ (x.m0.dmem.get? h.sl = some 0 ∧ uA = zeroU ∧ uB = zeroU)) {R : MachineState → Prop}
    (cont : ∀ st', SlotSt x k h 36 start stop uA uB (fun _ ↦ False) st' → (∀ a, x.O a → ¬ InRange h.sl 800 a → st'.data.dmem.get? a = x.m0.dmem.get? a) → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hf := A.fsz
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have l0 : ∀ q ∈ ([] : List (Nat × Nat)), q.2 ≤ x.fsz + 8 := by simp
  have hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ same a fun hs ↦ (hg.reads a ha).2.1 (BarFix.toRet hs)
  have hO : ∀ a, x.O a → st.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ same a fun hs ↦ (hg.owns a ha).2 (BarFix.toRet hs)
  have o0 : x.O h.sl := by
    have := H.oS.2.2 0 (by decide)
    rwa [show h.sl + BitVec.ofNat 64 0 = h.sl from BitVec.add_zero _] at this
  have hp : ∀ {d : DataMem} (q : Nat) (u : Nat → F192Unreduced), (∀ a, x.O a → d.get? a = x.m0.dmem.get? a) → ProdW x.m0.dmem (off h.sl q) u → q + 384 ≤ 800 → ProdW d (off h.sl q) u := fun q u hd hu hq l hl c hc g ↦
    (hu l hl c hc g).of_agree fun t ht ↦ hd _ (by
      have := prodO_le l hl c hc g
      have := H.oS.2.2 (q + (prodO l c g + t)) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  have sa : ∀ {s1 : MachineState} {pc : Int64} {ch : List Reg64}, Did x pc ch [] (fun _ ↦ False) st s1 → ∀ a, s1.data.dmem.get? a = st.data.dmem.get? a := fun D a ↦ D.same a (by rintro (h | ⟨q, hq, -⟩); exacts [h, by cases hq])
  rcases hsl with ⟨tg, pA, pB⟩ | ⟨tg, rfl, rfl⟩
  · refine find_slot (one := true) hlift hpl H A hax hbx h15 hR ((hO _ o0).trans tg) fun s1 d1 r15 rbx ↦ ?_
    have e1 := sa d1
    refine cont s1 ⟨A.next d1 (by simp), d1.df.trans hdf, (d1.regs _ (by simp)).trans h14, r15, rbx, hs.congr hg hf fun a _ _ ↦ e1 a, (rdF_congr hg hf (lo := 8) (by decide) (by decide) fun a _ _ ↦ e1 a).trans hstop,
      hp 32 _ (fun a ha ↦ (e1 a).trans (hO a ha)) pA (by decide), hp 416 _ (fun a ha ↦ (e1 a).trans (hO a ha)) pB (by decide), (e1 _).trans ((hO _ o0).trans tg), fun a ha ↦ (e1 a).trans (hR a ha), fun a ha ↦ (e1 a).trans (same a fun hn ↦ ha (.inl (.inr hn)))⟩
      fun a ha _ ↦ (e1 a).trans (hO a ha)
  · refine find_slot (one := false) hlift hpl H A hax hbx h15 hR ((hO _ o0).trans tg) fun s1 d1 r15 rbx ↦ ?_
    have e1 := sa d1
    refine zero_slot hlift hpl hms hSm H (A.next d1 (by simp)) (d1.df.trans hdf) r15 (fun a ha ↦ (e1 a).trans (hR a ha)) fun s2 hpc hsp hrg hdf2 hk hsm pA pB tg2 ↦ ?_
    have hrs := hg.rsp; have hrm := hg.room
    have fr : ∀ a : BitVec 64, (rspOf x.m0).toNat - 2080 + 8 ≤ a.toNat → a.toNat < (rspOf x.m0).toNat + 8 → s2.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 ↦
      (hsm a fun hn ↦ hn.elim (fun hi ↦ (hg.owns _ (obj_in H.oS hi)).2 ((hg.scrR _).2 (by omega))) fun hi ↦ by omega).trans (e1 a)
    have hsc : ∀ a : BitVec 64, (rspOf x.m0).toNat - x.S ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - 2072 → scratch x.m0 x.S a := fun a ha ↦ (hg.scr a).2 (by omega)
    refine cont s2 ⟨⟨hg, hf, (A.kept.trans d1.kept).trans hk, hpc, hsp⟩, hdf2, (hrg .r14 (by simp [callerCh]) (by simp)).trans ((d1.regs _ (by simp)).trans h14), (hrg .r15 (by simp [callerCh]) (by simp)).trans r15,
      (hrg .rbx (by simp [callerCh]) (by simp)).trans rbx, hs.congr hg hf fr, (rdF_congr hg hf (lo := 8) (by decide) (by decide) fr).trans hstop, pA, pB, tg2,
      fun a ha ↦ (hsm a fun hn ↦ hn.elim (fun hi ↦ (hg.reads a ha).2.2 (obj_in H.oS hi)) fun hi ↦ (hg.reads a ha).2.1 (BarFix.toRet (hsc a hi))).trans ((e1 a).trans (hR a ha)),
      fun a ha ↦ (hsm a fun hn ↦ ha (.inl (hn.imp_right (hsc a)))).trans ((e1 a).trans (same a fun hn ↦ ha (.inl (.inr hn))))⟩
      fun a ha hn ↦ (hsm a fun h ↦ h.elim hn fun hi ↦ (hg.owns a ha).2 (BarFix.toRet (hsc a hi))).trans ((e1 a).trans (hO a ha))

end

end ProverAsm.Bus.X64.Table.Fold
