module

public import ProverX64V3Clmul.Whir.FoldMsg.Job.State
import all ProverX64V3Clmul.Whir.FoldMsg.Job.State
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Checks
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Walks

/-!
# `fold_and_msg_lsb`'s claim closure: the call of the chunks' closure (x86-64)

`task_pre`: what the chunks' closure finds at a call for task `t`; `callT`: **the call**, from a walk's leaf to the cut at its return, with the task's sums named and its chunks made.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Whir.RoundMsg (tasksN taskU)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums sumsByte sumsByte_eq F192sAt accW in_of noWrap_sub noH num_eq byteOf_inj)
open ProverAsm.Statement.Commit.X64 (InRegions)

set_option Elab.async false

public section

/-- The chunks' closure's symbol. -/
@[expose] def taskSym : Label := "_RNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir16fold_and_msg_lsb0B5_"

variable [Host] {E : FoldEnv} {F G : ℕ → F192} {r : F192} {S Sm : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData} {k kt : Nat} {C : X64.Conf}

/-- The arguments of the call for task `t`. -/
@[expose] def argT (E : FoldEnv) (tb : BitVec 64) (c : Claim) (m : MachineData) (t : Nat) : TaskAt :=
  ⟨gJ E tb c m 17 + BitVec.ofNat 64 112, E.env, E.fp, E.bp, 2 * E.half, E.rp, E.fl, E.stream, E.chunk false t, E.chunk true t, E.part t, t⟩

/-- The machine at the call for task `t`. -/
structure AtTask (E : FoldEnv) (F G : ℕ → F192) (r : F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (t : Nat) (d : MachineData) : Prop where
  rdi : reg d .rdi = gJ E tb c m 17 + BitVec.ofNat 64 112
  rsi : reg d .rsi = E.env
  rdx : reg d .rdx = BitVec.ofNat 64 t
  rcx : reg d .rcx = E.chunk false t
  r8 : reg d .r8 = BitVec.ofNat 64 (E.part t)
  r9 : reg d .r9 = E.chunk true t
  rsp : rspOf d = gJ E tb c m 17
  len : WordAt d.dmem (gJ E tb c m 17 + BitVec.ofNat 64 8) 8 (E.part t)
  keep : Keep (cl E F G r S tb c m) d
  kept : Kept m.dmem d.dmem

/-- The callee's stack is the claim's below the frame. -/
theorem below (h : Hyp E F G r S Sm B e tb c m) {d : MachineData} (hr : rspOf d = gJ E tb c m 17) : (gJ E tb c m 17).toNat + 256 = (rspOf m).toNat ∧ S ≤ (rspOf m).toNat ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (∀ q, scratchRet d (S - 256) q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + 8) ∧
    (∀ q, scratch d (S - 256) q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat) ∧ (∀ q, scratchRet d (S - 256) q → scratchRet m S q) ∧
    ∀ o < 264, (gJ E tb c m 17 + BitVec.ofNat 64 o).toNat = (gJ E tb c m 17).toNat + o := by
  have hg := h.good
  have h1 : (gJ E tb c m 17).toNat + 256 = (rspOf m).toNat := hg.fb gJ_fixed
  have h2 : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := hg.rsp
  have h3 : 13672 + 256 ≤ S := h.room
  have h4 : ∀ q, scratchRet d (S - 256) q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + 8 := fun q ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hr]; omega) (by rw [hr]; omega), hr]
    omega
  refine ⟨h1, h2.1, h2.2, h4, fun q ↦ by rw [KeccakGkr.scratch_iff (by rw [hr]; omega), hr]; omega, fun q hq ↦ ?_, fun o ho ↦ KeccakGkr.toNat_add_of_lt (by omega)⟩
  rw [h4] at hq
  exact (hg.scrR q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega)

/-- A task's chunks are the claim's own. -/
theorem own_of {t : Nat} (ht : c.start ≤ t ∧ t < c.stop) {q : BitVec 64} (hq : E.P t q) : (cl E F G r S tb c m).O q :=
  .inr ⟨t, SlotTasks.mem_tasks.2 ht, hq⟩

/-- **What the chunks' closure finds.** -/
theorem task_pre (h : Hyp E F G r S Sm B e tb c m) {t : Nat} (ht : c.start ≤ t ∧ t < c.stop) {d : MachineData} (hd : AtTask E F G r S tb c m t d) :
    TaskPre (argT E tb c m t) F G r (S - 256) d ∧
      (∀ q, (argT E tb c m t).R d q ∨ (argT E tb c m t).O q ∨ scratchRet d (S - 256) q → (cl E F G r S tb c m).Rd q) ∧
      ∀ q, (argT E tb c m t).O q ∨ scratchRet d (S - 256) q → (cl E F G r S tb c m).Wr q := by
  have hg := h.good
  have hi := h.inp
  have hn := h.nums
  have htn := hn.2.2 t ht.2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := below h hd.rsp
  have hr : 13672 + 256 ≤ S := h.room
  have c0 := chunk_num (hi.noWrapO false) htn
  have c1 := chunk_num (hi.noWrapO true) htn
  have fr : ∀ {o n : Nat}, o + n ≤ 264 → 0 < n → ∀ q, InRange (gJ E tb c m 17 + BitVec.ofNat 64 o) n q → (gJ E tb c m 17).toNat + o ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + o + n :=
    fun {o n} ho h0 q hq ↦ by
      have e := b7 o (by omega)
      have := (Sym.inRange_iff (by rw [e]; omega)).1 hq
      omega
  have frS : ∀ q : BitVec 64, (gJ E tb c m 17).toNat ≤ q.toNat → q.toNat < (gJ E tb c m 17).toNat + 264 → scratchRet m S q := fun q h1 h2 ↦
    (hg.scrR q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega)
  have hout : ∀ q, InRange (argT E tb c m t).out 96 q → (gJ E tb c m 17).toNat + 112 ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + 208 := fun q hq ↦ fr (by decide) (by decide) q hq
  have harg : ∀ q, InRange (rspOf d + 8#64) 8 q → (gJ E tb c m 17).toNat + 8 ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + 16 := fun q hq ↦ by
    rw [hd.rsp] at hq
    exact fr (o := 8) (by decide) (by decide) q hq
  have hP : ∀ q, InRange (argT E tb c m t).fc (24 * (argT E tb c m t).n) q ∨ InRange (argT E tb c m t).bc (24 * (argT E tb c m t).n) q → E.P t q := fun q hq ↦
    hq.elim (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, h⟩
  have hPO : ∀ q, E.P t q → (cl E F G r S tb c m).O q := fun q hq ↦ own_of ht hq
  have hmap : ∀ q, scratchRet m S q → (d.dmem.get? q).isSome := fun q hq ↦ hd.kept _ (LocalJob.mapped_at h.ent.stack.2.2 hq)
  have objR : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ E.objs → ∀ q, InRange a n q → (cl E F G r S tb c m).R q := fun hm q hq ↦ .inl ⟨_, hm, hq⟩
  have gotR : ∀ q, InRange (gotAddr "memcpy") 8 q → (cl E F G r S tb c m).R q := fun q hq ↦ .inr (.inr ⟨"memcpy", by decide, by decide, hq⟩)
  have hR : ∀ q, (argT E tb c m t).R d q → (cl E F G r S tb c m).R q ∨ InRange (rspOf d + 8#64) 8 q := fun q hq ↦ by
    unfold TaskAt.R StageAt.Consts at hq
    rcases hq with hq | hq | hq | hq | hq | (hq | hq | hq) | hq | hq
    · exact .inl (objR (a := E.env) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (objR (a := E.rp) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (objR (a := E.fl) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (objR (a := E.fp) (n := 24 * (2 * E.half)) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (objR (a := E.bp) (n := 24 * (2 * E.half)) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (objR (a := addrOf tab4L) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (objR (a := addrOf tab2L) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (objR (a := addrOf dotsOne) (by simp [FoldEnv.objs]) q hq)
    · exact .inl (gotR q hq)
    · exact .inr hq
  have hO : ∀ q, (argT E tb c m t).O q → E.P t q ∨ InRange (argT E tb c m t).out 96 q := fun q hq ↦ hq.elim (fun h ↦ .inl (hP q (.inl h))) fun hq ↦ hq.elim (fun h ↦ .inl (hP q (.inr h))) .inr
  have arr : ∀ {a : BitVec 64} {f : ℕ → F192}, (a, 24 * (2 * E.half)) ∈ E.objs → F192sAt e a (2 * E.half) f → F192sAt d.dmem a (2 * E.half) f := fun hm hf j hj i hi' ↦
    (h.rd hd.keep ⟨_, hm, in_of (hi.noWrap _ hm) (by show 24 * j + i < _; omega)⟩).trans (hf j hj i hi')
  have w0 : ∀ {a : BitVec 64} {n v : Nat}, (a, n) ∈ E.objs → 8 ≤ n → WordAt e a 8 v → WordAt d.dmem a 8 v := fun {a n v} hm hn hw ↦ by
    have := h.word hd.keep 0 hm (by omega) (v := v) (by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]; exact hw)
    rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
  have oe : (E.env, 48) ∈ E.objs := by simp [FoldEnv.objs]
  have gt := h.ent.got "memcpy" (by decide) (by decide)
  refine ⟨{ rdi := hd.rdi, rsi := hd.rsi, rdx := hd.rdx, rcx := hd.rcx, r8 := hd.r8, r9 := hd.r9
            len := by rw [hd.rsp]; exact hd.len
            le := by show 4096 * t + 2 * E.part t ≤ 2 * E.half; omega
            pos := c0.2.2.1
            env := ⟨w0 oe (by decide) hi.env.1, h.word hd.keep 8 oe (by decide) hi.env.2.1, h.word hd.keep 16 oe (by decide) hi.env.2.2.1, h.word hd.keep 24 oe (by decide) hi.env.2.2.2.1,
              h.word hd.keep 32 oe (by decide) hi.env.2.2.2.2.1, h.word hd.keep 40 oe (by decide) hi.env.2.2.2.2.2⟩
            scalar := fun l hl ↦ h.word hd.keep (8 * l) (a := E.rp) (n := 24) (by simp [FoldEnv.objs]) (by omega) (hi.scalar l hl)
            flag := (h.rd hd.keep ⟨(E.fl, 1), by simp [FoldEnv.objs], by show (E.fl - E.fl).toNat < 1; rw [BitVec.sub_self]; decide⟩).trans hi.flag
            f := arr (a := E.fp) (by simp [FoldEnv.objs]) hi.f, b := arr (a := E.bp) (by simp [FoldEnv.objs]) hi.b
            consts := ⟨fun i hl ↦ h.word hd.keep (8 * i) (a := addrOf tab4L) (n := 32) (by simp [FoldEnv.objs]) (by omega) (hi.consts.tab4 i hl),
              fun i hl ↦ h.word hd.keep (8 * i) (a := addrOf tab2L) (n := 16) (by simp [FoldEnv.objs]) (by omega) (hi.consts.tab2 i hl),
              w0 (a := addrOf dotsOne) (n := 8) (by simp [FoldEnv.objs]) (by decide) hi.consts.one, hi.consts.align, hi.consts.noWrap⟩
            got := gt.1.of_agree fun i hl ↦ hd.keep.read hg (gotR _ (inRange_ofNat hl (by decide)))
            noWrap := ⟨hi.noWrap _ oe, hi.noWrap (E.rp, 24) (by simp [FoldEnv.objs]), hi.noWrap (E.fl, 1) (by simp [FoldEnv.objs]), hi.noWrap (E.fp, 24 * (2 * E.half)) (by simp [FoldEnv.objs]),
              hi.noWrap (E.bp, 24 * (2 * E.half)) (by simp [FoldEnv.objs]), gt.2, by rw [hd.rsp]; unfold NoWrap; omega⟩
            noWrapO := ⟨by show (E.chunk false t).toNat + 24 * E.part t ≤ _; omega, by show (E.chunk true t).toNat + 24 * E.part t ≤ _; omega,
              by show (gJ E tb c m 17 + BitVec.ofNat 64 112).toNat + 96 ≤ _; rw [b7 112 (by decide)]; omega⟩
            align := ⟨by show (E.chunk false t).toNat % 8 = 0; have := hi.align false; omega, by show (E.chunk true t).toNat % 8 = 0; have := hi.align true; omega⟩
            mapped := fun q hq ↦ (hO q hq).elim (fun hq ↦ hd.kept _ (hg.own q (hPO q hq)).1) fun hq ↦ hmap q (frS q (by have := hout q hq; omega) (by have := hout q hq; omega))
            stack := ⟨by rw [hd.rsp]; omega, by rw [hd.rsp]; omega, fun i hl ↦ hmap _ (b6 _ (inRange_ofNat hl (by omega)))⟩
            rule := .of (by rw [hd.rsp]; have : (rspOf m).toNat % 16 = 8 := h.ent.align; omega) hd.keep.1
            apart := fun q ↦ ⟨fun hq ↦ ⟨fun hq' ↦ h.pl.apart q (chunk_sub (b := false) (hi.noWrapO false) htn hq) (chunk_sub (b := true) (hi.noWrapO true) htn hq'), fun hq' ↦
              (hg.own q (hPO q ⟨false, hq⟩)).2.1 (frS q (by have := hout q hq'; omega) (by have := hout q hq'; omega))⟩, fun hq hq' ↦
              (hg.own q (hPO q ⟨true, hq⟩)).2.1 (frS q (by have := hout q hq'; omega) (by have := hout q hq'; omega))⟩
            offR := fun q hq ↦ ?_
            readOff := fun q hq hs ↦ (hR q hq).elim (fun hq ↦ (hg.read q hq).2 (b6 q hs)) fun hq ↦ by have := harg q hq; rw [b4] at hs; omega }, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hO q hq with hq | hq
    · have ho := hg.own q (hPO q hq)
      exact ⟨fun hr ↦ (hR q hr).elim ho.2.2 fun hr ↦ ho.2.1 (frS q (by have := harg q hr; omega) (by have := harg q hr; omega)), fun hs ↦ ho.2.1 (b6 q hs)⟩
    · have hq' := hout q hq
      exact ⟨fun hr ↦ (hR q hr).elim (fun hr ↦ (hg.read q hr).2 (frS q (by omega) (by omega))) fun hr ↦ by have := harg q hr; omega, fun hs ↦ by rw [b4] at hs; omega⟩
  · rcases hq with hq | hq | hq
    · exact (hR q hq).elim .inl fun hq ↦ .inr (.inr (frS q (by have := harg q hq; omega) (by have := harg q hq; omega)))
    · exact (hO q hq).elim (fun hq ↦ .inr (.inl (hPO q hq))) fun hq ↦ .inr (.inr (frS q (by have := hout q hq; omega) (by have := hout q hq; omega)))
    · exact .inr (.inr (b6 q hq))
  · rcases hq with hq | hq
    · exact (hO q hq).elim (fun hq ↦ .inl (hPO q hq)) fun hq ↦ .inr (frS q (by have := hout q hq; omega) (by have := hout q hq; omega))
    · exact .inr (b6 q hq)

/-- The closure's label. -/
theorem task_label (hkt : Placed FoldAndMsgLsbClosure0.code kt) : Kraken.label! taskSym = Host.addrOf kt :=
  hkt.label (show FoldAndMsgLsbClosure0.code[0]? = some (.label taskSym) by decide +kernel)

/-- The worker's slot, by its alias. -/
theorem slot_al {A' : Cut2} (hrs : A'.rs = rsJ) {g : Nat → BitVec 64} {d : MachineData} (hl : ∀ j < 50, g j = gJ E tb c m j) :
    ∀ q ∈ [(slotA, 8, (0 : Int))], q.1.eval (A'.envAt k g d) = (A'.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  rw [List.mem_singleton.mp hq]
  have h8 : (A'.regions g)[8]? = some (g 26, 104) := by rw [Cut.regions_get, hrs]; rfl
  have v38 : (Sym.var 38).eval (A'.envAt k g d) = BitVec.ofNat 64 c.worker := hl 38 (by decide)
  have v30 : (Sym.var 30).eval (A'.envAt k g d) = E.slots := hl 30 (by decide)
  refine (KeccakGkr.RowsSums.pv_add (KeccakGkr.RowsSums.pv_zero v30) (KeccakGkr.RowsSums.nv_shl v38 (by decide))).trans ?_
  show _ = (A'.envAt k g d).base 8 + 0#64
  rw [Env.base_eq h8, hl 26 (by decide), Nat.zero_add, Nat.mul_comm, BitVec.add_zero]
  rfl

/-- The frame's vector is on `16` bytes. -/
theorem bd_ok (h : Hyp E F G r S Sm B e tb c m) {A' : Cut2} (hrs : A'.rs = rsJ) {g : Nat → BitVec 64} {d : MachineData} (hl : ∀ j < 50, g j = gJ E tb c m j) :
    ∀ q ∈ bdJ, (q.1.eval (A'.envAt k g d)).toNat < q.2 := fun q hq ↦ by
  have hq : q ∈ [alignFactAt 0 24 16] := hq
  rw [List.mem_singleton.mp hq]
  have h0 : (A'.regions g)[0]? = some (g 17, 264) := by rw [Cut.regions_get, hrs]; rfl
  show (BinOp.apply .and .W64 ((A'.envAt k g d).base 0 + BitVec.ofInt 64 (24 : Int)) (BitVec.ofNat 64 15)).toNat < 1
  rw [Env.base_eq h0, hl 17 (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  have h1 : (gJ E tb c m 17).toNat + 256 = (rspOf m).toNat := h.good.fb gJ_fixed
  have h2 : (rspOf m).toNat % 16 = 8 := h.ent.align
  have h3 := (h.good.frameB (g := gJ E tb c m) gJ_fixed (i := 24) (by show 24 < 256 + 8; decide)).2
  rw [show BitVec.ofInt 64 (24 : Int) = BitVec.ofNat 64 24 from rfl, BitVec.toNat_and, h3, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- After the call. -/
structure Rt (E : FoldEnv) (F G : ℕ → F192) (r : F192) (c : Claim) (m : MachineData) (t : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  g53 : g 53 = BitVec.ofNat 64 (t + 1)
  g73 : g 73 = BitVec.ofNat 64 1
  acc : Acc g 60 (sumsAt E F G r c m t)
  out : Acc g 80 (taskS E F G r t)
  new : E.New F G r t d

/-- **The call**: from a walk's leaf to the cut at the return. -/
theorem callT (htask : TaskRun) (hkt : Placed FoldAndMsgLsbClosure0.code kt) (h : Hyp E F G r S Sm B e tb c m) (hRd : ∀ q, (cl E F G r S tb c m).Rd q → C.Rd q)
    (hWr : ∀ q, (cl E F G r S tb c m).Wr q → C.Wr q) (hmc : E.stream = true → X64.MemcpyR C Sm) {t : Nat} (ht : c.start ≤ t ∧ t < c.stop) {b : Bool} {d0 : DataMem} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m 256 (cl E F G r S tb c m).Out noH (cQ true b) (fun g d ↦ Pc E F G r S tb c m d0 t g d ∧ Tk E F G r c m t g) g st)
    (hm : Match ((cQ true b).envAt k g st.data) (T3 b) st1.data) (hpc : Stop.Ok ((cQ true b).envAt k g st.data) k st1 (.call taskSym c61.i)) :
    Eventually C.tr (AtM k (cl E F G r S tb c m) c61 fun g' d ↦ Pc E F G r S tb c m d0 t g' d ∧ Rt E F G r c m t g' d.dmem) st1 := by
  obtain ⟨hP, hT⟩ := hA.p
  have hg := h.good
  have hQrs : (cQ true b).rs = rsJ := rfl
  have hR := h.regs hP.low (regsQ true b)
  have hww : writesWithin (T3 b) dirtyF = true := by
    have := k3 b
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  obtain ⟨hK1, hS1⟩ := leafX hg hA hR hm hww (limF.2.1 true b)
  have hK1 := hK1 hP.keep
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have g17 : g 17 = gJ E tb c m 17 := hP.low 17 (by decide)
  have r0 : ((cQ true b).regions g)[0]? = some (g 17, 264) := by rw [Cut.regions_get, hQrs]; rfl
  have hbase : ∀ n : Nat, (Sym.ptr 0 n).eval ((cQ true b).envAt k g st.data) = gJ E tb c m 17 + BitVec.ofNat 64 n := fun n ↦ by
    show ((cQ true b).envAt k g st.data).base 0 + BitVec.ofInt 64 (n : Int) = _
    rw [Env.base_eq r0, g17, BitVec.ofInt_natCast]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := v3 b
  have v50 : ((cQ true b).envAt k g st.data).vars 50 = BitVec.ofNat 64 t := hT.g50
  have v33 : ((cQ true b).envAt k g st.data).vars 33 = BitVec.ofNat 64 E.half := hP.low 33 (by decide)
  have v35 : (Sym.var 35).eval ((cQ true b).envAt k g st.data) = E.bo := hP.low 35 (by decide)
  have hnum := num_ev v50 v33 (part_pos (h.nums.2.2 t ht.2)) (by have := h.nums.1; omega)
  have hpart : E.part t < 2 ^ 64 := by unfold FoldEnv.part; omega
  have hd : AtTask E F G r S tb c m t st1.data :=
    { rdi := (hm.regs _ _ a1).trans (hbase 112)
      rsi := (hm.regs _ _ a3).trans (hP.low 25 (by decide))
      rdx := (hm.regs _ _ a4).trans v50
      rcx := (hm.regs _ _ a5).trans hT.g52
      r8 := (hm.regs _ _ a6).trans hT.g51
      r9 := (hm.regs _ _ a7).trans ((KeccakGkr.RowsSums.pv_add (KeccakGkr.RowsSums.pv_zero v35) (ofs_ev v50).2).trans (by rw [Nat.zero_add]; rfl))
      rsp := (hm.regs _ _ a2).trans ((hbase 0).trans (BitVec.add_zero _))
      len := by
        refine (fun (e8 : WordAt st1.data.dmem (gJ E tb c m 17 + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 (E.part t)).toNat) ↦ by
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpart] at e8) (ChunkWalk.wordAt_of_bytes fun o ho ↦ ?_)
        have := ChunkWalk.stores_get hm (v3m b) (b := g 17) (N := 264) r0 (by decide) (s := 1) (by decide) ho
        rw [g17] at this
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact this.trans (congrArg (fun v ↦ some (Sym.byteOf v o)) hnum)
      keep := hK1
      kept := hk1 }
  obtain ⟨hpre, hrd, hwr⟩ := task_pre h ht hd
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := below h hd.rsp
  have hroom : 13672 + 256 ≤ S := h.room
  have hout : ∀ q, InRange (argT E tb c m t).out 96 q → (gJ E tb c m 17).toNat + 112 ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + 208 := fun q hq ↦ by
    have hq : InRange (gJ E tb c m 17 + BitVec.ofNat 64 112) 96 q := hq
    have e := b7 112 (by decide)
    have := (Sym.inRange_iff (by rw [e]; omega)).1 hq
    omega
  have hspec : SpecR C.tr (Kraken.label! taskSym) (fun d ↦ d = st1.data) (TaskPost (argT E tb c m t) F G r (S - 256)) := by
    rintro d rfl
    rw [task_label hkt]
    exact htask kt hkt C (S - 256) Sm _ F G r _ (by show 13672 ≤ _; omega) hpre (fun hs ↦ ⟨hmc hs, by have := h.roomS hs; omega⟩) (fun q hq ↦ hRd q (hrd q hq)) fun q hq ↦ hWr q (hwr q hq)
  have hgk : ∀ (d2 : MachineData) (j : Nat), j < 80 → gC (g3 b) [] resW ((cQ true b).envAt k g st.data) d2 j = gOf (g3 b) ((cQ true b).envAt k g st.data) j := fun d2 j hj ↦
    gC_gok (g3 b) [] resW _ d2 j (by
      simp only [exOf, resW, List.map_nil, List.nil_append, List.map_map, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
      omega)
  have hsm : ∀ (d2 : MachineData) (j : Nat), j < 80 → j ≠ 53 → gC (g3 b) [] resW ((cQ true b).envAt k g st.data) d2 j = g j := fun d2 j hj hne ↦ (hgk d2 j hj).trans (by
    rw [a8]
    unfold gOf sv
    rw [List.lookup_cons, show (j == 53) = false by simpa using hne]
    rfl)
  refine (At2.callR (B := c61) (σ := g3 b) (res := []) (resM := resW) (p := 9) (lim := dirtyF) (clim := outL) (cp := []) (H' := noH)
    (P' := fun g' d ↦ Pc E F G r S tb c m d0 t g' d ∧ Rt E F G r c m t g' d.dmem)
    (Rc := fun q ↦ scratch st1.data (S - 256) q ∨ E.P t q) hA hm hpc hspec rfl rfl (k3 b) fun st2 hq ↦ ?_).monoR fun _ h ↦ ⟨_, h⟩
  have hO : ∀ q, (argT E tb c m t).O q → E.P t q ∨ InRange (argT E tb c m t).out 96 q := fun q hq ↦ hq.elim (fun h ↦ .inl ⟨false, h⟩) fun hq ↦ hq.elim (fun h ↦ .inl ⟨true, h⟩) .inr
  have hsame : SameOutside st1.data.dmem st2.data.dmem (fun q ↦ E.P t q ∨ scratch m S q) := hq.same.mono fun q hq ↦ hq.elim (fun hq ↦ (hO q hq).imp_right fun hq ↦ by
      have := hout q hq
      exact (hg.scr q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat; omega)) fun hq ↦ .inr (by
      rw [b5] at hq
      exact (hg.scr q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat; omega))
  have hl2 : ∀ j < 50, gC (g3 b) [] resW ((cQ true b).envAt k g st.data) st2.data j = gJ E tb c m j := fun j hj ↦ (hsm _ j (by omega) (by omega)).trans (hP.low j hj)
  refine ⟨⟨fun q hn ↦ hq.same q fun hq ↦ hn ?_, fun q hs ↦ .inl (hs.elim (fun hs ↦ .inr ?_) fun hs ↦ .inl (own_of ht hs)), fun r' b' n hr i hi hs ↦ ?_, hq.saved.2, hq.saved.1⟩,
    fun c hc ↦ (by cases hc), fresh2_none (by decide), slot_al rfl hl2, bd_ok h rfl hl2, fun a ha ↦ ?_, ⟨⟨⟨hq.df, fun q hn ↦ ?_⟩, hl2⟩, ?_⟩, ?_⟩
  · rcases hq with hq | hq
    · rcases hO q hq with hq | hq
      · exact .inr (.inl (.inr hq))
      · have := hout q hq
        exact .inl ⟨(0, 112, 208), List.mem_singleton_self _, _, _, r0, by rw [g17]; exact this.1, by rw [g17]; exact this.2⟩
    · exact .inr (.inl (.inl hq))
  · rw [b5] at hs
    show (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat + 256 < (rspOf m).toNat
    omega
  · rcases hR.get hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hO⟩ | ⟨h1, h2, -, hO⟩
    · have e1 := hg.frameB hA.fixed (i := i) hi
      rcases hs with hs | hs
      · rw [b5, e1.2, g17] at hs
        omega
      · exact (hg.own _ (own_of ht hs)).2.1 e1.1
    · rcases hs with hs | hs
      · exact (hg.read _ (hO.2.2 i hi)).2 (b6 _ (LibcWitness.scratch_scratchRet hs))
      · exact (hg.own _ (own_of ht hs)).2.2 (hO.2.2 i hi)
    · rcases hs with hs | hs
      · exact (hg.own _ (hO.2.2 i hi)).2.1 (b6 _ (LibcWitness.scratch_scratchRet hs))
      · have hlt : r' < 9 := by
          have h9 : r' < ((cQ true b).regions g).length := (List.getElem?_eq_some_iff.mp hr).1
          have e9 : ((cQ true b).regions g).length = 9 := by rw [Cut.regions, hQrs]; rfl
          omega
        have h2 : r' ∉ [1, 2, 3, 4, 5, 6, 7] := h2
        obtain rfl : r' = 8 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
          omega
        have r8 : ((cQ true b).regions g)[8]? = some (g 26, 104) := by rw [Cut.regions_get, hQrs]; rfl
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj (r8.symm.trans hr))
        have hv : E.slotV c.worker (b' + BitVec.ofNat 64 i) := by
          rw [← e1, show g 26 = E.slot c.worker from hP.low 26 (by decide)]
          exact inRange_ofNat (by omega) (by decide)
        exact ((ok h.inp h.pl).own t (h.nums.2.2 t ht.2) _ hs).2.1 _ h.ent.claim.2.2 hv
  · exact ha.elim (fun ha ↦ .inl (covered_all (gC_gok _ _ _ _ _) (cov3 b) ha)) fun ha ↦ ha.elim
  · exact (hsame q fun hs ↦ hn (hs.elim (fun hs ↦ .inr (own_of ht hs)) .inl)).trans (hK1.2 q hn)
  · refine fun q hn ↦ (hsame q fun hs ↦ hn (hs.imp_left .inr)).trans ((hS1 q fun hs ↦ hn ?_).trans (hP.chg q hn))
    rcases hs with hs | ⟨p, hp, h0, -⟩
    · exact .inr hs
    · rw [List.mem_singleton.mp hp] at h0
      exact absurd h0 (by decide)
  · refine ⟨?_, (hsm _ 73 (by decide) (by decide)).trans hT.g73, fun i hi ↦ (hsm _ _ (by omega) (by omega)).trans (hT.acc i hi), fun i hi ↦ ?_, fun h' ↦ ?_⟩
    · refine (hgk _ 53 (by decide)).trans ?_
      rw [a8]
      exact KeccakGkr.RowsSums.nv_add (a := .var 50) v50 (KeccakGkr.RowsSums.nv_lit 1)
    · have e1 : gC (g3 b) [] resW ((cQ true b).envAt k g st.data) st2.data (80 + i) = NativeRustcX64.word st2.data.dmem (gJ E tb c m 17 + BitVec.ofNat 64 (112 + 8 * i)) := by
        have hf : resW.find? (fun q ↦ q.2.2 == 80 + i) = some (0, 112 + 8 * i, 80 + i) := by interval_cases i <;> rfl
        unfold gC
        rw [List.find?_nil, hf]
        show NativeRustcX64.word _ (((cQ true b).envAt k g st.data).base 0 + _) = _
        rw [Env.base_eq r0, g17]
      rw [e1]
      have hsum : taskS E F G r t = dots (foldF F r (4096 * t)) (foldF G r (4096 * t)) (E.part t / 2) := by rw [foldF_chunk, foldF_chunk]; rfl
      refine byteOf_inj fun u hu ↦ ?_
      have hb : ∀ u < 8, st2.data.dmem.get? (gJ E tb c m 17 + BitVec.ofNat 64 (112 + 8 * i) + BitVec.ofNat 64 u) = some (Sym.byteOf (accW (taskS E F G r t) i) u) := fun u hu ↦ by
        have : st2.data.dmem.get? (gJ E tb c m 17 + BitVec.ofNat 64 112 + BitVec.ofNat 64 (8 * i + u)) =
          some (sumsByte (dots (foldF F r (4096 * t)) (foldF G r (4096 * t)) (E.part t / 2)) (8 * i + u)) := hq.sums (8 * i + u) (by omega)
        rw [← hsum, sumsByte_eq _ (by omega), show (8 * i + u) / 8 = i by omega, show (8 * i + u) % 8 = u by omega] at this
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 112 + 8 * i + u = 112 + (8 * i + u) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact this
      have := get?_of_word (d := st2.data.dmem) (fun u hu ↦ by rw [hb u hu]; rfl) hu
      rw [hb u hu] at this
      exact (Option.some.inj this).symm
    · cases h'
      · have : F192sAt st2.data.dmem (E.chunk false t) (E.part t) (foldF F r (4096 * t)) := hq.fc
        rw [foldF_chunk] at this
        exact this
      · have : F192sAt st2.data.dmem (E.chunk true t) (E.part t) (foldF G r (4096 * t)) := hq.bc
        rw [foldF_chunk] at this
        exact this

end

end ProverX64V3Clmul.Whir.FoldMsg.Job
