module

public import ProverAsm.Whir.Rec.Zero.LoneCall
public import ProverAsm.Whir.Rec.Zero.BodyWalk
public import ProverAsm.Whir.Rec.Zero.ProjectLay
public import ProverX64V3Clmul.Whir.Project.Body.Finish
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Heavy

/-!
# One task of the projection on the body's own thread (x86-64)

- `task_go`: the walk of the projection's closure, called for one task, from `close_run`.
- `ProjMem.stay`: the job's memory after a step that does not write it. `mem_read`: each byte of it is data memory off the callee's stack.
- `task_call`: **the call** (397 to 398): the row's `Vec` is at 2176 of the frame, its block is the body's; or an allocation of the closure was refused.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Whir.Open (FrLow itAt SiteRo Clr Bd BdStay clr_ne clr_get lone_call)
open ProverX64V3Clmul.Whir.Project
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The return of the closure** called at `m` for task `t`, with its row's `Vec` at `o`, in the block `p`. -/
def TaskEnd (y : Lay) (t : Nat) (o : BitVec 64) (m : MachineData) (bs : List (BitVec 64 × Nat)) (e : MachineState) : Prop :=
  e.pc = retOf m ∧ rspOf e.data = rspOf m + 8#64 ∧ e.data.df = false ∧ (∀ r, calleeSaved r = true → e.data.regs.get64 r = m.regs.get64 r) ∧ ∃ p, bs = [(p, 24 * y.nT)] ∧ RowAt e.data.dmem o p (y.row t)

/-- **The code of the closure and of what it calls.** -/
structure ProjPlaced [Host] (kp kf kd ka : Nat) : Prop where
  pc : Placed ProverX64V3Clmul.Whir.ProjectClosure0.code kp
  pf : Placed ProverX64V3Clmul.Whir.BasisFlush.code kf
  pd : Placed ProverX64V3Clmul.Whir.BasisProjectionProjection.code kd
  pa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka

end

public section

section
variable [Host] {rt : Runtime} {Sr : Nat} {σ' : RtState} {tb : BitVec 64} {y : Lay} {t kp kf kd ka : Nat} {m : MachineData} {o : BitVec 64}

/-- **The closure's walk** for one task. -/
theorem task_go (hP : ProjPlaced kp kf kd ka) (hpre : RtPre rt Sr σ' m) (hSr : rt.budget + 1904 + 11984 ≤ Sr) (al : (rspOf m).toNat % 16 = 8) (df : m.df = false) (ho : NoWrap o 24)
    (hwr : ∀ q, InRange o 24 q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m Sr q ∧ ¬ HeapGot q) (hrd : ∀ q, y.Rd q → (m.dmem.get? q).isSome ∧ ¬ InRange o 24 q ∧ ¬ scratchRet m Sr q) (hin : y.In m.dmem)
    (hsh : ∃ nL, ProverX64V3Clmul.Whir.Project.Shape y nL) (ht : t < y.n) (rdi : reg m .rdi = o) (rsi : reg m .rsi = y.f) (rdx : reg m .rdx = BitVec.ofNat 64 t) :
    AllocGo rt Sr tb y.Rd (InRange o 24) m (fun _ _ ↦ True) (ClaimNull (projCalls kp)) (TaskEnd y t o m) 11 [] ⟨m, Host.addrOf kp⟩ := by
  obtain ⟨hstk, -, -, -, hgot, hgoff⟩ := hpre
  have hg : ∀ q, HeapGot q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m Sr q := fun q ⟨l, hl, _, hq⟩ ↦ by
    have h1 := hgot.1 l hl
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.Hrk.inRange_off hq
    exact ⟨h1.1.1 i hi, hgoff l hl i hi⟩
  let x : Walk.Fx := ⟨⟨rt, Sr, tb, y.Rd, InRange o 24, m, ClaimNull (projCalls kp), TaskEnd y t o m⟩, [], m, Sr, 11984, InRange o 24⟩
  have hx : Walk.Ok x :=
    { stk := hstk, room := by show 11984 ≤ Sr; omega, al := al, fal := by show 11984 % 16 = 0; decide, sub := fun _ h ↦ h, wr := fun _ h ↦ .inl h, wrS := fun q h ↦ (hwr q h).2.1
      rd := fun q hq ↦ hq.elim (fun h ↦ (hrd q h).2) fun h ↦ ⟨fun h' ↦ (hwr q h').2.2 h, (hg q h).2⟩
      rdMap := fun q hq ↦ hq.elim (fun h ↦ (hrd q h).1) fun h ↦ (hg q h).1 }
  have hp : Walk.Hp x [] m := Walk.Hp.start hx df (fun q hq ↦ (hwr q hq).1) (by simp) List.Pairwise.nil
  have T : Body.Tk x kp kf ka kd y t o :=
    { ok := hx, F := rfl, room := hSr, rd := fun _ h ↦ .inl h, inm := hin, sh := hsh, ht := ht
      got := fun l hl ↦ by
        have hl' : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by revert l; decide
        have h1 := hgot.1 l hl'.1
        refine ⟨Body.in_of h1.2.1 (by decide) fun q hq ↦ .inr ⟨l, hl'.1, hl'.2, hq⟩, ?_⟩
        have := Walk.W8.of_wordAt h1.1
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      pc := hP.pc, pf := hP.pf, pa := hP.pa, pd := hP.pd, stp := fun _ h ↦ h }
  have h0 := T.enter hp rdi rsi rdx
  have hW : Walk.In x.Wr o 24 := ⟨ho, by decide, fun i hi ↦ inRange_lt' hi⟩
  exact Body.close_run T (Body.patterns T T.nums) (Body.rings T T.nums) (Body.finish T) hW (N := 0) h0 fun p st' D ↦ Walk.go_end (.done _ (.inr ⟨D.pc, D.rsp, D.hp.df, D.saved, p, rfl, D.row⟩))

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData} {buf : BitVec 64}
  {own bs : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {s s' : MachineData} {L : List (Nat × Nat)} {f kp kf kd ka t : Nat} {vt : Label} {entry : Int64} {c : MachineState}

theorem clear_part {L : List (Nat × Nat)} {o n i k : Nat} (h : clear L o n = true) (hi : i + k ≤ n) : clear L (o + i) k = true := List.all_eq_true.mpr fun r hr ↦ by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
  omega

/-- The read-only data at a state of the body. -/
theorem bd_ro (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 f σ' lines' own s)
    {q : BitVec 64} (hq : InRegions readOnly q) : s.dmem.get? q = m0.dmem.get? q := by
  have R := ro_of hE hI
  have := (R.now (home_of hE hI htb) h.kept hq).1
  rwa [clr_ne (R.free q hq).2.2.2] at this

/-- **The job's memory after a step** that leaves the frame outside `L` and the kept blocks. -/
theorem ProjMem.stay (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hM : ProjMem a m0 T buf s) (h : BdStay m0 recFrame a.ps L bs s.dmem s'.dmem)
    (hL : (([288, 752, 136, 336, 256, 376, 400, 1504].all fun o ↦ clear L o) && clear L 1168 72 && clear L 1680 16 && clear L 3136 136) = true) (hbs : ∀ b ∈ stayBlocks a m0.dmem, b ∈ bs)
    (hb : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 f σ' lines' own s') : ProjMem a m0 T buf s' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hL
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hL
  have fw : ∀ {o v}, FrWord m0 o v s → clear L o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v s' := fun hw hc ho ↦ h.frame.frWord hw hc ho
  have hfr : recFrame = 7816 := rfl
  refine ⟨fun w hw ↦ fw (hM.nums w hw) (h1 _ ?_) ?_, fun i hi ↦ fw (hM.closure i hi) (clear_part h2 (by have : i < 9 := hi; omega)) (by have : i < 9 := hi; omega), ⟨fw hM.chain.1 (h1 _ (by simp)) (by omega),
    fun i hi ↦ fw (hM.chain.2.1 i hi) (clear_part h3 (by have : i < 2 := hi; omega)) (by have : i < 2 := hi; omega), fw hM.chain.2.2 (h1 _ (by simp)) (by omega)⟩, fun i hi ↦ ?_, hM.same.trans (h.own.sub hbs), fun q hq ↦ bd_ro hE hI htb hb hq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  · exact (h.frame.fr h4 (by omega) i hi).trans (hM.terms i hi)

/-- **Each byte of the job is data memory**, off the callee's stack and the place of the row, and the runtime owns none. -/
theorem mem_read (hS : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 (recFrame + 8) σ' lines' own s) (hst : ∀ b ∈ stayBlocks a m0.dmem, b ∈ own) {q : BitVec 64} (hq : ProjPlace a m0 q) :
    (s.dmem.get? q).isSome ∧ ¬ InRange (fr m0 2176) 24 q ∧ ¬ scratchRet s Sr q ∧ ¬ σ'.own q := by
  have H := home_of hE hI htb
  have hw := (args_of hE hI).wrap
  have h1 := H.rsp
  have hfr : recFrame = 7816 := rfl
  have hn : ∀ i, i < recFrame → (fr m0 i).toNat = (rspOf m0).toNat - recFrame + i := fun i hi ↦ H.slot_nat hw (by omega) (by omega)
  have e1 : (rspOf s).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [show rspOf s = _ from h.kept.rsp, H.sub (by omega)]
  have e2 : (rspOf s - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (recFrame + 8) - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e1]; omega), e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have st : scratchRet s Sr q → q.toNat < (rspOf m0).toNat - recFrame ∧ scratchRet m0 S q := fun hx ↦ by
    unfold scratchRet at hx
    rw [inRange_iff (by rw [e2]; omega), e2] at hx
    exact ⟨by omega, H.stkR.mpr (by omega)⟩
  have rw' : InRange (fr m0 2176) 24 q → (rspOf m0).toNat - recFrame + 2176 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - recFrame + 2200 := fun hx ↦ by
    rw [inRange_iff (by rw [hn _ (by omega)]; omega), hn _ (by omega)] at hx
    omega
  have rs : InRange (fr m0 2176) 24 q → scratchRet m0 S q := fun hx ↦ H.stkR.mpr (by have := rw' hx; omega)
  have mp : ((Clr tb s).dmem.get? q).isSome → (s.dmem.get? q).isSome := fun hx ↦ by
    by_cases e : q = itAt tb
    · rw [e]; exact h.map
    · rwa [clr_ne e] at hx
  rcases hq with ⟨o, rfl, h2, h3, h4⟩ | ⟨b, hb, hq⟩ | hq
  · have e := hn o (by omega)
    have hs : scratchRet m0 S (fr m0 o) := H.stkR.mpr (by omega)
    exact ⟨mp (h.kept.stk_map H hs), fun hx ↦ by have := rw' hx; omega, fun hx ↦ by have := (st hx).1; omega, fun hx ↦ h.kept.stk_rt H hs (.inl hx)⟩
  · have hb := hst b hb
    exact ⟨mp (mapped_in (ProverAsm.Whir.Open.own_live h.kept hb).1 hq), fun hx ↦ h.kept.own_stk H hb hq (rs hx), fun hx ↦ h.kept.own_stk H hb hq (st hx).2, fun hx ↦ h.kept.own_rt hb hq (.inl hx)⟩
  · have hr := (ro_of hE hI).now H h.kept hq
    exact ⟨mp hr.2.1, fun hx ↦ hr.2.2.2.2.2 (rs hx), fun hx ↦ hr.2.2.2.2.2 (st hx).2, hr.2.2.1⟩

/-- **The closure's call for task `t`**, from its entry `c`. -/
theorem task_call (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a) (hP : ProjPlaced kp kf kd ka) (Lb : LoneLib rt tb) (hhole : HoleOff rt)
    (Ro : SiteRo S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 vt entry) (hS : Sr + (recFrame + 8) ≤ S) (hbud : rt.budget + 1904 + 11984 ≤ Sr)
    (h : Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 (recFrame + 8) σ' lines' own c.data) (hM : ProjMem a m0 T buf c.data) (hst : ∀ b ∈ stayBlocks a m0.dmem, b ∈ own) (ht : t < a.nLanes * partsA T a)
    (rdi : reg c.data .rdi = fr m0 2176) (rsi : reg c.data .rsi = fr m0 1168) (rdx : reg c.data .rdx = BitVec.ofNat 64 t) (hpc : c.pc = Host.addrOf kp) :
    Eventually (step1 Host.exe) (fun e ↦ ClaimNull (projCalls kp) e ∨ ∃ σ'' p, e.pc = retOf c.data ∧ (∀ r, calleeSaved r = true → reg e.data r = reg c.data r) ∧
      Bd rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 recFrame σ'' lines' ((p, 24 * a.nTerms) :: own) e.data ∧ BdStay m0 recFrame a.ps [(2176, 2200)] own c.data.dmem e.data.dmem ∧
      RowAt e.data.dmem (fr m0 2176) p ((projLay a m0 T buf).row t)) c := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h1 := H.rsp
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have it := ProverAsm.Whir.Open.lead_off (F' := recFrame) H h.kept Ro (by omega) (by omega) (q := itAt tb) (.inr rfl)
  have P := ProverAsm.Whir.Open.clr_pre (h.kept.rtPre H (by omega) hS) h.map (fun hx ↦ it.2.1 (.inl hx)) it.2.2
  have hn : ∀ i, i < recFrame → (fr m0 i).toNat = (rspOf m0).toNat - recFrame + i := fun i hi ↦ H.slot_nat hAr.wrap (by omega) (by omega)
  have hnw : NoWrap (fr m0 2176) 24 := by unfold NoWrap; rw [hn _ (by omega)]; omega
  have hwf : ∀ q, InRange (fr m0 2176) 24 q → ∃ i < 24, q = fr m0 (2176 + i) := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.Hrk.inRange_off hq
    exact ⟨i, hi, (fr_off ..).symm⟩
  have e1 : (rspOf c.data).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [show rspOf c.data = _ from h.kept.rsp, H.sub (by omega)]
  have hrd := fun q hq ↦ mem_read hS hE hI htb h hst (proj_read hS8 hE hI htb hB hM (q := q) hq)
  have G := task_go (tb := tb) (y := projLay a m0 T buf) (o := fr m0 2176) hP P hbud (by rw [e1]; have := H.align; omega) h.kept.df hnw (fun q hq ↦ ?_) (fun q hq ↦ ⟨(hrd q hq).1, (hrd q hq).2.1, (hrd q hq).2.2.1⟩) (proj_mem hS8 hE hI htb hB hM)
    ⟨_, proj_shape hE hB⟩ ht rdi rsi rdx
  · have ec : (⟨c.data, Host.addrOf kp⟩ : MachineState) = c := by obtain ⟨d, pc⟩ := c; simp only at hpc; rw [hpc]
    rw [ec] at G
    refine (lone_call (L := [(2176, 2200)]) H hAr Ro h.kept h.map Lb hhole (by omega) hS (fun q hq ↦ ⟨(hrd q hq).1, (hrd q hq).2.2.2⟩) (fun q hq ↦ ?_) G fun bs e hx ↦ ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩).mono fun e hx ↦ hx.imp_right fun ⟨σ'', bs, hT, K, hm, f1, f2, f3⟩ ↦ ?_
    · obtain ⟨i, hi, rfl⟩ := hwf q hq
      exact ⟨2176 + i, rfl, by omega, _, List.mem_singleton_self _, by show 2176 ≤ _; omega, by show _ < 2200; omega⟩
    · obtain ⟨t1, -, -, t4, p, rfl, t5⟩ := hT
      exact ⟨σ'', p, t1, t4, ⟨K, hm⟩, ⟨f1, f2, f3⟩, t5⟩
  · obtain ⟨i, hi, rfl⟩ := hwf q hq
    have e := hn (2176 + i) (by omega)
    have hs : scratchRet m0 S (fr m0 (2176 + i)) := H.stkR.mpr (by omega)
    have hl : FrLow m0 recFrame (fr m0 (2176 + i)) := ⟨by omega, by omega⟩
    have h3 := ProverAsm.Whir.Open.lead_off H h.kept Ro (by omega) (by omega) (.inl hl)
    have hne : fr m0 (2176 + i) ≠ itAt tb := fun e ↦ H.taskOff.1 (show scratchRet m0 S (itAt tb) from e ▸ hs)
    refine ⟨by have := h.kept.stk_map H hs; rwa [clr_ne hne] at this, fun hx ↦ ?_, fun ⟨l, hl', _, hg⟩ ↦ ?_⟩
    · have e2 : (rspOf c.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (recFrame + 8) - Sr := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e1]; omega), e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold scratchRet at hx
      rw [inRange_iff (by rw [e2]; omega), e2] at hx
      omega
    · obtain ⟨j, hj, e⟩ := ProverAsm.Runtime.Hrk.inRange_off hg
      exact ProverAsm.Whir.Open.got_ne H h.kept h3.2.2 hl' hj e

end

#guard_axioms task_call

end

#guard_axioms task_go

end ProverAsm.Whir.Rec.Zero
