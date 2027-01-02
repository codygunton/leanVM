module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Fold
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.LoneSlots
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Arm
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Slots
import ProverAsm.Bus.X64.Table.Jobs.FoldClaims
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
import ProverAsm.Bus.X64.Table.Prove.Join
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Heavy

/-!
# The fold of a large table: the thread does all tasks itself (4338 to 4346)

`fold_alone`: the trampoline's run as one claim of worker 0, which is `FoldAlone`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime.X64.DispSite ProverAsm.Bus.X64.Table.Prove.Disp
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

public section
variable [Host] {c : TCall} {k r i Se : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m m1 : MachineData}

/-- **At the trampoline's entry** the job's bytes are as before, and off the runtime, the GOT slots and the claim's stack; so is the thread's number. -/
theorem fold_sees (he : Entry c) (H : HomeC c) (h : Armed c r i X v q σ' lines P d rk sp bytes pv m) (k1 : KeptC c (depth c.m0 + 8) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (clr (itOf c) m1))
    (i1 : (m1.dmem.get? (itOf c)).isSome) (s1 : Stay c [] (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (clr (itOf c) m) (clr (itOf c) m1)) (hS : Se + (depth c.m0 + 8) ≤ c.S) :
    LoneSees Se (FoldBytes (jobF c r i X v q P d rk)) c.cell σ' m1 ∧ ∀ x, FoldBytes (jobF c r i X v q P d rk) x → x ≠ itOf c ∧ m1.dmem.get? x = (clr (itOf c) m).dmem.get? x := by
  have S := h.st.st
  have hk := S.kept
  have hd := H.depth
  have hr0 := H.rsp
  have eB : LocalArea.bytes = 3840 := rfl
  have e1 : (rspOf m1).toNat = (rspOf c.m0).toNat - (depth c.m0 + 8) := (congrArg BitVec.toNat k1.rsp).trans (H.sub (by omega))
  have low : ∀ x, scratchRet m1 Se x → (rspOf c.m0).toNat - c.S ≤ x.toNat ∧ x.toNat < (rspOf c.m0).toNat - depth c.m0 := fun x hx ↦ by
    have e2 : (rspOf m1 - BitVec.ofNat 64 Se).toNat = (rspOf m1).toNat - Se := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold scratchRet at hx
    rw [inRange_iff (by rw [e2]; omega), e2] at hx
    omega
  have stk : ∀ x, scratchRet m1 Se x → scratchRet c.m0 c.S x := fun x hx ↦ H.stkR.mpr (by have := low x hx; omega)
  have pb : ∀ {x}, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem x → PoolByte c.σ c.T c.pool c.wp c.cell c.sc c.m0 x := fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inl hx)
  obtain ⟨b1, b2, -⟩ := fold_held he H S
  have key : ∀ x, FoldBytes (jobF c r i X v q P d rk) x → ((m1.dmem.get? x).isSome ∧ ¬ σ'.own x ∧ GotApart x 1 ∧ ¬ scratchRet m1 Se x) ∧ (x ≠ itOf c ∧ m1.dmem.get? x = (clr (itOf c) m).dmem.get? x) ∧
      ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem x) := by
    intro x hx
    have ownb : ∀ {b : BitVec 64 × Nat}, b ∈ slotsOf c q :: (P.blocks c.a.n ++ pv.block 1) → InRange b.1 b.2 x →
        ((m1.dmem.get? x).isSome ∧ ¬ σ'.own x ∧ GotApart x 1 ∧ ¬ scratchRet m1 Se x) ∧ (x ≠ itOf c ∧ m1.dmem.get? x = (clr (itOf c) m).dmem.get? x) ∧ ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem x) := fun {b} hb hx ↦ by
      have R := Evals.rd_own H k1 i1 hb (Nat.le_refl _)
      obtain ⟨a1, a2, a3, a4⟩ := R.byte x hx
      exact ⟨⟨a4, a2, fun l hl j hj hy ↦ R.got l hl j hj (by rw [task_byte hy]; exact hx), fun hy ↦ a1 (stk x hy)⟩, ⟨a3, (clr_off a3).symm.trans (s1.blocks b hb x hx)⟩, fun hp ↦ k1.own_pool H hb hx (pb hp)⟩
    have stp := fun {a n : Nat} (ha : a + n ≤ 4 * quarterOf c r i d) (hx : InRange (off v.1 (192 * a)) (192 * n) x) ↦ (state_part he H S ha hx).1
    rcases hx with ⟨ob, ht, hx⟩ | hx | hx
    · rcases fold_kind he H S ht with ⟨p, hp, rfl⟩ | ⟨e1, e2⟩ | rfl | ht
      · obtain ⟨-, p2, -⟩ := frameObjs_ok p hp
        have hv := H.gf_nat (o := p.1) (by omega)
        obtain ⟨j, hj, rfl⟩ : ∃ j < p.2, x = gf c.m0 (p.1 + j) := ⟨_, hx, ((gf_add ..).trans eq_add_off).symm⟩
        have hst : scratchRet c.m0 c.S (gf c.m0 (p.1 + j)) := H.slot_stk (by omega)
        have hv' := H.gf_nat (o := p.1 + j) (by omega)
        have hne : gf c.m0 (p.1 + j) ≠ itOf c := fun e ↦ H.taskOff.1 (show scratchRet c.m0 c.S (itOf c) from e ▸ hst)
        have hm := k1.stk_map H hst
        rw [clr_some i1] at hm
        exact ⟨⟨hm, fun hx ↦ k1.stk_rt H hst (.inl hx), fun l hl j' hj' hx ↦ H.rt.2.2.2.2.2 l hl j' hj' (by rw [task_byte hx]; exact hst), fun hy ↦ by have := low _ hy; omega⟩,
          ⟨hne, (clr_off hne).symm.trans (s1.frame (p.1 + j) (by omega) fun _ h ↦ by cases h)⟩, fun hp ↦ (H.poolByte (pb hp)).1 hst⟩
      · exact ownb (.tail _ b2) (by rw [e1] at hx; exact Nat.lt_of_lt_of_le hx e2)
      · exact ownb (.tail _ b1) (stp (a := 2 * quarterOf c r i d) (n := 2 * quarterOf c r i d) (by omega) hx)
      · obtain ⟨R, R2⟩ := Evals.rd_ro he H k1 i1 ht
        obtain ⟨a1, a2, a3, a4⟩ := R.byte x hx
        have e0 : (clr (itOf c) m).dmem.get? x = c.m0.dmem.get? x := (he.ro.now H hk ⟨ob, ht, hx⟩).1
        exact ⟨⟨a4, a2, fun l hl j hj hy ↦ R.got l hl j hj (by rw [task_byte hy]; exact hx), fun hy ↦ a1 (stk x hy)⟩, ⟨a3, (R2 x hx).trans e0.symm⟩, he.off_shared (fun u hu ↦ inputs_sub (List.mem_singleton.mp hu ▸ ht)) x ⟨ob, .head _, hx⟩⟩
    · refine ownb (.tail _ b1) (stp (a := 0) (n := 4 * quarterOf c r i d) (by omega) ?_)
      rw [Nat.mul_zero, show off v.1 0 = v.1 from BitVec.add_zero _]
      exact hx
    · exact ownb (.head _) hx
  obtain ⟨⟨-, -, hz, -, -, hw, -⟩, -⟩ := k1.ready
  have num : ∀ x, InRange c.cell 8 x → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x := fun x hx ↦ .inr (.inr (.inr (.inl hx)))
  have nit : ∀ x, InRange c.cell 8 x → x ≠ itOf c := fun x hx e ↦ (Entry.siteHome he (v := (tableFoldVtableLabel, _)) (.tail _ (.head _))).reads (by have := num x hx; rw [e] at this; exact this)
  refine ⟨⟨fun x hx ↦ (key x hx).1, fun x hx ↦ ?_, hz.of_agree fun j hj ↦ (clr_off (nit _ (inRange_lt' hj))).symm, hw⟩, fun x hx ↦ (key x hx).2.1⟩
  obtain ⟨p1, p2, p3⟩ := H.poolByte (pb (.inl (num x hx)))
  refine ⟨?_, fun ho ↦ (k1.back (.inl ho)).elim p2 fun hx ↦ p3 (inr_reg hx), fun hj ↦ (key x hj).2.2 (.inl (num x hx)), fun hy ↦ p1 (stk x hy)⟩
  have := hz.byte (i := (x - c.cell).toNat) hx
  rw [eq_add_off, clr_off (nit x hx)] at this
  rw [this]
  rfl

/-- **The thread runs the job itself.** -/
theorem fold_alone {ke : Nat} (he : Entry c) (hpc : Placed tableCode k) (hp : Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code ke) (L : LoneLib c.rt (c.sc.tbs 0)) (hSe : foldStack c ≤ Se) (hhu : HoleUnmapped c.m0.dmem)
    (hS : Se + drainFrame + 3840 + 120 ≤ c.S) : FoldAlone c k r P d rk sp bytes pv := by
  intro i X v q σ' lines m h
  have H : HomeC c := he.home (by omega)
  have eB : LocalArea.bytes = 3840 := rfl
  have hdp := H.depth
  have hr0 := H.rsp
  have V := Entry.siteHome he (v := (tableFoldVtableLabel, _)) (.tail _ (.head _))
  have S := h.st.st
  have hk := S.kept
  have hS' : Se + drainFrame + 8 + depth c.m0 ≤ c.S := by omega
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := S.at_.sizes he H
  obtain ⟨n0, n1⟩ : 0 < tasksN c r ∧ tasksN c r < 2 ^ 62 := by
    have h1 : blocksOf c r ≤ quarterOf c r i d := Nat.le_mul_of_pos_right _ z3
    have h2 : tasksN c r ≤ blocksOf c r + foldBlocks - 1 := Nat.div_le_self _ _
    have h3 : foldBlocks = 32 := rfl
    exact ⟨Nat.div_pos (by omega) (by decide), by omega⟩
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (tasksN c r), q]
  have hrs : aloneT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine busy_walk 2 (A := aloneT) (st := ⟨m, _⟩) H hk h.some S.at_.held.rounds.body.rbp hpc wAlone hrs trivial trivial (fun r hr ↦ by rw [hrs] at hr; cases hr) rfl rfl ⟨S.r15, S.r12, S.r13, S.r14, trivial⟩ trivial
    trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 q1 k1 i1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 q1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · have e := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 (tasksN c r))) (BitVec.ofNat 64 0) = true at e
    rw [zero64, decide_eq_true_eq] at e
    have := congrArg BitVec.toNat e
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ tasksN c r = 0; omega)
  have rg := fun {q v} (hx : wAlone.S1.reg q = some v) ↦ hl1.1.regs q v hx
  obtain ⟨hJ, same⟩ := fold_sees he H h k1 i1 s1 (Se := Se) (by omega)
  have hpl := fold_places he H h hS'
  have hin : (jobF c r i X v q P d rk).In st1.data.dmem := Bind.FoldJob.In.agree (fold_in he H h.st h.env) hpl.noWrap fun x hx ↦ (same x hx).2
  let job : Job := ⟨gf c.m0 688, 0, tasksN c r, Host.addrOf (ke + 0)⟩
  have hE : ProverAsm.Bus.X64.Table.Entered c.rt ke job (jobF c r i X v q P d rk).data (taskCount (jobF c r i X v q P d rk).blocks foldBlocks) foldFrame Se c.rt.budget :=
    ⟨rfl, rfl, rfl, by show tasksN c r < 2 ^ 64; omega, hSe, Nat.le_refl _⟩
  have hrun := fold_claims hp (jobF c r i X v q P d rk) c.rt Se c.rt.budget c.sc.tbs job c.cell (FoldBytes (jobF c r i X v q P d rk)) st1.data.dmem (ClaimNull []) hE hin hpl
  have hU := fold_use (jobF c r i X v q P d rk) _ _ hin hpl
  obtain ⟨hT0, hT⟩ := threads_few hk
  have hrt := k1.task_pre H i1 V.got (by omega) (show Se + (depth c.m0 + 8) ≤ c.S by omega)
  have hsp1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - (depth c.m0 + 8) := (congrArg BitVec.toNat k1.rsp).trans (H.sub (by omega))
  have est : (⟨st1.data, job.entry⟩ : MachineState) = st1 := by
    have e : st1.pc = Kraken.label! _ := hl1.2.2.1
    rw [show Kraken.label! _ = Host.addrOf (ke + 0) from hp.label (j := 0) rfl] at e
    cases st1
    exact congrArg _ e.symm
  have hwJ : ∀ {x}, FoldWr (jobF c r i X v q P d rk) x → FoldBytes (jobF c r i X v q P d rk) x := fun {x} hx ↦ hx.elim (fun hx ↦ .inr (.inl (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide)))))) fun hx ↦ .inr (.inr hx)
  have hlone := ClaimRunSlots.lone (m := st1.data) (σ := σ') hrun hU L k1.ready.1.2.2.2.2.1 hT0 n0 ((rg (v := .ptr 0 (688 + 8 : Nat)) (by decide +kernel)).trans (frame_ptr (k := k) (st := ⟨m, _⟩) H hrs 688)) (rg (v := .lit 0) (by decide +kernel))
    ((congrArg BitVec.toNat (rg (v := .var 21) (by decide +kernel))).trans (ofNat_word (by omega))) (by have := H.align; omega) k1.df hrt (fun x hx ↦ by
      have := k1.hole x hx (hhu x hx)
      rwa [← Option.not_isSome, clr_some i1, Option.not_isSome] at this) hJ fun cl x hc hx ↦ hx.elim .inl fun hx ↦ hwJ (claim_wr he H h hc hx)
  rw [est] at hlone
  refine hlone.mono fun st2 h2 ↦ h2.elim (fun h2 ↦ (no_stop h2).elim) ?_
  rintro ⟨σ2, bs, R⟩
  have hcl : ClaimOf c.T (tasksN c r) ⟨0, tasksN c r, 0⟩ := ⟨n0, Nat.le_refl _, hT0⟩
  obtain rfl : bs = [] := R.val.1
  have hstk : ∀ x, InRange (rspOf st1.data) 8 x → scratchRet c.m0 c.S x := fun x hx ↦ H.stkR.mpr (by rw [inRange_iff (by omega), hsp1] at hx; omega)
  obtain ⟨k2, i2, sv, f2, -, w2⟩ := task_call_new (own' := slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (bs := []) H k1 i1 V.got (by omega) R.post R.gift R.live R.df R.hole R.rsp
    (fun x hx ↦ hx.imp_left fun hx ↦ wr_held he H S (claim_wr he H h hcl hx)) (fun b hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl hb) (own_nodup hk) fun b hb ↦ absurd hb List.not_mem_nil
  have rr : ∀ r v, calleeSaved r = true → wAlone.S1.reg r = some v → reg st2.data r = v.eval (aloneT.envAt k (gh c vs) m) := fun r v hc hx ↦ (sv r hc).trans (rg hx)
  have e2 : ∀ {x}, FoldBytes (jobF c r i X v q P d rk) x → (clr (itOf c) st2.data).dmem.get? x = st2.data.dmem.get? x := fun hx ↦ clr_off (same _ hx).1
  have hpc2 : st2.pc = Host.addrOf (k + 4346) := R.pc.trans hl1.2.2.2
  refine .inl ⟨hpc2, σ2, lines, ran_of (L := []) he H h i2 k2 ⟨(sv .rbp rfl).trans s1.rbp, ?_, fun b hb x hx hn ↦ ?_, fun x hx ↦ (w2 x hx).trans (s1.own x hx)⟩ ⟨⟨[⟨0, tasksN c r, 0⟩], ⟨rfl, n0, Nat.le_refl _, hT0, Nat.le_refl _⟩, fun w hw ↦ ?_⟩, fun t ht u hu ↦ ?_⟩
    ((rr .r12 (.var 20) rfl (by decide +kernel)).trans S.r12.symm) ((rr .r14 (.var 22) rfl (by decide +kernel)).trans S.r14.symm) ((rr .r15 (.var 19) rfl (by decide +kernel)).trans S.r15.symm)⟩
  · exact (s1.frame.trans f2).mono (by decide)
  · obtain ⟨a1, a2, a3, a4⟩ := (Evals.rd_own H k1 i1 hb (Nat.le_refl _)).byte x hx
    rw [clr_off a3]
    refine (R.post.2.2.2.1 x fun hy ↦ ?_).trans ((clr_off a3).symm.trans (s1.blocks b hb x hx))
    rcases hy with hy | hy | hy | hy
    · exact a2 hy
    · exact a1 (H.stkR.mpr (by have := (k1.callee_stk H (by omega)).mp hy; omega))
    · exact hy.elim (fun hy ↦ hn (claim_wr he H h hcl hy)) fun hy ↦ a1 (hstk x hy)
    · exact some_not_none a4 hy
  · refine hU.keep w _ _ _ (R.slot w hw) fun x hx ↦ ?_
    rcases hx with hx | ⟨b, hb, -⟩
    · exact e2 (hpl.slot w hw x hx).1
    · exact absurd hb List.not_mem_nil
  · have hu2 : u < 2 * quarterOf c r i d := pairVecs_lt hu
    refine x8At_agree (R.val.2 t (ProverAsm.Bus.X64.Table.mem_tasksOf.mpr ⟨Nat.zero_le _, by show t < 0 + (tasksN c r - 0); omega⟩) u hu) fun x hx ↦ e2 (.inr (.inl ?_))
    exact inRange_sub (o := 192 * u) (by show _ ≤ 192 * (4 * quarterOf c r i d); omega) (by show 192 * (4 * quarterOf c r i d) ≤ _; omega) hx

end

#guard_axioms fold_alone

end ProverAsm.Bus.X64.Table.Prove.Bind
