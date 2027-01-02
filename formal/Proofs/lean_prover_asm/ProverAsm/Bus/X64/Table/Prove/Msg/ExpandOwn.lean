module

public import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandSite
public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Runtime.X64.LoneSlots
import ProverAsm.Bus.X64.Table.Prove.Msg.OwnCallWalk
import all ProverAsm.Bus.X64.Table.Prove.Msg.OwnCallWalk
import ProverAsm.Bus.X64.Table.Jobs.ExpClaims
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Heavy

/-!
# A table's first active round: `expand`'s job by the thread itself (2343 to 2351)

- `own_sees`: the job's bytes at the entry of the trampoline.
- `expand_own`: the call, to the cut after the job, or to a refused allocation.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

section
variable [Host] {c : TCall} {k r i Se : Nat} {g q v s : BitVec 64} {rs : List (BitVec 64)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m1 : MachineData}

/-- **At the trampoline's entry** the job's bytes are as before, and off the runtime, the GOT slots and the claim's stack; so is the thread's number. -/
theorem own_sees (he : Entry c) (H : HomeC c) (h : Busy c r i g q rs v s σ' lines P d sp bytes pv m) (k1 : KeptC c (depth c.m0 + 8) σ' lines (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv) (clr (itOf c) m1))
    (i1 : (m1.dmem.get? (itOf c)).isSome) (s1 : Stay c [] (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv) (clr (itOf c) m) (clr (itOf c) m1)) (hS : Se + (depth c.m0 + 8) ≤ c.S) :
    LoneSees Se (jobJ (jobX c r i g q rs v s P d)) c.cell σ' m1 ∧ ∀ x, jobJ (jobX c r i g q rs v s P d) x → x ≠ itOf c ∧ m1.dmem.get? x = (clr (itOf c) m).dmem.get? x := by
  have hk := h.keptC H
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
  -- Each byte of the job, by where it is.
  have pb : ∀ {x}, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem x → PoolByte c.σ c.T c.pool c.wp c.cell c.sc c.m0 x := fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inl hx)
  have key : ∀ x, jobJ (jobX c r i g q rs v s P d) x → ((m1.dmem.get? x).isSome ∧ ¬ σ'.own x ∧ GotApart x 1 ∧ ¬ scratchRet m1 Se x) ∧ (x ≠ itOf c ∧ m1.dmem.get? x = (clr (itOf c) m).dmem.get? x) ∧ ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem x) := by
    intro x hx
    have ownb : ∀ {b : BitVec 64 × Nat}, b ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv → InRange b.1 b.2 x →
        ((m1.dmem.get? x).isSome ∧ ¬ σ'.own x ∧ GotApart x 1 ∧ ¬ scratchRet m1 Se x) ∧ (x ≠ itOf c ∧ m1.dmem.get? x = (clr (itOf c) m).dmem.get? x) ∧ ¬ (DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem x) := fun {b} hb hx ↦ by
      have R := Evals.rd_own H k1 i1 hb (Nat.le_refl _)
      obtain ⟨a1, a2, a3, a4⟩ := R.byte x hx
      exact ⟨⟨a4, a2, got_point R.got hx, fun hy ↦ a1 (stk x hy)⟩, ⟨a3, (clr_off a3).symm.trans (s1.blocks b hb x hx)⟩, fun hp ↦ k1.own_pool H hb hx (pb hp)⟩
    rcases hx with ⟨t, ht, hx⟩ | hx
    swap
    · obtain ⟨b, hb, hin, -⟩ := made_reg H h hx
      exact ownb hb hin
    rcases objs_kind he H h.slots ht with ⟨o, n, rfl, ho⟩ | ht | ht
    · have ho' : o + n ≤ 3840 := (by decide : ∀ p ∈ expFr, p.1 + p.2 ≤ 3840) (o, n) ho
      have hv := H.gf_nat (o := o) (by omega)
      obtain ⟨j, hj, rfl⟩ : ∃ j < n, x = gf c.m0 (o + j) := ⟨_, hx, by rw [gf_add]; exact eq_add_off.symm⟩
      have hst : scratchRet c.m0 c.S (gf c.m0 (o + j)) := H.slot_stk (by omega)
      have hv' := H.gf_nat (o := o + j) (by omega)
      have hne : gf c.m0 (o + j) ≠ itOf c := fun e ↦ H.taskOff.1 (show scratchRet c.m0 c.S (itOf c) from e ▸ hst)
      have hm := k1.stk_map H hst
      rw [clr_some i1] at hm
      exact ⟨⟨hm, fun hx ↦ k1.stk_rt H hst (.inl hx), fun l hl j' hj' hx ↦ H.rt.2.2.2.2.2 l hl j' hj' (by rw [task_byte hx]; exact hst), fun hy ↦ by have := low _ hy; omega⟩,
        ⟨hne, (clr_off hne).symm.trans (s1.frame (o + j) (by omega) fun _ h ↦ by cases h)⟩, fun hp ↦ (H.poolByte (pb hp)).1 hst⟩
    · obtain ⟨b, hb, hin⟩ := ht.2 x hx
      exact ownb ((made_blocks H h).2.2.2 b hb).1 hin
    · obtain ⟨R, R2⟩ := Evals.rd_ro he H k1 i1 ht
      obtain ⟨a1, a2, a3, a4⟩ := R.byte x hx
      have e0 : (clr (itOf c) m).dmem.get? x = c.m0.dmem.get? x := (he.ro.now H hk ⟨t, ht, hx⟩).1
      exact ⟨⟨a4, a2, got_point R.got hx, fun hy ↦ a1 (stk x hy)⟩, ⟨a3, (R2 x hx).trans e0.symm⟩, he.off_shared (fun u hu ↦ inputs_sub (List.mem_singleton.mp hu ▸ ht)) x ⟨t, .head _, hx⟩⟩
  obtain ⟨⟨-, -, hz, -, -, hw, -⟩, -⟩ := k1.ready
  have num : ∀ x, InRange c.cell 8 x → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem x := fun x hx ↦ .inr (.inr (.inr (.inl hx)))
  have nit : ∀ x, InRange c.cell 8 x → x ≠ itOf c := fun x hx e ↦ (Entry.siteHome he (v := (expandVtableLabel, _)) (.head _)).reads (by have := num x hx; rw [e] at this; exact this)
  refine ⟨⟨fun x hx ↦ (key x hx).1, fun x hx ↦ ?_, hz.of_agree fun j hj ↦ (clr_off (nit _ (inRange_lt' hj))).symm, hw⟩, fun x hx ↦ (key x hx).2.1⟩
  obtain ⟨p1, p2, p3⟩ := H.poolByte (pb (.inl (num x hx)))
  refine ⟨?_, fun ho ↦ (k1.back (.inl ho)).elim p2 fun hx ↦ p3 (inr_reg hx), fun hj ↦ (key x hj).2.2 (.inl (num x hx)), fun hy ↦ p1 (stk x hy)⟩
  have := hz.byte (i := (x - c.cell).toNat) hx
  rw [eq_add_off, clr_off (nit x hx)] at this
  rw [this]
  rfl

/-- **The thread runs the job itself**: from the test of the count (2343) to the cut after the job, or to a refused allocation. -/
public theorem expand_own {ke kn : Nat} (he : Entry c) (hpc : Placed tableCode k) (hp : Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code ke) (hpn : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code kn)
    (L : LoneLib c.rt (c.sc.tbs 0)) (hSe : expandFrame + 40 ≤ Se) (hb : expandFrame + c.rt.budget ≤ Se) (hhu : HoleUnmapped c.m0.dmem) (hS : Se + drainFrame + 3840 + 120 ≤ c.S) :
    Stretch k 2343 (fun m ↦ Busy c r i g q rs v s σ' lines P d sp bytes pv m ∧ Empties (clr (itOf c) m).dmem s c.T ∧ SlotRegs c s m)
      fun st ↦ At k 2351 (fun m ↦ ∃ σ1 l1, Swept c r i g q rs v s σ1 l1 P d sp bytes pv m) st ∨ ClaimNull (expandCalls ke) st := by
  rintro m ⟨h, hem, hg⟩
  have H : HomeC c := he.home (by omega)
  have eB : LocalArea.bytes = 3840 := rfl
  have hdp := H.depth
  have V := Entry.siteHome he (v := (expandVtableLabel, _)) (.head _)
  have hk := h.keptC H
  have hS' : Se + drainFrame + 8 + depth c.m0 ≤ c.S := by omega
  obtain ⟨n0, n1⟩ := tasks_le he h.slots.job
  obtain ⟨b1, b2, b3, b4⟩ := made_blocks H h
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (tasksN c r)]
  have hrs : ownCallT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have h32 : FW c m 32 _ := (frame_busy H (by decide)).mp (h.slots.job.run.nat 8 rfl (Nat.lt_trans n1 (by decide)))
  refine busy_walk 2 (st := ⟨m, _⟩) H hk h.some h.slots.job.buf.ent.act.turn.body.rbp hpc wOwnCall hrs trivial trivial (fun r hr ↦ by rw [hrs] at hr; cases hr) rfl rfl trivial ⟨frame_in H hrs (.ofNat h32), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 q1 k1 i1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 q1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · have e := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 0) = true at e
    rw [show CmpOp.eq.apply .W64 (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 0) = decide (BitVec.ofNat 64 (tasksN c r) = BitVec.ofNat 64 0) from eq64 _ _, decide_eq_true_eq] at e
    have := congrArg BitVec.toNat e
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ tasksN c r = 0; omega)
  have rg := fun {q v} (hx : wOwnCall.S1.reg q = some v) ↦ tmpl_reg hl1 hx
  obtain ⟨hJ, same⟩ := own_sees he H h k1 i1 s1 (Se := Se) (by omega)
  have hpl' := places_at he H h hS'
  have hin : (jobX c r i g q rs v s P d).In st1.data.dmem := by
    have h0 := in_at he H h.slots h.env hem
    exact h0.agree (fun x hx ↦ (same x (.inl hx)).2) fun w hw x hx ↦ (same x (.inr (made_slot h0.slotsEnd hw hx))).2
  let job : Job := ⟨gf c.m0 1472, 0, tasksN c r, Host.addrOf (ke + 0)⟩
  have hE : ProverAsm.Bus.X64.Table.Entered c.rt ke job (jobX c r i g q rs v s P d).data (taskCount (jobX c r i g q rs v s P d).blocks taskBlocks) expandFrame Se (max 40 c.rt.budget) :=
    ⟨rfl, rfl, rfl, by show tasksN c r < 2 ^ 64; omega, by omega, Nat.le_max_right _ _⟩
  have hrun := expand_claims hp hpn (jobX c r i g q rs v s P d) c.rt Se (max 40 c.rt.budget) c.sc.tbs job c.cell (jobJ (jobX c r i g q rs v s P d)) st1.data.dmem (ClaimNull (expandCalls ke)) (Nat.le_max_left _ _) (fun _ h ↦ h) hE hin hpl'
  have hU := expand_use (jobX c r i g q rs v s P d) _ _ hin hpl'
  obtain ⟨hT0, hT⟩ := threads_few hk
  have hrt := k1.task_pre H i1 V.got (by omega) (show Se + (depth c.m0 + 8) ≤ c.S by omega)
  have W_in : ∀ cl x, ClaimOf c.T (tasksN c r) cl → (jobX c r i g q rs v s P d).W cl x → Made (jobX c r i g q rs v s P d) x := fun cl x hc hx ↦
    hx.elim (made_slot hin.slotsEnd hc.2.2) fun ⟨_, _, _, hu, hx⟩ ↦ made_vec hin.stateEnd hu hx
  have hr0 := H.rsp
  have hsp1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - (depth c.m0 + 8) := (congrArg BitVec.toNat k1.rsp).trans (H.sub (by omega))
  have est : (⟨st1.data, job.entry⟩ : MachineState) = st1 := by
    have e : st1.pc = Kraken.label! _ := hl1.2.2.1
    rw [show Kraken.label! _ = Host.addrOf (ke + 0) from hp.label (j := 0) rfl] at e
    cases st1
    exact congrArg _ e.symm
  have hlone := ClaimRunSlots.lone (m := st1.data) (σ := σ') hrun hU L k1.ready.1.2.2.2.2.1 hT0 n0 ((rg (v := .ptr 0 1480) (by decide +kernel)).trans (frame_ptr (k := k) (st := ⟨m, _⟩) H hrs 1472)) (rg (v := .lit 0) (by decide +kernel))
    ((congrArg BitVec.toNat (rg (v := .var 21) (by decide +kernel))).trans (ofNat_word (by omega))) (by have := H.align; omega) k1.df hrt (fun x hx ↦ by
      have := k1.hole x hx (hhu x hx)
      rwa [← Option.not_isSome, clr_some i1, Option.not_isSome] at this) hJ fun cl x hc hx ↦ hx.elim .inl fun hx ↦ .inr (W_in cl x hc hx)
  rw [est] at hlone
  refine hlone.mono fun st2 h2 ↦ h2.elim (fun h2 ↦ .inl (.inr h2)) ?_
  rintro ⟨σ2, bs, R⟩
  let hs := heldBy (jobX c r i g q rs v s P d) st2.data.dmem
  have hcl : ClaimOf c.T (tasksN c r) ⟨0, tasksN c r, 0⟩ := ⟨n0, Nat.le_refl _, hT0⟩
  have hhs : ∀ b ∈ hs, b ∈ bs := fun b hb ↦ by
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · exact R.held b hb
    · rw [R.empty w (List.mem_range.mp hw) (by omega)] at hb
      cases hb
  have hnd : hs.Nodup := heldBy_nodup fun w hw w' hw' hne b hb hb' ↦ by
    by_cases h0 : w = 0
    · rw [R.empty w' hw' (by omega)] at hb'
      cases hb'
    · rw [R.empty w hw h0] at hb
      cases hb
  have hmade : ∀ x, (jobX c r i g q rs v s P d).W ⟨0, tasksN c r, 0⟩ x → ∃ b ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv, InRange b.1 b.2 x ∧ (b = (v, 384 * sideOf c r i d) ∨ b = (s, slotBytes * c.T)) := fun x hx ↦
    made_reg H h (W_in _ x hcl hx)
  obtain ⟨k2, i2, sv, f2, o2, w2⟩ := task_call_new (own' := ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: hs) P d pv) (bs := ownE c i g q rs [] P d pv) H k1 i1 V.got (by omega) R.post R.gift R.live R.df R.hole R.rsp
    (fun x hx ↦ hx.imp_left fun hx ↦ let ⟨b, hb, hin, _⟩ := hmade x hx; ⟨b, hb, hin⟩) (fun b hb ↦ (R.new b hb).2) (fun b hb ↦ (List.mem_append.mp (ownE_hs.mem_iff.mp hb)).imp_right (hhs b))
    (ownE_hs.nodup_iff.mpr (List.nodup_append.mpr ⟨own_nodup hk, hnd, fun a ha b hb e ↦ (R.new b (hhs b hb)).1 (e ▸ k1.own.live a ha)⟩)) fun b hb ↦ by
      obtain ⟨m1, m2, m3⟩ := b4 b hb
      refine ⟨m1, fun x hx hy ↦ ?_⟩
      rcases hy with hy | hy
      · obtain ⟨b', hb', hin', e'⟩ := hmade x hy
        have e := own_eq hk m1 hb' hx hin'
        exact e'.elim (fun e' ↦ m2 (e.trans e')) fun e' ↦ m3 (e.trans e')
      · refine k1.own_stk H m1 hx (H.stkR.mpr ?_)
        rw [inRange_iff (by omega), hsp1] at hy
        omega
  have s2 : Stay c [] (ownE c i g q rs [] P d pv) (clr (itOf c) st1.data) (clr (itOf c) st2.data) := ⟨sv .rbp rfl, f2, o2, w2⟩
  have s12 : Stay c [] (ownE c i g q rs [] P d pv) (clr (itOf c) m) (clr (itOf c) st2.data) := (s1.sub fun b hb ↦ (b4 b hb).1).trans s2 fun _ h ↦ h
  have rr : ∀ r, calleeSaved r = true → wOwnCall.S1.reg r = some (.reg r) → reg st2.data r = reg m r := fun r hc hx ↦ (sv r hc).trans (rg hx)
  have hJ' : ∀ x, Made (jobX c r i g q rs v s P d) x → (clr (itOf c) st2.data).dmem.get? x = st2.data.dmem.get? x := fun x hx ↦ clr_off (same x (.inr hx)).1
  have hh := heldBy_keep hin.slotsEnd hJ'
  refine .inl (.inl ⟨R.pc.trans hl1.2.2.2, σ2, lines, ?_⟩)
  exact
    { buf := by rw [hh]; exact h.slots.job.buf.stay he H s12 k2 (fun _ hb ↦ hb) (rr .r14 rfl (by decide +kernel)) (rr .r12 rfl (by decide +kernel))
      done := ⟨[⟨0, tasksN c r, 0⟩], (⟨show Tiles c.T 0 (tasksN c r) [⟨0, tasksN c r, 0⟩] from ⟨rfl, n0, Nat.le_refl _, hT0, Nat.le_refl _⟩, R.slot, fun cl hc ↦ by obtain rfl := List.mem_singleton.mp hc; exact R.val⟩ : SlotsDone (jobX c r i g q rs v s P d) (tasksN c r) _ st2.data.dmem).keep hin.slotsEnd hin.stateEnd hJ'⟩
      words := ⟨s12.word (os := [1248]) (by decide) (by decide) h.slots.words.1, s12.word (os := [1064]) (by decide) (by decide) (h.env.nat 0 rfl (by omega)), s12.word (os := [1072]) (by decide) (by decide) (h.env.get 1 rfl), s12.word (os := [352]) (by decide) (by decide) h.slots.words.2.2.2, s12.word (os := [528]) (by decide) (by decide) (h.slots.job.run.get 0 rfl)⟩
      align := h.slots.align
      some := i2
      regs := ⟨(rr .r15 rfl (by decide +kernel)).trans hg.r15, (rr .r13 rfl (by decide +kernel)).trans hg.r13⟩
      rbx := (rr .rbx rfl (by decide +kernel)).trans h.slots.rbx }

end

#guard_axioms expand_own

end ProverAsm.Bus.X64.Table.Prove.Msg
