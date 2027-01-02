module

public import ProverAsm.Bus.X64.Balance.Share.Slots
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Runtime.X64.RtFrame
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The copy of the weights in `leaf::prove_balance` (directives 5482 to 5489)

- `Pre.copy`: `memcpy` of 384 bytes between two held blocks, from its entry in the body to its return.
- `copy_step`: the weights are in the new buffer (`AtSum`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Bus.X64.Balance.Share
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim dot)

set_option Elab.async false

@[expose] public section

/-- **The share's sum** (directives 5489 to 5568): the weights are in `wb`, which is in R13, and the slots in `sb`. -/
structure AtSum [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (sb wb : BitVec 64) (m : MachineData) : Prop where
  pre : Pre c F z Fs Cs pv s sp bytes σ' lines [(wb, 384), (sb, 384)] m
  r13 : reg m .r13 = wb
  buf : FW c m 56 sb.toNat
  weights : EsAt m.dmem wb s.w
  slots : EsAt m.dmem sb (theSlots c s).toList

end

public section

section
variable [Host] {k S0 Sw j : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge}
  {bytes : List UInt8} {sb wb : BitVec 64}

/-- **The weights are copied** (directives 5482 to 5489), and the blocks beside change their order. -/
theorem copy_step (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hp : Placed balanceCode k) (h : AtCopy c F z Fs Cs pv s sp bytes σ' lines sb wb st.data) (hpc : st.pc = Host.addrOf (k + 5482)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5489) ∧ AtSum c F z Fs Cs pv s sp bytes σ' lines sb wb st'.data) st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have H := hE.home
  have hb := h.pre.ctx.body
  have msym : "memcpy" ∈ runtimeSyms := by decide +kernel
  obtain ⟨hg, hgw⟩ := got_region hE hb msym
  let vs : List (BitVec 64) := [gotAddr "memcpy", wb, F.w]
  have hrs : Share.atA.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [(gotAddr "memcpy", 8)] := rfl
  refine hb.go (A := Share.atA) (vs := vs) hE hS2 hp Share.wA hrs hg (List.pairwise_singleton _ _) hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.rax, trivial⟩ ⟨⟨rfl, hgw⟩, ⟨rfl, fwin h.pre.ctx.wPtr rfl⟩, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
    ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl _ ↦ ?_, fun st1 hl _ ↦ ?_, trivial⟩
  · have := hl.2.1.1
    simp only [SBool.eval, Sym.eval] at this
    rw [and_self64] at this
    exact absurd (BitVec.eq_of_toNat_eq (of_decide_eq_true (BackWalks.eq_zero this).symm)) h.ne
  obtain ⟨g1, g2, g3⟩ := h.pre.ctx.leaf (wb := []) (bs := [(sb, 384), (wb, 384)]) (o := 0) (δ' := 8) (lim := [(0, 0, 8)]) hE hS2 hrs hg (List.pairwise_singleton _ _) hl (by decide +kernel) rfl (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide))
    (fun b hb ↦ by cases hb) fun b hb ↦ ⟨hb, List.not_mem_nil⟩
  have rdi : reg st1.data .rdi = wb := tmpl_reg (st := st) hl (v := .var 19) (by decide +kernel)
  have rsi : reg st1.data .rsi = F.w := tmpl_reg (st := st) hl (v := .var 20) (by decide +kernel)
  have rdx : (reg st1.data .rdx).toNat = 384 := congrArg BitVec.toNat (tmpl_reg (st := st) hl (v := .lit 384) (by decide +kernel))
  have r13 : reg st1.data .r13 = wb := tmpl_reg (st := st) hl (v := .var 19) (by decide +kernel)
  -- The two blocks.
  have hk := g1.call
  have hwX : (wb, 384) ∈ [(sb, 384), (wb, 384)] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hwo : (wb, 384) ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384), (wb, 384)]) := List.mem_append_right _ (List.mem_append_right _ hwX)
  have hf0 : (F.w, 384) ∈ rest0 c F z Fs Cs s := by
    simp only [rest0, Fix.blocks, Fix.blocks0, List.mem_append, List.mem_cons]
    tauto
  have hfo : (F.w, 384) ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384), (wb, 384)]) := List.mem_append_right _ (List.mem_append_left _ hf0)
  have hne : ∀ q, InRange wb 384 q → ¬ InRange F.w 384 q := fun q hq hq' ↦ (h.pre.ctx.sep hwX).2 (own_eq hk hwo hfo hq hq' ▸ hf0)
  obtain ⟨m1, m2, -⟩ := own_live hk hwo
  obtain ⟨n1, n2, -⟩ := own_live hk hfo
  obtain ⟨a1, a2⟩ := g1.allocPre (Sr := S0) (by omega) hE
  have a0 := hk.rtPre H (Sr := 0) (by decide) (by omega)
  have free : ∀ q, InRange wb 384 q → ¬ σ'.own q := fun q hq hx ↦ hk.own_rt hwo hq (.inl hx)
  have noStk : ∀ q, InRange wb 384 q → ¬ scratchRet st1.data S0 q := fun q hq hx ↦
    hk.own_stk H hwo hq (stk_ret H (hk.callee_ret (Sr := S0) H (by decide) (by omega) (Nat.lt_of_lt_of_le hx (by omega))))
  have hpre : MemcpyPre st1.data := by
    refine ⟨a0.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [rdi, rsi, rdx]
    · exact m1
    · exact n1
    · exact m2
    · exact n2
    · exact Fragment.apart_of_disjoint (by decide) (by decide) m2 n2 hne
    · have hr := a0.1.2.1
      refine Fragment.apart_of_disjoint (by decide) (by decide) m2 (by unfold NoWrap; omega) fun q hq hq' ↦ hk.own_stk H hwo hq (stk_ret H (hk.callee_ret (Sr := 0) H (by decide) (by omega) ?_))
      have e : rspOf st1.data - BitVec.ofNat 64 0 = rspOf st1.data := BitVec.sub_zero _
      unfold scratchRet
      rw [e]
      exact hq'
  obtain ⟨-, -, hcpy, -⟩ := hB.contracts.1
  have hrun := hcpy st1.data ⟨hpre, a1.1, DataRule.of_rt a2 a1 (by rw [rdi, rdx]; exact free)⟩
  rw [show (⟨st1.data, Kraken.label! "memcpy"⟩ : MachineState) = st1 by rw [← hl.2.2.1]] at hrun
  refine hrun.mono fun st2 ⟨hpc2, hsp2, hq2, hdf2⟩ ↦ ⟨hpc2.trans hl.2.2.2, ?_⟩
  have hw1 : EsAt st1.data.dmem F.w s.w := (Eqs.ofOwn g3.own (.inr ⟨_, hfo, rfl, by rw [h.pre.wLen]⟩)).es h.pre.w
  have hlen : (s.w.flatMap E.toBytes).length = 384 := by rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, h.pre.wLen]
  obtain ⟨hk2, hby⟩ := rtBack_memcpy (l := s.w.flatMap E.toBytes) a1 hq2 hdf2 (by rw [rdi, rdx]; exact fun i hi ↦ ⟨m1 i hi, free _ (inRange_lt' hi)⟩) (by rw [rdi, rdx]; exact m2) (by rw [rdi, rdx]; exact (got_at hk).2.1 _ (hk.own.live _ hwo))
    (by rw [rdx, hlen]) (by rw [rsi]; exact hw1.2) (by
      rw [rdi, hlen]
      exact fun i hi hx ↦ noStk _ (inRange_lt' hi) (Nat.lt_of_lt_of_le hx (by omega)))
  rw [rdi] at hby
  rw [rdi, rdx] at hk2
  have hsp' : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hsp2, hk.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  have mem' : ∀ b, b ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(wb, 384), (sb, 384)]) → b ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384), (wb, 384)]) := fun b hb ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto
  have perm : (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(wb, 384), (sb, 384)])).Perm (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384), (wb, 384)])) := (List.Perm.append_left _ (List.Perm.swap _ _ _)).append_left _
  have body : Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(wb, 384), (sb, 384)])) 0 st2.data :=
    g1.rtCall (old := []) (new := []) hE (Sr := S0) (by omega) hk2.post hk2.hole hsp' hk2.df (fun b ↦ by simp) (fun b hb ↦ by cases hb) (fun q hq ↦ .inr (.inr ⟨_, hwo, hq⟩)) (fun q hq ho ↦ absurd ho (free q hq)) (fun q hq ↦ hq.elim) (fun b hb ↦ by cases hb)
      (fun b hb ↦ .inl ⟨mem' b hb, List.not_mem_nil⟩) (perm.nodup_iff.mpr (own_nodup hk))
  have hsbn := own_nodup hk
  have stay : Stay c [] (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)])) st1.data st2.data := by
    refine ⟨frSame_rt H hE.args hk (Sr := S0) (by omega) hk2.post fun o ho hq ↦ ?_, ownSame_rt H hk (by decide) (Sr := S0) (by omega) hk2.post (fun b hb ↦ ?_) fun b hb q hq hq' ↦ ?_⟩
    · have hst := (slot_cases H hE.args (F := 2456) (by omega) ho).1
      exact ((hk.own_src hwo hq).elim hst.1 fun ⟨r, hr, hx⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hx⟩).elim
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      tauto
    · have hbo : b ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384), (wb, 384)]) := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        tauto
      obtain rfl := own_eq hk hbo hwo hq hq'
      have e : psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384), (wb, 384)]) = (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)])) ++ [(wb, 384)] := by simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [e] at hsbn
      exact (List.nodup_append.mp hsbn).2.2 _ hb _ (List.mem_singleton_self _) rfl
  have hps : ∀ q, InRange (balancePs c.m0) 288 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ hk2.post.2.2.2.1 q fun hx ↦ by
    have back : RtMem σ' c.T lines st1.data.dmem q → False := fun hx ↦ (hk.back hx).elim (H.ps_rt hq).2 (H.ps_blocks hq)
    rcases hx with hx | hx | hx | hx
    · exact back (.inl hx)
    · exact H.stk_blocks (stk_ret H (hk.callee_ret (Sr := S0) H (by decide) (by omega) (Nat.lt_of_lt_of_le hx (by omega)))) ⟨_, List.mem_cons_self, hq⟩
    · exact hk.own_ps H hwo hx hq
    · exact back (.inr (.inl hx))
  have hs2 : Sent c pv sp bytes σ' st2.data := g2.keep (fun _ _ h ↦ h) hps (stay.own.sub fun b hb ↦ List.mem_append_left _ hb)
  have all := (g3.sub (wb := psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(sb, 384)])) fun b hb ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto).trans stay
  refine ⟨h.pre.keep hE body hs2 (all.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) (by decide), (hk2.post.1.1 _ rfl).trans r13, all.fw h.buf (by decide) (by omega), ⟨by rw [h.pre.wLen]; exact m2, hby⟩,
    (Eqs.ofOwn all.own (.inr ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl, by rw [slots_len]⟩)).es h.slots⟩

#guard_axioms copy_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
