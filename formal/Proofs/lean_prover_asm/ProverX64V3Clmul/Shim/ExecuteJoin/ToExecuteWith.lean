import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverAsm.Runtime.X64.OutFrame
import ProverAsm.Runtime.X64.Hrk.Steps
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Heavy

/-!
# `cpu::execute::execute` up to its call of `execute_with` (x86-64)

**`to_execute_with`**: `ToExecuteWith`. The code saves RBX, writes an empty `Vec` to its frame of 48 bytes, puts its address into R9 and calls. So the call has the caller's arguments and memory, and all of `execute_with`'s precondition comes from the caller's (`AtExecute`).

The walk of the code is `wCore`, its one leaf. Its region `0` is the frame with the return address of `cpu::execute::execute` above it.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (ProgramRepr fieldOf)
open ProverAsm.Model.End.Repr (callRepr)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff stackOk_mapped)
open ProverAsm.Runtime.Hrk (walk_run rets_ok wfRo_split word_written)

set_option Elab.async false

/-- The entry. Region `0`: the frame of 48 bytes and the return address. -/
def coreS : SState := init [56] [(.rsp, .ptr 0 48)]

sym_walk wCore := run ProverX64V3Clmul.Execute.ExecuteExecute.code ProverX64V3Clmul.Execute.ExecuteExecute.jumpTargets [] 0 coreS

/-- **`cpu::execute::execute` up to its call of `execute_with`.** -/
theorem to_execute_with [Host] : ToExecuteWith := by
  intro c k ke σ M t p bl m2 hAll hp hc h
  obtain ⟨hrt, hcall, hprog, hlive, hoffs, hsl, ⟨wbl, hwit, hwoff⟩, hlen, hpub, -, hobjs, ⟨hg1, hg2⟩, hal⟩ := id h.args
  have hroom := hc.room.start
  have hS : c.Te + 48 ≤ c.S := by
    show c.S - coreFrame + 48 ≤ c.S
    unfold Call.S coreFrame entryFrame at *
    omega
  have h1 := hrt.1.1
  have h2 := hrt.1.2.1
  have hb : (rspOf m2 - 48#64).toNat = (rspOf m2).toNat - 48 := toNat_sub_of_le (S := 48) (by omega)
  have hmine : ∀ i < 56, scratchRet m2 c.S (rspOf m2 - 48#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  let env : Env := Env.ofMachine m2 [(rspOf m2 - 48#64, 56)] (fun _ ↦ 0) (Host.addrOf (ke + 8)).toBitVec
  have hwf : env.WFRo := wfRo_split [(rspOf m2 - 48#64, 56)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨fun i hi ↦ stackOk_mapped hrt.1 (hmine i hi), by show (rspOf m2 - 48#64).toNat + 56 ≤ 2 ^ 64; omega⟩) (List.pairwise_singleton _ _) nofun
  have hm0 : Match env coreS m2 := match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩ (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  refine walk_run hp wCore hwf (rets_ok (j := 8) rfl rfl) (hp.label (j := 0) rfl) hm0 [(0, 0, 48)] (fun lf hlf ↦ ?_) fun lf hlf st g hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · heavy_decide
  obtain ⟨hm, -, hpc, hret⟩ := g
  have hk : NativeRustcX64.Kept m2.dmem st.data.dmem := hk
  have hsame : ∀ q, ¬ InRange (rspOf m2 - 48#64) 48 q → st.data.dmem.get? q = m2.dmem.get? q := fun q hq ↦ hs q fun ⟨x, hx, b, sz, hb', h3, h4⟩ ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    cases hb'
    refine hq ?_
    rw [Sym.inRange_iff (by omega)]
    simp only at h3 h4
    omega
  generalize hd : st.data = m at *
  have hfr : ∀ q, InRange (rspOf m2 - 48#64) 48 q → scratchRet m2 c.S q := fun q hq ↦ by
    rw [Sym.inRange_iff (by omega)] at hq
    rw [scratchRet_iff h1 h2]
    omega
  have hkeep : ∀ q, ¬ scratchRet m2 c.S q → m.dmem.get? q = m2.dmem.get? q := fun q hq ↦ hsame q fun h ↦ hq (hfr q h)
  have hsp : rspOf m = rspOf m2 - BitVec.ofNat 64 48 := (hm.regs .rsp (.ptr 0 0) (by heavy_decide)).trans (BitVec.add_zero _)
  have hr9 : reg m .r9 = rspOf m2 - 32#64 := (hm.regs .r9 (.ptr 0 16) (by heavy_decide)).trans (by show rspOf m2 - 48#64 + 16#64 = _; bv_omega)
  have hregs : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbx, .rbp, .r12, .r13, .r14, .r15], reg m r = reg m2 r := fun r hr ↦
    hm.regs r (.reg r) ((by heavy_decide : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbx, .rbp, .r12, .r13, .r14, .r15], wCore.S0.reg r = some (.reg r)) r hr)
  have e1 := hregs .rdi (by simp)
  have e2 := hregs .rsi (by simp)
  have e3 := hregs .rdx (by simp)
  have e4 := hregs .rcx (by simp)
  have e5 := hregs .r8 (by simp)
  have word : ∀ (o : Nat) (v : Sym), o + 8 ≤ 56 → (∀ i < 8, findWrite 0 (o + i) wCore.S0.mem = some (v, i)) → ProverAsm.Runtime.WordAt m.dmem (rspOf m2 - 48#64 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun o v ho hw ↦
    word_written hm (b := rspOf m2 - 48#64) (sz := 56) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have f0 : fieldOf m.dmem (reg m .r9) 0 = 0 := by
    have h := (word 16 (.lit 0) (by decide) (by heavy_decide)).2
    rw [hr9]
    show wordOf _ (rspOf m2 - 32#64 + 0#64) 8 = 0
    rw [show rspOf m2 - 32#64 + 0#64 = rspOf m2 - 48#64 + BitVec.ofNat 64 16 by bv_omega]
    exact h
  have f1 : fieldOf m.dmem (reg m .r9) 1 = 8 := by
    have h := (word 24 (.lit 8) (by decide) (by heavy_decide)).2
    rw [hr9]
    show wordOf _ (rspOf m2 - 32#64 + 8#64) 8 = 8
    rw [show rspOf m2 - 32#64 + 8#64 = rspOf m2 - 48#64 + BitVec.ofNat 64 24 by bv_omega]
    exact h
  have f2 : fieldOf m.dmem (reg m .r9) 2 = 0 := by
    have h := (word 32 (.lit 0) (by decide) (by heavy_decide)).2
    rw [hr9]
    show wordOf _ (rspOf m2 - 32#64 + 16#64) 8 = 0
    rw [show rspOf m2 - 32#64 + 16#64 = rspOf m2 - 48#64 + BitVec.ofNat 64 32 by bv_omega]
    exact h
  -- the call's stack and the `Vec` are on the caller's stack
  have hdown : ∀ q, scratchRet m c.Te q → scratchRet m2 c.S q := fun q hq ↦ X64.OutFrame.scratchRet_callee hrt hS hsp hq
  have hv : (rspOf m2 - 32#64).toNat = (rspOf m2).toNat - 32 := toNat_sub_of_le (S := 32) (by omega)
  have hvec : ∀ q, InRange (reg m .r9) 24 q → scratchRet m2 c.S q ∧ ¬ scratchRet m c.Te q := fun q hq ↦ by
    have a1 : c.Te ≤ (rspOf m).toNat := by rw [hsp, hb]; omega
    rw [hr9, Sym.inRange_iff (by omega), hv] at hq
    rw [scratchRet_iff h1 h2, scratchRet_iff a1 (by rw [hsp, hb]; omega), hsp, hb]
    omega
  have hobj : ∀ o ∈ [(reg m2 .rdi, 296), (reg m2 .rsi, 216), (reg m2 .r8, 48)], ∀ q, InRange o.1 o.2 q → ¬ scratchRet m2 c.S q := fun o ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact ((hobjs o ho).2.2 i hi).2
  have hkrt : KeptRel (rtRel σ.own) m2.dmem m.dmem := NativeRustcX64.Kept.toRel hk
  have hgot : GotSlots σ m.dmem := by
    obtain ⟨g1, g2, g3⟩ := hrt.2.2.2.2.1
    exact ⟨fun l hl ↦ ⟨(g1 l hl).1.of_agree fun i hi ↦ hkeep _ (hrt.2.2.2.2.2 l hl i hi), (g1 l hl).2⟩, g2, g3⟩
  have hpre : RtPre c.rt c.Te σ m := X64.OutFrame.rtpre_callee hrt hS hsp hkrt (c.rt.inv_frame _ _ _ hrt.2.1 fun q hq ↦ hkeep q fun h ↦ hrt.2.2.2.1 q h hq) hgot
  have hinv : ∀ b ∈ wbl, ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = m2.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ hkeep _ ((hwoff b hb).2 i hi)
  have hV := h.memory.shared
  have hVm : ∀ q, HeldMem σ (shared c M t) q → ¬ scratchRet m2 c.S q ∧ ∀ o ∈ [(reg m2 .rdi, 296), (reg m2 .rsi, 216), (reg m2 .r8, 48)], ¬ InRange o.1 o.2 q := hV.2
  have hnowrap : NoWrap (reg m .r9) 24 := by rw [hr9]; show _ + 24 ≤ 2 ^ 64; omega
  have hvap : ∀ o ∈ [(reg m2 .rdi, 296), (reg m2 .rsi, 216), (reg m2 .r8, 48)], 0 < o.2 → Apart o.1 o.2 (reg m .r9) 24 := fun o ho h0 ↦
    ProverAsm.Runtime.Hrk.apart_of_off h0 (by decide) (hobjs o ho).2.1 hnowrap fun i hi hin ↦ ((hobjs o ho).2.2 i hi).2 (hvec _ hin).1
  have hvgot : GotApart (reg m .r9) 24 := fun l hl i hi hin ↦ hrt.2.2.2.2.2 l hl i hi (hvec _ hin).1
  have hhole : HoleUnmapped m.dmem := fun q hq ↦ by
    have h0 := h.memory.hole q hq
    rw [hsame q fun hx ↦ ProverAsm.Runtime.not_none_of_some (stackOk_mapped hrt.1 (hfr q hx)) h0]
    exact h0
  have hwitm : WitnessIn (callRepr.only (· = p)) m.dmem (reg m .rdx).toNat p.decoded.witness wbl := fun d' hd' ↦ by
    rw [e3]
    exact hwit d' fun b hb i hi ↦ (hd' b hb i hi).trans (hinv b hb i hi)
  have hcallpre : ExecuteWithPre (callRepr.only (· = p)) c.rt c.Te σ c.x p bl m := by
    refine ⟨hpre, hm.df.trans hcall.df, ?_, hlive, fun b hb i hi hq ↦ hoffs b hb i hi (hdown _ hq), hwitm _ fun _ _ _ _ ↦ rfl,
      ⟨wbl, hwitm, fun b hb ↦ ⟨(hwoff b hb).1, fun i hi ↦ ⟨fun hq ↦ (hwoff b hb).2 i hi (hdown _ hq), fun hq ↦ (hwoff b hb).2 i hi (hvec _ hq).1⟩⟩⟩, by rw [e4]; exact hlen, fun j hj ↦ ?_, f0, f2, fun o ho ↦ ?_, ?_, ?_⟩
    · rw [e2]
      refine ProverAsm.Model.End.programAt_only.2 ⟨ProgramRepr.programAt_copy (PR := callRepr) hprog (fun i hi ↦ hkeep _ ?_) fun b hb i hi ↦ hkeep _ (hoffs b hb i hi), rfl⟩
      exact ((hobjs (reg m2 .rsi, 216) (by simp)).2.2 i hi).2
    · rw [e5, ← hpub j hj]
      unfold fieldOf
      refine wordOf_congr fun i hi ↦ ?_
      rw [addr_add]
      exact hkeep _ ((hobjs (reg m2 .r8, 48) (by simp)).2.2 _ (by omega)).2
    · have old : ∀ o ∈ [(reg m2 .rdi, 296), (reg m2 .rsi, 216), (reg m2 .r8, 48)], Mapped m.dmem o.1 o.2 ∧ NoWrap o.1 o.2 ∧ ∀ i < o.2, ¬ σ.own (o.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m c.Te (o.1 + BitVec.ofNat 64 i) := fun o ho ↦
        ⟨fun i hi ↦ hk _ ((hobjs o ho).1 i hi), (hobjs o ho).2.1, fun i hi ↦ ⟨((hobjs o ho).2.2 i hi).1, fun hq ↦ ((hobjs o ho).2.2 i hi).2 (hdown _ hq)⟩⟩
      simp only [e1, e2, e5, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact old _ (by simp)
      · exact old _ (by simp)
      · exact old _ (by simp)
      · refine ⟨fun i hi ↦ hk _ (stackOk_mapped hrt.1 (hvec _ (inRange_add hi)).1), hnowrap, fun i hi ↦ ⟨fun hq ↦ hrt.2.2.2.1 _ (hvec _ (inRange_add hi)).1 hq, (hvec _ (inRange_add hi)).2⟩⟩
    · refine ⟨fun o ho ↦ ?_, fun o ho ↦ ?_, fun b hb i hi hq ↦ hoffs b hb i hi (hvec _ hq).1, by rw [f1]; decide, by rw [e2]; exact hg2⟩
      · rw [e1, e2, e5] at ho
        exact hvap o ho (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl <;> exact Nat.succ_pos _)
      · simp only [e1, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hg1
        · exact hvgot
    · rw [hsp, show (rspOf m2 - BitVec.ofNat 64 48).toNat = _ from hb]
      omega
  have hsh : SharedAt (vocab c σ m2) c.Te σ (shared c M t) [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] m := by
    have hA : (vocab c σ m2).Sh.At σ m2.dmem (shared c M t) := tabled_start (vocab_restart hV.1)
    have hoff := (vocab c σ m2).Sh.off hA
    refine ⟨(vocab c σ m2).Sh.step hA ⟨rfl, rfl⟩ hpre.2.2.1 (fun q hq ↦ hkeep q (hVm q (.inl hq)).1) (fun q hq ↦ (hoff q hq).2.1) (fun _ h _ ↦ h) fun _ h ↦ .inl h, fun q hq ↦ ⟨fun hx ↦ (hVm q hq).1 (hdown q hx), fun o ho hx ↦ ?_⟩⟩
    simp only [e1, e2, e5, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact (hVm q hq).2 _ (by simp) hx
    · exact (hVm q hq).2 _ (by simp) hx
    · exact (hVm q hq).2 _ (by simp) hx
    · exact (hVm q hq).1 (hvec q hx).1
  have hin : InputsOff (callRepr.only (· = p)) (shared c M t) (InRange (reg m .r9) 24) c.Te σ p bl m := by
    obtain ⟨g1, wb, g2, g3⟩ := h.memory.inputs
    refine ⟨g1, wb, fun d' hd' ↦ ?_, fun b hb ↦ ⟨(g3 b hb).1, (g3 b hb).2.1, fun i hi ↦ ⟨fun hq ↦ ((g3 b hb).2.2 i hi).1 (hdown _ hq), fun hq ↦ ((g3 b hb).2.2 i hi).1 (hvec _ hq).1⟩⟩⟩
    rw [e3]
    exact g2 d' fun b hb i hi ↦ (hd' b hb i hi).trans (hkeep _ ((g3 b hb).2.2 i hi).1)
  have hZ : ∀ q, scratchRet m2 c.S q → HeapByte (coreWrites c σ M t m2) σ m2 q := fun q hq ↦ .inr (.inr (.inr (.inl (.inl hq))))
  have hZo : ∀ o ∈ [(reg m2 .rdi, 296), (reg m2 .rsi, 216), (reg m2 .r8, 48)], ∀ q, InRange o.1 o.2 q → HeapByte (coreWrites c σ M t m2) σ m2 q := fun o ho q hq ↦ .inr (.inr (.inr (.inl (.inr ⟨o, ho, hq⟩))))
  have hrun : RunSeg (coreWrites c σ M t m2) σ m2 σ m := {
    own := fun q hq ↦ .inl hq
    live := fun b hb q hq ↦ .inr (.inr ⟨b, hb, hq⟩)
    gone := fun q hq ↦ .inr (.inl (Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 fun hx ↦ ProverAsm.Runtime.not_none_of_some (hk q hx) hq)))
    same := fun q hq ↦ hkeep q fun hx ↦ hq (hZ q hx)
    hole := fun q hq _ ↦ hhole q hq }
  have hnot : ∀ q, scratchRet m2 c.S q → ¬ SrcByte σ m2 q := fun q hq hx ↦ by
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact hrt.2.2.2.1 q hq hx
    · exact ProverAsm.Runtime.not_none_of_some (stackOk_mapped hrt.1 hq) hx
    · exact (h.places.live b hb q hx).1 hq
  refine .done _ { pc := hpc, ret := hd ▸ hret, rsp := hd ▸ hsp, regs := hd ▸ hregs, lanes := hd ▸ ⟨hr9, hr9 ▸ f0⟩, rbx := ?_, same := hd ▸ hsame, pre := hd ▸
    { pre := hcallpre, shared := hsh, inputs := hin, seg := ⟨hrun, fun q hq ↦ ?_⟩, reads := fun q ⟨o, ho, hq⟩ ↦ .inl ?_, held := fun q hq ↦ .inr (.inr (.inr (.inr hq))), notSrc := fun q hq ↦ hnot q (hq.elim (hdown q) fun h ↦ (hvec q h).1) } }
  · rw [hd]
    have h := word 40 (.reg .rbx) (by decide) (by heavy_decide)
    rw [show rspOf m2 - 48#64 + BitVec.ofNat 64 40 = rspOf m2 - 8#64 by bv_omega] at h
    exact h
  · rcases hq with hq | ⟨o, ho, hq⟩
    · exact hZ q (hdown q hq)
    · simp only [e1, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact hZo _ (by simp) q hq
      · exact hZ q (hvec q hq).1
  · simp only [e2, e5, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hZo _ (by simp) q hq
    · exact hZo _ (by simp) q hq

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.to_execute_with
