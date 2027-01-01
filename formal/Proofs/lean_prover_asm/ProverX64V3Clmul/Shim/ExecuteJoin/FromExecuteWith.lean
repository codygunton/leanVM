import ProverX64V3Clmul.Shim.ExecuteJoin.CoreBack

/-!
# The return of `cpu::execute::execute` (x86-64)

**`from_execute_with`**: `FromExecuteWith`. `core_back` gives the run of the code from `execute_with`'s return. Here the two parts, `execute_with`'s and the free of the lanes' buffer, are put together to one step from the call of `cpu::execute::execute` (`ExecuteBack`): the buffer's bytes came from the runtime in
`execute_with`, so the caller sees nothing of it.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock fieldOf resultAt_congr)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

private theorem some_of_not_none {α : Type} {o : Option α} (h : ¬ o.isNone) : o.isSome := by cases o <;> simp_all

/-- **The code of `cpu::execute::execute` from `execute_with`'s return to its own.** -/
theorem from_execute_with [Host] : FromExecuteWith := by
  intro c k ke σ M t p bl m2 m run st hAll hp hc h hw hback ⟨C, ks, hC, hpost⟩
  obtain ⟨σ1, H1, hS, ebl, kbl, hvec, ⟨hnd, hout⟩, hres⟩ := hpost
  rw [hC] at hvec hres
  obtain ⟨hrt, hcall, -, -, -, -, -, -, -, -, hobjs, -, hal⟩ := id h.args
  have hroom := hc.room.start
  have hle : c.Te + 48 ≤ c.S := by
    show c.S - coreFrame + 48 ≤ c.S
    unfold Call.S coreFrame entryFrame at *
    omega
  have hbud : c.rt.budget ≤ c.Te := by
    show c.rt.budget ≤ c.S - coreFrame
    unfold Call.S coreFrame entryFrame at *
    omega
  have h1 := hrt.1.1
  have h2 := hrt.1.2.1
  have hla := hrt.2.2.1
  let H := shared c M t
  let Fd : HeapBlock → Prop := (vocab c σ m2).frees σ m.dmem H
  have hFd : ∀ {b q}, Fd b → InRange b.1 b.2 q → HeldMem σ H q := fun hb hq ↦ .inr ⟨_, hb.1, hb.2, hq⟩
  have hVm : ∀ q, HeldMem σ H q → ¬ scratchRet m2 c.S q ∧ ∀ o ∈ [(reg m2 .rdi, 296), (reg m2 .rsi, 216), (reg m2 .r8, 48)], ¬ InRange o.1 o.2 q := h.memory.shared.2
  have hsp : rspOf m = rspOf m2 - 48#64 := hw.rsp
  have hb : (rspOf m2 - 48#64).toNat = (rspOf m2).toNat - 48 := toNat_sub_of_le (S := 48) (by omega)
  have hv : (rspOf m2 - 32#64).toNat = (rspOf m2).toNat - 32 := toNat_sub_of_le (S := 32) (by omega)
  have up : ∀ q, scratch m2 c.S q → scratchRet m2 c.S q := fun q hq ↦ Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  have hlow : ∀ q, scratch m c.Te q → scratch m2 c.S q := fun q hq ↦ by
    rw [scratch_iff (by rw [hsp, hb]; omega), hsp, hb] at hq
    rw [scratch_iff h1]
    omega
  have hframe : ∀ q, InRange (rspOf m2 - 48#64) 48 q → scratch m2 c.S q := fun q hq ↦ by
    rw [Sym.inRange_iff (by omega)] at hq
    rw [scratch_iff h1]
    omega
  have hr9 : ∀ q, InRange (reg m .r9) 24 q → scratch m2 c.S q := fun q hq ↦ by
    rw [hw.lanes.1, Sym.inRange_iff (by omega), hv] at hq
    rw [scratch_iff h1]
    omega
  have hdi : reg m .rdi = reg m2 .rdi := hw.regs .rdi (by simp)
  have hsame0 : ∀ q, ¬ scratch m2 c.S q → m.dmem.get? q = m2.dmem.get? q := fun q hq ↦ hw.same q fun hx ↦ hq (hframe q hx)
  -- the caller's stack is not memory that the runtime can hand out
  have hns : ∀ q, scratchRet m2 c.S q → ¬ Source σ m2 Fd q := fun q hq hx ↦ by
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact hrt.2.2.2.1 q hq hx
    · exact ProverAsm.Runtime.not_none_of_some (stackOk_mapped hrt.1 hq) hx
    · exact (hVm q (hFd hb hx)).1 hq
  have hk0 : ∀ q, (m2.dmem.get? q).isSome → (m.dmem.get? q).isSome := fun q hq ↦ by
    by_cases hx : scratch m2 c.S q
    · refine some_of_not_none fun h0 ↦ ?_
      rcases hw.pre.seg.1.gone q h0 with hy | hy | ⟨b, hb', hy⟩
      · exact hrt.2.2.2.1 q (up q hx) hy
      · exact ProverAsm.Runtime.not_none_of_some hq hy
      · exact (h.places.live b hb' q hy).1 (up q hx)
    · rw [hsame0 q hx]
      exact hq
  have src : ∀ {q}, Source σ m Fd q → Source σ m2 Fd q := fun hq ↦ hq.imp_right (Or.imp_left fun h0 ↦ Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 fun hx ↦ ProverAsm.Runtime.not_none_of_some (hk0 _ hx) h0))
  obtain ⟨⟨r1, r2⟩, r3, r4, r5, -, r7⟩ := hS.post
  -- what is gone at `execute_with`'s return came from there
  have gone : ∀ q, (st.data.dmem.get? q).isNone → Source σ m2 Fd q := fun q hq ↦ Classical.byContradiction fun hx ↦ by
    have hm : (m2.dmem.get? q).isSome := some_of_not_none fun h0 ↦ hx (.inr (.inl h0))
    exact ProverAsm.Runtime.not_none_of_some (r2 q (fun h ↦ hx (h.imp_right .inr)) (hk0 q hm)) hq
  have hstk : ∀ q, scratchRet m2 c.S q → (st.data.dmem.get? q).isSome ∧ ¬ σ1.own q := fun q hq ↦
    ⟨some_of_not_none fun h0 ↦ hns q hq (gone q h0), fun hx ↦ hns q hq (src (hS.own q hx))⟩
  have hkS : ∀ b ∈ kbl, ∀ q, InRange b.1 b.2 q → Source σ m2 Fd q := fun b hb' q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact src ((hout b (List.mem_append_right _ hb')).2.2.2 i hi)
  have heS : ∀ b ∈ ebl, ∀ q, InRange b.1 b.2 q → Source σ m2 Fd q := fun b hb' q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact src ((hout b (List.mem_append_left _ hb')).2.2.2 i hi)
  -- the frame's last 16 bytes
  have hfr : ∀ q, (rspOf m2).toNat - 8 ≤ q.toNat → q.toNat < (rspOf m2).toNat + 8 → st.data.dmem.get? q = m.dmem.get? q := fun q h3 h4 ↦ by
    have hq : scratchRet m2 c.S q := by rw [scratchRet_iff h1 h2]; omega
    refine r5 q ?_
    rintro (hx | hx | ((hx | hx) | hx | ⟨b, hb', hx⟩) | hx)
    · exact hrt.2.2.2.1 q hq hx
    · rw [scratch_iff (by rw [hsp, hb]; omega), hsp, hb] at hx
      omega
    · rw [hdi] at hx
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact ((hobjs (reg m2 .rdi, 296) (by simp)).2.2 i hi).2 hq
    · rw [hw.lanes.1, Sym.inRange_iff (by omega), hv] at hx
      omega
    · exact (hVm q hx).1 hq
    · exact (hVm q (hFd hb' hx)).1 hq
    · exact ProverAsm.Runtime.not_none_of_some (hk0 q (stackOk_mapped hrt.1 hq)) hx
  have hbx : ProverAsm.Runtime.WordAt st.data.dmem (rspOf m2 - 8#64) 8 (reg m2 .rbx).toNat := hw.rbx.of_agree fun i hi ↦ by
    have e : (rspOf m2 - 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m2).toNat - 8 + i := by rw [toNat_add_of_lt (by rw [toNat_sub_of_le (S := 8) (by omega)]; omega), toNat_sub_of_le (S := 8) (by omega)]
    exact hfr _ (by omega) (by omega)
  have hra : ProverAsm.Runtime.WordAt st.data.dmem (rspOf m2) 8 (retOf m2).toBitVec.toNat := (Hrk.wordAt_ret (m := m2) fun i hi ↦ stackOk_mapped hrt.1 (by rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]; omega)).of_agree fun i hi ↦ by
    have e : (rspOf m2 + BitVec.ofNat 64 i).toNat = (rspOf m2).toNat + i := toNat_add_of_lt (by omega)
    rw [hfr _ (by omega) (by omega)]
    refine hw.same _ fun hx ↦ ?_
    rw [show rspOf m2 - BitVec.ofNat 64 coreFrame = rspOf m2 - 48#64 from rfl, show coreFrame = 48 from rfl, Sym.inRange_iff (by omega)] at hx
    omega
  have hfree : FreeSpec c.rt c.Te := FreeSpec.up hc.contracts.1.2.2.2.2.2.2.2.2.2.2.1 hbud
  have hkb := hvec.2.2.2
  rw [hw.lanes.1] at hkb
  refine (core_back hp hfree hle h1 h2 hal (hback.1.trans hw.ret) (hback.2.trans (by rw [hsp]; bv_omega)) hS.df hstk hrt.2.2.2.2.2 r3 r4 r7 hbx hra hkb (fun b hb' ↦ (hout b (List.mem_append_right _ hb')).2.1)
    fun b hb' q hq hx ↦ hns q hx (hkS b hb' q hq)).mono fun out ⟨b1, b2, b3, b4, σ2, hF⟩ ↦ ⟨b1, σ2, H1, ebl, ?_⟩
  have up2 : ∀ b ∈ σ2.live, b ∈ σ1.live := hF.live
  have held2 : ∀ {q}, HeldMem σ2 H1 q → HeldMem σ1 H1 q := fun hq ↦ heldMem_sub (fun b hb' ↦ .inl (up2 b hb')) hq
  have own2 : ∀ q, σ2.own q → Source σ m2 Fd q := fun q hq ↦ by
    rcases hF.own q hq with hx | hx | ⟨b, hb', hx⟩
    · exact src (hS.own q hx)
    · exact gone q hx
    · exact hkS b hb' q hx
  -- memory that the free leaves as it is
  have keep : ∀ q, (st.data.dmem.get? q).isSome → ¬ σ1.own q → ¬ scratchRet m2 c.S q → (∀ b ∈ kbl, ¬ InRange b.1 b.2 q) → out.data.dmem.get? q = st.data.dmem.get? q := fun q a1 a2 a3 a4 ↦ hF.same q (by
    rintro (hx | hx | ⟨b, hb', hx⟩ | hx)
    · exact a2 hx
    · exact a3 (up q hx)
    · exact a4 b hb' hx
    · exact ProverAsm.Runtime.not_none_of_some a1 hx)
  have hslot : ∀ i < 296, out.data.dmem.get? (reg m2 .rdi + BitVec.ofNat 64 i) = st.data.dmem.get? (reg m2 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
    have ho := hobjs (reg m2 .rdi, 296) (by simp)
    have hn : ¬ Source σ m2 Fd (reg m2 .rdi + BitVec.ofNat 64 i) := by
      rintro (hx | hx | ⟨b, hb', hx⟩)
      · exact (ho.2.2 i hi).1 hx
      · exact ProverAsm.Runtime.not_none_of_some (ho.1 i hi) hx
      · exact (hVm _ (hFd hb' hx)).2 (reg m2 .rdi, 296) (by simp) (inRange_add hi)
    exact keep _ (some_of_not_none fun h0 ↦ hn (gone _ h0)) (fun hx ↦ hn (src (hS.own _ hx))) (ho.2.2 i hi).2 fun b hb' hx ↦ hn (hkS b hb' _ hx)
  have hne : ∀ b ∈ ebl, b ∉ kbl := fun b hb' hx ↦ (List.nodup_append.1 hnd).2.2 b hb' b hx rfl
  have heb : ∀ b ∈ ebl, ∀ i < b.2, out.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦ by
    have hbl := (hout b (List.mem_append_left _ hb')).2.1
    refine keep _ ((r4.2.2 b hbl).1 i hi) (r4.1 b hbl i hi) (fun hx ↦ hns _ hx (heS b hb' _ (inRange_add hi))) fun b' hb'' hx ↦ ?_
    have hbl' := (hout b' (List.mem_append_right _ hb'')).2.1
    exact hne b hb' (live_eq r4 hbl hbl' (inRange_add hi) hx ▸ hb'')
  have hfield : ∀ j, j < 37 → fieldOf out.data.dmem (reg m2 .rdi) j = fieldOf st.data.dmem (reg m2 .rdi) j := fun j hj ↦ wordOf_congr fun i hi ↦ by
    rw [addr_add]
    exact hslot _ (by omega)
  have hmeet : ∀ q, H1 q → out.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨o1, o2, -⟩ := (vocab c σ m2).Sh.off hS.state q hq
    exact keep q o1 o2 (fun hx ↦ (hS.grow q (.inl hq)).elim (fun h ↦ (hVm q h).1 hx) fun h ↦ hns q hx (src h)) fun b hb' hx ↦ (hout b (List.mem_append_right _ hb')).2.2.1 ⟨q, hq, hx⟩
  have keep2 : ∀ b ∈ σ1.live, b ∉ kbl → b ∈ σ2.live := fun b hb' hx ↦ (hF.keeps b hb').resolve_right hx
  refine ⟨{
    post := ⟨⟨fun r hr ↦ ?_, fun q hq hx ↦ ?_⟩, hF.inv, hF.apart, fun q hq ↦ ?_, fun q hq ↦ ?_, hF.got⟩
    own := own2
    live := fun b hb' ↦ (hS.live b (up2 b hb')).imp_right fun h i hi ↦ src (h i hi)
    keeps := fun b hb' hx ↦ keep2 b (hS.keeps b hb' hx) fun hy ↦ ?_
    df := b2
    hole := fun q hq hx ↦ hF.hole q hq (hS.hole q hq (hw.pre.seg.1.hole q hq hx))
    state := (vocab c σ m2).Sh.step hS.state hF.threads hF.apart hmeet (fun q hq hx ↦ ?_) (fun b hb' hm ↦ keep2 b hb' fun hy ↦ (hout b (List.mem_append_right _ hy)).2.2.1 hm) fun b hb' ↦ .inl (up2 b hb')
    grow := fun q hq ↦ (hS.grow q (held2 hq)).imp_right src
    next := fun q hq ↦ (hS.next q (held2 hq)).imp_right src
    nextFrees := fun b hb' ↦ (hS.nextFrees b ⟨up2 b hb'.1, hb'.2⟩).imp_right fun h i hi ↦ src (h i hi) }, ⟨(List.nodup_append.1 hnd).1, fun b hb' ↦ ?_⟩, ?_⟩
  · have hr0 : r = .rbx ∨ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15] := by cases r <;> first | (cases hr; done) | simp
    rcases hr0 with rfl | hr0
    · exact b3
    · exact (b4 r hr0).trans ((r1 r hr).trans (hw.regs r (List.mem_append_right [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbx] hr0)))
  · have hn : ¬ Source σ m2 Fd q := fun h ↦ h.elim (fun h ↦ hq (.inl h)) fun h ↦ h.elim (ProverAsm.Runtime.not_none_of_some hx) fun h ↦ hq (.inr h)
    rcases hF.kept q (some_of_not_none fun h0 ↦ hn (gone q h0)) with h | h | ⟨b, hb', h⟩
    · exact h
    · exact absurd (src (hS.own q h)) hn
    · exact absurd (hkS b hb' q h) hn
  · have hn : ¬ Source σ m2 Fd q := fun h ↦ h.elim (fun h ↦ hq (.inl h)) fun h ↦ h.elim (fun h ↦ hq (.inr (.inr (.inr h)))) fun h ↦ hq (.inr (.inr (.inl (.inr (.inr h)))))
    have hst : ¬ scratch m2 c.S q := fun h ↦ hq (.inr (.inl h))
    have e1 : st.data.dmem.get? q = m.dmem.get? q := r5 q (by
      rintro (hx | hx | ((hx | hx) | hx | hx) | hx)
      · exact hq (.inl hx)
      · exact hst (hlow q hx)
      · exact hq (.inr (.inr (.inl (.inl (hdi ▸ hx)))))
      · exact hst (hr9 q hx)
      · exact hq (.inr (.inr (.inl (.inr (.inl hx)))))
      · exact hq (.inr (.inr (.inl (.inr (.inr hx)))))
      · exact hn (src (.inr (.inl hx))))
    refine (hF.same q ?_).trans (e1.trans (hsame0 q hst))
    rintro (hx | hx | ⟨b, hb', hx⟩ | hx)
    · exact hn (src (hS.own q hx))
    · exact hst hx
    · exact hn (hkS b hb' q hx)
    · exact hn (gone q hx)
  · exact (own2 q hq).imp_right (Or.imp_right fun h ↦ .inr (.inr h))
  · have hpos := (hla.2.2 b hb').2.2.2.2.1
    have h0 : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_add hpos
    rcases hkS b hy _ h0 with h' | h' | ⟨b', hb'', h'⟩
    · exact hla.1 b hb' 0 hpos h'
    · exact ProverAsm.Runtime.not_none_of_some ((hla.2.2 b hb').1 0 hpos) h'
    · exact free_off hla hb' (fun hm ↦ hx ⟨hb', hm⟩) h0 (hFd hb'' h')
  · obtain ⟨o1, o2, -⟩ := (vocab c σ m2).Sh.off hS.state q hq
    rcases hF.own q hx with hy | hy | ⟨b, hb', hy⟩
    · exact o2 hy
    · exact ProverAsm.Runtime.not_none_of_some o1 hy
    · exact (hout b (List.mem_append_right _ hb')).2.2.1 ⟨q, hq, hy⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hout b (List.mem_append_left _ hb')
    exact ⟨a1, keep2 b a2 (hne b hb'), a3, fun i hi ↦ src (a4 i hi)⟩
  · rw [hdi] at hres
    cases run with
    | ok e =>
      obtain ⟨q1, q2, -⟩ := hres
      exact ⟨by rw [hfield 0 (by decide)]; exact q1, (reprOf (.ok e)).execAt_move q2 hslot heb⟩
    | error e =>
      obtain ⟨q1, q2⟩ := hres
      exact ⟨by rw [hfield 0 (by decide)]; exact q1, resultAt_congr (d := out.data.dmem) (fun j hj ↦ hfield (j + 1) (by omega)) q2⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.from_execute_with
