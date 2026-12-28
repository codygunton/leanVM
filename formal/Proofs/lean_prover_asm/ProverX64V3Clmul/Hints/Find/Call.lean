module

public import ProverX64V3Clmul.Hints.Find.Ends
public import ProverX64V3Clmul.Hints.Addr
public import ProverX64V3Clmul.Hints.Init
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `GPow::find`'s call of `bounded_dlog`

When the coarse index misses `x` after 64 divisions, `b5` computes `log2_ceil_usize(bound)` and
calls `bounded_dlog(out, x, nbits)` with `out` the 32 bytes at `E - 72`; `b6` reads its tag and the
low word of its value. `call_dlog` runs `b5`, the call (by `DlogSpec`) and `b6`, to `b17`
(`AtRet`), with the run's effect from the entry as a `Frame`.
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.GPowFind
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **At `b17`**, about to return `r` (in RDX, its flag in AL), the frame of the entry `m0` in
place. -/
structure AtRet [Host] (k : Nat) (m0 : MachineData) (bound s : BitVec 64) (r : Option Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b17Offset)
  rsp : rspOf st.data = rspOf m0 - 72#64
  rbx : reg st.data .rbx = bound
  r13 : reg st.data .r13 = s
  map : Mapped st.data.dmem (rspOf m0 - 80#64) 88
  pushed : Pushed m0 st.data.dmem
  df : st.data.df = false
  rdx : ∀ v, r = some v → reg st.data .rdx = BitVec.ofNat 64 v
  al : (reg st.data .rax).getLsbD 0 = r.isSome

end

/-! ## The call -/

public section

/-- `TABLE` and the blocks of the table built are off a call's stack. -/
theorem tableMem_off_stack [Kraken.Labels] {σ : RtState} {m : MachineData} {n : Nat}
    {tb : Option GPowHdr} (hstk : StackOk m n) (htab : DlogTableAt σ m.dmem tb)
    (htoff : TableOffStack m n) (htboff : TableBlocksOffStack tb m n) :
    ∀ p, TableMem tb p → ¬ scratchRet m n p := by
  rintro p (hp | ⟨g, hg, hp⟩) hs
  · have hap : Apart (addrOf tableLabel) tableBytes (rspOf m - BitVec.ofNat 64 n) (n + 8) := htoff
    have hnw := htab.2.1
    unfold Apart at hap; unfold NoWrap at hnw
    rw [KeccakGkr.toNat_sub_of_le hstk.1] at hap
    rw [scratchRet_iff hstk.1 hstk.2.1] at hs
    rw [inRange_num rfl hnw] at hp
    omega
  · obtain ⟨b, hb, hin⟩ := hp
    have hap := htboff g hg b hb
    unfold Apart at hap
    obtain ⟨-, -, -, -, hbuilt⟩ := htab
    subst hg
    have hnw := (hbuilt.2.2.2.1 b hb).2.2
    unfold NoWrap at hnw
    rw [KeccakGkr.toNat_sub_of_le hstk.1] at hap
    rw [scratchRet_iff hstk.1 hstk.2.1] at hs
    rw [inRange_num rfl hnw] at hin
    omega

/-- The tag byte of an `Option<u128>`, from its tag word. -/
theorem load_tag [Kraken.Labels] {env : Env} {r o : Nat} {b : Bool}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 (if b then 1 else 0)) :
    (UnOp.apply (.zext .W8) .W32 (env.load r o 1)).getLsbD 0 = b := by
  have hl : env.load r o 1 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 o) 8 % 256) := by
    rw [load_eq_wordOf]
    congr 1
    have := ProverX64V3Clmul.Pool.GPowers.wordOf_add env.mem0 (env.base r + BitVec.ofNat 64 o) 1 7
    have h1 := ProverX64V3Clmul.Pool.GPowers.wordOf_lt env.mem0 (env.base r + BitVec.ofNat 64 o) 1
    rw [show (1 : Nat) + 7 = 8 from rfl] at this
    omega
  rw [hl, h.2]
  cases b <;> rfl

/-- The low word of an `Option<u128>`'s value. -/
theorem load_lo [Kraken.Labels] {env : Env} {r o : Nat} {w : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 16 w) :
    env.load r o 8 = BitVec.ofNat 64 (w % 2 ^ 64) := by
  rw [load_eq_wordOf, (ProverX64V3Clmul.Pool.GPowers.wordAt16 h).1]

variable [Host] {k : Nat}

/-- **The call of `bounded_dlog`** from `b5`, the coarse index having missed: `b5`, the call, `b6`,
to `b17` with `bounded_dlog`'s logarithm of `x` below `2 ^ log2_ceil_usize(bound)`. -/
theorem call_dlog (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Sd : Nat}
    (hdlog : DlogSpec rt Sd) {σ : RtState} {tb : Option GPowHdr} {m0 : MachineData} {c : Co}
    {bound x s : BitVec 64} {d1 : DataMem} {st : MachineState} {R : MachineState → Prop}
    (hrt : RtPre rt (Sd + dlogFrame + findFrame) σ m0) (h16 : (rspOf m0).toNat % 16 = 8)
    (hcs : HintsConsts σ m0 (Sd + dlogFrame + findFrame)) (htab : DlogTableAt σ m0.dmem tb)
    (htoff : TableOffStack m0 (Sd + dlogFrame + findFrame)) (hvt : VtableAt m0.dmem)
    (hvoff : VtableOffStack σ m0 (Sd + dlogFrame + findFrame)) (hct : ConstsOffTable)
    (htboff : TableBlocksOffStack tb m0 (Sd + dlogFrame + findFrame))
    (hst : In k c (rspOf m0) bound x s d1 b5Offset st) (hpu : Pushed m0 d1)
    (hs01 : SameOutside m0.dmem d1 (InRange (rspOf m0 - 40#64) 40)) (hk01 : Kept m0.dmem d1)
    (hstop : ∀ st, AtAllocFailure st → R st)
    (cont : ∀ st' σ' g, Frame rt σ σ' (scratch m0 (Sd + dlogFrame + findFrame)) (TableMem (some g))
      m0 st'.data → KeptOff σ.own m0.dmem st'.data.dmem → HoleKept m0 st'.data → DlogTableAt σ' st'.data.dmem (some g) → TableStep tb (some g) →
      LiveSwap σ σ' [] (tableNew tb (some g)) →
      HandedAll (Sd + dlogFrame + findFrame) σ σ' m0 st'.data (tableNew tb (some g)) →
      AtRet k m0 bound s ((boundedDlog (kOf x) (log2CeilUsize bound.toNat)).map (· % 2 ^ 64)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set S := Sd + dlogFrame + findFrame with hSdef
  have hS : S = Sd + 128 := rfl
  have hdl : dlogFrame = 48 := rfl
  have hff : findFrame = 80 := rfl
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsown0, -, hgo0⟩ := id hrt
  set E := rspOf m0 with hE
  set r0 := E.toNat with hr0
  have hr0' : (rspOf m0).toNat = r0 := rfl
  have hstkN : (E - BitVec.ofNat 64 S).toNat = r0 - S := KeccakGkr.toNat_sub_of_le hT
  have h80 : (E - 80#64).toNat = r0 - 80 := KeccakGkr.toNat_sub_of_le (S := 80) (by omega)
  have h40 : (E - 40#64).toNat = r0 - 40 := KeccakGkr.toNat_sub_of_le (S := 40) (by omega)
  have hsr : ∀ p, scratchRet m0 S p ↔ r0 - S ≤ p.toNat ∧ p.toNat < r0 + 8 :=
    fun p ↦ scratchRet_iff hT htop
  have hsc : ∀ p, scratch m0 S p ↔ r0 - S ≤ p.toNat ∧ p.toNat < r0 := fun p ↦ scratch_iff hT
  have hsmap : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    have := hmap (p.toNat - (r0 - S)) (by rw [hsr] at hp; omega)
    rwa [show E - BitVec.ofNat 64 S + BitVec.ofNat 64 (p.toNat - (r0 - S)) = p from
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [hstkN]; rw [hsr] at hp; omega), hstkN]
        rw [hsr] at hp; omega)] at this
  have hfrmap0 : Mapped m0.dmem (E - 80#64) 88 := fun i hi ↦ hsmap _ (by
    rw [hsr, toNat_add_of_lt (by rw [h80]; omega), h80]; omega)
  have hfrnw : NoWrap (E - 80#64) 88 := by unfold NoWrap; rw [h80]; omega
  -- `b5`: `log2_ceil_usize(bound)` and the call.
  set ret5 := (Host.addrOf (k + b5Offset + b5.length)).toBitVec with hret5
  have hwf5 : (stkEnv E st.data ret5).WF :=
    stk_wf (hst.mem ▸ ⟨fun i hi ↦ hk01 _ (hfrmap0 i hi), hfrnw⟩)
  have hm5 : Match (stkEnv E st.data ret5) stkS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hst.regs.rsp.trans (ptr8 E).symm, trivial⟩ trivial trivial trivial
  refine run_block hdk (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) p5.run hwf5 (fun _ _ ↦ rfl)
    hst.pc hm5 fun st5 hm5' hpc5 hdf5 ↦ ?_
  rw [p5_exit] at hpc5
  obtain ⟨hpc5, hret5'⟩ := hpc5
  obtain ⟨hrdx5, hrdi5, hrsi5, hrsp5, hrbx5, hr135⟩ := p5_regs
  have r5 : ∀ r v, p5.out.reg r = some v → reg st5.data r = v.eval (stkEnv E st.data ret5) :=
    fun r v hv ↦ hm5'.regs r v hv
  have e_rsp5 : rspOf st5.data = E - 80#64 := by
    rw [show rspOf st5.data = reg st5.data .rsp from rfl, r5 _ _ hrsp5]
    show E - 80#64 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  set out := E - 80#64 + 8#64 with hout
  have e_rdi5 : reg st5.data .rdi = out := by
    rw [r5 _ _ hrdi5]
    show E - 80#64 + BitVec.ofInt 64 8 = _
    rw [show BitVec.ofInt 64 8 = 8#64 by decide]
  have hoN : out.toNat = r0 - 72 := by
    rw [hout, toNat_add_of_lt (i := 8) (by rw [h80]; omega), h80]; omega
  have hoR : ∀ p, InRange out 32 p ↔ r0 - 72 ≤ p.toNat ∧ p.toNat < r0 - 40 :=
    fun p ↦ by rw [inRange_num hoN (by omega)]; omega
  have hd5k : Kept st.data.dmem st5.data.dmem := hm5'.kept hwf5
  have hs5 : SameOutside st.data.dmem st5.data.dmem (InRange (E - 80#64) 8) := by
    intro q hq
    refine hm5'.get?_mem0 hwf5 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [p5_mem, List.mem_singleton] at hw'
    subst hw'
    cases hbs
    rw [inRange_num h80 (by omega)]
    rw [h80] at h1 h2
    simp only at h1 h2
    omega
  -- Memory at the call: the frame written in `[E - 80, E)`.
  have hk05 : Kept m0.dmem st5.data.dmem := fun p hp ↦ hd5k p (hst.mem ▸ hk01 p hp)
  have hs05 : SameOutside m0.dmem st5.data.dmem (InRange (E - BitVec.ofNat 64 80) 80) := by
    intro q hq
    rw [inRange_num h80 (by omega)] at hq
    refine (hs5 q fun h ↦ hq ?_).trans ((congrArg (·.get? q) hst.mem).trans (hs01 q fun h ↦ hq ?_))
    · rw [inRange_num h80 (by omega)] at h; omega
    · rw [inRange_num h40 (by omega)] at h; omega
  have hW05 : ∀ p, InRange (E - BitVec.ofNat 64 80) 80 p → scratchRet m0 S p := fun p hp ↦ by
    rw [inRange_num h80 (by omega)] at hp; rw [hsr]; omega
  -- `TABLE`, its blocks, the vtable's word and the constants: off the entry's stack.
  have hTo : ∀ p, TableMem tb p → ¬ scratchRet m0 S p := tableMem_off_stack hrt.1 htab htoff htboff
  have hvS : ∀ p, InRange (addrOf vtableLabel + 32#64) 8 p → ¬ scratchRet m0 S p := fun p hp hs ↦ by
    obtain ⟨hnw, hap, -⟩ := hvoff
    unfold Apart at hap; unfold NoWrap at hnw
    rw [hstkN] at hap
    rw [inRange_num rfl hnw] at hp
    rw [hsr] at hs
    omega
  have hcS : ∀ p, ConstByte p → ¬ scratchRet m0 S p := by
    obtain ⟨hl, ⟨-, ⟨-, he⟩, -⟩, hfa⟩ := hcs
    rintro p (⟨l, hlm, hin⟩ | hin | hin) hs <;> rw [hsr] at hs
    · obtain ⟨-, -, hnw, hap, -⟩ := hl l hlm
      unfold Apart at hap; unfold NoWrap at hnw
      rw [hstkN] at hap
      rw [inRange_num rfl hnw] at hin
      omega
    · obtain ⟨hnw, hap, -⟩ := hfa
      unfold Apart at hap; unfold NoWrap at hnw
      rw [hstkN] at hap
      rw [inRange_num rfl hnw] at hin
      omega
    · obtain ⟨hnw, hap, -⟩ := he
      unfold Apart at hap; unfold NoWrap at hnw
      rw [hstkN] at hap
      rw [inRange_num rfl hnw] at hin
      omega
  have hag05 : ∀ p, ¬ scratchRet m0 S p → st5.data.dmem.get? p = m0.dmem.get? p :=
    fun p hp ↦ hs05 p fun h ↦ hp (hW05 p h)
  -- `bounded_dlog`'s precondition.
  have hrsp5N : (rspOf st5.data).toNat = r0 - 80 := by rw [e_rsp5, h80]
  have hstk5N : (rspOf st5.data - BitVec.ofNat 64 (Sd + dlogFrame)).toNat = r0 - S := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [hrsp5N]; omega), hrsp5N]; omega
  have hsr5 : ∀ p, scratchRet st5.data (Sd + dlogFrame) p → scratchRet m0 S p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hrsp5N]; omega) (by rw [hrsp5N]; omega), hrsp5N] at hp
    rw [hsr]; omega
  have hpre : DlogPre rt Sd σ tb st5.data := by
    refine ⟨RtPre.of_push (j := 80) hrt e_rsp5 hk05 hs05, by rw [hdf5, hst.df],
      by rw [hrsp5N]; omega,
      HintsConsts.of_agree hcs (fun p hp ↦ hag05 p (hcS p hp)) hT
        (by rw [hrsp5N]; omega) (by rw [hrsp5N]; omega) (by rw [hrsp5N]; omega),
      ⟨fun b hb ↦ absurd hb List.not_mem_nil, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ConstArea.of_stack hvoff hT (by rw [hrsp5N]; omega) (by rw [hrsp5N]; omega)
        (by rw [hrsp5N]; omega), hct, ?_⟩
    · -- `out` mapped
      rw [e_rdi5]
      intro i hi
      exact hk05 _ (hsmap _ (by rw [hsr, toNat_add_of_lt (by rw [hoN]; omega), hoN]; omega))
    · intro r hr
      simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · unfold NoWrap; rw [hstk5N]; omega
      · unfold NoWrap; rw [e_rdi5, hoN]; omega
    · refine .cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
      rw [List.mem_singleton] at he; subst he
      unfold Apart stackRegion
      rw [hstk5N, e_rdi5, hoN]; omega
    · rintro p ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr; subst hr
      rw [e_rdi5] at hin
      exact hsown0 p (by rw [hoR] at hin; rw [hsr]; omega)
    · intro l hl i hi hin
      rw [e_rdi5] at hin
      exact hgo0 l hl i hi (by rw [hoR] at hin; rw [hsr]; omega)
    · intro r hr
      rw [List.mem_singleton] at hr; subst hr
      rw [e_rdi5]
      refine ⟨?_, fun g hg b hb ↦ ?_⟩
      · have hap : Apart (addrOf tableLabel) tableBytes (E - BitVec.ofNat 64 S) (S + 8) := htoff
        unfold Apart at hap ⊢; rw [hstkN] at hap; rw [hoN]; omega
      · have hap := htboff g hg b hb
        unfold Apart at hap ⊢; rw [hstkN] at hap; rw [hoN]; omega
    · exact DlogTableAt.of_agree htab fun p hp ↦ hag05 p (hTo p hp)
    · have hap : Apart (addrOf tableLabel) tableBytes (E - BitVec.ofNat 64 S) (S + 8) := htoff
      show Apart _ _ _ _
      unfold Apart at hap ⊢; rw [hstkN] at hap; rw [hstk5N]; omega
    · exact ⟨hvt.1.of_agree fun i hi ↦ hag05 _ (hvS _ (inRange_off0 hi)), hvt.2⟩
    · intro g hg b hb
      have hap := htboff g hg b hb
      unfold Apart at hap ⊢; rw [hstkN] at hap; rw [hstk5N]; omega
  -- The call.
  have hlab : Kraken.label! dlogLabel = Kraken.label! boundedDlogLabel := rfl
  rw [hlab] at hpc5
  refine Init.eventually_at hpc5 (Eventually.bind (hdlog σ tb st5.data hpre) fun st6 h6 ↦ ?_)
  rcases h6 with ⟨hpc6, hrsp6, hpost⟩ | hstop6
  swap
  · exact .done _ (hstop _ hstop6)
  obtain ⟨hdf6, σ', g, hrp, htab6, hstep, hswap, hhand, hnout, htag6, -, hval6, hhk56⟩ := hpost
  rw [e_rdi5] at hrp hnout htag6 hval6
  have hsv56 := hrp.1
  have hF56 := Frame.of_post hrp
  -- No byte of the entry's stack is in the table's memory after the call.
  have hgS : ∀ p, scratchRet m0 S p → ¬ TableMem (some g) p := by
    rintro p hs (h | ⟨g', hg', h⟩)
    · exact hTo p (.inl h) hs
    · cases hg'
      cases tb with
      | some g0 =>
        have e : g = g0 := Option.some.inj (hstep rfl)
        subst e
        exact hTo p (.inr ⟨g, rfl, h⟩) hs
      | none =>
        obtain ⟨b, hb, hin⟩ := h
        obtain ⟨-, -, hall⟩ := hhand b hb
        have e : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        have := (hall _ hin).1
        rw [e] at this
        rcases this with h | h | h
        · exact hsown0 p hs h
        · exact not_isNone_of_isSome (hk05 p (hsmap p hs)) h
        · exact h
  -- The bytes of the entry's frame from `E - 40`: none written by `bounded_dlog`.
  have hag6 : ∀ p, r0 - 40 ≤ p.toNat → p.toNat < r0 + 8 →
      st6.data.dmem.get? p = st5.data.dmem.get? p := fun p h1 h2 ↦ by
    have hs : scratchRet m0 S p := by rw [hsr]; omega
    refine hrp.2.2.2.1 p fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hsown0 p hs h
    · rw [scratch_iff (by rw [hrsp5N]; omega), hrsp5N] at h; omega
    · rcases h with h | h
      · rw [hoR] at h; omega
      · exact hgS p hs h
    · exact not_isNone_of_isSome (hk05 p (hsmap p hs)) h
  have hag56 : ∀ p, r0 - 40 ≤ p.toNat → p.toNat < r0 + 8 →
      st6.data.dmem.get? p = d1.get? p := fun p h1 h2 ↦
    (hag6 p h1 h2).trans ((hs5 p fun h ↦ by rw [inRange_num h80 (by omega)] at h; omega).trans
      (congrArg (·.get? p) hst.mem))
  have hpw : ∀ o v, 40 ≤ o → o + 8 ≤ 88 → WordAt d1 (E - 80#64 + BitVec.ofNat 64 o) 8 v →
      WordAt st6.data.dmem (E - 80#64 + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦
    hw.of_agree fun i hi ↦ hag56 _
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h80]; omega), h80]; omega),
        toNat_add_of_lt (by rw [h80]; omega), h80]; omega)
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h80]; omega), h80]; omega),
        toNat_add_of_lt (by rw [h80]; omega), h80]; omega)
  have hpu6 : Pushed m0 st6.data.dmem :=
    ⟨hpw 40 _ (by decide) (by decide) hpu.rbx, hpw 48 _ (by decide) (by decide) hpu.r12,
      hpw 56 _ (by decide) (by decide) hpu.r14, hpw 64 _ (by decide) (by decide) hpu.r15,
      hpw 72 _ (by decide) (by decide) hpu.rbp, fun j hj ↦ by
        rw [show rspOf m0 = E from rfl]
        rw [hag56 _ (by rw [toNat_add_of_lt (by omega)]; omega)
          (by rw [toNat_add_of_lt (by omega)]; omega)]
        exact hpu.ret j hj⟩
  have hk06 : KeptOff σ.own m0.dmem st6.data.dmem := fun p ho hp ↦ hsv56.2 p (fun h ↦ h.elim ho id) (hk05 p hp)
  have hmap6 : Mapped st6.data.dmem (E - 80#64) 88 := fun i hi ↦ hk06 _
    (hsown0 _ (by rw [hsr, toNat_add_of_lt (by rw [h80]; omega), h80]; omega)) (hfrmap0 i hi)
  -- `b6`: the tag and the low word.
  have hrsp6' : rspOf st6.data = E - 72#64 := by
    rw [hrsp6, e_rsp5]; bv_omega
  have hpc6' : st6.pc = Host.addrOf (k + b6Offset) := by
    rw [hpc6, hret5', Nat.add_assoc, b5_next]
  have hwf6 : (stkEnv E st6.data 0).WF := stk_wf ⟨hmap6, hfrnw⟩
  refine run_block hdk (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) p6.run hwf6
    (fun _ h ↦ by rw [p6_exit] at h; cases h) hpc6' (stk_match hrsp6') fun st7 hm7 hpc7 hdf7 ↦ ?_
  rw [p6_exit] at hpc7
  simp only [PcOk] at hpc7
  obtain ⟨hrax7, hrdx7, hrbx7, hrsp7, hr137⟩ := p6_regs
  have hd7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq hwf6 p6_mem
  have hbase : (stkEnv E st6.data 0).base 0 + BitVec.ofNat 64 8 = out := rfl
  have hbase24 : (stkEnv E st6.data 0).base 0 + BitVec.ofNat 64 24 = out + 16#64 := by
    show E - 80#64 + BitVec.ofNat 64 24 = E - 80#64 + 8#64 + 16#64
    rw [BitVec.add_assoc]; rfl
  -- The run's effect from the entry.
  have hF05 : Frame rt σ σ (InRange (E - BitVec.ofNat 64 80) 80) (fun _ ↦ False) m0 st5.data :=
    Frame.of_writes hrt hk05 hs05 hW05
  have hF : Frame rt σ σ' (scratch m0 S) (TableMem (some g)) m0 st7.data := by
    refine (frame_shift (hF05.trans hF56) ?_ ?_).congr hd7
    · rintro p (h | h)
      · rw [inRange_num h80 (by omega)] at h; rw [hsc]; omega
      · rw [scratch_iff (by rw [hrsp5N]; omega), hrsp5N] at h; rw [hsc]; omega
    · rintro p (h | h | h)
      · exact h.elim
      · have hs : scratch m0 S p := by rw [hoR] at h; rw [hsc]; omega
        exact .inl ⟨hnout p ⟨_, List.mem_singleton_self _, h⟩, hs, fun hm ↦ hsv56.2 p
          (fun h' ↦ h'.elim (hsown0 p (by rw [hsc] at hs; rw [hsr]; omega)) id) (hk05 p hm)⟩
      · exact .inr h
  have hhk : HoleKept m0 st7.data := fun p hp hn ↦ by
    rw [hd7]; exact ((holeKept_of_writes hrt hs05 hW05).trans hhk56) p hp hn
  refine cont st7 σ' g hF (hd7 ▸ hk06) hhk (hd7 ▸ htab6) hstep hswap ?_ ⟨?_, ?_, ?_, ?_, hd7 ▸ hmap6, hd7 ▸ hpu6,
    hdf7.trans hdf6, ?_, ?_⟩
  · -- The table's new blocks, handed out from the entry's point of view.
    intro b hb
    obtain ⟨hmapb, hnw, hall⟩ := hhand b hb
    refine ⟨fun i hi ↦ by rw [hd7]; exact hmapb i hi, hnw, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, -⟩ := hall i hi
    have h1' : σ.own (b.1 + BitVec.ofNat 64 i) ∨
        (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone = true := by
      rcases h1 with h | h | h
      · exact .inl h
      · exact .inr (isNone_of_kept hk05 h)
      · exact h.elim
    refine ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ ?_⟩
    rcases h1' with h | h
    · exact hsown0 _ hs h
    · exact not_isNone_of_isSome (hsmap _ hs) h
  · rw [hpc7, hp.label label_16_at, label_16_eq]
  · show st7.data.regs.get64 .rsp = _
    rw [hm7.regs _ _ hrsp7]; exact ptr8 E
  · show st7.data.regs.get64 .rbx = _
    rw [hm7.regs _ _ hrbx7]
    exact (hsv56.1 .rbx rfl).trans ((r5 _ _ hrbx5).trans hst.regs.rbx)
  · show st7.data.regs.get64 .r13 = _
    rw [hm7.regs _ _ hr137]
    exact (hsv56.1 .r13 rfl).trans ((r5 _ _ hr135).trans hst.regs.r13)
  · intro v hv
    show st7.data.regs.get64 .rdx = _
    rw [hm7.regs _ _ hrdx7]
    have hx : reg st5.data .rsi = x := (r5 _ _ hrsi5).trans hst.regs.rsi
    have hnb : ((reg st5.data .rdx).setWidth 32).toNat = log2CeilUsize bound.toNat := by
      rw [r5 _ _ hrdx5, nbitsS_eval]
      show log2CeilUsize (reg st.data .rbx).toNat = _
      rw [hst.regs.rbx]
    rw [hx, hnb] at hval6
    show (stkEnv E st6.data 0).load 0 24 8 = _
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact load_lo (by rw [hbase24]; exact hval6 w hw)
  · show (st7.data.regs.get64 .rax).getLsbD 0 = _
    have hx : reg st5.data .rsi = x := (r5 _ _ hrsi5).trans hst.regs.rsi
    have hnb : ((reg st5.data .rdx).setWidth 32).toNat = log2CeilUsize bound.toNat := by
      rw [r5 _ _ hrdx5, nbitsS_eval]
      show log2CeilUsize (reg st.data .rbx).toNat = _
      rw [hst.regs.rbx]
    rw [hx, hnb] at htag6
    rw [hm7.regs _ _ hrax7, Option.isSome_map]
    exact load_tag (by rw [hbase]; exact htag6)

end

end ProverX64V3Clmul.Hints.FindProof
