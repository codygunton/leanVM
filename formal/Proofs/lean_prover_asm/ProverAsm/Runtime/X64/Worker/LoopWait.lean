module

public import ProverAsm.Runtime.X64.Worker.LoopSwap
public meta import ProverAsm.Runtime.X64.Worker.LoopWalks
import all Kraken.X64.Semantics

/-!
# The worker sleeps, and the whole loop

`turn_sleep`: the load of the parker, the futex wait and the read of `errno`, back to a cut. `loop_turn`: every cut.
`drain_back`: `drain`'s return.
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Pool.Closure0Closure1Closure12 (code jumpTargets)

set_option Elab.async false

sym_walk w160 := run code jumpTargets stops 161 (st 160)
sym_walk w174 := run code jumpTargets stops 174 (st 174)

@[expose] public section

/-- After `__errno_location`: region `0` is the thread's `errno`, which RAX points at. -/
def errS : SState := cutS [4] [(.rax, .ptr 0 0)] [] [] [0] []

/-- A leaf of the code after `__errno_location` writes nothing and keeps every register but RAX and RCX. -/
def errKeeps (S : SState) : Bool :=
  S.mem == [] && [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ S.reg r == some (.reg r)

end

sym_walk w177 := run code jumpTargets stops 177 errS

public section

section
variable [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {c c' : OneThread Nat} {m0 : MachineData}
  {T B k i nT : Nat} {tb pool pk t num arr : BitVec 64} {Post : OneThread Nat → Prop}

/-- **The cut's facts at a call's return**: `s1` is where the call returns, and what follows keeps the thread's bytes
and the cut's registers. -/
theorem Body.ret (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B) {K : Nat → DataMem → Prop}
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hb : Body m0 tb pool t num arr nT i c.st.data 0)
    {Q : MachineData → MachineData → Prop} {s1 : MachineState}
    (hr : RetOf (LibPost rt B c.rt (fun _ ↦ False) Q) c.st.data s1) {m' : MachineData}
    (hm : ∀ q, M q → m'.dmem.get? q = s1.data.dmem.get? q)
    (hg : ∀ r ∈ Reg64.rsp :: (kept ++ cutRegs i).map (·.1), m'.regs.get64 r = s1.data.regs.get64 r)
    (hcs : ((kept ++ cutRegs i).all fun p ↦ calleeSaved p.1) = true) : Body m0 tb pool t num arr nT i m' := by
  have h1 := hC.stk.le
  have h2 := hC.stk.top
  have hf := frame_toNat hC.stk
  have hrsp : rspOf c.st.data = frameOf m0 128 := hb.rsp.trans (BitVec.add_zero _)
  have hsv : ∀ r, calleeSaved r = true → s1.data.regs.get64 r = c.st.data.regs.get64 r := by
    obtain ⟨-, -, ⟨σ', hp, -⟩, -⟩ := hr
    exact hp.1.1
  refine ⟨?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · refine (hg _ (List.mem_cons_self ..)).trans (hr.2.1.trans ?_)
    rw [hrsp]
  · exact (hg _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))).trans ((hsv _ (List.all_eq_true.mp hcs p hp)).trans
      ((hb.regs p hp).trans (const_eval (regs_const hp))))
  · obtain ⟨hc, hn, hw3⟩ := words_mem hw
    rw [const_eval (m' := c.st.data) (ret' := 0) hc]
    refine (hb.words w hw).of_agree fun j hj ↦ ?_
    have hq : M (wAddr m0 tb w + BitVec.ofNat 64 j) ∧ ¬ scratch c.st.data B (wAddr m0 tb w + BitVec.ofNat 64 j) := by
      rw [scratch_iff (by rw [hrsp]; omega), hrsp, wAddr, addr_add]
      rcases hw3 with ⟨hr0, h3, h4⟩ | ⟨hr3, h4⟩
      · rw [ite_eq_left hr0]
        refine ⟨frame_own hC.stk (by omega), ?_⟩
        rw [toNat_add_of_lt (by omega)]
        omega
      · rw [ite_eq_right (by rw [hr3]; decide)]
        have h5 : w.off + j < 8 := by omega
        refine ⟨hC.rng.own (tb + addrOf currentDtpoffLabel, 8) (by simp [ws]) _ h5, fun h6 ↦ ?_⟩
        refine hC.rng.off (tb + addrOf currentDtpoffLabel, 8) (by simp [ws]) _ h5 ?_
        rw [scratchRet_iff h1 h2]
        show _ ≤ (tb + addrOf currentDtpoffLabel + BitVec.ofNat 64 (w.off + j)).toNat ∧
          (tb + addrOf currentDtpoffLabel + BitVec.ofNat 64 (w.off + j)).toNat < _
        omega
    exact (hm _ hq.1).trans (lib_get h hr (.inl hq.1) hq.2 id)

/-- A call from the loop's body: its stack, and the runtime's precondition. -/
theorem call_pre (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B) {K : Nat → DataMem → Prop}
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hb : Body m0 tb pool t num arr nT i c.st.data 0) :
    RtPre rt B c.rt c.st.data ∧ (rspOf c.st.data).toNat % 16 = 8 ∧ (∀ q, scratchRet c.st.data B q → M q) ∧
      ∀ q, scratch c.st.data B q ∨ False → M q := by
  have hk := hC.stk.call hb.rsp (by decide) (by decide)
  rw [Nat.zero_add] at hk
  refine ⟨h.rtPre hC.set hk.le hk.top hk.own, hk.align, hk.own, fun q hq ↦ hk.own q ?_⟩
  have hq := hq.resolve_right id
  have h1 := hk.le
  have h2 := hk.top
  rw [scratch_iff h1] at hq
  rw [scratchRet_iff h1 h2]
  omega

/-- A stretch of the thread's code that writes nothing. -/
theorem Adv.quiet {X : Type} {W fr : BitVec 64 → Prop} {c : OneThread X} {s s' : MachineState} {σ' : RtState}
    (h : Adv rt W fr c s σ') (hd : s'.data.dmem = s.data.dmem) (hdf : s'.data.df = s.data.df) :
    Adv rt W fr c s' σ' where
  rt := by rw [hd]; exact h.rt
  kept := by rw [hd]; exact h.kept
  same := by rw [hd]; exact h.same
  own := h.own
  live := h.live
  hole := by rw [hd]; exact h.hole
  df := hdf.trans h.df

/-- **`errno` after a failed wait**: the call of `__errno_location` and the code that reads the word, to a cut. The two
are one segment: between them the thread's `errno` is its own. -/
theorem err_at (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t 3) c) (hb : Body m0 tb pool t num arr nT 174 c.st.data 0)
    (hpc : c.st.pc = Kraken.label! "__errno_location") (hret : retOf c.st.data = Host.addrOf (k + 177)) :
    Runs rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  obtain ⟨hpre, hal, hst, hsc⟩ := call_pre hC h hb
  refine h.cut hC.set hC.sh.stable (Q := fun s ↦ (s.pc = Host.addrOf (k + 160) ∨ s.pc = Host.addrOf (k + 154)) ∧
    ∃ s1, RetOf (LibPost rt B c.rt (fun _ ↦ False) fun _ _ ↦ True) c.st.data s1 ∧ s.data.dmem = s1.data.dmem ∧
      ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], s.data.regs.get64 r = s1.data.regs.get64 r)
    (.step _ (RetOf (CallPost rt B c.rt (fun _ ↦ False) fun σ σ' m m' ↦ Pk.Keep (fun _ ↦ False) σ σ' m m' ∧
        reg m' .rax = Pk.errno tb ∧ Mapped m'.dmem (Pk.errno tb) 4 ∧ NoWrap (Pk.errno tb) 4) c.st.data)
      (.inr (.inr (.inr (.inr (.inl ⟨B, c.rt, hC.lib, hpc, hpre, h.df, hal, trivial, fun q hq ↦
        ⟨.inl (hst q hq), hst q hq⟩, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun st' h' ↦ h'⟩))))) fun s1 hs1 ↦ ?_)
    fun s c' ⟨hp, s1, hs1, hd, hg⟩ hc' ha ↦ ?_
  · have hs2 := hs1
    obtain ⟨hpc1, -, ⟨σ', hp1, hp2, hp3, -, hax, hmap, hnw⟩, hh, hdf⟩ := hs2
    have hadv := Ok.adv_call (M := M) hsc hp1 hp2 hp3 hh hdf
    have hs1' : RetOf (LibPost rt B c.rt (fun _ ↦ False) fun _ _ ↦ True) c.st.data s1 :=
      ⟨hs1.1, hs1.2.1, hs1.2.2.lib fun _ _ ↦ trivial⟩
    have hwf : ({ Env.ofMachine s1.data [(Pk.errno tb, 4)] (fun _ ↦ 0) 0 with roRegions := [0] } : Env).WFRo :=
      wfRo_split [] [(Pk.errno tb, 4)] rfl rfl (fun r hr ↦ by
        rw [List.nil_append, List.mem_singleton] at hr
        subst hr
        exact ⟨hmap, hnw⟩) .nil fun _ hw ↦ nomatch hw
    have hm : Match { Env.ofMachine s1.data [(Pk.errno tb, 4)] (fun _ ↦ 0) 0 with roRegions := [0] } errS s1.data :=
      match_ofMachine_ro (ro := [0]) ⟨rfl, trivial⟩ ⟨hax.trans (BitVec.add_zero _).symm, trivial⟩ trivial
        (bounds := []) trivial (aliases := []) trivial
    have hs1pc : s1 = ⟨s1.data, Host.addrOf (k + 177)⟩ := by rw [← hret, ← hpc1]
    rw [hs1pc]
    refine (Eventually.of_imp (fun s P hs ↦ .inr (.inr (.inr (.inr (.inr (step1Acc_iff.mp hs))))))
      (run_reachesAcc (Rd := fun q ↦ (M q ∨ H.ro q) ∨ InRange (Pk.errno tb) 4 q) (Wr := M) hC.code w177 hwf
        (fun lf hlf ↦ ?_) hm (fun r b n hr j hj ↦ ?_) fun r b n hr hro j hj ↦ ?_)).monoR fun s ⟨lf, hlf, hl⟩ ↦ .inr ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> exact trivial
    · rcases r with _ | r
      · cases hr
        exact .inr (inRange_at hnw hj)
      · cases hr
    · rcases r with _ | r
      · exact absurd (List.mem_singleton_self 0) hro
      · cases hr
    · have hk : errKeeps lf.S = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl <;> decide +kernel
      simp only [errKeeps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
      have hd : s.data.dmem = s1.data.dmem := hl.1.dmem_eq_ro hwf hk.1
      refine ⟨⟨σ', Adv.quiet hadv hd hl.1.df⟩, ?_, s1, hs1', hd, fun r hr ↦ hl.1.regs r _ (hk.2 r hr)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      · exact .inl hl.2.2
      · exact .inr hl.2.2
  · have hb' : Body m0 tb pool t num arr nT 174 c'.st.data := by
      refine hb.ret hC h hs1 (fun q hq ↦ (ha.mem q hq).trans (by rw [hd])) (fun r hr ↦ ?_) (by decide +kernel)
      rw [ha.regs]
      refine hg r ?_
      have : ∀ r ∈ Reg64.rsp :: (kept ++ cutRegs 174).map (·.1),
          r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] := by simp [kept, cutRegs]
      exact this r hr
    rcases hp with hp | hp
    · exact to_cut (j := 160) (by decide) hc' (ha.pc.trans hp) (hb'.sub (by simp [cutRegs]) (by simp [cutWords]))
        (by decide)
    · exact to_cut (j := 154) (by decide) hc' (ha.pc.trans hp) (hb'.sub (by simp [cutRegs]) (by simp [cutWords]))
        (by decide)

/-- The frame's word at RSP is the thread's. -/
theorem ret_at (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B) {K : Nat → DataMem → Prop}
    (h : Ok rt Pk H I M0 σ1 d1 M K c) {s : MachineState} (ha : After M s c)
    (hr : rspOf s.data = frameOf m0 128 + BitVec.ofInt 64 0) : retOf c.st.data = retOf s.data :=
  ret_keep h ha fun j hj ↦ by
    rw [hr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact frame_own hC.stk (by omega)

/-- **After the wait**, woken or not. -/
theorem woken (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t 3) c) (hb : Body m0 tb pool t num arr nT 174 c.st.data)
    (hpc : c.st.pc = Host.addrOf (k + 174)) :
    Runs rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 177) h hpc hb w174 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact to_cut (j := 154) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · exact err_at hC h2 (he 174 0 (by decide +kernel)) (ha.pc.trans hh.2.2.1)
      ((ret_at hC h2 ha (hh.1.regs .rsp (.ptr 0 0) rfl)).trans hh.2.2.2)

/-- **The worker sleeps**: it reads its parker, and while that says so it waits on it. The wait may end at any time. -/
theorem turn_sleep (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 160 c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  refine load_at hC h mem_parker (b := .r13) (off := 0) (S' := (init [4] [(.r13, .ptr 0 0)] [] [] []).setReg .rax
    (some (.load 0 0 4))) (by decide +kernel) rfl ((h.body.regs (.r13, .ptr 5 24) (by simp [cutRegs])).trans
      (add_off (by decide))) (by decide +kernel) fun c1 h1 hpc hb ↦ ?_
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
      hC.small (j := 174) h1 hpc hb w160 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact to_cut (j := 154) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · have hb2 : Body m0 tb pool t num arr nT 174 c2.st.data 0 := he 174 0 (by decide +kernel)
    obtain ⟨hpre, hal, hst, hsc⟩ := call_pre hC h2 hb2
    refine h2.callK hC.set hC.sh.stable (S := B) (W := fun _ ↦ False) (Ret := Pk.Keep fun _ ↦ False)
      (ks := fun _ _ ↦ False) (fun post hpost ↦ .inr (.inr (.inr (.inl ⟨B, c2.rt, hC.lib, ha.pc.trans hh.2.2.1, hpre,
        h2.df, hal, ⟨ha.reg hh.1 (v := .lit 202) rfl, ha.reg hh.1 (v := .lit 137) rfl,
          ha.reg hh.1 (v := .lit 0) rfl⟩, fun q hq ↦
          ⟨.inl (hst q hq), hst q hq⟩, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun st' h' ↦ hpost st' h'⟩))))
      hsc (fun _ _ _ _ h ↦ h.elim) fun s1 c3 hs1 h3 ha3 _ ↦ ?_
    have hs1' : RetOf (LibPost rt B c2.rt (fun _ ↦ False) fun _ _ ↦ True) c2.st.data s1 :=
      ⟨hs1.1, hs1.2.1, hs1.2.2.lib fun _ _ ↦ trivial⟩
    exact woken hC h3 (hb2.ret hC h2 hs1' ha3.mem (fun r _ ↦ by rw [ha3.regs]) (by decide +kernel))
      (ha3.pc.trans (hs1.1.trans ((ret_at hC h2 ha (hh.1.regs .rsp (.ptr 0 0) rfl)).trans hh.2.2.2)))

/-- **THE WAIT LOOP, one turn**: from every cut the worker comes to a cut, or to its call of `drain`, or stops at a stop
entry, whatever the shared words hold. On the way it writes only what `LoopGuar` allows of the pool's words, its own
`parked` and its own `Thread`. -/
theorem loop_turn (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B) (hi : i ∈ cuts)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k i c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact turn_gen hC h (.inl rfl)
  · exact turn_gen hC h (.inr (.inl rfl))
  · exact turn_parked hC h (.inl rfl)
  · exact turn_gen hC h (.inr (.inr (.inl rfl)))
  · exact turn_inc hC h
  · exact turn_token hC h
  · exact turn_dec hC h
  · exact turn_parked hC h (.inr rfl)
  · exact turn_gen hC h (.inr (.inr (.inr (.inl rfl))))
  · exact turn_take hC h
  · exact turn_sleep hC h
  · exact turn_gen hC h (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact turn_entry hC h
  · exact turn_join hC h
  · exact turn_exit hC h
  · exact turn_gen hC h (.inr (.inr (.inr (.inr (.inr rfl)))))

/-- **`drain`'s return**: a callee that keeps the callee-saved registers and the thread's bytes off its stack brings the
worker back to the loop, where it leaves the dispatch. `drain` itself is a parameter here. -/
theorem drain_back (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : DrainAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k c) {s1 : MachineState}
    (hr : RetOf (LibPost rt B c.rt (fun _ ↦ False) fun _ _ ↦ True) c.st.data s1) (ha : After M s1 c')
    (hc : Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t 2) c') :
    LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 205 c' :=
  ⟨hc, ha.pc.trans (hr.1.trans h.ret), h.body.ret hC h.ok hr ha.mem (fun r _ ↦ by rw [ha.regs]) (by decide +kernel),
    fun h' ↦ absurd h' (by decide)⟩

end

end

end ProverAsm.Runtime.Worker.Loop
