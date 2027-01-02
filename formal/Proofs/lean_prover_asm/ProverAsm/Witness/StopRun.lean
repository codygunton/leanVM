module

public import ProverAsm.Runtime.LibcWitness.Pinned.TopoStop
public meta import ProverAsm.Runtime.LibcWitness.Pinned.TopoStop
public import ProverAsm.Runtime.LibcWitness.Pinned.KitAcc
public import ProverAsm.Runtime.X64.OnceMoves
public meta import ProverAsm.Runtime.X64.OnceCallWalk
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public meta import ProverAsm.Runtime.LibcWitness.Code
public import ProverAsm.Witness.Place.All
public meta import ProverAsm.Witness.Place.All
import ProverAsm.Heavy

/-!
# `TOPOLOGY`'s setup where the heap is full (x86-64)

`topology_full`: with a full heap of the model library, the pinned setup calls `Once::call`, its closure and `perf_cores`, whose first act is `malloc(128)`. That fails, and the run is at
`raw_vec::handle_error`. Up to there each step writes only the call's stack and the `Once` word (`WF`). **The run stops at its first allocation**: it shows nothing about a run that completes the setup.
-/

namespace ProverAsm.Witness.StopRun

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.TopoStop ProverAsm.Runtime.LibcWitness.StopFull ProverAsm.Runtime.OnceWalk
open ProverAsm.Runtime.Topo.HashSet (wst wenv_wf Win Fr frame_scr StackAt slot_win slot_known)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped inRange_num not_isNone_of_isSome)
open ProverAsm.Witness.Place.All (libNames)

@[expose] public section

/-- The model library. -/
abbrev lib0 : List Directive := libcOf libNames

/-- What the setup writes before the first allocation: its stack, with the return address, and the `Once` word. -/
def WF [Kraken.Labels] (Sc : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratchRet m0 (Sc + 176) p ∨ InRange (addrOf topologyLabel + 16#64) 4 p

/-- **The heap is full**: the bump word is the heap's end, and no thread has started. -/
structure Full (d : DataMem) : Prop where
  bump : WordAt d bumpW 8 536870912
  thr : WordAt d thrW 8 0

/-- R13 is not above RBP. So it is no range of CPUs (`BigCpuRange`). -/
def Low (m : MachineData) : Prop := (reg m .r13).toNat ≤ (reg m .rbp).toNat

end

set_option Elab.async false

sym_walk fI := run codeI ProverX64V3Clmul.Pool.TopologyTopologyClosure0.jumpTargets [] 0
  (wst [56, 24] [1] [(.rsp, .ptr 0 48)] [(topologyLabel, 1)] [⟨1, 16, 4, .lit 3⟩])
sym_walk fC := run codeC ProverX64V3Clmul.Pool.TopologyTopologyClosure02.jumpTargets [12] 0
  (wst [24, 8, 8] [2] [(.rsp, .ptr 0 16), (.rdi, .ptr 2 0)] [] [⟨1, 0, 8, .label topologyLabel⟩, ⟨2, 0, 8, .ptr 1 0⟩])
sym_walk fO := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [] 0 (sEntry 3)
sym_walk fP := run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets [] 0
  (wst [840, 8] [1] [(.rsp, .ptr 0 832)] [(gotLabel "malloc", 1)] [⟨1, 0, 8, .label "malloc"⟩])
sym_walk fH := run codeP ProverX64V3Clmul.Pool.TopologyPerfCores.jumpTargets [] 10
  (wst [840] [] [(.rsp, .ptr 0 8), (.rax, .lit 0)])
sym_walk fM := run lib0 [] [] 279 (wst [8, 8, 8] [0, 1, 2] [(.rsp, .ptr 0 0)] [] [⟨1, 0, 8, .lit 536870912⟩, ⟨2, 0, 8, .lit 0⟩] [(.lit 268435456, 1, 0), (.lit 268435464, 2, 0)])
sym_walk fM2 := run lib0 [] [] (off 22) (wst [8, 8, 8] [0, 1, 2] [(.rsp, .ptr 0 0)] [] [⟨1, 0, 8, .lit 536870912⟩, ⟨2, 0, 8, .lit 0⟩] [(.lit 268435456, 1, 0), (.lit 268435464, 2, 0)])
sym_walk fM3 := run lib0 [] [] (off 30) (wst [8, 8, 8] [0, 1, 2] [(.rsp, .ptr 0 0)] [] [⟨1, 0, 8, .lit 536870912⟩, ⟨2, 0, 8, .lit 0⟩] [(.lit 268435456, 1, 0), (.lit 268435464, 2, 0)])
sym_walk fM4 := run lib0 [] [] (off 26) (wst [8, 8, 8] [0, 1, 2] [(.rsp, .ptr 0 0), (.r8, .lit 0)] [] [⟨1, 0, 8, .lit 536870912⟩, ⟨2, 0, 8, .lit 0⟩] [(.lit 268435456, 1, 0), (.lit 268435464, 2, 0)])
public section

theorem Low.regs {m m' : MachineData} (h : Low m) (h1 : m'.regs.get64 .r13 = m.regs.get64 .r13) (h2 : m'.regs.get64 .rbp = m.regs.get64 .rbp) : Low m' := by
  unfold Low
  rw [show reg m' .r13 = reg m .r13 from h1, show reg m' .rbp = reg m .rbp from h2]
  exact h

/-- R13 where `Once::call` calls the closure: an address of its frame. -/
theorem once_r13 : e3W.S0.reg .r13 = some (.ptr 0 48) := by
  have e : fO.S0 = e3W.S0 := by
    have := Option.some.inj (fO.symm.trans entry3_eq)
    simpa using this
  exact e ▸ rfl

section Run
variable [Host] {k k' : Nat} {rt : Runtime} {Sc S : Nat} {σ σ0 : RtState} {m0 m m1 : MachineData}

/-- **From the entry to `Once::call`.** -/
theorem to_onceE (hp : NativeRustcX64.Placed codeI k) (h : Entry rt Sc σ m0) :
    Eventually (OnlyW (WF Sc m0)) (fun st ↦ st.pc = Kraken.label! onceCallLabel ∧ AtOnce m0 st.data)
      ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hr := h.r0
  have hb : (HashSet.fr 48 m0).toNat = (rspOf m0).toNat - 48 := h.ib_toNat
  have ht : Win (Sc + 176) m0 m0 (addrOf topologyLabel, 24) := win_of (by decide) h.map h.nw h.off
  refine wstepE (F := 48) (m0 := m0) (Ws := []) (Rs := [(addrOf topologyLabel, 24)]) (j := 17) hp fI
    ?_ (fun i hi ↦ .inl (h.frame hi)) (fun _ hw ↦ nomatch hw) rfl (by decide +kernel) rfl ?_ ?_ ?_ (fun w hm ↦ ?_) trivial trivial [(0, 0, 48)] (by decide +kernel) fun lf hlf st hl hk hs ↦ ?_
  · refine wenv_wf h.pre.1 (by omega) (fun _ hp ↦ stackOk_mapped h.pre.1 hp) (fun r hr ↦ ?_) .nil fun _ hw ↦ nomatch hw
    rw [List.nil_append, List.mem_singleton] at hr
    exact hr ▸ ht
  · exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rsp_top rfl, trivial⟩
  · exact ⟨rfl, trivial⟩
  · rw [List.mem_singleton] at hm
    subst hm
    exact WordAt.bytes (o := 16) (x := BitVec.ofNat 64 3) h.word
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc⟩ := hl
  have wd := fun (o : Nat) (v : Sym) (ho : o + 8 ≤ 56) (hw : ∀ i < 8, findWrite 0 (o + i) fI.S0.mem = some (v, i)) ↦
    word_written hm (r := 0) (n := 8) (b := ib m0) (sz := 56) rfl ho hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w24 := wd 24 (.ptr 0 32) (by decide) (by decide +kernel)
  have w32 := wd 32 (.label topologyLabel) (by decide) (by decide +kernel)
  refine .done _ ⟨hpc.1, (hm.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _),
    (hm.regs .rdi (.bin .add .W64 (.label topologyLabel) (.lit 16)) rfl).trans Topo.add64, hm.regs .rsi (.ptr 0 24) rfl,
    hm.regs .rdx (.label topoOnceVtableLabel) rfl, hk, fun p hp ↦ hs p fun ⟨q, hq, b, sz, hbs, h3, h4⟩ ↦ hp ?_, w24,
    w32, hm.df.trans h.df⟩
  rw [List.mem_singleton] at hq
  subst hq
  cases hbs
  simp only at h3 h4
  omega

/-- **From the closure's entry to `perf_cores`.** -/
theorem closure_perf (hp : NativeRustcX64.Placed codeC k')
    (ht0 : addrOf topologyLabel ≠ 0) (hlow : Low m1)
    (h : Entry rt Sc σ m0) (a : AtOnce m0 m) (hcb : OnceCallback rt (Sc + 16) σ m m1) :
    Eventually (OnlyW (WF Sc m0)) (fun st ↦ st.pc = Kraken.label! ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel ∧ CorePre rt Sc σ st.data ∧ Low st.data ∧
      ∃ j, j ≤ 176 ∧ rspOf st.data = rspOf m0 - BitVec.ofNat 64 j) ⟨m1, Host.addrOf (k' + 0)⟩ := by
  obtain ⟨⟨j, hj, hrj⟩, hal, hdi, hdf, hk1, hs1, -⟩ := hcb
  have hr := h.r0
  have hj' : j ≤ 112 := hj
  clear hj
  have hnw := h.nw
  have hnw' : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := hnw
  have hm : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, h.ib_toNat]
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 - j := by rw [hrj, toNat_sub_of_le (by omega), hm]
  have h24 := h.ib_add (o := 24) (by decide)
  have h32 := h.ib_add (o := 32) (by decide)
  -- what `Once::call` wrote
  have hV1 : ∀ p, onceFrameAt m p ∨ InRange (reg m .rdi) 4 p →
      ((rspOf m0).toNat - 160 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 48) ∨
        InRange (addrOf topologyLabel + 16#64) 4 p := fun p hp ↦ by
    rcases hp with hp | hp
    · left
      unfold onceFrameAt at hp
      rw [show onceFrame = 112 from rfl, inRange_num (A := (rspOf m0).toNat - 160)
        (by rw [toNat_sub_of_le (by omega), hm]; omega) (by omega)] at hp
      omega
    · right
      rwa [a.rdi] at hp
  have hB2 : Body rt σ [] (WI Sc m0) σ.live m0 σ [] m1 := (h.body1 a).write h.wr hk1 hs1 fun p hp ↦ .inl (by
    rcases hV1 p hp with hp | hp
    · exact .inl (h.scr.2 (by omega))
    · exact .inr (word_part h hp))
  -- the captures' words
  have cw : ∀ o v, 24 ≤ o → o + 8 ≤ 48 → WordAt m.dmem (ib m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m1.dmem (ib m0 + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦ hw.of_agree fun i hi ↦ hs1 _ fun hq ↦ by
    rw [addr_add] at hq
    rcases hV1 _ hq with hq | hq
    · rw [h.ib_add (by omega)] at hq
      omega
    · exact h.off _ (word_part h hq) (h.frame (by omega))
  have cdata := cw 24 _ (by decide) (by decide) a.data
  have ccap := cw 32 _ (by decide) (by decide) a.cap
  -- the closure's frame
  have hcb : (HashSet.fr 16 m1).toNat = (rspOf m0).toNat - 64 - j := by
    rw [toNat_sub_of_le (S := 16) (by omega), hr1]
    omega
  have hrj1 : rspOf m1 = rspOf m0 - BitVec.ofNat 64 (48 + j) := by
    apply BitVec.eq_of_toNat_eq
    rw [hr1, toNat_sub_of_le (by omega)]
    omega
  have hst2 := hB2.stack h.pre no_blk
  have h1 : StackOk m1 16 := HashSet.stackOk_down h.pre.1 hst2 hrj1 (by omega)
  have hk0 : HashSet.StackAt 16 m1 m1 := fun _ hp ↦ stackOk_mapped h1 hp
  have iw : ∀ {o v}, 24 ≤ o → o + 8 ≤ 48 → WordAt m1.dmem (ib m0 + BitVec.ofNat 64 o) 8 v →
      Win 16 m1 m1 (ib m0 + BitVec.ofNat 64 o, 8) := fun {o v} h3 h4 hw ↦ by
    have h5 := h.ib_add (o := o) (by omega)
    have h6 : NoWrap (ib m0 + BitVec.ofNat 64 o) 8 := by unfold NoWrap; omega
    refine win_of (by decide) hw.1 h6 fun p hp hs ↦ ?_
    rw [Sym.inRange_iff h6] at hp
    rw [scratchRet_iff h1.1 h1.2.1] at hs
    omega
  refine wstepE (F := 16) (m0 := m1) (Ws := [(ib m0 + BitVec.ofNat 64 32, 8)])
    (Rs := [(ib m0 + BitVec.ofNat 64 24, 8)]) (j := 8) hp fC ?_ (fun i hi ↦ ?_) (fun w hw i hi ↦ ?_) rfl ?_ rfl ?_ ?_ trivial (fun w hw ↦ ?_) trivial trivial
    [(0, 0, 16), (1, 0, 8)] ?_ fun lf hlf st hl hk hs ↦ ?_
  · refine wenv_wf h1 (Nat.le_refl _) hk0 (fun r hr ↦ ?_) (List.pairwise_singleton _ _)
      fun w hw r hr ↦ ?_
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact iw (by decide) (by decide) ccap
      · exact iw (by decide) (by decide) cdata
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
      subst hr hw
      exact .inr (show (ib m0 + BitVec.ofNat 64 24).toNat + 8 ≤ (ib m0 + BitVec.ofNat 64 32).toNat by omega)
  · refine .inl (h.srt.2 ?_)
    rw [toNat_add_of_lt (by omega), hcb]
    omega
  · rw [List.mem_singleton] at hw
    subst hw
    rw [addr_add]
    exact .inl (h.frame (by omega))
  · decide +kernel
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · exact ⟨rsp_top rfl, (hdi.trans a.rsi).trans (ptr0 (sz := 8) rfl), trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact bytes0 ccap
    · exact fun i hi ↦ (bytes0 cdata i hi).trans (congrArg (some <| NativeRustcX64.Sym.byteOf · i) (BitVec.add_zero _).symm)
  · decide +kernel
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- the captures are there
    have hc := of_decide_eq_true (eq64.symm.trans hl.2.1.1)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hc
    exact absurd hc ht0
  -- `perf_cores`
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc⟩ := hl
  have hB3 := hB2.write h.wr hk hs fun p hp ↦ .inl (.inl (h.scr.2 (by
    obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb <;> simp only at h3 h4 <;> omega)))
  have hrsp3 : rspOf st.data = HashSet.fr 16 m1 := (hm3.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
  have hrj3 : rspOf st.data = rspOf m0 - BitVec.ofNat 64 (48 + (j + 16)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrsp3, hcb, toNat_sub_of_le (by omega)]
    omega
  have hal3 : (rspOf st.data).toNat % 16 = 8 := by
    rw [hrsp3, hcb]
    rw [hr1] at hal
    omega
  have rd : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ coreReads → CallerBytes σ Sc st.data a n ∧
      ∀ v, WordAt m0.dmem a n v → WordAt st.data.dmem a n v := fun {a n} hr ↦ by
    obtain ⟨hc, ht⟩ := h.reads _ hr
    have hb : ∀ i < n, ¬ InBlks [] (a + BitVec.ofNat 64 i) := fun _ _ ↦ not_inBlks_nil
    exact ⟨hB3.callerBytes h.pre hrj3 (by omega) hc hb, fun v hv ↦ hB3.word hv (not_zone hc hb) fun i hi hw ↦
      hw.elim (fun hw ↦ (hc.2.2 i hi).2 (scr_ret h.pre.1 hw)) (ht i hi)⟩
  have ra := rd (a := gotAddr "sched_getaffinity") (n := 8) (by simp [coreReads])
  have ro := rd (a := gotAddr "open64") (n := 8) (by simp [coreReads])
  exact .done _ ⟨hpc.1, ⟨⟨hB3.rtPre h.pre no_blk hrj3 (by omega), hm3.df.trans hdf, hal3⟩,
    (rd (by simp [coreReads])).1, h.nul, ra.1, ra.2 _ h.affB, ro.1, ro.2 _ h.opnB⟩, hlow.regs (hm3.regs .r13 (.reg .r13) rfl) (hm3.regs .rbp (.reg .rbp) rfl), _, by omega, hrj3⟩

/-- **From the setup's entry to `perf_cores`.** -/
theorem to_perf (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k')
    {ko : Nat} (hq : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (ht0 : addrOf topologyLabel ≠ 0)
    (h : Entry rt Sc σ m0) : Eventually (OnlyW (WF Sc m0)) (fun st ↦ st.pc = Kraken.label! ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel ∧ CorePre rt Sc σ st.data ∧ Low st.data ∧
      ∃ j, j ≤ 176 ∧ rspOf st.data = rspOf m0 - BitVec.ofNat 64 j) ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine Eventually.bindR (to_onceE hp h) fun st1 ⟨hpc1, a⟩ ↦ ?_
  have hr := h.r0
  have hm : (rspOf st1.data).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, h.ib_toNat]
  -- what the frame's writes leave alone
  have keep : ∀ p, ¬ scratchRet m0 (Sc + 176) p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hn ↦
    a.same p fun hq ↦ hn (h.srt.2 (by omega))
  have h16 : NoWrap (addrOf topologyLabel + 16#64) 4 := by
    have hnw : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := h.nw
    unfold NoWrap
    rw [show (addrOf topologyLabel + 16#64).toNat = (addrOf topologyLabel).toNat + 16 from toNat_add_of_lt (by omega)]
    omega
  have hw3 : WordAt st1.data.dmem (reg st1.data .rdi) 4 3 := by
    rw [a.rdi]
    exact h.word.of_agree fun i hi ↦ keep _ (h.off _ (word_part h (inRange_at h16 hi)))
  have hvt : WordAt st1.data.dmem (reg st1.data .rdx + 32#64) 8
      (Kraken.label! topoOnceClosureLabel).toBitVec.toNat := by
    rw [a.rdx]
    exact h.vt.of_agree fun i hi ↦ keep _ (h.voff _ (inRange_at h.vnw hi)).1
  have hrt1 : RtPre rt (Sc + 16 + onceFrame) σ st1.data := (h.body1 a).rtPre h.pre no_blk (j := 48) a.rsp
    (by unfold onceFrame; omega)
  have hpre : OncePre rt (Sc + 16) σ (Kraken.label! topoOnceClosureLabel) st1.data := by
    refine ⟨hrt1, a.df, ?_, .inl hw3, by rw [a.rdi]; exact h16, fun p hp ↦ ?_, fun l hl i hi hq ↦ ?_, hvt,
      by rw [a.rdx]; exact h.vnw, fun p hp ↦ ?_, h.err.frame a.kept fun p hp ↦ h.once_ret a hp, ?_⟩
    · have := h.al
      rw [hm]
      omega
    · rw [a.rdi] at hp
      exact ⟨h.own p (word_part h hp), fun hq ↦ h.off p (word_part h hp) (h.once_ret a hq)⟩
    · rw [a.rdi] at hq
      exact h.got l hl i hi (word_part h hq)
    · rw [a.rdx] at hp
      exact ⟨fun hq ↦ (h.voff p hp).1 (h.once_ret a hq), by rw [a.rdi]; exact (h.voff p hp).2⟩
    · have ho := h.errOff
      have hnw : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := h.nw
      have h17 : (addrOf topologyLabel + 16#64).toNat = (addrOf topologyLabel).toNat + 16 := toNat_add_of_lt (by omega)
      rw [a.rdi]
      unfold Apart at ho ⊢
      omega
  obtain ⟨hwf, hm0⟩ := entry_match hpre hw3 rfl (Host.addrOf (ko + 77)).toBitVec
  have e0 : fO.S0 = e3W.S0 := by
    have := Option.some.inj (fO.symm.trans entry3_eq)
    simpa using this
  refine walkE0 hq entry3_eq hwf (fun p hw ↦ ?_) (fun lf hlf ↦ ?_) (hpc1.trans (entry_pc hq)) hm0 fun lf hlf st2 hl ↦ ?_
  · obtain ⟨r, b, n, hreg, hnr, i, hi, hpi⟩ := hw
    rcases r with _ | _ | _ | _ | _ | r
    · cases hreg
      refine .inl (h.once_ret a ?_)
      subst hpi
      have := hrt1.1
      rw [scratchRet_iff this.1 this.2.1, toNat_add_of_lt (by rw [toNat_sub_of_le (S := 112) (by omega)]; omega), toNat_sub_of_le (S := 112) (by omega)]
      unfold onceFrame
      omega
    · cases hreg
      subst hpi
      exact .inr (a.rdi ▸ inRange_at (a.rdi ▸ h16) hi)
    · exact absurd (by simp) hnr
    · exact absurd (by simp) hnr
    · exact absurd (by simp) hnr
    · exact nomatch hreg
  · rw [List.mem_singleton] at hlf
    subst hlf
    exact rfl
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hmt, -, hpc, -⟩ := hl
  have hlow : Low st2.data := by
    have hb : (rspOf st1.data - 112#64).toNat = (rspOf st1.data).toNat - 112 := toNat_sub_of_le (S := 112) (by omega)
    unfold Low
    rw [show reg st2.data .r13 = _ from hmt.regs .r13 (.ptr 0 48) (e0 ▸ rfl), show reg st2.data .rbp = _ from hmt.regs .rbp (.ptr 0 104) (e0 ▸ rfl)]
    show (rspOf st1.data - 112#64 + 48#64).toNat ≤ (rspOf st1.data - 112#64 + 104#64).toNat
    rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
    omega
  have hpc2 : st2.pc = Host.addrOf (k' + 0) := (hpc.trans (Int64.ofBitVec_toBitVec _)).trans (hp'.label (j := 0) rfl)
  obtain ⟨d2, q2⟩ := st2
  simp only at hpc2
  subst hpc2
  exact closure_perf hp' ht0 hlow h a (callback hpre hw3 hmt).1

/-- **From the entry to the call of `malloc`** for 128 bytes. -/
theorem to_mallocE (hp : NativeRustcX64.Placed codeP k) (hc : CorePre rt S σ0 m0) (hS1 : 832 ≤ S) {Wr : BitVec 64 → Prop} (hW : ∀ p, scratchRet m0 S p → Wr p) (hlow : Low m0) :
    Eventually (OnlyW Wr) (fun st ↦ st.pc = Kraken.label! "malloc" ∧ retOf st.data = Host.addrOf (k + 10) ∧
      Low st.data ∧ St rt S σ0 m0 0 [] σ0 [] st.data) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h0 := hc.pre.1.1
  have mm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hB0 : Body rt σ0 [] (W S m0) σ0.live m0 σ0 [] m0 := .start hc.pre.1 (.refl _)
  have hst0 : StackAt S m0 m0 := fun _ hp ↦ stackOk_mapped h0 hp
  have wm := slot_win hc.pre.1 hB0.at_ mm
  refine wstepE (F := 832) (m0 := m0) (Ws := []) (Rs := [(gotAddr "malloc", 8)]) (j := 10) hp fP
    ?_ (fun i hi ↦ hW _ (frame_scr h0 hS1 hi)) (fun _ hw ↦ nomatch hw) rfl ?_ rfl ?_ ?_ ?_ (fun w hw ↦ ?_) trivial trivial [(0, 0, 832)] ?_ fun lf hlf st1 hl hk1 hs1 ↦ ?_
  · exact wenv_wf h0 hS1 hst0 (fun r hr ↦ by rw [List.nil_append, List.mem_singleton] at hr; exact hr ▸ wm) .nil
      fun _ hw ↦ nomatch hw
  · decide +kernel
  · exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rsp_top rfl, trivial⟩
  · exact ⟨rfl, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hB0.at_ mm
  · decide +kernel
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  have hF1 : Fr 832 0 [] [] [] m0 st1.data := .start (Ws := []) h0 hS1 (fun _ hw ↦ nomatch hw) hc.pre.2.1 hm1 hs1
    (by decide) rfl rfl rfl
  have hB1 : Body rt σ0 [] (W S m0) σ0.live m0 σ0 [] st1.data := hB0.leaf (Ws := []) (b := 832) hc.wrOk h0 hS1
    (fun _ hw ↦ nomatch hw) hk1 hs1 (by decide) (by decide) (fun _ hp ↦ hp) fun _ hw ↦ nomatch hw
  exact .done _ ⟨hpc1, hret1, hlow.regs (hm1.regs .r13 (.reg .r13) rfl) (hm1.regs .rbp (.reg .rbp) rfl), hB1, hF1⟩

/-! ## `malloc` with a full heap -/

/-- What the model's `malloc` reads: the return address, the bump word and the threads' word. -/
def mEnv (m : MachineData) : Env := { Env.ofMachine m [(rspOf m, 8), (bumpW, 8), (thrW, 8)] (fun _ ↦ 0) 0 with roRegions := [0, 1, 2] }

omit [Host] in
theorem mEnv_wf (hf : Full m.dmem) (hs : StackOk m 0) : (mEnv m).WFRo := by
  have hr : ∀ i < 8, (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome := fun i hi ↦ stackOk_mapped hs (by
    rw [scratchRet_iff hs.1 hs.2.1, toNat_add_of_lt (by have := hs.2.1; omega)]
    omega)
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' h0 _ h _ ↦ ?_⟩ <;> rcases r with _ | _ | _ | r
  · cases h
    exact hs.2.1
  · cases h
    decide
  · cases h
    decide
  · exact nomatch h
  · cases h
    exact hr
  · cases h
    exact hf.bump.1
  · cases h
    exact hf.thr.1
  · exact nomatch h
  · exact absurd (by simp [mEnv]) h0
  · exact absurd (by simp [mEnv]) h0
  · exact absurd (by simp [mEnv]) h0
  · exact nomatch h

/-- **A walk of the model library** that writes nothing. -/
theorem mwalk {kl i : Nat} (hp : NativeRustcX64.Placed lib0 kl) (hf : Full m.dmem) (hs : StackOk m 0) {S' : SState} {stp : Stop} {regs : List (Reg64 × Sym)}
    (hw : run lib0 [] [] i (wst [8, 8, 8] [0, 1, 2] ((.rsp, .ptr 0 0) :: regs) [] [⟨1, 0, 8, .lit 536870912⟩, ⟨2, 0, 8, .lit 0⟩] [(.lit 268435456, 1, 0), (.lit 268435464, 2, 0)]) = some [⟨[], S', stp⟩])
    (hregs : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (mEnv m)) regs) (hret : stp.RetOk (mEnv m) kl) (hmem : S'.mem = []) {Wr : BitVec 64 → Prop} {R : MachineState → Prop} {st : MachineState}
    (hpc : st.pc = Host.addrOf (kl + i)) (hd : st.data = m)
    (cont : ∀ st', Match (mEnv m) S' st'.data → stp.Ok (mEnv m) kl st' → st'.data.dmem = m.dmem → Eventually (OnlyW Wr) R st') : Eventually (OnlyW Wr) R st := by
  subst hd
  have hwf := mEnv_wf hf hs
  refine walkE0 hp hw hwf (fun p h ↦ ?_) (fun lf hlf ↦ ?_) hpc ?_ fun lf hlf st' hl ↦ ?_
  · obtain ⟨r, b, n, h, h0, -⟩ := h
    rcases r with _ | _ | _ | r
    · exact absurd (by simp [mEnv]) h0
    · exact absurd (by simp [mEnv]) h0
    · exact absurd (by simp [mEnv]) h0
    · exact nomatch h
  · rw [List.mem_singleton] at hlf
    exact hlf ▸ hret
  · have e1 : BitVec.ofNat 64 268435456 = bumpW + BitVec.ofInt 64 0 := by decide
    have e2 : BitVec.ofNat 64 268435464 = thrW + BitVec.ofInt 64 0 := by decide
    refine { match_ofMachine_ro (m := st.data) (vars := fun _ ↦ 0) (ret := 0) (ro := [0, 1, 2]) (regions := [(rspOf st.data, 8), (bumpW, 8), (thrW, 8)]) (sregions := [8, 8, 8])
      (known := (.rsp, .ptr 0 0) :: regs) (labels := []) (bounds := []) (aliases := [(.lit 268435456, 1, 0), (.lit 268435464, 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, hregs⟩ trivial trivial ⟨e1, e2, trivial⟩ with known := fun w hw ↦ ?_ }
    · have hw' : w ∈ [(⟨1, 0, 8, .lit 536870912⟩ : Write), ⟨2, 0, 8, .lit 0⟩] := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact bytes0 (x := BitVec.ofNat 64 536870912) hf.bump
      · exact bytes0 (x := BitVec.ofNat 64 0) hf.thr
  · rw [List.mem_singleton] at hlf
    subst hlf
    refine cont st' hl.1 hl.2.2 (Commit.X64.Keep.dmem_ext fun p ↦ hl.1.sameOutside_ro hwf p fun ⟨w, hw, _⟩ ↦ ?_)
    rw [hmem] at hw
    exact nomatch hw

/-- The registers that the callers use are kept. -/
structure Kp (m m' : MachineData) : Prop where
  mem : m'.dmem = m.dmem
  rsp : rspOf m' = rspOf m
  saved : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  df : m'.df = m.df

theorem Kp.next {S' : SState} {m2 : MachineData} (h : Kp m m1) (hm : Match (mEnv m1) S' m2) (hd : m2.dmem = m1.dmem) (h1 : S'.reg .rsp = some (.ptr 0 0)) (h2 : ∀ r, calleeSaved r = true → S'.reg r = some (.reg r)) :
    Kp m m2 :=
  ⟨hd.trans h.mem, ((hm.regs .rsp _ h1).trans (BitVec.add_zero _)).trans h.rsp, fun r hr ↦ (hm.regs r _ (h2 r hr)).trans (h.saved r hr), hm.df.trans h.df⟩

omit [Host] in
theorem Kp.full (h : Kp m m1) (hf : Full m.dmem) : Full m1.dmem := by
  rw [h.mem]
  exact hf

omit [Host] in
theorem Kp.stack (h : Kp m m1) (hs : StackOk m 0) : StackOk m1 0 := by
  refine ⟨Nat.zero_le _, by rw [h.rsp]; exact hs.2.1, fun i hi ↦ ?_⟩
  rw [h.mem, h.rsp]
  exact hs.2.2 i hi

/-- **`malloc` with a full heap returns `0`**, and it writes nothing and keeps the callee-saved registers and the direction flag. -/
theorem malloc_none {kl : Nat} (hp : NativeRustcX64.Placed lib0 kl) (hf : Full m.dmem) (hs : StackOk m 0) {Wr : BitVec 64 → Prop} {st : MachineState} (hpc : st.pc = Kraken.label! "malloc") (hd : st.data = m) :
    Eventually (OnlyW Wr) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = m.dmem ∧ st'.data.regs.get64 .rax = 0#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = m.df) st := by
  have k0 : Kp m m := ⟨rfl, rfl, fun _ _ ↦ rfl, rfl⟩
  refine mwalk hp hf hs fM trivial trivial rfl (hpc.trans (hp.label (j := 279) (by decide +kernel))) hd fun st1 hm1 hpc1 hd1 ↦ ?_
  have k1 := k0.next hm1 hd1 rfl fun r h ↦ by cases r <;> first | rfl | cases h
  refine mwalk hp (k1.full hf) (k1.stack hs) fM2 trivial trivial rfl (Eq.trans hpc1 (hp.label (j := off 22) (by decide +kernel))) rfl fun st2 hm2 hpc2 hd2 ↦ ?_
  have k2 := k1.next hm2 hd2 rfl fun r h ↦ by cases r <;> first | rfl | cases h
  refine mwalk hp (k2.full hf) (k2.stack hs) fM3 trivial trivial rfl (Eq.trans hpc2 (hp.label (j := off 30) (by decide +kernel))) rfl fun st3 hm3 hpc3 hd3 ↦ ?_
  have k3 := k2.next hm3 hd3 rfl fun r h ↦ by cases r <;> first | rfl | cases h
  have r8 : st3.data.regs.get64 .r8 = 0#64 := (hm3.regs .r8 _ rfl).trans (hm2.regs .r8 (.lit 0) rfl)
  have ra : st3.data.regs.get64 .rax = 0#64 := hm3.regs .rax (.lit 0) rfl
  have s3 := k3.stack hs
  refine mwalk hp (k3.full hf) s3 fM4 ⟨r8, trivial⟩ trivial rfl (Eq.trans hpc3 (hp.label (j := off 26) (by decide +kernel))) rfl fun st4 hm4 hpc4 hd4 ↦ ?_
  have hm : Mapped st3.data.dmem (rspOf st3.data) 8 := fun i hi ↦ stackOk_mapped s3 (by
    rw [scratchRet_iff s3.1 s3.2.1, toNat_add_of_lt (by have := s3.2.1; omega)]
    omega)
  have hret : (Sym.load 0 0 8).eval (mEnv st3.data) = (retOf st3.data).toBitVec := load_reg (a := rspOf st3.data) (BitVec.add_zero _) (wordAt_ret hm)
  refine .done _ ⟨?_, (hm4.regs .rsp (.ptr 0 8) rfl).trans (congrArg (· + 8#64) k3.rsp), hd4.trans k3.mem, (hm4.regs .rax (.reg .rax) rfl).trans ra,
    fun r h ↦ (hm4.regs r (.reg r) (by cases r <;> first | rfl | cases h)).trans (k3.saved r h), hm4.df.trans k3.df⟩
  refine (show st4.pc = Int64.ofBitVec _ from hpc4).trans ?_
  rw [hret, Int64.ofBitVec_toBitVec]
  exact retOf_congr k3.rsp fun q _ ↦ by rw [k3.mem]

theorem malloc_full {kl : Nat} (hp : NativeRustcX64.Placed lib0 kl) (hf : Full m.dmem) (hs : StackOk m 0) {Wr : BitVec 64 → Prop} {st : MachineState} (hpc : st.pc = Kraken.label! "malloc") (hd : st.data = m) :
    Eventually (OnlyW Wr) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = m.dmem ∧ st'.data.regs.get64 .rax = 0#64 ∧
      st'.data.regs.get64 .r13 = m.regs.get64 .r13 ∧ st'.data.regs.get64 .rbp = m.regs.get64 .rbp) st :=
  (malloc_none hp hf hs hpc hd).monoR fun _ ⟨h1, h2, h3, h4, h5, _⟩ ↦ ⟨h1, h2, h3, h4, h5 .r13 rfl, h5 .rbp rfl⟩

/-- **`TOPOLOGY`'s setup with a full heap is at `raw_vec::handle_error`** at its first allocation, with its layout's alignment in RDI. Up to there each step writes only `WF`, and the 64 bytes below RSP are in it. -/
theorem topology_full {B kp ko kl : Nat} (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k') (hpp : NativeRustcX64.Placed codeP kp)
    (hq : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hl : NativeRustcX64.Placed lib0 kl) (ht0 : addrOf topologyLabel ≠ 0) (hS : 896 ≤ Sc)
    (h : Entry (wrt B) Sc σ m0) (hf : Full m0.dmem) :
    Eventually (OnlyW (WF Sc m0)) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 1#64 ∧ Low st.data ∧ ∀ p, InRange (rspOf st.data - 64#64) 64 p → WF Sc m0 p) ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨_, hi⟩ := h.pre.2.1
  have hS8 : 832 ≤ Sc := by omega
  have own : ∀ p, σ.own p → ¬ WF Sc m0 p := fun p ho hw ↦ hw.elim (fun hw ↦ h.pre.2.2.2.1 p hw ho) fun hw ↦ h.own p (word_part h hw) ho
  have hfull : ∀ {d : DataMem}, SameOutside m0.dmem d (WF Sc m0) → Full d := fun hs ↦
    ⟨hf.bump.of_agree fun i h8 ↦ hs _ (own _ (hi.ownBump i (by omega))), hf.thr.of_agree fun i h8 ↦ hs _ (own _ (hi.ownThr h8))⟩
  refine (sameW (to_perf hp hp' hq ht0 h)).bindR fun st1 ⟨⟨hpc1, hc, hlow, j, hj, hrj⟩, hs1⟩ ↦ ?_
  have hW : ∀ p, scratchRet st1.data Sc p → WF Sc m0 p := fun p hp ↦ .inl (scratchRet_down h.pre.1 hrj (by omega) hp)
  have hc0 := hc.pre.1.1
  obtain ⟨d1, q1⟩ := st1
  simp only at hpc1
  rw [hpc1, show Kraken.label! ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel = Host.addrOf (kp + 0) from hpp.label (j := 0) rfl]
  refine (sameW (to_mallocE hpp hc hS8 hW hlow)).bindR fun st2 ⟨⟨hpc2, hret2, hlow2, hst⟩, hs2⟩ ↦ ?_
  have hsp2 : rspOf st2.data = HashSet.fr 832 d1 := hst.fr.rsp.trans (BitVec.add_zero _)
  have hstk := hst.body.stack hc.pre.1 no_blk
  have s2 : StackOk st2.data 0 := HashSet.stackOk_down hc0 hstk hsp2 (by omega)
  refine (malloc_full hl (hfull fun p hp ↦ (hs2 p hp).trans (hs1 p hp)) s2 hpc2 rfl).bindR fun st3 ⟨hpc3, hsp3, hd3, ha3, h13, hbp⟩ ↦ ?_
  have hlow3 := hlow2.regs h13 hbp
  refine wstepE (F := 832) (m0 := d1) (Ws := []) (Rs := []) (j := 2733) hpp fH ?_ (fun i hi ↦ hW _ (frame_scr hc0 hS8 hi)) (fun _ hw ↦ nomatch hw) (hpc3.trans hret2) (by decide +kernel) rfl
    ⟨rfl, trivial⟩ ⟨?_, ha3, trivial⟩ trivial (fun _ hw ↦ nomatch hw) trivial trivial [(0, 0, 8)] (by decide +kernel) fun lf hlf st4 hl4 _ _ ↦ ?_
  · exact wenv_wf hc0 hS8 (fun p hp ↦ hd3 ▸ hstk p hp) (fun _ hr ↦ nomatch hr) .nil fun _ hw ↦ nomatch hw
  · exact hsp3.trans (congrArg (· + 8#64) hsp2)
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm4, -, hpc4⟩ := hl4
  refine .done _ ⟨hpc4.1, hm4.regs .rdi (.lit 1) rfl, hlow3.regs (hm4.regs .r13 (.reg .r13) rfl) (hm4.regs .rbp (.reg .rbp) rfl), fun p hp ↦ hW p ?_⟩
  have hc0 : StackOk d1 Sc := hc0
  have h1 := hc0.1
  have h2 : (HashSet.fr 832 d1).toNat = (rspOf d1).toNat - 832 := toNat_sub_of_le (S := 832) (by omega)
  have h3 : rspOf st4.data = HashSet.fr 832 d1 := (hm4.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
  refine (scratchRet_iff hc0.1 hc0.2.1).2 ?_
  rw [h3, inRange_num (A := (rspOf d1).toNat - 896) (by rw [toNat_sub_of_le (S := 64) (by omega)]; omega) (by omega)] at hp
  omega

end Run

end

#guard_axioms topology_full

end ProverAsm.Witness.StopRun
