module

public import ProverX64V3Clmul.Runtime.DispKit.InitEntryPart
public import ProverX64V3Clmul.Runtime.DispKit.ThreadsPart
public import ProverAsm.Runtime.DispatchRt

/-!
# Part of `InitEntry` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.DispKit.InitEntry`:
`AtHeadU`, `datU`, `head_endsU`, `head_stepU`, `poolPre_of_init`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero get?_of_unwritten
  apart_of_not_inRange apart_symm)

@[expose] public section

section
variable [Host]

/-- **At the head before the pool's setup**, `n` tasks: `AtHeadK`'s registers, and of `HeadInv`
only what the head's walk reads: the frame's numbers, the frame data memory, apart from `IN_TASK`
and `TOPOLOGY`; `TOPOLOGY` with `T` threads, `IN_TASK` clear. -/
structure AtHeadU (K : DispSite) (k : Nat) (c : DispCtx) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.head)
  rsp : rspOf st.data = c.base + 16#64
  it : K.itS.eval (K.headEnv c st.data) = c.X.it
  cnt : K.nS.eval (K.headEnv c st.data) = BitVec.ofNat 64 n
  nLt : n < 2 ^ 64
  df : st.data.df = false
  nt : ∀ b, K.nt = some b → b.eval (K.headEnv c st.data) = decide (n < 2)
  regs : ∀ r ∈ K.headRegs, reg st.data r.1 = r.2.eval c st.data
  fr : FrameOk K c
  frMapped : Mapped st.data.dmem c.base K.fsz
  frIt : ∀ q, InRange c.base K.fsz q → q ≠ c.X.it
  frTopo : ∀ q, InRange c.base K.fsz q → ¬ InRange (addrOf topologyLabel) topoBytes q
  topo : TopologyAt c.X.T st.data.dmem
  inTask : WordAt st.data.dmem c.X.it 1 0
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  itStatics : ¬ ProverX64V3Clmul.Runtime.Statics c.X.it

end

end

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {n : Nat}

/-- **The job's environment register** at a head leaf passing `dataROk` (`dat_of_dataROk` from
`AtHeadU`). -/
theorem datU {st : MachineState} (h : AtHeadU K k c n st) {S : SState}
    (hok : dataROk K S = true) {d' : MachineData} (hm : Match (K.headEnv c st.data) S d') :
    ∀ r, K.dataR = some r → reg d' r = K.e c := by
  intro r hr
  unfold dataROk at hok
  rw [hr] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hok
  rcases hok with hp | ⟨q, hq, hq2, hqr⟩
  · refine (hm.regs r _ hp).trans ?_
    show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
    rw [BitVec.ofInt_natCast]
  · refine (hm.regs r _ hqr).trans ?_
    show reg st.data q.1 = _
    rw [h.regs q hq, hq2]
    rfl

/-- **The head's ends before the pool's setup** (from `AtHeadU`): from the head, `IN_TASK` clear and
`TOPOLOGY` initialized, to the inline path only with fewer than two tasks or threads (the code adds
`TOPOLOGY`'s counts modulo `2^64`), else to `POOL`'s test. -/
theorem head_endsU (H : HeadCode code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadU K k c n st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (AtInlU K k c rs st.data st' ∧ (n < 2 ∨ c.X.T % 2 ^ 64 < 2)) ∨
      AtPoolU K rs k c H.pool n st.data st') st := by
  have hf := h.fr
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts h.topo
  set env := K.headEnv c st.data with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨h.frMapped, hf.frame_nw⟩, ⟨h.inTask.1, c.X.it.isLt⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped h.topo, h.topoNw⟩, trivial⟩ ?_
    have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by have := hf.f16; omega)
      (by decide) fun i hi hin ↦ by
        obtain rfl : i = 0 := by omega
        rw [add_ofNat_zero] at hin
        exact h.frIt _ hin rfl
    have h02 : Apart c.base K.fsz (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
        h.frTopo _ hin (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
    have h12 : Apart c.X.it 1 (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
        have e := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
        exact h.itStatics (e ▸ .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, DispSite.headEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm h01
      · exact h12
  have hm0 : Match env K.headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show K.itS.eval env = c.X.it + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      exact h.it
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (c.X.it + BitVec.ofNat 64 0) 1 0
    rw [add_ofNat_zero]; exact h.inTask)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
    exact ProverX64V3Clmul.Runtime.TopologyAt.once h.topo)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
    rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
    exact heff)
  have c_it : cIT.eval env = false := by
    show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : cTopo.eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  have c_n : H.cN.eval env = decide (n < 2) := by
    cases hK : K.nt with
    | none => exact H.cN_eval hK env n h.nLt h.cnt
    | some b => rw [H.okNt b hK]; exact h.nt b hK
  have c_T := H.cT_eval env perf eff hLp hLe
  obtain ⟨ok2, ok3, ok4⟩ := H.ok
  have hit := h.it
  have hdf := h.df
  have inl : ∀ {S : SState} {st' : MachineState}, leafOk K rs S = true → Match env S st'.data →
      st'.pc = Host.addrOf (k + K.inl) → AtInlU K k c rs st.data st' := fun hok hm hpc ↦ by
    obtain ⟨g1, g2, g3, g4⟩ := leaf_postU hf hdf hit hwf hok hm
    exact ⟨hpc, g1, g2, g3, g4⟩
  refine walk_then hp H.wH hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ h.pc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1; cases hc1
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ (.inl ⟨inl ok2 hm' hpc', .inl (of_decide_eq_true hc1)⟩)
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    refine .done _ (.inl ⟨inl ok3 hm' hpc', .inr ?_⟩)
    rw [hTT, Nat.add_comm perf eff]
    exact of_decide_eq_true hc1
  · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    have h1 := of_decide_eq_false hc1
    have h2 := of_decide_eq_false hc2
    obtain ⟨g1, g2, g3, g4⟩ := leaf_postU hf hdf hit hwf ok4 hm'
    have hle : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact .done _ (.inr ⟨hpc', by omega, by omega, g1, g2, g3, g4, datU h H.okD hm'⟩)

/-- **The head before the pool's setup**: `head_endsU` without the inline path's reason. -/
theorem head_stepU (H : HeadCode code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadU K k c n st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtInlU K k c rs st.data st' ∨
      AtPoolU K rs k c H.pool n st.data st') st :=
  (head_endsU H hp h).mono fun _ h' ↦ h'.imp_left And.left

end

public section

variable [Kraken.Labels]

/-- **The pool's facts after `POOL`'s setup** (`HeadInv.pool`), in the setup's memory `d`, the
runtime at `σ'` after it, `σ` and data `m` at the call: from `PoolInitSpec`'s post (`PoolAt`,
`PoolLive`, the pool's memory the runtime's or unmapped at the call and none of the runtime's after
it), the live blocks apart after it (`RtPost`'s `LiveApart`), and the dispatch's fixed bytes (the
statics, `GLOBAL_PANIC_COUNT`, `IN_TASK`, `WORKER_ID`, the GOT slots) data memory and none of the
runtime's at the call. -/
theorem poolPre_of_init {σ σ' : RtState} {p wp it cell : BitVec 64} {T : Nat} {m : MachineData}
    {d : DataMem} (halign : p.toNat % 128 = 0)
    (hclosed : ∃ v, entryClosed ≤ v ∧ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v)
    (hpool : PoolAt p wp T d) (hlive : PoolLive σ' p wp T d) (hla : LiveApart σ' d)
    (hfresh : ∀ q, PoolMem p wp T d q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q)
    (hfix : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ q = it ∨
      (∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q) :
    PoolPre p wp T it cell σ' d := by
  have off : ∀ q, PoolMem p wp T d q → (m.dmem.get? q).isSome → ¬ σ.own q → False :=
    fun q hq hm ho ↦ by
      rcases (hfresh q hq).1 with h | h
      · exact ho h
      · rw [Option.isNone_iff_eq_none] at h
        rw [h] at hm
        cases hm
  have offF : ∀ q, PoolMem p wp T d q →
      (DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ q = it ∨
        (∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i)) → False :=
    fun q hq hx ↦ off q hq (hfix q hx).1 (hfix q hx).2
  have hpw : ((p, poolBytes) : BitVec 64 × Nat) ≠ (wp, workerBytes * T) := fun e ↦ by
    have := (congrArg Prod.snd e : poolBytes = workerBytes * T)
    unfold poolBytes workerBytes at this
    omega
  refine ⟨halign, hclosed, hpool, pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hla.2.1 hlive.1
      hlive.2.1 hpw, fun q hq ↦ ⟨fun hs ↦ offF q hq (.inl hs), fun hs ↦ offF q hq (.inr (.inl hs))⟩,
    fun hq ↦ offF it hq (.inr (.inr (.inl rfl))),
    fun i hi hq ↦ offF _ hq (.inl (.inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))),
    fun q hq ↦ (hfresh q hq).2,
    fun l hl i hi hq ↦ offF _ hq (.inr (.inr (.inr ⟨l, hl, i, hi, rfl⟩))), fun i hi ho ↦ ?_⟩
  obtain ⟨hb, hbw⟩ := hlive.2.2.1 i hi ho
  have hbp : ((threadOf d wp i, threadBytes) : BitVec 64 × Nat) ≠ (p, poolBytes) := fun e ↦
    absurd (congrArg Prod.snd e : threadBytes = poolBytes) (show threadBytes ≠ poolBytes by decide)
  have hlt : (threadOf d wp i).toNat + threadBytes < 2 ^ 64 := (hla.2.2 _ hb).2.2.2.2.2
  refine ⟨?_, fun j hj ↦ ?_⟩
  · unfold NoWrap
    rw [show parkerOf d wp i = threadOf d wp i + BitVec.ofNat 64 threadParker from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show threadParker < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (by unfold threadParker threadBytes at *; omega)]
    unfold threadParker threadBytes at *
    omega
  · have hqt : InRange (threadOf d wp i) threadBytes (parkerOf d wp i + BitVec.ofNat 64 j) :=
      inRange_parker (ProverX64V3Clmul.Runtime.inRange_add (n := 4) (by decide) hj)
    exact ⟨fun hqp ↦ live_not_both hla hb hlive.1 hbp hqt hqp,
      fun hqw ↦ live_not_both hla hb hlive.2.1 hbw hqt hqw⟩

end

#guard_axioms head_endsU
#guard_axioms poolPre_of_init

end ProverX64V3Clmul.DispKit
