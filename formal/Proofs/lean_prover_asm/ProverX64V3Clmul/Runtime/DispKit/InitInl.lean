module

public import ProverX64V3Clmul.Runtime.DispKit.InitStep

/-!
# Inline pool dispatches: the inline path with the pool not set up (x86-64)

With fewer than two tasks or threads a dispatch never reads `POOL`: before `POOL`'s setup it leaves
`POOL` not initialized. `inl_done` ends at `AtDoneK`, whose `PoolAt` clause is false there with two
threads or more. This module runs that path from `AtInlU` (`head_stepU`) under the head's facts
before the setup (`HeadInvU`):

- `inl_stepU`: to the trampoline's entry on `[0, n)` (`AtTrampU`) or, with no task, to the clear;
- `clear_stepU`: `IN_TASK` cleared, to the dispatch's end;
- `inl_doneU`: under the trampoline's contract, stated for the dispatcher's scratch only (`DispPost`
  with one worker: the other workers do not exist), to a stop or the end `AtDoneU`, which states
  `POOL` still not initialized (`uninit`) and no pool.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Trace (get?_of_unwritten eval_load apart_of_not_inRange)

@[expose] public section

/-- The dispatcher's scratch lines, as the one worker's. -/
def lineU (line : BitVec 64 × Nat) (_ : Nat) : BitVec 64 × Nat := line

section
variable [Host]

/-- **At the trampoline's entry before the pool's setup**, on `[0, n)`, `0 < n`: `AtTramp` with
`KeepU`, no pool. -/
structure AtTrampU (K : DispSite) (k : Nat) (c : DispCtx) (n : Nat) (d0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! K.tramp
  rsp : rspOf st.data = c.base + 8#64
  retA : retOf st.data = Host.addrOf (k + K.tback)
  rdi : reg st.data .rdi = K.e c
  rsi : reg st.data .rsi = 0#64
  rdx : reg st.data .rdx = BitVec.ofNat 64 n
  pos : 0 < n
  df : st.data.df = false
  keep : KeepU K c d0 st.data.dmem

/-- **The head's registers before the pool's setup** the inline path reads, `n` tasks, at the head's
data `d0`: `IN_TASK`'s address, the count, `headRegs`, the test of no task. -/
structure HeadRegsU (K : DispSite) (c : DispCtx) (n : Nat) (d0 : MachineData) : Prop where
  it : K.itS.eval (K.headEnv c d0) = c.X.it
  cnt : K.nS.eval (K.headEnv c d0) = BitVec.ofNat 64 n
  regs : ∀ r ∈ K.headRegs, reg d0 r.1 = r.2.eval c d0
  zt : ∀ env : Env, (∀ r ∈ K.zR, env.regs r.1 = r.2.eval (K.headEnv c d0)) →
    K.cI.eval env = decide (n = 0)

/-- **The dispatch's end with the pool not set up** (`K.done`), from the head's `d0`, the runtime `σ'`
and the lines `lines'` the call left: `AtDoneK`'s registers, slots and memory without the pool.
`POOL` is still not initialized; `IN_TASK` is clear; the call `m → m'` stepped the runtime with the
dispatcher's scratch only. -/
structure AtDoneU (K : DispSite) (k : Nat) (c : DispCtx) (σ : RtState) (line : BitVec 64 × Nat)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0
  kept : KeptOff (RtMem σ 1 (lineU line) d0.dmem) d0.dmem st.data.dmem
  same : SameOutside d0.dmem st.data.dmem (fun q ↦ HeadW K c q ∨ InRange c.lo (c.S - 8) q ∨ Bf q ∨
    RtMem σ 1 (lineU line) d0.dmem q)
  it : st.data.dmem.get? c.X.it = some 0
  uninit : PoolUninit st.data.dmem
  eff : ∃ m m', Val σ (lineU line) σ' lines' m m' ∧ Kept d0.dmem m.dmem ∧
    SameOutside d0.dmem m.dmem (HeadW K c) ∧
    RtStep c.rt 1 c.X.tbs c.X.off σ (lineU line) σ' lines' m m' ∧
    KeptOff (RtMem σ 1 (lineU line) m.dmem) m.dmem m'.dmem ∧
    SameOutside m'.dmem st.data.dmem (HeadW K c)

end

end

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {n : Nat} {σ : RtState} {line : BitVec 64 × Nat} {d0 : MachineData}

/-- **`KeepU` outside the head's walk's bytes.** -/
theorem KeepU.outside {d : DataMem} (h : KeepU K c d0 d) : SameOutside d0.dmem d (HeadW K c) :=
  fun q hq ↦ by
    by_cases hin : InRange c.base K.fsz q
    · exact h.frame q hq hin
    · exact h.same q fun hx ↦ hx.elim (fun e ↦ hq (.inl e)) hin

/-- The stack's bytes and `IN_TASK` are data memory. -/
theorem HeadInvU.fix_mapped (hU : HeadInvU K c σ line d0) {q : BitVec 64} (hq : K.Stk c q ∨ q = c.X.it) :
    (d0.dmem.get? q).isSome :=
  hq.elim (hU.stkMapped q) fun h ↦ hU.mapped q (h ▸ sharedU_it)

/-- **What the trampoline may release is none of the call's stack and not `IN_TASK`**: both stay data memory. -/
theorem callU_mapped (hU : HeadInvU K c σ line d0) {m m' : MachineData} (hkm : Kept d0.dmem m.dmem)
    (hk2 : KeptOff (RtMem σ 1 (lineU line) m.dmem) m.dmem m'.dmem) {q : BitVec 64} (hq : K.Stk c q ∨ q = c.X.it) :
    (m'.dmem.get? q).isSome := by
  have hm := hU.fix_mapped hq
  refine hk2 q (fun h ↦ ?_) (hkm q hm)
  rcases h with h | h | ⟨i, -, hin⟩
  · exact hq.elim (fun hs ↦ hU.stkOwn q hs h) fun e ↦ (hU.own q (e ▸ sharedU_it)).1 h
  · exact not_isNone_of_isSome (hkm q hm) h
  · exact hq.elim (fun hs ↦ hU.stackX q hs (.inl hin)) fun e ↦ hU.lineApart q hin (e ▸ .inr (.inl (inRange_self _)))

/-- `KeepU` across a write of the frame's lowest `16` bytes. -/
theorem KeepU.of_low (hU : HeadInvU K c σ line d0) (hsl : slotsOk K = true)
    (hhs : hslotsOk K = true) {d1 d : DataMem} (hk : KeepU K c d0 d1) (hk' : Kept d1 d)
    (hs : SameOutside d1 d (InRange c.base 16)) : KeepU K c d0 d := by
  have hf := hU.fr
  refine ⟨fun q hq ↦ hk' q (hk.kept q hq), fun q hq ↦ ?_, ?_, fun q hq hin ↦ ?_, fun s hs' ↦ ?_⟩
  · exact (hs q fun h16 ↦ hq (.inr (low_frame hf h16))).trans (hk.same q hq)
  · exact (hs _ fun h16 ↦ hU.it_stk (hf.frame_stk (low_frame hf h16))).trans hk.it
  · exact (hs q fun h16 ↦ hq (.inr (.inl h16))).trans (hk.frame q hq hin)
  · have hb := of_decide_eq_true (List.all_eq_true.mp hsl s
      (of_decide_eq_true (List.all_eq_true.mp hhs s hs')))
    refine WordAt.of_agree (hk.slots s hs') fun i hi ↦ hs _ ?_
    rw [add_add_ofNat]
    exact (frame_hi hf (o := s.1 + i) (by omega) (by omega)).2.1

/-- **A frame byte** from offset `16`, off the slots, is none of the head's walk's writes. -/
theorem not_headW (hU : HeadInvU K c σ line d0) {o : Nat} (h16 : 16 ≤ o) (ho : o < K.fsz)
    (hs : OffSlots K c o) : ¬ HeadW K c (c.base + BitVec.ofNat 64 o) := by
  rintro (hx | hx | ⟨s, hs', hin⟩)
  · exact hU.it_stk (hx ▸ hU.fr.frame_stack ho)
  · exact (frame_hi hU.fr h16 ho).2.1 hx
  · exact hs s hs' hin

/-- **A frame word off the slots** (`frameFree`) in memory the head's outside `HeadW`. -/
theorem free_same (hU : HeadInvU K c σ line d0) (hsl : slotsOk K = true) {d : DataMem}
    (hd : SameOutside d0.dmem d (HeadW K c)) {o : Nat} (hf : frameFree K o 8 = true) {i : Nat}
    (hi : i < 8) : d.get? (c.base + BitVec.ofNat 64 (o + i)) =
      d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := by
  have hf' := hf
  simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
  exact hd _ (not_headW hU (by omega) (by omega) (offSlots_of_free hU.fr hsl hf hi))

/-- **The task count at the inline path's head** (`symOk`) is the head's (`headSym_eval`). -/
theorem headSym_evalU (hU : HeadInvU K c σ line d0) (hsl : slotsOk K = true) {s t : Sym}
    (hn : symOk K rs s t = true) {d : MachineData} (hd : SameOutside d0.dmem d.dmem (HeadW K c))
    (hregs : ∀ r ∈ rs, reg d r.1 = r.2.eval (K.headEnv c d0)) {env : Env}
    (hr : ∀ x, env.regs x = reg d x) (hb0 : env.base 0 = c.base) (hm : env.mem0 = d.dmem) :
    s.eval env = t.eval (K.headEnv c d0) := by
  revert hn
  cases s <;> intro hn <;> simp only [symOk, Bool.false_eq_true] at hn
  case reg r =>
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqr
    have := hregs q hq
    rw [hqr.1, hqr.2] at this
    exact (hr r).trans this
  case load r o w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hf⟩ := hn
    have hwo : wordOf d.dmem (c.base + BitVec.ofNat 64 o) 8 =
        wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8 := wordOf_congr fun i hi ↦ by
      rw [add_add_ofNat]
      exact free_same hU hsl hd hf hi
    show env.load 0 o 8 = (K.headEnv c d0).load 0 o 8
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf', ProverX64V3Clmul.Trace.load_eq_wordOf', hb0, hm]
    exact congrArg (BitVec.ofNat 64) hwo

/-- **The inline path before the pool's setup** (`inl_step`): from its head, with no task to the
clear, memory and `tr` kept; else to the trampoline's entry on `[0, n)`, `tr` kept. -/
theorem inl_stepU (hp : Placed code k) (hU : HeadInvU K c σ line d0) (hR : HeadRegsU K c n d0)
    (hsl : slotsOk K = true) (hhs : hslotsOk K = true) (hn : nOk K rs = true)
    {tr : List (Reg64 × DVal)} (htr : rsOk K tr rs = true)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts K.inl (inlS K.fsz) = some lv) (hok : inlOk K tr lv = true)
    {st : MachineState} (h : AtInlU K k c rs d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (AtTrampU K k c n d0 st' ∧ ∀ r ∈ tr, reg st'.data r.1 = r.2.eval c d0) ∨
      (n = 0 ∧ st'.pc = Host.addrOf (k + K.clear) ∧ rspOf st'.data = c.base + 16#64 ∧
        st'.data.df = false ∧ st'.data.dmem = st.data.dmem ∧
        ∀ r ∈ tr, reg st'.data r.1 = r.2.eval c d0)) st := by
  have hf := hU.fr
  have := hf.top; have := hf.f24
  let env : Env := Env.ofMachine st.data [(c.base, K.fsz)] (fun _ ↦ 0)
    (Host.addrOf (k + K.tback)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env)
    ⟨⟨fun i hi ↦ h.keep.kept _ (hU.stkMapped _ (hf.frame_stack hi)), hf.frame_nw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env (inlS K.fsz) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = c.base + BitVec.ofInt 64 16
    exact h.rsp, trivial⟩ trivial trivial trivial
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  simp only [nOk, Bool.and_eq_true, List.all_eq_true] at hn
  have hnS : K.nC.eval env = BitVec.ofNat 64 n :=
    (headSym_evalU hU hsl hn.1 h.keep.outside h.regs (fun _ ↦ rfl) (Env.base_eq hb0) rfl).trans hR.cnt
  have hcZ : K.cI.eval env = decide (n = 0) := hR.zt env fun r hr ↦ by
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp (hn.2 r hr)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqr
    rw [← hqr.1, ← hqr.2]
    exact h.regs q hq
  have htv := rs_val htr hR.it h.regs
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) h.pc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩ | h''
    · rw [hs]; trivial
    · rw [h''.1.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hl := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨hst, hc⟩, hmem⟩, hsp⟩, hkeep⟩ |
    ⟨⟨⟨⟨⟨⟨⟨⟨hst, hc⟩, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hmem⟩, hwi⟩, hkeep⟩
  · have hz := mem_of_allOf hcs hc
    rw [hcZ] at hz
    rw [hst] at hpc'
    exact .done _ (.inr ⟨of_decide_eq_true hz, hpc', (hm'.regs .rsp _ hsp).trans (by
        show c.base + BitVec.ofInt 64 16 = c.base + 16#64; rfl),
      hm'.df.trans h.df, hm'.dmem_eq_ro hwf hmem,
      fun r hr ↦ (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep
        (List.mem_map.mpr ⟨r, hr, rfl⟩)).trans (htv r hr)⟩)
  · have hz := mem_of_allOf hcs hc
    rw [hcZ] at hz
    rw [hst] at hpc'
    obtain ⟨hpc1, hret1⟩ := hpc'
    have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.base 16) := fun q hq ↦ by
      by_cases hin : InRange c.base K.fsz q
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
        have := hm'.mem 0 c.base K.fsz hb0 j hj
        unfold memByte at this
        rw [hmem] at this
        have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (inRange_of_lt _ (by omega))
        simp only [findWrite, true_and, hj16, ite_false] at this
        exact this
      · exact get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ by
          rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
    exact .done _ (.inl ⟨⟨hpc1, (hm'.regs .rsp _ hsp).trans (by
        show c.base + BitVec.ofInt 64 8 = c.base + 8#64; rfl),
      hret1, (hm'.regs .rdi _ hdi).trans (by
        show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
        rw [BitVec.ofInt_natCast]), (hm'.regs .rsi _ hsi).trans rfl,
      (hm'.regs .rdx _ hdx).trans hnS, Nat.pos_of_ne_zero (of_decide_eq_false hz),
      hm'.df.trans h.df, KeepU.of_low hU hsl hhs h.keep (hm'.kept_ro hwf) hs⟩,
      fun r hr ↦ (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep
        (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (htv r hr)⟩)

/-- **The clear before the pool's setup** (`clear_step`): from the trampoline's return or the clear
(`a`), in memory the head's on the head's slots and the frame words off the slots, `IN_TASK` cleared,
to the dispatch's end with `outRegs`. `IN_TASK`'s address is one of the head's slots (`hitS`) where the clear reads it
from the frame (`itH`), else in the registers `itR`. -/
theorem clear_stepU (hp : Placed code k) (hU : HeadInvU K c σ line d0) (hR : HeadRegsU K c n d0)
    (hitS : itH K = true → (K.itO, 8, DVal.it) ∈ K.hslots) {tr : List (Reg64 × DVal)} {itR : List Reg64}
    (hitR : itROk K tr itR = true) {a : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts a (clrS K itR) = some lv) (hok : clrOk K tr lv = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + a)) (hrsp : rspOf st.data = c.base + 16#64)
    (hkd : ∀ {q}, K.Stk c q ∨ q = c.X.it → (st.data.dmem.get? q).isSome) (hregs : ∀ r ∈ tr, reg st.data r.1 = r.2.eval c d0)
    (hslt : ∀ s ∈ K.hslots, WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
      (s.2.2.eval c d0).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      st.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
        d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i))) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + K.done) ∧
      rspOf st'.data = c.base + 16#64 ∧ st'.data.df = st.data.df ∧
      (∀ r ∈ K.outRegs, reg st'.data r.1 = r.2.eval c d0) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (· = c.X.it) ∧
      st'.data.dmem.get? c.X.it = some 0) st := by
  have hf := hU.fr
  have := hf.top; have := hf.f24
  have hsl' : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
      (s.2.2.eval c d0).toNat := fun s hs h8 ↦ by rw [← h8]; exact hslt s hs
  let env : Env := { Env.ofMachine st.data [(c.base, K.fsz), (c.X.it, 1)] with roRegions := [] }
  have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by omega) (by decide)
    fun i hi hin ↦ by
      obtain rfl : i = 0 := by omega
      rw [ProverX64V3Clmul.Trace.add_ofNat_zero] at hin
      exact hU.it_stk (hf.frame_stk hin)
  have hwf : env.WFRo :=
    (Env.wf_of (env := env)
      ⟨⟨fun i hi ↦ hkd (.inl (hf.frame_stack hi)), hf.frame_nw⟩,
        ⟨fun i hi ↦ hkd (.inr (by
          obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
          exact ProverX64V3Clmul.Trace.add_ofNat_zero _)), by unfold NoWrap; have := c.X.it.isLt; omega⟩,
        trivial⟩ (List.pairwise_pair.mpr h01)).toWFRo
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  have hLit (h : itH K = true) : env.load 0 K.itO 8 = c.X.it := by
    rw [eval_load (v := c.X.it.toNat) (hsl' _ (hitS h) rfl), ProverX64V3Clmul.Trace.ofNat_toNat']
  have hkn : ∀ x v, knTr K tr x v = true → env.regs x = v.eval c d0 := fun x v hx ↦ by
    simp only [knTr, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    rcases hx with ⟨q, hq, rfl, rfl⟩ | ⟨⟨q, hq, rfl, hq2⟩, q', hq', hx, rfl⟩
    · exact hregs q hq
    · show reg st.data q.1 = _
      rw [hregs q hq, hq2, ← hx]
      exact hR.regs q' hq'
  have hm0 : Match env (clrS K itR) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      (allOf_of_forall fun x hx ↦ ?_)
    · show reg st.data .rsp = c.base + BitVec.ofInt 64 16
      exact hrsp
    · rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · next h =>
          obtain rfl := List.mem_singleton.mp hx
          show env.load 0 K.itO 8 = c.X.it + BitVec.ofInt 64 0
          rw [hLit h, ProverX64V3Clmul.Trace.add_ofInt_zero]
        · exact absurd hx List.not_mem_nil
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        show env.regs r = c.X.it + BitVec.ofInt 64 0
        rw [hkn r .it (List.all_eq_true.mp hitR r hr), ProverX64V3Clmul.Trace.add_ofInt_zero]
        rfl
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [endOk, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1]; trivial
  obtain ⟨hm', -, hpc'⟩ := h'
  obtain ⟨e1, e2, e3, e4, e5⟩ := end_leaf hwf hb0 hb1 hkn hsl' hfr (List.all_eq_true.mp hok lf hlf)
    hm' hpc'
  exact .done _ ⟨e1, e2, hm'.df, e5, hm'.kept_ro hwf,
    fun q hq ↦ e4 q hq fun r hr ↦ absurd hr (List.not_mem_nil), e3⟩

/-- **The inline path with the pool not set up**: from its head, under the trampoline's contract for
the dispatcher's scratch, to a stop in `Stp` or the dispatch's end (`AtDoneU`), `POOL` still not
initialized. -/
theorem inl_doneU {Stp : MachineState → Prop} (I : InlCode code K rs) (hp : Placed code k)
    (hU : HeadInvU K c σ line d0) (hR : HeadRegsU K c n d0)
    (hsl : slotsOk K = true) (hhs : hslotsOk K = true) (hn : nOk K rs = true)
    (hitS : itH K = true → (K.itO, 8, DVal.it) ∈ K.hslots)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ SharedU c line q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {Si : Nat}
    (hSi : Si + 8 ≤ c.S)
    (htr : CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σ (lineU line) m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σ 1 c.X.tbs c.X.off (lineU line) Val))
    (hpre : ∀ st', AtTrampU K k c n d0 st' → PreI σ (lineU line) st'.data)
    (hempty : n = 0 → Val σ (lineU line) σ (lineU line) d0 d0) {st : MachineState}
    (h : AtInlU K k c rs d0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneU K k c σ line Bf Val d0 σ' lines' st') st := by
  have hf := hU.fr
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8; have := hf.al
  have hsl8 : ∀ s ∈ K.hslots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ K.fsz - 8 ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 :=
    fun s hs ↦ of_decide_eq_true (List.all_eq_true.mp hsl s
      (of_decide_eq_true (List.all_eq_true.mp hhs s hs)))
  -- `POOL`'s `Once` word off `HeadW`.
  have hPw : ∀ i < 4, ProverX64V3Clmul.Runtime.Statics
      (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact .inr (.inl (inRange_of_lt _ (by unfold poolStaticBytes; omega)))
  have hWoff : ∀ q, SharedU c line q → q ≠ c.X.it → ¬ HeadW K c q := fun q hq hi hx ↦ by
    rcases hx with hx | hx | ⟨s, hs, hx⟩
    · exact hi hx
    · exact hU.not_stk hq (hf.frame_stk (low_frame hf hx))
    · have hs8 := of_decide_eq_true (List.all_eq_true.mp hsl s hs)
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      rw [add_add_ofNat] at hq
      exact hU.not_stk hq (hf.frame_stack (by omega))
  have huninit : ∀ d : DataMem, (∀ q, ProverX64V3Clmul.Runtime.Statics q → d.get? q = d0.dmem.get? q) →
      PoolUninit d := fun d hd ↦ WordAt.of_agree hU.uninit fun i hi ↦ hd _ (hPw i hi)
  have hsIt : ∀ q, ProverX64V3Clmul.Runtime.Statics q → q ≠ c.X.it := fun q hq e ↦
    hU.pub.itStatics (e ▸ hq)
  refine Eventually.bind (inl_stepU hp hU hR hsl hhs hn I.okRs I.wI I.okI h) fun s1 h1 ↦ ?_
  rcases h1 with ⟨ht, htr1⟩ | ⟨hn0, hpc1, hrsp1, hdf1, hd1, hregs1⟩
  · -- the trampoline
    have hPre := hpre s1 ht
    obtain ⟨dm, pcm⟩ := s1
    have hpc0 : pcm = Kraken.label! K.tramp := ht.pc
    subst hpc0
    have hkm : Kept d0.dmem dm.dmem := ht.keep.kept
    have hout1 : SameOutside d0.dmem dm.dmem (HeadW K c) := ht.keep.outside
    have hcell : WordAt dm.dmem c.X.cell 8 c.X.w0 := hU.pub.cellW.of_agree fun i hi ↦ by
      have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) := inRange_of_lt _ hi
      exact hout1 _ (hWoff _ (.inr (.inr (.inr hin))) fun e ↦ hU.pub.itCell (e ▸ hin))
    have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
    refine Eventually.bind (htr dm ⟨ht.rdi, ht.rsi, ht.rdx, ht.pos,
      stackOk_of hf ht.rsp hSi (fun q hq ↦ hkm q (hU.stkMapped q hq)),
      by rw [ht.rsp, hbase]; omega, ht.df, hcell, hU.pub.w0, hPre⟩) fun s2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
    swap
    · exact .done _ (.inl hstop)
    obtain ⟨hsv, hdf2, σ', lines', hst, hso, hval⟩ := hpost
    -- What the call keeps.
    have keep : ∀ q, (d0.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange c.base 16 q →
        ¬ InRange c.lo (c.S - 8) q → ¬ Bf q → ¬ InRange (lineBlock line).1 (lineBlock line).2 q →
        s2.data.dmem.get? q = dm.dmem.get? q := fun q hs ho h16 hlo hb hl ↦ hso q fun hx ↦ by
      rcases hx with hx | hx | hx | hx | hx | ⟨i, -, hx⟩
      · exact (callee_low hf ht.rsp hSi hx).elim h16 hlo
      · exact hx
      · exact hb hx
      · exact ho hx
      · exact not_isNone_of_isSome (hkm q hs) hx
      · exact hl hx
    have hfr2 : ∀ {o : Nat}, 16 ≤ o → o < K.fsz → s2.data.dmem.get? (c.base + BitVec.ofNat 64 o) =
        dm.dmem.get? (c.base + BitVec.ofNat 64 o) := fun h16 ho ↦ by
      obtain ⟨f1, f2, f3⟩ := frame_hi hf h16 ho
      exact keep _ (hU.stkMapped _ f1) (hU.stkOwn _ f1) f2 f3 (fun hb ↦ (hBf _ hb).1 f1)
        fun hl ↦ hU.stackX _ f1 (.inl hl)
    have hst2 : ∀ q, ProverX64V3Clmul.Runtime.Statics q → s2.data.dmem.get? q = d0.dmem.get? q :=
      fun q hq ↦ by
        have hsh : SharedU c line q := .inr (.inl hq)
        have hns := hU.not_stk hsh
        exact (keep q (hU.mapped q hsh) (hU.own q hsh).1
          (fun hx ↦ hns (hf.frame_stk (low_frame hf hx))) (fun hx ↦ hns (hf.out_stack hx).1)
          (fun hb ↦ (hBf q hb).2 hsh) fun hl ↦ hU.lineApart q hl (.inl hq)).trans
          (hout1 q (hWoff q hsh (hsIt q hq)))
    have hsl2 : ∀ s ∈ K.hslots, WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
        (s.2.2.eval c d0).toNat := fun s hs ↦ WordAt.of_agree (ht.keep.slots s hs) fun i hi ↦ by
      rw [add_add_ofNat]
      have := hsl8 s hs
      exact hfr2 (by omega) (by omega)
    have hff2 : ∀ o, frameFree K o 8 = true → ∀ i < 8,
        s2.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
          d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hfo i hi ↦ by
      have hf' := hfo
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      exact (hfr2 (by omega) (by omega)).trans (free_same hU hsl hout1 hfo hi)
    refine Eventually.bind (clear_stepU hp hU hR hitS I.okItR I.wT I.okT (hpc2.trans ht.retA)
      (by rw [hrsp2, ht.rsp, BitVec.add_assoc]; rfl) (fun hq ↦ callU_mapped hU hkm hsv.2 hq)
      (fun r hr ↦ (hsv.1 r.1 (List.all_eq_true.mp I.okSv r hr)).trans (htr1 r hr)) hsl2 hff2)
      fun s3 h3 ↦ .done _ (.inr ⟨σ', lines', ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    refine ⟨e1, e2, e3.trans hdf2, e4, fun q hq hm ↦ e5 q (hsv.2 q
      (fun h ↦ hq (h.imp_right fun h ↦ h.imp_left (isNone_of_kept hkm))) (hkm q hm)), fun q hq ↦ ?_, e7,
      huninit _ fun q hq ↦ (e6 q (hsIt q hq)).trans (hst2 q hq),
      dm, s2.data, hval, hkm, hout1, hst, hsv.2, fun q hq ↦ e6 q fun e ↦ hq (.inl e)⟩
    refine (e6 q fun e ↦ hq (.inl (.inl e))).trans (Eq.trans (hso q fun hx ↦ ?_)
      (hout1 q fun hx ↦ hq (.inl hx)))
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact (callee_low hf ht.rsp hSi hx).elim (fun h16 ↦ hq (.inl (.inr (.inl h16))))
        fun hlo ↦ hq (.inr (.inl hlo))
    · exact hx
    · exact hq (.inr (.inr (.inl hx)))
    · exact hq (.inr (.inr (.inr (.inl hx))))
    · exact hq (.inr (.inr (.inr (.inr (.inl (isNone_of_kept hkm hx))))))
    · exact hq (.inr (.inr (.inr (.inr (.inr hx)))))
  · -- no task
    have hout1 : SameOutside d0.dmem s1.data.dmem (HeadW K c) := by rw [hd1]; exact h.keep.outside
    have hkd1 : Kept d0.dmem s1.data.dmem := by rw [hd1]; exact h.keep.kept
    refine Eventually.bind (clear_stepU hp hU hR hitS I.okItR I.wE I.okE hpc1 hrsp1 (fun hq ↦ hkd1 _ (hU.fix_mapped hq)) hregs1
      (fun s hs ↦ by rw [hd1]; exact h.keep.slots s hs)
      fun o hfo i hi ↦ free_same hU hsl hout1 hfo hi) fun s3 h3 ↦ .done _ (.inr ⟨σ, lineU line, ?_⟩)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
    have hsame : SameOutside d0.dmem s3.data.dmem (HeadW K c) := fun q hq ↦
      (e6 q fun e ↦ hq (.inl e)).trans (hout1 q hq)
    exact ⟨e1, e2, e3.trans hdf1, e4, fun q _ hm ↦ e5 q (hkd1 q hm), fun q hq ↦
        hsame q fun hx ↦ hq (.inl hx), e7,
      huninit _ fun q hq ↦ hsame q (hWoff q (.inr (.inl hq)) (hsIt q hq)),
      d0, d0, hempty hn0, fun _ hq ↦ hq, fun _ _ ↦ rfl,
      ⟨hU.rt, hU.tls, fun i hi _ hq ↦ .inr (.inr ⟨i, hi, hq⟩), fun _ hb _ ↦ hb, fun _ hq ↦ .inl hq,
        fun _ hb hnb ↦ absurd hb hnb, rfl, rfl⟩, fun _ _ h ↦ h, hsame⟩

end

#guard_axioms inl_doneU

end ProverX64V3Clmul.DispKit
