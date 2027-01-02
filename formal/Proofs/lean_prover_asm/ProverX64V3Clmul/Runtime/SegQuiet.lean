module

public import ProverX64V3Clmul.Runtime.Register
public import ProverAsm.Runtime.RtCuts
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Runtime.X64.SegCalls
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A claim's segment that ends at a call which keeps the live blocks

A claim that calls `__tls_get_addr` or `__cxa_thread_atexit_impl` ends a segment there (`QuietIn`). `RtCuts.quiet_core`
gives the ghost clauses of such a call. Here are the rest of the segment's clauses, for any job (`LocalJob.walk`):

- `QuietCall`: the claim's code is at the call, and since the segment's start it wrote only its own stack.
  `QuietCall.of` proves it from what `LocalJob.walk` gives, for a callee whose stack is in the claim's.
- `QuietCall.tlsIn`, `QuietCall.cxaIn`: the two calls' `QuietIn`, given the next boundary at each return.
- `QuietCall.here`: a segment that ends without a call.
- `QuietCall.solid`, `QuietCall.stack`, `QuietCall.line`: what a return leaves: the claim's memory off the callee's
  stack, and the worker's scratch.
-/

namespace ProverX64V3Clmul.Runtime.SegQuiet

open NativeRustcX64 ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- **A claim entered at `m0` is at a call**, in the state `m`, with `S` bytes of stack for the callee. The segment
started with the memory `d` and the ghost state `γ`, and it wrote only the claim's stack since. -/
structure QuietCall [Host] (D : Disp) (m0 : MachineData) (γ : Ghost) (d : DataMem) (S : Nat)
    (m : MachineData) : Prop where
  ghost : GhostOk D.rt D.T γ d
  kept : Kept d m.dmem
  same : SameOutside d m.dmem (scratchRet m0 D.S)
  pre : RtPre D.rt S γ.rt m
  sub : ∀ q, scratchRet m S q → scratchRet m0 D.S q
  foot : ∀ q, scratchRet m0 D.S q → D.Local q ∧ ¬ D.Id q ∧ (d.get? q).isSome
  df : m.df = false

/-- What `LocalJob.walk` says of the bytes that the claims share: they are data memory, none of the runtime's. -/
def Solid (D : Disp) (γ : Ghost) (d : DataMem) : Prop :=
  ∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q → (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q

end

public section

/-- The stack of a callee entered `j` bytes below the claim's entry is in the claim's. -/
theorem scratchRet_down {m0 m : MachineData} {S j N : Nat} (h0 : StackOk m0 N)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : S + j ≤ N) {q : BitVec 64} (hq : scratchRet m S q) :
    scratchRet m0 N q := by
  obtain ⟨h1, h2, -⟩ := h0
  have e0 : (rspOf m0 - BitVec.ofNat 64 N).toNat = (rspOf m0).toNat - N := ProverAsm.Commit.X64.toNat_sub_ofNat h1
  have e1 : (rspOf m).toNat = (rspOf m0).toNat - j := by
    rw [hr]
    exact ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have e2 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - j - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e1]
  unfold scratchRet at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0]
  omega

section
variable [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {c : Claim} {m0 : MachineData}
  {γ : Ghost} {S i : Nat}

/-- **A claim at a call**, from what `LocalJob.walk` gives: its code wrote only its stack, and the callee's stack,
entered `j` bytes below the claim's entry, is in the claim's. -/
theorem QuietCall.of (O : LocalJob.EntryOk D) (hco : ClaimOf D.T D.job.tasks c) (hstk : rspOf m0 = D.stk c.worker)
    (h0 : StackOk m0 D.S) {d : DataMem} (hg : GhostOk D.rt D.T γ d) (hpl : Solid D γ d) {m : MachineData}
    (hk : Kept d m.dmem) (hs : SameOutside d m.dmem (scratchRet m0 D.S)) (hdf : m.df = false) {j : Nat}
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : S + j ≤ D.S) : QuietCall D m0 γ d S m := by
  have loc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q h => LocalJob.scratch_local hstk hco h
  have pl : ∀ q, scratchRet m0 D.S q → (d.get? q).isSome ∧ ¬ γ.rt.own q := fun q h =>
    have h' := hpl q (O.loc q (loc q h)).2 fun h' => O.loc_src (loc q h) (src_iff.2 h')
    ⟨h'.1, h'.2.1⟩
  have got : ∀ q, scratchRet m0 D.S q → GotApart q 1 := fun q h => (O.loc q (loc q h)).1.2.1
  have sub : ∀ q, scratchRet m S q → scratchRet m0 D.S q := fun q h => scratchRet_down h0 hr hj h
  have hg' : GhostOk D.rt D.T γ m.dmem :=
    LocalJob.ghostOk_congr hg (fun q hq => hs q fun h => (pl q h).2 hq) hk
      fun l hl i hi => hs _ fun h => got _ h l hl i hi (BarFix.self _)
  obtain ⟨h1, h2, -⟩ := h0
  have e1 : (rspOf m).toNat = (rspOf m0).toNat - j := by
    rw [hr]
    exact ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  refine ⟨hg, hk, hs, ⟨⟨by omega, by omega, fun i hi => hk _ (pl _ (sub _ ?_)).1⟩, hg'.1.1, hg'.1.2.1,
    fun p hp => (pl p (sub p hp)).2, hg'.1.2.2, fun l hl i hi hp => got _ (sub _ hp) l hl i hi (BarFix.self _)⟩, sub,
    fun q hq => ⟨loc q hq, fun hid => O.cell q hid (.inl ⟨_, hco.2.2, LocalJob.scratch_stk hstk hq⟩), (pl q hq).1⟩, hdf⟩
  exact ProverAsm.Runtime.inRange_ofNat hi (by omega)

/-- **The segment's clauses at the call's return**, which keeps the live blocks, given the next boundary. -/
theorem QuietCall.segPost {st st' : MachineState} {m : MachineData} (h : QuietCall D m0 γ st.data.dmem S m) (hU : U)
    (hA : ¬ A) (hi : i + 1 ≠ n c) {σ' : RtState} (hp : RtPost D.rt S γ.rt σ' (fun _ => False) m st'.data)
    (hl : σ'.live = γ.rt.live) (hh : HoleKept m st'.data) (hB : B c m0 (i + 1) (γ.tok c.worker) st') :
    SegPost D U A W Q n B c m0 i γ st (fun _ => False) st' := by
  obtain ⟨⟨-, hk'⟩, hinv, hla, hso, hown, hgot, hth⟩ := hp
  have hc := RtCuts.quiet_core (w := c.worker) h.ghost h.kept h.same
    (fun q hq => h.sub q (BarFix.toRet hq)) (fun q ho => hk' q fun h => h.elim ho False.elim) ⟨hinv, hla, hgot⟩ hso hown
    hth hl
  refine hc.segPost (fun q hq => ⟨.inr (.inl hq), (h.foot q hq).2.1⟩) hB (fun hn => absurd hU hn)
    (fun ha => absurd ha hA) (fun p hin hn => hh p hin ?_) hi
  rw [h.same p fun hq => not_isSome hn (h.foot p hq).2.2]
  exact hn

/-- **A segment that ends without a call**, the live blocks and the runtime's state as they were: the claim's code wrote
only its stack, and it is at the next boundary. -/
theorem QuietCall.here {st st1 : MachineState} (h : QuietCall D m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hi : i + 1 ≠ n c) (hB : B c m0 (i + 1) (γ.tok c.worker) st1) :
    SegPost D U A W Q n B c m0 i γ st (fun _ => False) st1 := by
  obtain ⟨-, g2, g3, g4⟩ := h.ghost
  have hc : RtCuts.CutOk D.rt D.T c.worker γ γ st.data.dmem st1.data.dmem (scratchRet m0 D.S) fun _ => False :=
    ⟨⟨⟨h.pre.2.1, h.pre.2.2.1, h.pre.2.2.2.2.1⟩, g2, g3, g4⟩,
      ⟨fun q _ hq => h.kept q hq, fun _ _ => rfl, fun _ hb => .inl hb, fun _ hq => .inl hq,
        fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩,
      fun _ hq => hq.elim, fun _ hq => .inl hq, fun _ hb hb' => hb'.resolve_left fun h => h hb,
      fun q hq => h.same q fun h => hq (.inl h)⟩
  refine hc.segPost (fun q hq => ⟨.inr (.inl hq), (h.foot q hq).2.1⟩) hB (fun hn => absurd hU hn)
    (fun ha => absurd ha hA) (fun p _ hn => ?_) hi
  rw [h.same p fun hq => not_isSome hn (h.foot p hq).2.2]
  exact hn

/-- **A segment that ends at `__tls_get_addr`**: `QuietIn`, given the next boundary at each return. -/
theorem QuietCall.tlsIn {st st1 : MachineState} (h : QuietCall D m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hi : i + 1 ≠ n c) (hS : D.rt.budget ≤ S) (hcr : CallRule st1.data) (hpc : st1.pc = Kraken.label! "__tls_get_addr@PLT")
    (hm : Mapped st1.data.dmem (reg st1.data .rdi) 16) (hnw : NoWrap (reg st1.data .rdi) 16)
    (hR : ∀ q, InRange (reg st1.data .rdi) 16 q → R c q)
    (hB : ∀ (σ' : RtState) (st' : MachineState), RtPost D.rt S γ.rt σ' (fun _ => False) st1.data st'.data →
      σ'.live = γ.rt.live → st'.pc = retOf st1.data → rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
      reg st'.data .rax = D.tbs c.worker + BitVec.ofNat 64 (wordOf st1.data.dmem (reg st1.data .rdi + 8#64) 8) →
      B c m0 (i + 1) (γ.tok c.worker) st') :
    QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st1
      (SegPost D U A W Q n B c m0 i γ st fun _ => False) :=
  .inl ⟨S, γ.rt, ⟨hS, rfl⟩, hpc, h.pre, hm, hnw, hcr,
    fun q hq => hq.elim (fun hq => .inr (.inr (.inr (.inl (h.sub q hq))))) fun hq => .inl (hR q hq),
    fun q hq => .inr (.inl (h.sub q hq)),
    fun st' ⟨h1, h2, ⟨σ', hp, hl, hx, hh⟩, hdf⟩ => h.segPost hU hA hi hp hl hh (hB σ' st' hp hl h1 h2 hdf hx)⟩

/-- **A segment that ends at `__cxa_thread_atexit_impl`**: `QuietIn`, given the next boundary at each return. -/
theorem QuietCall.cxaIn {st st1 : MachineState} (h : QuietCall D m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hi : i + 1 ≠ n c) (hS : D.rt.budget ≤ S) (hcr : CallRule st1.data) (hpc : st1.pc = Kraken.label! "__cxa_thread_atexit_impl")
    (hdso : reg st1.data .rdx = addrOf dsoHandleWordLabel)
    (hB : ∀ (σ' : RtState) (st' : MachineState), RtPost D.rt S γ.rt σ' (fun _ => False) st1.data st'.data →
      σ'.live = γ.rt.live → st'.pc = retOf st1.data → rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
      B c m0 (i + 1) (γ.tok c.worker) st') :
    QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st1
      (SegPost D U A W Q n B c m0 i γ st fun _ => False) :=
  .inr ⟨S, γ.rt, ⟨hS, rfl⟩, hpc, h.pre, hcr, hdso,
    fun q hq => ⟨.inr (.inr (.inr (.inl (h.sub q hq)))), .inr (.inl (h.sub q hq))⟩,
    fun st' ⟨h1, h2, ⟨σ', hp, hl, hh⟩, hdf⟩ => h.segPost hU hA hi hp hl hh (hB σ' st' hp hl h1 h2 hdf)⟩

/-- The same as `RtCallIn`, given the next boundary at each return. -/
theorem QuietCall.tls {st st1 : MachineState} (h : QuietCall D m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hi : i + 1 ≠ n c) (hS : D.rt.budget ≤ S) (hcr : CallRule st1.data) (hpc : st1.pc = Kraken.label! "__tls_get_addr@PLT")
    (hm : Mapped st1.data.dmem (reg st1.data .rdi) 16) (hnw : NoWrap (reg st1.data .rdi) 16)
    (hR : ∀ q, InRange (reg st1.data .rdi) 16 q → R c q)
    (hB : ∀ (σ' : RtState) (st' : MachineState), RtPost D.rt S γ.rt σ' (fun _ => False) st1.data st'.data →
      σ'.live = γ.rt.live → st'.pc = retOf st1.data → rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
      reg st'.data .rax = D.tbs c.worker + BitVec.ofNat 64 (wordOf st1.data.dmem (reg st1.data .rdi + 8#64) 8) →
      B c m0 (i + 1) (γ.tok c.worker) st') :
    RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) D.stop st1
      (SegPost D U A W Q n B c m0 i γ st fun _ => False) :=
  .inl ⟨S, γ.rt, ⟨hS, rfl⟩, hpc, h.pre, hm, hnw, hcr,
    fun q hq => hq.elim (fun hq => .inr (.inr (.inr (.inl (h.sub q hq))))) fun hq => .inl (hR q hq),
    fun q hq => .inr (.inl (h.sub q hq)),
    fun st' ⟨h1, h2, ⟨σ', hp, hl, hx, hh⟩, hdf⟩ => h.segPost hU hA hi hp hl hh (hB σ' st' hp hl h1 h2 hdf hx)⟩

/-- The same as `RtCallIn`, given the next boundary at each return. -/
theorem QuietCall.cxa {st st1 : MachineState} (h : QuietCall D m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hstop : ∀ st', LibAbort st' → Host.refuses → D.stop st')
    (hi : i + 1 ≠ n c) (hS : D.rt.budget ≤ S) (hcr : CallRule st1.data) (hpc : st1.pc = Kraken.label! "__cxa_thread_atexit_impl")
    (hdso : reg st1.data .rdx = addrOf dsoHandleWordLabel)
    (hB : ∀ (σ' : RtState) (st' : MachineState), RtPost D.rt S γ.rt σ' (fun _ => False) st1.data st'.data →
      σ'.live = γ.rt.live → st'.pc = retOf st1.data → rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
      B c m0 (i + 1) (γ.tok c.worker) st') :
    RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) D.stop st1
      (SegPost D U A W Q n B c m0 i γ st fun _ => False) :=
  (h.cxaIn hU hA hi hS hcr hpc hdso hB).call hstop

/-! ## What a return leaves -/

/-- A byte of data memory that is not the runtime's nor on the callee's stack is as at the call. -/
theorem post_same {σ' : RtState} {m m' : MachineData} (hp : RtPost D.rt S γ.rt σ' (fun _ => False) m m') {q : BitVec 64}
    (hm : (m.dmem.get? q).isSome) (ho : ¬ γ.rt.own q) (hs : ¬ scratch m S q) : m'.dmem.get? q = m.dmem.get? q :=
  hp.2.2.2.1 q fun h => h.elim ho fun h => h.elim hs fun h => h.elim False.elim fun h => not_isSome h hm

/-- **The claim's stack above the callee's** is as at the call. -/
theorem QuietCall.stack {d : DataMem} {σ' : RtState} {m m' : MachineData} (h : QuietCall D m0 γ d S m)
    (O : LocalJob.EntryOk D) (hpl : Solid D γ d) (hp : RtPost D.rt S γ.rt σ' (fun _ => False) m m') {q : BitVec 64}
    (hq : scratchRet m0 D.S q) (hs : ¬ scratch m S q) : m'.dmem.get? q = m.dmem.get? q :=
  have hl := (h.foot q hq).1
  post_same hp (h.kept q (h.foot q hq).2.2) (hpl q (O.loc q hl).2 fun h' => O.loc_src hl (src_iff.2 h')).2.1 hs

/-- **A byte that the claims share**, off their stacks, is as at the segment's start. -/
theorem QuietCall.solid {d : DataMem} {σ' : RtState} {m m' : MachineData} (h : QuietCall D m0 γ d S m)
    (hpl : Solid D γ d) (hp : RtPost D.rt S γ.rt σ' (fun _ => False) m m') {q : BitVec 64}
    (hm : (D.mem.get? q).isSome) (hr : ¬ RtMem D.σ D.T D.lines D.mem q) (hq : ¬ D.Local q) :
    m'.dmem.get? q = d.get? q := by
  obtain ⟨h1, h2, -⟩ := hpl q hm hr
  have hs : ¬ scratchRet m0 D.S q := fun h' => hq (h.foot q h').1
  exact (post_same hp (h.kept q h1) h2 fun h' => hs (h.sub q (BarFix.toRet h'))).trans (h.same q hs)

/-- **The worker's scratch** is as at the segment's start. -/
theorem QuietCall.line {d : DataMem} {σ' : RtState} {m m' : MachineData} (h : QuietCall D m0 γ d S m)
    (O : LocalJob.EntryOk D) (hco : ClaimOf D.T D.job.tasks c) (hpl : Solid D γ d)
    (hp : RtPost D.rt S γ.rt σ' (fun _ => False) m m') (hl : σ'.live = γ.rt.live) {line : BitVec 64 × Nat}
    (hc : ScratchAt d (scratchCell (D.tbs c.worker) D.off) line) (ht : γ.tok c.worker = lineTok line) :
    (∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → m'.dmem.get? q = d.get? q) ∧
      ScratchAt m'.dmem (scratchCell (D.tbs c.worker) D.off) line := by
  have hb : ∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → m'.dmem.get? q = d.get? q :=
    fun q hq => h.solid hpl hp (O.cell_mapped hco.2.2 hq) (fun h' => O.cell_src hco.2.2 hq (src_iff.2 h'))
      (O.cell_loc hco.2.2 hq)
  refine ⟨hb, LocalJob.scratchAt_congr hc hb (LocalJob.mapped_line (γ := γ) ht fun b hb => ?_)⟩
  exact (hp.2.2.1.2.2 b (by rw [hl]; exact h.ghost.2.1 _ hco.2.2 b hb)).1

end

end

#guard_axioms QuietCall.of
#guard_axioms QuietCall.tls
#guard_axioms QuietCall.cxa
#guard_axioms QuietCall.line

end ProverX64V3Clmul.Runtime.SegQuiet
