import ProverX64V3Clmul.Runtime.Threads.Drain.Run
import ProverX64V3Clmul.Runtime.Threads.Site.MemCall
import ProverX64V3Clmul.Ntt.Replicate.FnJob

/-!
# `replicate`'s dispatch, one thread's `drain`, in the relation with store buffers (threads, a site)

The first real site: a thread that runs `drain` on `replicate`'s job (`replJob`), whose claims are proved as a
confined walk (`repl_run`, a `ClaimRunIn`).

- `SiteJ`: what the claims need of memory, `drain`'s `J`: `replicate`'s invariant, the thread's `WORKER_ID`, the
  thread's stack below `drain`'s frame mapped, the runtime's GOT slots, the job's bytes mapped;
- `relyR`: `drain`'s rely: agreement on `drain`'s bytes, the claims' reads, the thread's own stack and `WORKER_ID`,
  the GOT slots; the counter data and not falling; the job's bytes and the stack staying mapped. `relyC v w`, a
  claim's on the tasks from `v` to `w`: that, and agreement on the tasks' regions (the counter's tiling);
- `claimPre`: at a call of the trampoline, the pool's `ClaimPre` and `GotSeen`, from `Calls` and `J`;
- `repl_claim`: `Hyp.claim` from `repl_run`, by `eventually_runStepIn`;
- `repl_hyp`, `repl_drain_ends`: `drain`'s `Hyp` at this site, and `drain_ends` there.

The library's places, `MemCalls` and `LibApart` (OPEN, for P.02's certificate) are premises.
-/

namespace ProverAsm.Threads.Site

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64 ProverAsm.Threads.DrainWalk
open ProverAsm.Threads.Lift (StepAt StepA)
open ProverX64V3Clmul.Ntt.ReplicateFn
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack)
open ProverAsm.Runtime.DrainWalk (Geo)

/-- The byte `q` is in one of the runtime's GOT slots. -/
def Got [Kraken.Labels] (q : BitVec 64) : Prop := ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q

/-- The thread's own: its stack below `drain`'s frame (`S` bytes) and the frame. -/
def Own (x : MachineData) (S : Nat) (q : BitVec 64) : Prop := InRange (frame x - BitVec.ofNat 64 S) (S + 88) q

/-- **What the claims need of memory** (`drain`'s `J`). -/
structure SiteJ [Kraken.Labels] (env : BitVec 64) (c : Capture) (B : Nat → UInt8) (cell : BitVec 64) (wk : Nat)
    (x : MachineData) (S : Nat) (d : DataMem) : Prop where
  inv : ReplInv env c B d
  cell : WordAt d cell 8 wk
  stk : Mapped d (frame x - BitVec.ofNat 64 S) S
  got : ∀ l ∈ runtimeSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8
  mapped : ∀ q, replJ env c q → (d.get? q).isSome

/-- The bytes `drain`'s rely keeps. -/
def KR [Kraken.Labels] (x : MachineData) (job : Job) (env : BitVec 64) (c : Capture) (cell : BitVec 64) (S : Nat)
    (q : BitVec 64) : Prop :=
  Kd x job q ∨ replR env c q ∨ Own x S q ∨ InRange cell 8 q ∨ Got q

/-- **`drain`'s rely at this site.** -/
def relyR [Kraken.Labels] (x : MachineData) (env : BitVec 64) (c : Capture) (cell : BitVec 64) (S : Nat)
    (d₁ d₂ : DataMem) : Prop :=
  Ag (KR x (replJob env c) env c cell S) (KR x (replJob env c) env c cell S) d₁ d₂ ∧ Mapped d₂ (ctrAt x) 8 ∧
    wordOf d₁ (ctrAt x) 8 ≤ wordOf d₂ (ctrAt x) 8 ∧
    ∀ q, replJ env c q ∨ Own x S q → (d₁.get? q).isSome → (d₂.get? q).isSome

/-- The claim of the tasks from `v` to `w` by the worker `wk`. -/
def clOf (v w wk : Nat) : Claim := ⟨v, w, wk⟩

/-- **A claim's rely**: `drain`'s, and agreement on its tasks' regions. -/
def relyC [Kraken.Labels] (x : MachineData) (env : BitVec 64) (c : Capture) (cell : BitVec 64) (S wk : Nat)
    (v w : Nat) (d₁ d₂ : DataMem) : Prop :=
  relyR x env c cell S d₁ d₂ ∧
    Ag (regionsW (taskReg c) (ntask c) (clOf v w wk)) (regionsW (taskReg c) (ntask c) (clOf v w wk)) d₁ d₂

/-- **What a claim's library calls write**: the tasks' regions of `[v, w)` and the thread's own stack and frame. The
other threads must not read these while thread `i` runs the claim (`Atomic`'s premise `NoReadOn`). -/
def replW [Kraken.Labels] (x : MachineData) (c : Capture) (S wk v w : Nat) (q : BitVec 64) : Prop :=
  regionsW (taskReg c) (ntask c) (clOf v w wk) q ∨ Own x S q

/-- **The site's layout**: the thread's stack and frame, the counter, `WORKER_ID`, the GOT slots, the job's bytes
and `F` apart where the claims and `drain` need them to be. -/
structure ReplSite [Kraken.Labels] (x : MachineData) (env : BitVec 64) (c : Capture) (cell : BitVec 64) (S wk T : Nat)
    (F : BitVec 64 → Prop) : Prop where
  wk : wk < T
  sle : S ≤ (frame x).toNat
  al : (frame x).toNat % 16 = 8
  own : ∀ q, Own x S q → ¬ replJ env c q ∧ ¬ replR env c q ∧ ¬ Got q ∧ ¬ InRange cell 8 q ∧ ¬ InRange (ctrAt x) 8 q
  ctr : ∀ q, InRange (ctrAt x) 8 q → ¬ replJ env c q ∧ ¬ replR env c q ∧ ¬ Got q ∧ ¬ InRange cell 8 q
  cellJ : ∀ q, InRange cell 8 q → ¬ replJ env c q ∧ ¬ replR env c q
  gotJ : ∀ q, Got q → ¬ replJ env c q
  kd : ∀ q, Kd x (replJob env c) q → ¬ InRange (frame x) 88 q → ¬ Own x S q ∧ ¬ replJ env c q
  fA : ∀ q, F q → ¬ replJ env c q ∧ ¬ Own x S q

section
variable [Kraken.Labels] {x : MachineData} {env : BitVec 64} {c : Capture} {B : Nat → UInt8} {cell : BitVec 64}
  {S wk T : Nat} {F : BitVec 64 → Prop}

/-! ## Bytes -/

omit [Kraken.Labels] in
theorem in_add {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) :=
  ProverAsm.Runtime.inRange_ofNat hi hn

theorem got_of {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : Got (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨l, hl, in_add hi (by decide)⟩

omit [Kraken.Labels] in
theorem own_fr (g : Geo x) {q : BitVec 64} (h : InRange (frame x) 88 q) : Own x S q := by
  have := g.low; have := g.top
  unfold Own InRange at *; bv_omega

omit [Kraken.Labels] in
theorem own_ret {m : MachineData} (hr : rspOf m = frame x) {q : BitVec 64} (h : scratchRet m S q) : Own x S q := by
  unfold Own scratchRet InRange at *; rw [hr] at h; omega

omit [Kraken.Labels] in
theorem scratch_ret {m : MachineData} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q := by
  unfold scratch scratchRet InRange at *; omega

omit [Kraken.Labels] in
theorem fr_not_scr (g : Geo x) (hs : S ≤ (frame x).toNat) {m : MachineData} (hr : rspOf m = frame x) {q : BitVec 64}
    (h : InRange (frame x) 88 q) : ¬ scratch m S q := by
  have := g.low; have := g.top
  unfold scratch InRange at *; rw [hr]; bv_omega

omit [Kraken.Labels] in
theorem win_J {q : BitVec 64} (h : InRange c.dst c.winBytes q) : replJ env c q := .inr (.inl h)

omit [Kraken.Labels] in
theorem W_win {v w : Nat} (hR : 0 < c.replicas) (hw : NoWrap c.dst c.winBytes) {q : BitVec 64}
    (h : regionsW (taskReg c) (ntask c) (clOf v w wk) q) : replJ env c q := by
  obtain ⟨t, -, -, ht, hr⟩ := h
  exact win_J (taskReg_win ht hR hw hr)

theorem W_not_R {d : DataMem} (hI : ReplInv env c B d) {v w : Nat} {q : BitVec 64}
    (h : regionsW (taskReg c) (ntask c) (clOf v w wk) q) : ¬ replR env c q := by
  obtain ⟨t, -, -, ht, hr⟩ := h
  exact hI.apart ht hr

/-- `J` from agreement on what it reads, and its bytes staying mapped. -/
theorem SiteJ.tr (hS : S ≤ 2 ^ 64) {d d' : DataMem} (h : SiteJ env c B cell wk x S d)
    (hK : ∀ q, replR env c q ∨ InRange cell 8 q ∨ Got q → d'.get? q = d.get? q)
    (hm : ∀ q, replJ env c q ∨ InRange (frame x - BitVec.ofNat 64 S) S q → (d.get? q).isSome → (d'.get? q).isSome) :
    SiteJ env c B cell wk x S d' where
  inv := h.inv.of_mapped (fun q hq ↦ hK q (.inl hq)) fun q hq ↦ hm q (.inl hq) (h.mapped q hq)
  cell := h.cell.of_agree fun i hi ↦ hK _ (.inr (.inl (in_add hi (by decide))))
  stk i hi := hm _ (.inr (in_add hi hS)) (h.stk i hi)
  got l hl := ⟨(h.got l hl).1.of_agree fun i hi ↦ hK _ (.inr (.inr (got_of hl hi))), (h.got l hl).2⟩
  mapped q hq := hm q (.inl hq) (h.mapped q hq)

omit [Kraken.Labels] in
/-- Two memories written outside `X`, equal on `X`, agree where the old ones did. -/
theorem ag_out {X : BitVec 64 → Prop} {d₁ d₂ e₁ e₂ : DataMem} (h₁ : SameOutside d₁ e₁ X) (h₂ : SameOutside d₂ e₂ X)
    (hX : ∀ q, X q → e₁.get? q = e₂.get? q) {q : BitVec 64} (hd : d₁.get? q = d₂.get? q) : e₁.get? q = e₂.get? q := by
  by_cases h : X q
  · exact hX q h
  · rw [h₁ q h, h₂ q h]; exact hd

omit [Kraken.Labels] in
theorem some_out {X : BitVec 64 → Prop} {d₁ d₂ e₁ e₂ : DataMem} (h₁ : SameOutside d₁ e₁ X) (h₂ : SameOutside d₂ e₂ X)
    (hX : ∀ q, X q → e₁.get? q = e₂.get? q) {q : BitVec 64} (hd : (d₁.get? q).isSome → (d₂.get? q).isSome) :
    (e₁.get? q).isSome → (e₂.get? q).isSome := by
  by_cases h : X q
  · rw [hX q h]; exact id
  · rw [h₁ q h, h₂ q h]; exact hd

/-- **`drain`'s rely survives equal writes to bytes `X` apart from the counter.** -/
theorem relyR_out {X : BitVec 64 → Prop} (hX : ∀ q, X q → ¬ InRange (ctrAt x) 8 q) {d₁ d₂ e₁ e₂ : DataMem}
    (h : relyR x env c cell S d₁ d₂) (h₁ : SameOutside d₁ e₁ X) (h₂ : SameOutside d₂ e₂ X)
    (hag : ∀ q, X q → e₁.get? q = e₂.get? q) : relyR x env c cell S e₁ e₂ := by
  have hc : ∀ i < 8, e₁.get? (ctrAt x + BitVec.ofNat 64 i) = d₁.get? (ctrAt x + BitVec.ofNat 64 i) ∧
      e₂.get? (ctrAt x + BitVec.ofNat 64 i) = d₂.get? (ctrAt x + BitVec.ofNat 64 i) := fun i hi ↦
    have hn := fun h' ↦ hX _ h' (in_add hi (by decide))
    ⟨h₁ _ hn, h₂ _ hn⟩
  refine ⟨fun q hq ↦ ag_out h₁ h₂ hag (h.1 q hq), fun i hi ↦ by rw [(hc i hi).2]; exact h.2.1 i hi, ?_,
    fun q hq ↦ some_out h₁ h₂ hag (h.2.2.2 q hq)⟩
  rw [wordOf_tr fun i hi ↦ (hc i hi).1, wordOf_tr fun i hi ↦ (hc i hi).2]
  exact h.2.2.1

/-- **`drain`'s rely meets `Rely`.** -/
theorem rely_ok (g : Geo x) : Rely x (replJob env c) (relyR x env c cell S) where
  ag _ _ h q hq := h.1 q (.inl (.inl (hq.elim id id)))
  wr _ _ _ _ h h₁ h₂ hag := relyR_out (fun _ hq ↦ frame_not_ctr g hq) h h₁ h₂ fun q hq ↦ hag q (.inr hq)
  ctr _ _ h := ⟨h.2.1, h.2.2.1⟩
  refl _ _ _ _ _ hm := ⟨fun _ _ ↦ rfl, hm, Nat.le_refl _, fun _ _ ↦ id⟩
  trans _ _ _ h₁ h₂ := ⟨fun q hq ↦ (h₁.1 q hq).trans (h₂.1 q hq), h₂.2.1, Nat.le_trans h₁.2.2.1 h₂.2.2.1,
    fun q hq h ↦ h₂.2.2.2 q hq (h₁.2.2.2 q hq h)⟩

end

/-! ## At a call of the trampoline -/

section
variable [Host] {x : MachineData} {env : BitVec 64} {c : Capture} {B : Nat → UInt8} {cell : BitVec 64}
  {S wk T : Nat} {F : BitVec 64 → Prop}


/-- **The pool's `ClaimPre` and `GotSeen` at a call**, from `Calls` and `J`. -/
theorem claimPre {k v w r : Nat} {st : MachineState} (g : Geo x) (hs : ReplSite x env c cell S wk T F)
    (hC : Calls k x (replJob env c) T v w r st) (hI : Inv x (replJob env c) st.data.dmem)
    (hJ : SiteJ env c B cell wk x S st.data.dmem) :
    ClaimOf T (replJob env c).tasks (clOf v w wk) ∧
      ClaimPre S (replJob env c) cell (ReplInv env c B) (replJ env c) (fun _ _ ↦ True) (clOf v w wk) st.data ∧
      GotSeen st.data S := by
  have hsle := hs.sle
  have hlow := g.low; have htop := g.top
  have hrsp : rspOf st.data = frame x := hC.rsp
  have hf : (frame x).toNat = (rspOf x).toNat - 80 := by simp only [frame]; bv_omega
  refine ⟨⟨hC.lt, hC.le, hs.wk⟩, ⟨hC.rdi, hC.rsi, hC.rdx, ⟨by rw [hrsp]; exact hsle, by rw [hrsp]; omega,
    fun i hi ↦ ?_⟩, by rw [hrsp]; exact hs.al, fun p hp hJp ↦ (hs.own p (own_ret hrsp hp)).1 hJp, hJ.cell, hJ.inv,
    trivial, hC.df⟩, hJ.got, fun q hq ↦ fun l hl i hi hin ↦ (hs.own q (own_ret hrsp hq)).2.2.1 ?_⟩
  · rw [hrsp]
    by_cases hi' : i < S
    · exact hJ.stk i hi'
    · have e : frame x - BitVec.ofNat 64 S + BitVec.ofNat 64 i = frame x + BitVec.ofNat 64 (i - S) := by
        bv_omega
      rw [e]
      exact hI.fr (i - S) (by omega)
  · have e : q = gotAddr l + BitVec.ofNat 64 i := by unfold InRange at hin; bv_omega
    exact e ▸ got_of hl hi

/-! ## The claims -/

variable {lib : Int64 → Prop} {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64} {k kr : Nat}
  {rt : Runtime} {Smc : Nat} {stop : MachineState → Prop}

/-- **`Hyp.claim` at this site**, from `repl_run`. -/
theorem repl_claim (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kr)
    (hbud : rt.budget ≤ Smc) (hC0 : MemCalls rt Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hsp : ∀ tb st st' o, Spawn tb st st' o → ¬ MemPc st.pc)
    (g : Geo x) (hs : ReplSite x env c cell (replStack Smc) wk T F) {v w r : Nat} {st : MachineState}
    (hC : Calls k x (replJob env c) T v w r st) (hI : Inv x (replJob env c) st.data.dmem)
    (hJ : SiteJ env c B cell wk x (replStack Smc) st.data.dmem) :
    Eventually (StepA lib Call Spawn tb F (replW x c (replStack Smc) wk v w) (relyC x env c cell (replStack Smc) wk v w))
      (fun st' ↦ (Back x (replJob env c) st st' ∧ SiteJ env c B cell wk x (replStack Smc) st'.data.dmem) ∨ stop st')
      st := by
  obtain ⟨hco, hpre, hgs⟩ := claimPre (B := B) g hs hC hI hJ
  have hrsp : rspOf st.data = frame x := hC.rsp
  have hSle : (replStack Smc) ≤ 2 ^ 64 := by have := hs.sle; have := (frame x).isLt; omega
  have hR := hJ.inv.pos
  have hwn := hJ.inv.winNw
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = (replJob env c).entry := hC.pc
  have hrun := repl_run hpr rt hbud env c B cell (fun i hi h ↦ (hs.cellJ _ (in_add hi (by decide))).1 (win_J h))
    stop (clOf v w wk) hco m hpre hgs
  let Wc := regionsW (taskReg c) (ntask c) (clOf v w wk)
  have hWo : ∀ q, Wc q ∨ scratchRet m (replStack Smc) q → ¬ InRange (ctrAt x) 8 q := fun q hq hc ↦
    hq.elim (fun h ↦ (hs.ctr q hc).1 (W_win hR hwn h)) fun h ↦ (hs.own q (own_ret hrsp h)).2.2.2.2 hc
  refine eventually_weaken _ _ _ _ ?post (Lift.eventually_rel
    (fun _ _ h ↦ ⟨h.1, h.2.mono fun q hq ↦ hq.imp id (own_ret hrsp)⟩)
    (eventually_runStepIn hC0 hA hlibM hlib hsp ?hAg ?hW ?hF hrun))
  case hAg =>
    intro d₁ d₂ h q hq
    rcases hq with (hq | hq | hq) | (hq | hq)
    · exact h.1.1 q (.inl (.inr (.inl hq)))
    · exact h.2 q (.inl hq)
    · exact h.1.1 q (.inl (.inr (.inr (.inl (own_ret hrsp hq)))))
    · exact h.2 q (.inl hq)
    · exact h.1.1 q (.inl (.inr (.inr (.inl (own_ret hrsp hq)))))
  case hW =>
    intro d₁ d₂ e₁ e₂ h h₁ h₂ hag
    have hX : ∀ q, (Wc q ∨ scratchRet m (replStack Smc) q) → e₁.get? q = e₂.get? q := fun q hq ↦ hag q (.inr hq)
    refine ⟨relyR_out hWo h.1 h₁ h₂ hX, fun q hq ↦ ?_⟩
    exact ag_out h₁ h₂ hX (h.2 q hq)
  case hF =>
    intro q hq hw
    exact hw.elim (fun h ↦ (hs.fA q hq).1 (W_win hR hwn h)) fun h ↦ (hs.fA q hq).2 (own_ret hrsp h)
  case post =>
    rintro st' (⟨hpc', hsp', heff, hsv, hdf'⟩ | hstop)
    swap
    · exact .inr hstop
    have hTR := taskRegions (c := c) (cell := cell) B hR hwn fun i hi h ↦ (hs.cellJ _ (in_add hi (by decide))).1 (win_J h)
    have hun : ∀ q, ¬ Wc q → ¬ scratch m (replStack Smc) q → st'.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦
      (heff q h2).trans (hTR.foldl_writes _ _ _ q fun h' ↦ h1 ((regionsW_iff _ q).mpr h'))
    have hunJ : ∀ q, ¬ replJ env c q → ¬ Own x (replStack Smc) q → st'.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦
      hun q (fun h ↦ h1 (W_win hR hwn h)) fun h ↦ h2 (own_ret hrsp (scratch_ret h))
    refine .inl ⟨⟨hpc', hsp', hsv.1, hdf', fun q hq ↦ ?_, ?_⟩, hJ.tr hSle (fun q hq ↦ ?_) fun q _ h ↦ hsv.2 q h⟩
    · -- `drain`'s bytes: the frame is above the claim's stack, the rest apart
      by_cases hfr : InRange (frame x) 88 q
      · exact (hun q (fun h ↦ (hs.own q (own_fr g hfr)).1 (W_win hR hwn h))
          (fr_not_scr g hs.sle hrsp hfr)).symm
      · have hq' := hq.elim id id
        exact (hunJ q (hs.kd q hq' hfr).2 (hs.kd q hq' hfr).1).symm
    · rw [wordOf_tr fun i hi ↦ hunJ _ (hs.ctr _ (in_add hi (by decide))).1
        fun h ↦ (hs.own _ h).2.2.2.2 (in_add hi (by decide))]
    · rcases hq with hq | hq | hq
      · exact hun q (fun h ↦ W_not_R hJ.inv h hq) fun h ↦ (hs.own q (own_ret hrsp (scratch_ret h))).2.1 hq
      · exact hunJ q (hs.cellJ q hq).1 fun h ↦ (hs.own q h).2.2.2.1 hq
      · exact hunJ q (hs.gotJ q hq) fun h ↦ (hs.own q h).2.2.1 hq

/-- **`drain`'s `Hyp` at `replicate`'s site.** -/
theorem repl_hyp (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kr)
    (hbud : rt.budget ≤ Smc) (hC0 : MemCalls rt Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb st st' o, Spawn tb st st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (replJob env c)) 8) (hsc : Apart (slotAt (replJob env c)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : ReplSite x env c cell (replStack Smc) wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q) :
    Hyp lib Call Spawn tb F k x (replJob env c) T (relyR x env c cell (replStack Smc))
      (relyC x env c cell (replStack Smc) wk) (replW x c (replStack Smc) wk) (SiteJ env c B cell wk x (replStack Smc))
      stop where
  hp := hp
  hlib := hlib
  g := g
  hT := hT
  hT4 := hT4
  hroom := hroom
  ha := ha
  hsc := hsc
  hx := hx
  ctrAl := hal
  rely := rely_ok g
  fFr := fFr
  fCtr := fCtr
  jR d₁ d₂ h hJ := hJ.tr (by have := hs.sle; have := (frame x).isLt; omega) (fun q hq ↦ (h.1 q (.inl (by
      rcases hq with hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))))).symm)
    fun q hq ↦ h.2.2.2 q (hq.imp id fun h' ↦ by
      have := hs.sle
      unfold Own InRange at *; bv_omega)
  jW d e hJ hso := hJ.tr (by have := hs.sle; have := (frame x).isLt; omega) (fun q hq ↦ hso q fun h ↦ by
      rcases h with h | h
      · have ho := hs.own q (own_fr g h)
        rcases hq with hq | hq | hq
        · exact ho.2.1 hq
        · exact ho.2.2.2.1 hq
        · exact ho.2.2.1 hq
      · have hc := hs.ctr q h
        rcases hq with hq | hq | hq
        · exact hc.2.1 hq
        · exact hc.2.2.2 hq
        · exact hc.2.2.1 hq)
    fun q hq h ↦ by
      by_cases hx' : InRange (frame x) 88 q ∨ InRange (ctrAt x) 8 q
      · rcases hq with hq | hq
        · rcases hx' with hx' | hx'
          · exact absurd hq (hs.own q (own_fr g hx')).1
          · exact absurd hq (hs.ctr q hx').1
        · rcases hx' with hx' | hx'
          · have := g.low; have := g.top; have := hs.sle
            unfold InRange at hq hx'; simp only [frame] at *; bv_omega
          · exact absurd hx' (hs.own q (by unfold Own InRange at *; omega)).2.2.2.2
      · rw [hso q hx']; exact h
  rcR _ _ _ _ h := h.1
  rcOf v w d₁ d₂ h := ⟨⟨fun _ _ ↦ rfl, h.2.1, Nat.le_refl _, fun _ _ ↦ id⟩, fun _ _ ↦ rfl⟩
  rcTrans v w a b c' h₁ h₂ := ⟨(rely_ok g).trans _ _ _ h₁.1 h₂.1, fun q hq ↦ (h₁.2 q hq).trans (h₂.2 q hq)⟩
  claim v w r st hC hI hJ := repl_claim (tb := tb) (stop := stop) hpr hbud hC0 hA hlibM hlib hsp g hs hC hI hJ

/-- **`drain` at `replicate`'s site in a fair run**: a thread at `drain`'s entry on `replicate`'s job reaches
`drain`'s return with `SiteJ` of its view, or a stop entry, in every fair run in which the other moves keep
`relyR` from `n` on, and `relyC v w` once the thread has claimed the tasks from `v` (`hkeepC`), while its own steps
have kept `F`. `LibApart` is an OPEN premise, for P.02's certificate. -/
theorem repl_drain_ends (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kr)
    (hbud : rt.budget ≤ Smc) (hC0 : MemCalls rt Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb st st' o, Spawn tb st st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (replJob env c)) 8) (hsc : Apart (slotAt (replJob env c)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : ReplSite x env c cell (replStack Smc) wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → AtStop s) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) (replJob env c) x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem (replJob env c).vtable vtableCall (replJob env c).entry)
    (hJ : SiteJ env c B cell wk x (replStack Smc) x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i n : Nat)
    (hkeep : ∀ m, n ≤ m → ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      relyR x env c cell (replStack Smc) ((r.s m).view (arch lib Call Spawn) i)
        ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → ¬ Lift.IS r i m →
      Lift.Quiet r i F n m → relyC x env c cell (replStack Smc) wk v w ((r.s m).view (arch lib Call Spawn) i)
        ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x env c cell (replStack Smc)) t ((r.s n).view (arch lib Call Spawn) i)
      ⟨x, Kraken.label! drainLabel⟩) :
    ∃ n', n ≤ n' ∧ Lift.Quiet r i F n n' ∧ ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      EndsAt x (SiteJ env c B cell wk x (replStack Smc)) t' ((r.s n').view (arch lib Call Spawn) i) :=
  drain_ends hsys hspL r hfair i n
    (repl_hyp (tb := tb) (stop := stop) hpr hbud hC0 hA hlibM hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr)
    hst hf htop hjob hdf htn hta hsl hJ hkeep hkeepC t ht htb hr hat

/-- **`drain` at `replicate`'s site up to a moment, with `Atomic`**: with the rely of the others from `n` up to `M`
only, and no fairness, thread `i` runs `drain` at `M` (able to step once its buffer is empty) or reached `drain`'s
return with `SiteJ` of its view or a stop entry by `M`; either way its steps from `n` kept `F` and met `Atomic`'s
clauses for the windows from `n` (`AtomOn`). The premises on the others: `hkeep` (they keep `relyR`), `hkeepC`
(once thread `i` claimed the tasks from `v`, they keep `relyC v w`), and `hnr` (once it claimed them, no other
thread reads a byte of the tasks' regions or of thread `i`'s stack, `replW`, which the claims' `memcpy` writes).
`LibApart` is an OPEN premise, for P.02's certificate. -/
theorem repl_drain_safe (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kr)
    (hbud : rt.budget ≤ Smc) (hC0 : MemCalls rt Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb st st' o, Spawn tb st st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (replJob env c)) 8) (hsc : Apart (slotAt (replJob env c)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : ReplSite x env c cell (replStack Smc) wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → AtStop s) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) (replJob env c) x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem (replJob env c).vtable vtableCall (replJob env c).entry)
    (hJ : SiteJ env c B cell wk x (replStack Smc) x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (i n M : Nat) (hnM : n ≤ M)
    (hkeep : Lift.KeepOn r i F (relyR x env c cell (replStack Smc)) n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m → relyC x env c cell (replStack Smc) wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (replW x c (replStack Smc) wk v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x env c cell (replStack Smc)) t ((r.s n).view (arch lib Call Spawn) i)
      ⟨x, Kraken.label! drainLabel⟩) :
    SafeAt r i n (F := F) x (SiteJ env c B cell wk x (replStack Smc)) M :=
  drain_safe hsys hspL r i n
    (repl_hyp (tb := tb) (stop := stop) hpr hbud hC0 hA hlibM hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr)
    hst hf htop hjob hdf htn hta hsl hJ hnM hkeep hkeepC hnr t ht htb hr hat

end

end ProverAsm.Threads.Site
