import ProverX64V3Clmul.Runtime.Threads.Drain.Run
import ProverX64V3Clmul.Runtime.Threads.Site.MemCall
import ProverAsm.Runtime.ClaimIn

/-!
# A site of `drain`, for any job whose claims are a confined walk (threads, a site)

A thread runs `drain` on a job whose claims are proved as a confined walk (`ClaimRunIn`, the sequential proofs'
form): each claim reads only `R` (the same for every claim), its tasks' bytes `W c` and its stack, writes only `W c`
and its stack, and returns with the effect `eff c`, or stops at `stop`. What the site needs of the job is `Shape`:
the claims' writes are job bytes apart from `R`, a claim's effect is nothing outside its writes, and the job's
invariant `Inv` needs only `R` as it was and `J` mapped. `Site/Replicate.lean` and `Site/StepSums.lean` are two such
jobs.

- `SiteJ`: what the claims need of memory, `drain`'s `J`: `Inv`, the thread's `WORKER_ID`, its stack below `drain`'s
  frame mapped, the runtime's GOT slots, `J` mapped;
- `relyR`: `drain`'s rely: agreement on `drain`'s bytes, `R`, the thread's own stack and `WORKER_ID`, the GOT slots;
  the counter data and not falling; `J` and the stack staying mapped. `relyC v w`, a claim's on the tasks from `v`
  to `w`: that, and agreement on the claim's bytes `W (clOf v w wk)` (the counter's tiling);
- `siteLg`: the library states a claim's calls may start from, owning no byte of `J` or of the thread's stack
  (every state of the run in it: the premise `hg`);
- `siteW v w`: what a claim's library calls may write, the claim's bytes and the thread's own stack; the other
  threads must not read it meanwhile (`Atomic`, `NoReadOn`);
- `SiteLay`: the layout; `keepF`: the bytes that `drain` and its claims leave unchanged, everything but `J`, the
  thread's own stack and the counter;
- `site_claim`, `site_hyp`: `Hyp.claim` and `drain`'s `Hyp` from the claims' `ClaimRunIn`;
- `site_drain_ends`, `site_drain_safe`: `drain_ends` and `drain_safe` (with `Atomic`) at the site.

The library's places, `MemCalls` and `LibApart` (OPEN, for P.02's certificate) are premises.
-/

namespace ProverAsm.Threads.Site

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64 ProverAsm.Threads.DrainWalk
open ProverAsm.Threads.Lift (StepAt StepA)
open ProverAsm.Runtime.DrainWalk (Geo)

/-- **What the site needs of the job**: a claim's bytes `W c` are job bytes (`J`) apart from what every claim reads
(`R`); its effect changes nothing outside them; the invariant needs only `R` as it was and `J` mapped. -/
structure Shape (T : Nat) (job : Job) (Inv : DataMem → Prop) (J R : BitVec 64 → Prop)
    (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) : Prop where
  wJ : ∀ d cl q, Inv d → ClaimOf T job.tasks cl → W cl q → J q
  wR : ∀ d cl q, Inv d → ClaimOf T job.tasks cl → W cl q → ¬ R q
  out : ∀ d cl q, Inv d → ClaimOf T job.tasks cl → ¬ W cl q → (eff cl d).get? q = d.get? q
  tr : ∀ d d', Inv d → (∀ q, R q → d'.get? q = d.get? q) → (∀ q, J q → (d'.get? q).isSome) → Inv d'

/-- The byte `q` is in one of the runtime's GOT slots. -/
def Got [Kraken.Labels] (q : BitVec 64) : Prop := ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q

/-- The thread's own: its stack below `drain`'s frame (`S` bytes) and the frame. -/
def Own (x : MachineData) (S : Nat) (q : BitVec 64) : Prop := InRange (frame x - BitVec.ofNat 64 S) (S + 88) q

/-- **What the claims need of memory** (`drain`'s `J`). -/
structure SiteJ [Kraken.Labels] (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (cell : BitVec 64) (wk : Nat)
    (x : MachineData) (S : Nat) (d : DataMem) : Prop where
  inv : Inv d
  cell : WordAt d cell 8 wk
  stk : Mapped d (frame x - BitVec.ofNat 64 S) S
  got : ∀ l ∈ runtimeSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8
  mapped : ∀ q, J q → (d.get? q).isSome

/-- The bytes `drain`'s rely keeps. -/
def KR [Kraken.Labels] (x : MachineData) (job : Job) (R : BitVec 64 → Prop) (cell : BitVec 64) (S : Nat)
    (q : BitVec 64) : Prop :=
  Kd x job q ∨ R q ∨ Own x S q ∨ InRange cell 8 q ∨ Got q

/-- **`drain`'s rely at the site.** -/
def relyR [Kraken.Labels] (x : MachineData) (job : Job) (J R : BitVec 64 → Prop)
    (cell : BitVec 64) (S : Nat) (d₁ d₂ : DataMem) : Prop :=
  Ag (KR x job R cell S) (KR x job R cell S) d₁ d₂ ∧ Mapped d₂ (ctrAt x) 8 ∧
    wordOf d₁ (ctrAt x) 8 ≤ wordOf d₂ (ctrAt x) 8 ∧
    (∀ q, J q ∨ Own x S q → (d₁.get? q).isSome → (d₂.get? q).isSome)

/-- The claim of the tasks from `v` to `w` by the worker `wk`. -/
def clOf (v w wk : Nat) : Claim := ⟨v, w, wk⟩

/-- **A claim's rely**: `drain`'s, and agreement on the claim's bytes. -/
def relyC [Kraken.Labels] (x : MachineData) (job : Job) (J R : BitVec 64 → Prop)
    (W : Claim → BitVec 64 → Prop) (cell : BitVec 64) (S wk v w : Nat) (d₁ d₂ : DataMem) : Prop :=
  relyR x job J R cell S d₁ d₂ ∧ Ag (W (clOf v w wk)) (W (clOf v w wk)) d₁ d₂

/-- **What a claim's library calls may write**: the claim's bytes and the thread's own stack and frame. The other
threads must not read these while thread `i` runs the claim (`Atomic`'s premise `NoReadOn`). -/
def siteW (x : MachineData) (W : Claim → BitVec 64 → Prop) (S wk v w : Nat) (q : BitVec 64) : Prop :=
  W (clOf v w wk) q ∨ Own x S q

/-- **The library states a claim may start its calls from**: the library owns no byte of the job, of what `drain`'s
rely keeps (`KR`: `drain`'s bytes, what the claims read, the thread's stack and frame, its cell, the GOT slots) or of
the counter; so the site's relies do not look at the library's bytes. -/
def siteLg {G : Type} [Kraken.Labels] (Call : LibCalls G) (x : MachineData) (job : Job) (J R : BitVec 64 → Prop)
    (cell : BitVec 64) (S : Nat) (g : G) : Prop :=
  ∀ q, J q ∨ KR x job R cell S q ∨ InRange (ctrAt x) 8 q → ¬ Call.own g q

/-- **What a claim reads**: `R`, the claim's bytes and the thread's own stack and frame. -/
def siteRd (x : MachineData) (R : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (S wk v w : Nat)
    (q : BitVec 64) : Prop :=
  R q ∨ siteW x W S wk v w q

/-- **What `drain` and its claims leave unchanged**: every byte but the job's (`J`), the thread's own stack and
frame, and the counter. With `F := keepF`, `Quiet` says that thread `i`'s steps keep these bytes on its view and
buffer no entry naming one: its first write of another byte is after `drain` returns. -/
def keepF (x : MachineData) (J : BitVec 64 → Prop) (S : Nat) (q : BitVec 64) : Prop :=
  ¬ J q ∧ ¬ Own x S q ∧ ¬ InRange (ctrAt x) 8 q

/-- **The site's layout**: the thread's stack and frame, the counter, `WORKER_ID`, the GOT slots, the job's bytes
and `F` apart where the claims and `drain` need them to be. -/
structure SiteLay [Kraken.Labels] (x : MachineData) (job : Job) (J R : BitVec 64 → Prop) (cell : BitVec 64)
    (S wk T : Nat) (F : BitVec 64 → Prop) : Prop where
  wk : wk < T
  sle : S ≤ (frame x).toNat
  al : (frame x).toNat % 16 = 8
  own : ∀ q, Own x S q → ¬ J q ∧ ¬ R q ∧ ¬ Got q ∧ ¬ InRange cell 8 q ∧ ¬ InRange (ctrAt x) 8 q
  ctr : ∀ q, InRange (ctrAt x) 8 q → ¬ J q ∧ ¬ R q ∧ ¬ Got q ∧ ¬ InRange cell 8 q
  cellJ : ∀ q, InRange cell 8 q → ¬ J q ∧ ¬ R q
  gotJ : ∀ q, Got q → ¬ J q
  kd : ∀ q, Kd x job q → ¬ InRange (frame x) 88 q → ¬ Own x S q ∧ ¬ J q
  fA : ∀ q, F q → ¬ J q ∧ ¬ Own x S q

section
variable [Kraken.Labels] {x : MachineData} {job : Job} {J R : BitVec 64 → Prop} {Inv : DataMem → Prop}
  {cell : BitVec 64} {S wk T : Nat} {F : BitVec 64 → Prop}

/-- The layout holds for `keepF`. -/
theorem SiteLay.keep (hs : SiteLay x job J R cell S wk T F) : SiteLay x job J R cell S wk T (keepF x J S) :=
  { hs with fA := fun _ hq ↦ ⟨hq.1, hq.2.1⟩ }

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

/-- `J` from agreement on what it reads, and its bytes staying mapped. -/
theorem SiteJ.tr (sh : ∀ d d', Inv d → (∀ q, R q → d'.get? q = d.get? q) → (∀ q, J q → (d'.get? q).isSome) → Inv d')
    (hS : S ≤ 2 ^ 64) {d d' : DataMem} (h : SiteJ Inv J cell wk x S d)
    (hK : ∀ q, R q ∨ InRange cell 8 q ∨ Got q → d'.get? q = d.get? q)
    (hm : ∀ q, J q ∨ InRange (frame x - BitVec.ofNat 64 S) S q → (d.get? q).isSome → (d'.get? q).isSome) :
    SiteJ Inv J cell wk x S d' where
  inv := sh _ _ h.inv (fun q hq ↦ hK q (.inl hq)) fun q hq ↦ hm q (.inl hq) (h.mapped q hq)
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
theorem relyR_out {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → ¬ InRange (ctrAt x) 8 q) {d₁ d₂ e₁ e₂ : DataMem}
    (h : relyR x job J R cell S d₁ d₂) (h₁ : SameOutside d₁ e₁ X) (h₂ : SameOutside d₂ e₂ X)
    (hag : ∀ q, X q → e₁.get? q = e₂.get? q) : relyR x job J R cell S e₁ e₂ := by
  have hc : ∀ i < 8, e₁.get? (ctrAt x + BitVec.ofNat 64 i) = d₁.get? (ctrAt x + BitVec.ofNat 64 i) ∧
      e₂.get? (ctrAt x + BitVec.ofNat 64 i) = d₂.get? (ctrAt x + BitVec.ofNat 64 i) := fun i hi ↦
    have hn := fun h' ↦ hX _ h' (in_add hi (by decide))
    ⟨h₁ _ hn, h₂ _ hn⟩
  refine ⟨fun q hq ↦ ag_out h₁ h₂ hag (h.1 q hq), fun i hi ↦ by rw [(hc i hi).2]; exact h.2.1 i hi, ?_,
    fun q hq ↦ some_out h₁ h₂ hag (h.2.2.2 q hq)⟩
  · rw [wordOf_tr fun i hi ↦ (hc i hi).1, wordOf_tr fun i hi ↦ (hc i hi).2]
    exact h.2.2.1

/-- **`drain`'s rely meets `Rely`.** -/
theorem rely_ok (g : Geo x) :
    Rely x job (relyR x job J R cell S) where
  ag _ _ h q hq := h.1 q (.inl (.inl (hq.elim id id)))
  wr _ _ _ _ h h₁ h₂ hag := relyR_out (fun _ hq ↦ frame_not_ctr g hq) h h₁ h₂
    fun q hq ↦ hag q (.inr hq)
  ctr _ _ h := ⟨h.2.1, h.2.2.1⟩
  refl _ _ _ _ _ hm := ⟨fun _ _ ↦ rfl, hm, Nat.le_refl _, fun _ _ ↦ id⟩
  trans _ _ _ h₁ h₂ := ⟨fun q hq ↦ (h₁.1 q hq).trans (h₂.1 q hq), h₂.2.1, Nat.le_trans h₁.2.2.1 h₂.2.2.1,
    fun q hq h ↦ h₂.2.2.2 q hq (h₁.2.2.2 q hq h)⟩

end

/-- **The internal premise `SeqOffLib`, for a job's claims** (`drafts/live/SEQ-OFF-LIB.diff.md`, until the one rebuild
puts it in the Bridge's `RunStepIn`): the claims' `ClaimRunIn` with each instruction step off the C library's places
(`RunStepOff`). A claim reaches the library only by a call; the sequential proofs' walks never step at a place of the
library, so the rebuilt `ClaimRunIn` is this. -/
def SeqOffLib.Claims [Host] (lib : Int64 → Prop) (rt : Runtime) (S T : Nat) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (W R : Claim → BitVec 64 → Prop)
    (stop : MachineState → Prop) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ m, ClaimPre S job cell Inv J (fun _ _ ↦ True) c m → GotSeen m S →
    Eventually (RunStepOff lib Host.exe rt.loose (fun q ↦ R c q ∨ W c q ∨ scratchRet m S q) (fun q ↦ W c q ∨ scratchRet m S q))
      (fun st ↦ RetOf (fun m m' ↦ SameOutside (eff c m.dmem) m'.dmem (scratch m S) ∧ Saved m m' ∧ m'.df = false) m st ∨
        stop st) ⟨m, job.entry⟩

/-! ## At a call of the trampoline -/

section
variable [Host] {x : MachineData} {job : Job} {J R : BitVec 64 → Prop} {Inv : DataMem → Prop}
  {W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {cell : BitVec 64} {S wk T : Nat}
  {F : BitVec 64 → Prop}

/-- **The pool's `ClaimPre` and `GotSeen` at a call**, from `Calls` and `J`. -/
theorem claimPre {k v w r : Nat} {st : MachineState} (g : Geo x) (hs : SiteLay x job J R cell S wk T F)
    (hC : Calls k x job T v w r st) (hI : DrainWalk.Inv x job st.data.dmem)
    (hJ : SiteJ Inv J cell wk x S st.data.dmem) :
    ClaimOf T job.tasks (clOf v w wk) ∧ ClaimPre S job cell Inv J (fun _ _ ↦ True) (clOf v w wk) st.data ∧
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

variable {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64} {k : Nat}
  {rt : Runtime} {stop Stp : MachineState → Prop}

/-- **`Hyp.claim` at the site**, from the claims' `ClaimRunIn`. -/
theorem site_claim (sh : Shape T job Inv J R eff W) (hrun : SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (g : Geo x) (hs : SiteLay x job J R cell S wk T F) {v w r : Nat} {st : MachineState}
    (hC : Calls k x job T v w r st) (hI : DrainWalk.Inv x job st.data.dmem) (hJ : SiteJ Inv J cell wk x S st.data.dmem) :
    Eventually (StepA lib Call Spawn tb (fun q ↦ F q ∨ ¬ siteW x W S wk v w q) (siteW x W S wk v w)
      (siteRd x R W S wk v w) (relyC x job J R W cell S wk v w) (siteLg Call x job J R cell S))
      (fun st' ↦ (Back x job st st' ∧ SiteJ Inv J cell wk x S st'.data.dmem) ∨ stop st') st := by
  obtain ⟨hco, hpre, hgs⟩ := claimPre g hs hC hI hJ
  have hrsp : rspOf st.data = frame x := hC.rsp
  have hSle : S ≤ 2 ^ 64 := by have := hs.sle; have := (frame x).isLt; omega
  have hWJ : ∀ q, W (clOf v w wk) q → J q := fun q ↦ sh.wJ _ _ q hJ.inv hco
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = job.entry := hC.pc
  have hrun := hrun (clOf v w wk) hco m hpre hgs
  have hWo : ∀ q, W (clOf v w wk) q ∨ scratchRet m S q → ¬ InRange (ctrAt x) 8 q := fun q hq hc ↦
    hq.elim (fun h ↦ (hs.ctr q hc).1 (hWJ q h)) fun h ↦ (hs.own q (own_ret hrsp h)).2.2.2.2 hc
  refine eventually_weaken _ _ _ _ ?post (Lift.eventually_rel
    (fun _ _ h ↦ ⟨h.1, h.2.mono (fun q hq ↦ hq.imp id (own_ret hrsp))
      fun q hq ↦ hq.imp id fun h ↦ h.imp id (own_ret hrsp)⟩)
    (eventually_runStepIn hC0 hA hlibM hsp ?hAg ?hM ?hRo ?hW ?hF hrun))
  case hM =>
    intro g hg q hq
    exact hg q (hq.elim (fun h' ↦ .inl (hWJ q h')) fun h' ↦ .inr (.inl (.inr (.inr (.inl (own_ret hrsp h'))))))
  case hRo =>
    -- the claim's rely looks only at bytes the library does not own
    intro g' d₁ d₂ d₃ hg' h ho
    have hk : ∀ q, J q ∨ KR x job R cell S q ∨ InRange (ctrAt x) 8 q → d₃.get? q = d₂.get? q :=
      fun q hq ↦ ho q (hg' q hq)
    have hc : ∀ i < 8, d₃.get? (ctrAt x + BitVec.ofNat 64 i) = d₂.get? (ctrAt x + BitVec.ofNat 64 i) :=
      fun i hi ↦ hk _ (.inr (.inr (in_add hi (by decide))))
    refine ⟨⟨fun q hq ↦ (h.1.1 q hq).trans (hk q (.inr (.inl (hq.elim id id)))).symm, fun i hi ↦ ?_, ?_,
      fun q hq hs ↦ ?_⟩, fun q hq ↦ (h.2 q hq).trans (hk q (.inl (hWJ q (hq.elim id id)))).symm⟩
    · rw [hc i hi]; exact h.1.2.1 i hi
    · rw [wordOf_tr hc]; exact h.1.2.2.1
    · rw [hk q (hq.elim .inl fun h' ↦ .inr (.inl (.inr (.inr (.inl h')))))]; exact h.1.2.2.2 q hq hs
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
    have hX : ∀ q, (W (clOf v w wk) q ∨ scratchRet m S q) → e₁.get? q = e₂.get? q := fun q hq ↦ hag q (.inr hq)
    refine ⟨relyR_out hWo h.1 h₁ h₂ hX, fun q hq ↦ ?_⟩
    exact ag_out h₁ h₂ hX (h.2 q hq)
  case hF =>
    intro q hq hw
    rcases hq with hq | hq
    · exact hw.elim (fun h ↦ (hs.fA q hq).1 (hWJ q h)) fun h ↦ (hs.fA q hq).2 (own_ret hrsp h)
    · exact hq (hw.imp id (own_ret hrsp))
  case post =>
    rintro st' (⟨hpc', hsp', heff, hsv, hdf'⟩ | hstop)
    swap
    · exact .inr hstop
    have hun : ∀ q, ¬ W (clOf v w wk) q → ¬ scratch m S q → st'.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦
      (heff q h2).trans (sh.out _ _ q hJ.inv hco h1)
    have hunJ : ∀ q, ¬ J q → ¬ Own x S q → st'.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦
      hun q (fun h ↦ h1 (hWJ q h)) fun h ↦ h2 (own_ret hrsp (scratch_ret h))
    refine .inl ⟨⟨hpc', hsp', hsv.1, hdf', fun q hq ↦ ?_, ?_⟩, hJ.tr sh.tr hSle (fun q hq ↦ ?_) fun q _ h ↦ hsv.2 q h⟩
    · -- `drain`'s bytes: the frame is above the claim's stack, the rest apart
      by_cases hfr : InRange (frame x) 88 q
      · exact (hun q (fun h ↦ (hs.own q (own_fr g hfr)).1 (hWJ q h)) (fr_not_scr g hs.sle hrsp hfr)).symm
      · have hq' := hq.elim id id
        exact (hunJ q (hs.kd q hq' hfr).2 (hs.kd q hq' hfr).1).symm
    · rw [wordOf_tr fun i hi ↦ hunJ _ (hs.ctr _ (in_add hi (by decide))).1
        fun h ↦ (hs.own _ h).2.2.2.2 (in_add hi (by decide))]
    · rcases hq with hq | hq | hq
      · exact hun q (fun h ↦ sh.wR _ _ q hJ.inv hco h hq) fun h ↦ (hs.own q (own_ret hrsp (scratch_ret h))).2.1 hq
      · exact hunJ q (hs.cellJ q hq).1 fun h ↦ (hs.own q h).2.2.2.1 hq
      · exact hunJ q (hs.gotJ q hq) fun h ↦ (hs.own q h).2.2.1 hq

/-- **`drain`'s `Hyp` at the site.** -/
theorem site_hyp (sh : Shape T job Inv J R eff W) (hrun : SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt job) 8) (hsc : Apart (slotAt job) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : SiteLay x job J R cell S wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q) :
    Hyp lib Call Spawn tb F k x job T (relyR x job J R cell S) (relyC x job J R W cell S wk)
      (siteW x W S wk) (siteRd x R W S wk)
      (SiteJ Inv J cell wk x S) stop (siteLg Call x job J R cell S) where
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
  jR d₁ d₂ h hJ := hJ.tr sh.tr (by have := hs.sle; have := (frame x).isLt; omega) (fun q hq ↦ (h.1 q (.inl (by
      rcases hq with hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))))).symm)
    fun q hq ↦ h.2.2.2 q (hq.imp id fun h' ↦ by
      have := hs.sle
      unfold Own InRange at *; bv_omega)
  jW d e hJ hso := hJ.tr sh.tr (by have := hs.sle; have := (frame x).isLt; omega) (fun q hq ↦ hso q fun h ↦ by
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
  rcTrans v w a b c' h₁ h₂ := ⟨(rely_ok g).trans _ _ _ h₁.1 h₂.1,
    fun q hq ↦ (h₁.2 q hq).trans (h₂.2 q hq)⟩
  claim v w r st hC hI hJ := site_claim (tb := tb) sh hrun hC0 hA hlibM hsp g hs hC hI hJ
  wcCtr v w r st hC hI hJ q hq hc := by
    obtain ⟨hco, -, -⟩ := claimPre g hs hC hI hJ
    rcases hq with h | h
    · exact (hs.ctr q hc).1 (sh.wJ _ _ q hJ.inv hco h)
    · exact (hs.own q h).2.2.2.2 hc
  lgCtr _ hg q hc := hg q (.inr (.inr hc))

/-- **`drain` at the site in a fair run**: a thread at `drain`'s entry reaches `drain`'s return with `SiteJ` of its
view, or in `Stp` (the claims' `stop` weakened before the lift), in every fair run in which the other moves keep
`relyR` from `n` on, and `relyC v w` once the thread has claimed the tasks from `v` (`hkeepC`), while its own steps
have kept `F`. `LibApart` is an OPEN premise, for P.02's certificate. -/
theorem site_drain_ends (sh : Shape T job Inv J R eff W)
    (hrun : SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt job) 8) (hsc : Apart (slotAt job) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : SiteLay x job J R cell S wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : SiteJ Inv J cell wk x S x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hg : ∀ k, siteLg Call x job J R cell S (r.s k).lib) (hfair : r.Fair) (i n : Nat)
    (hkeep : ∀ m, n ≤ m → ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      relyR x job J R cell S ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → ¬ Lift.IS r i m →
      Lift.Quiet r i F n m → relyC x job J R W cell S wk v w ((r.s m).view (arch lib Call Spawn) i)
        ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x job J R cell S) t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    ∃ n', n ≤ n' ∧ Lift.Quiet r i F n n' ∧ ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      EndsAt x (SiteJ Inv J cell wk x S) Stp t' ((r.s n').view (arch lib Call Spawn) i) :=
  drain_ends hsys hspL r hfair i n hg
    (site_hyp (tb := tb) sh hrun hC0 hA hlibM hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr)
    hst hNM hf htop hjob hdf htn hta hsl hJ hkeep hkeepC t ht htb hr hat

/-- **`drain` at the site up to a moment, with `Atomic`**: with the rely of the others from `n` up to `M` only, and
no fairness, thread `i` runs `drain` at `M` (able to step once its buffer is empty) or reached `drain`'s return with
`SiteJ` of its view or in `Stp` by `M`; either way its steps from `n` kept `F` and met `Atomic`'s clauses for
the windows from `n` (`AtomOn`). The premises on the others: `hkeep` (they keep `relyR`), `hkeepC` (once thread `i`
claimed the tasks from `v`, they keep `relyC v w`), and `hnr` (once it claimed them, no other thread reads a byte of
the claim's or of thread `i`'s stack, `siteW`, which the claims' library calls write). `LibApart` is an OPEN premise,
for P.02's certificate. -/
theorem site_drain_safe (sh : Shape T job Inv J R eff W)
    (hrun : SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt job) 8) (hsc : Apart (slotAt job) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : SiteLay x job J R cell S wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : SiteJ Inv J cell wk x S x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hg : ∀ k, siteLg Call x job J R cell S (r.s k).lib) (i n M : Nat) (hnM : n ≤ M)
    (hkeep : Lift.KeepOn r i F (relyR x job J R cell S) n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m → relyC x job J R W cell S wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (siteW x W S wk v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x job J R cell S) t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeAt r i n (F := F) x (SiteJ Inv J cell wk x S) Stp M :=
  drain_safe hsys hspL r i n hg
    (site_hyp (tb := tb) sh hrun hC0 hA hlibM hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr)
    hst hNM hf htop hjob hdf htn hta hsl hJ hnM hkeep hkeepC hnr t ht htb hr hat

/-- **`drain` at the site up to a moment, with what it writes and reads** (`drain_safe_rd`): as `site_drain_safe`,
and thread `i`'s steps write only `WrAt` (with `siteW`) and read only `RdAt` (with `siteRd`: `R`, the claim's bytes,
the thread's stack). -/
theorem site_drain_rd (sh : Shape T job Inv J R eff W)
    (hrun : SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt job) 8) (hsc : Apart (slotAt job) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : SiteLay x job J R cell S wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : SiteJ Inv J cell wk x S x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hg : ∀ k, siteLg Call x job J R cell S (r.s k).lib) (i n M : Nat) (hnM : n ≤ M)
    (hkeep : Lift.KeepOn r i F (relyR x job J R cell S) n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m → relyC x job J R W cell S wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (siteW x W S wk v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x job J R cell S) t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeRd r i n (F := F) x job (SiteJ Inv J cell wk x S) Stp (siteW x W S wk) (siteRd x R W S wk) M :=
  drain_safe_rd hsys hspL r i n hg
    (site_hyp (tb := tb) sh hrun hC0 hA hlibM hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr)
    hst hNM hf htop hjob hdf htn hta hsl hJ hnM hkeep hkeepC hnr t ht htb hr hat

/-- **What `drain` and its claims leave unchanged** (`site_drain_safe` with `F := keepF`): up to `M`, or up to
`drain`'s end if it comes first, thread `i`'s steps keep every byte but the job's (`J`), its own stack and frame and
the counter, on its view, and add to its buffer no entry naming one; and they meet `Atomic`'s clauses. The rely of
the others is asked for only while that holds, so up to the thread's first write outside them (a worker's `exited`,
after `drain` returns). Whatever a dispatch's threads change is thus within the job's bytes, their stacks and the
counter: `Keep`'s other half, that no thread writes the job after the dispatch's end, is the pool's (a worker's exit
is a locked step, which drains its buffer). -/
theorem site_drain_keep (sh : Shape T job Inv J R eff W)
    (hrun : SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt job) 8) (hsc : Apart (slotAt job) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) (hs : SiteLay x job J R cell S wk T F)
    (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : SiteJ Inv J cell wk x S x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hg : ∀ k, siteLg Call x job J R cell S (r.s k).lib) (i n M : Nat) (hnM : n ≤ M)
    (hkeep : Lift.KeepOn r i (keepF x J S) (relyR x job J R cell S) n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i (keepF x J S) n m → relyC x job J R W cell S wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i (keepF x J S) (siteW x W S wk v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x job J R cell S) t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeAt r i n (F := keepF x J S) x (SiteJ Inv J cell wk x S) Stp M :=
  site_drain_safe sh hrun hC0 hA hlibM hsp hp hlib g hT hT4 hroom ha hsc hx hal hs.keep
    (fun _ hq h ↦ hq.2.1 (own_fr g h)) (fun _ hq ↦ hq.2.2) hst hNM hf htop hjob hdf htn hta hsl hJ hsys hspL r hg i n M hnM
    hkeep hkeepC hnr t ht htb hr hat

end

end ProverAsm.Threads.Site
