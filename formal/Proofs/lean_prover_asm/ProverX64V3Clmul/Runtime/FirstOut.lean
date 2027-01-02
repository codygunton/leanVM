module

public import ProverAsm.Runtime.X64.DrainFirst
public import ProverAsm.Runtime.X64.Cause.SecondHost
public import ProverX64V3Clmul.Runtime.SetupStopIn
public import Bridge.ProverAsm.Statement.Runtime.Machine
import ProverAsm.Runtime.RunKept
import ProverAsm.Runtime.Realize
import ProverAsm.Runtime.LibcWitness.Confine
import ProverAsm.Heavy

/-!
# The first arrival at an address, outside the pool's dispatches (x86-64)

"The run comes to the cut with its claim, or to a stop" holds too for a run that is at the cut's address without the claim, goes on, and stops later. To exclude it a text says that the place with the claim is the first one at this address. `FirstArrival.lean` gives this from a theorem for each host, at the host
with data at the address. The contract of the pool's dispatch (`DrainSpecMachine`) does not go over to that host: it says where a dispatch ends, and not which addresses it passes.

Here each place before at the address is **inside a dispatch** (`InDispatch`): the execution called `drain`, and the end that `drain`'s contract names has not come.

- **`first_outside`**: an execution `r` comes to a place with `G`, and each place before at an address of `B` is inside a dispatch, if "surely `G`" holds at the host and at each `standHost`;
- **`standHost`**: for a place `l` of `r` at an address of `B`, the host where a run stands still at the state `r l`. Each other step is the first host's. The code at `B` and the first instruction of `drain` are data there, which the library answers with these instructions' own results;
- **`standHost_drain`**: `drain`'s contract holds at that host, if `r` is inside no dispatch at `l`. So no clause on the way of a dispatch is a premise;
- **`InDispatch.ahead`**: inside a dispatch its end is still to come, on each run. So the clause does not hold of each state;
- `run_standHost`: a contract that holds with data at `B` and at `drain`'s entry holds there.

**Not said**: where a run goes inside a dispatch.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **`t` can be the state after `s`**: the machine has a step from `s`, and `t` is in each set that this step surely reaches. -/
def CanFollow [Host] (s t : MachineState) : Prop := t.data.fsBase = s.data.fsBase ∧ (∃ Q : MachineState → Prop, Host.step s Q) ∧ ∀ Q : MachineState → Prop, Host.step s Q → Q t

/-- **One instance of `drain`'s contract** (`DrainSpecMachine`): what the contract is for all of. `T`: the threads; `job`, `c`: the job and the counter's first value; `σ`, `tbs`, `lines`: the runtime and the threads' memory; `Post`: what the job leaves; `slot`, `out`, `priv`, `J`, `I`, `stop`, `μ`, `wp`: the site's side; `o`: the
state at the dispatch's opening; `m`: the sequential view. -/
structure DrainInstance where
  T : Nat
  job : Job
  c : Nat
  σ : RtState
  tbs : Nat → BitVec 64
  lines : Nat → BitVec 64 × Nat
  Post : Ghost → DataMem → Prop
  slot : BitVec 64 → Prop
  out : Int64
  priv : BitVec 64 → Prop
  J : MachineState → Prop
  I : MachineState → Prop
  stop : Prop → MachineState → Prop
  μ : MachineState → Nat
  wp : BitVec 64
  o : MachineState
  m : MachineData

/-- **The premises of `drain`'s contract** for the instance `x`, word for word (`drainSpec_iff`). Only this definition, `DrainEnd`, `drainSpec_iff` and the change of the host (`Under.premises`) have the contract's words; all else speaks of these. -/
structure DrainPremises [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (x : DrainInstance) : Prop where
  pre : DrainPre S x.T x.job cell x.c 0 x.m
  cellAt : cell = x.tbs 0 + addrOf workerIdDtpoffLabel
  rtAt : RtAt rt x.σ x.m.dmem
  scratch : TlsScratch x.σ x.T x.tbs off x.lines x.m.dmem
  got : CellsGot x.T x.tbs off
  offRt : ∀ p, scratchRet x.m (S + drainFrame) p → OffRt x.σ x.T x.tbs off x.lines p
  there : PoolThere S x.T x.tbs off cell x.σ x.lines x.job x.wp x.m
  room : CounterRoom x.T x.job.tasks x.c
  entry : WordAt x.m.dmem (reg x.m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt x.m.dmem (reg x.m .rdi + BitVec.ofNat 64 poolExited) 8 0
  opening : QuietOpen Host.exe rt S x.T x.wp x.σ x.slot x.priv x.o x.m x.J x.μ
  wait : QuietWait Host.exe (reg x.m .rdi) x.slot x.m x.J x.out x.I
  stops : ∀ short, StopsOk (x.stop short)
  safe : ∀ (short : Prop) stk mem, Placed S x.T stk x.σ x.m mem →
    let D : Disp := ⟨rt, S, x.T, x.tbs, off, x.job, cell, x.σ, x.lines, x.c, x.m, stk, mem, fun w ↦ x.tbs w + addrOf workerIdDtpoffLabel, WorkerIdsOk S x.T x.tbs off cell x.σ x.lines x.m, x.slot, x.priv, x.stop short⟩
    D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), @Safe (Host.because short) D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S x.T stk x.m j M d →
      ∀ σ' d', Late rt x.T x.wp x.tbs γ.rt d σ' d' → x.Post { γ with rt := σ' } d') X Inv fp

/-- **The wait of the instance `x` is over**: the state is at the instruction `out`, in the site's `I`, and no worker is in the dispatch. -/
def DrainOver (x : DrainInstance) (st : MachineState) : Prop := st.pc = x.out ∧ x.I st ∧ ∃ j < entryClosed, Waited (reg x.m .rdi) j st.data.dmem

/-- **The dispatch is left**: a claim of it stopped, or the wait is over. Nothing of the job's `Post`. -/
def DrainLeft [Host] (x : DrainInstance) (st : MachineState) : Prop := DrainStop x.stop st ∨ DrainOver x st

/-- **The end that `drain`'s contract names** for the instance `x`: a claim of the dispatch stopped, or the wait is over and the job's `Post` holds. -/
def DrainEnd [Host] (x : DrainInstance) (st : MachineState) : Prop := DrainStop x.stop st ∨ DrainOver x st ∧ ∃ γ, x.Post γ st.data.dmem

/-- **No claim of the instance can panic**: each of its stops ends the process. Where a claim can panic, `drain` catches it and returns, and the wait ends without `Post`. -/
def DrainInstance.Aborts [Kraken.Labels] (x : DrainInstance) : Prop := ∀ short st, x.stop short st → AbortStop st

/-- **`drain`'s contract, by its instances**: each run from the opening comes to the end; and if no claim can panic, the first state after the opening's step where the wait is over has the job's `Post`, if no claim stopped before. -/
theorem drainSpec_iff [Host] {rt : Runtime} {S : Nat} {cell : BitVec 64} {off : Nat} : DrainSpecMachine rt S cell off ↔ ∀ x : DrainInstance, DrainPremises rt S cell off x →
    Eventually (step1 Host.exe) (DrainEnd x) x.o ∧ (x.Aborts → step1 Host.exe x.o (Eventually (fun s P ↦ ¬ DrainOver x s ∧ step1 Host.exe s P) (DrainEnd x))) :=
  ⟨fun h x P ↦ (h x.T x.job x.c x.σ x.tbs x.lines x.Post x.slot x.out x.priv x.J x.I x.stop x.μ x.wp x.o x.m P.pre P.cellAt P.rtAt P.scratch P.got P.offRt P.there P.room P.entry P.exited P.opening P.wait P.stops P.safe).imp_left
      fun h ↦ h.mono fun _ h ↦ h.imp_right fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩,
    fun h T job c σ tbs lines Post slot out priv J I stop μ wp o m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ↦
      (h ⟨T, job, c, σ, tbs, lines, Post, slot, out, priv, J, I, stop, μ, wp, o, m⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩).imp_left
        fun h ↦ h.mono fun _ h ↦ h.imp_right fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **The claims of `x` can panic**: `x` has a stop that does not end the process, and there is no proof of its premises with stops of `x` that all do. -/
def DrainInstance.Panics [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (x : DrainInstance) : Prop :=
  ∀ stop' : Prop → MachineState → Prop, (∀ short st, stop' short st → x.stop short st) → ({ x with stop := stop' } : DrainInstance).Aborts → ¬ DrainPremises rt S cell off { x with stop := stop' }

/-- **Where the dispatch of `x` ends for the clause**: where it is left (`DrainLeft`), with nothing of `Post`, if no claim of `x` can panic. If one can, only at the contract's end, with `Post` (`DrainEnd`): of such a job the contract says no more. -/
def DrainWindow [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (x : DrainInstance) (E : MachineState → Prop) : Prop :=
  x.Aborts ∧ E = DrainLeft x ∨ x.Panics rt S cell off ∧ ¬ DrainEnd x x.o ∧ E = DrainEnd x

/-- **`d` is a call of `drain` in a dispatch that ends at `E`** (`DrainWindow`): from the state after the opening `x.o` of an instance with the contract's premises a run comes to `d` with no state of `E` before; `d` is a state of the site's `J` at `drain`'s entry, with RSP and RDI as in the sequential view `x.m`.

`E` belongs to SOME instance of the contract (a job, its claims, an exit `out`) that holds at this call. -/
def DrainCall [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (d : MachineState) (E : MachineState → Prop) : Prop :=
  ∃ x t, DrainPremises rt S cell off x ∧ x.J d ∧ CanFollow x.o t ∧ RunsBy Host.exe E t d ∧ d.pc = Kraken.label! drainLabel ∧ rspOf d.data = rspOf x.m ∧ reg d.data .rdi = reg x.m .rdi ∧ DrainWindow rt S cell off x E

/-- **At the place `l` the execution `r` is inside a dispatch** that it made from the place `p` on: it called `drain` at a place `i`, and a run from this call comes to the state at `l`, and the dispatch was not left before or at it. `S` to `Sw`: the stacks for which the contract is a premise.

So "inside" means: **no claim stopped, and the wait is not over** (`DrainLeft`), for some instance of the contract that holds at this call (`DrainCall`). The job's `Post` is not in it: a run that leaves the wait with a wrong result is not inside. `InDispatch.ahead`: the first such state is still to come, on each run from the state at `l`, and it has `Post`.

**A dispatch whose claims can panic** (`DrainInstance.Panics`) is the exception. There "inside" lasts until the wait is over with `Post`, as the contract says nothing of a wait that ends after a panic. It counts only if the job has no proof of safety with stops that all end the process.

The run from the call is perhaps not `r` itself: an instruction can leave a flag undefined, so a run can leave `r` and meet it again, and `drain`'s contract does not say which states a run passes. -/
def InDispatch [Host] (rt : Runtime) (S Sw : Nat) (cell : BitVec 64) (off : Nat) (r : Nat → MachineState) (p l : Nat) : Prop :=
  ∃ i, p ≤ i ∧ i ≤ l ∧ ∃ S' E, S ≤ S' ∧ S' ≤ Sw ∧ DrainCall rt S' cell off (r i) E ∧ RunsBy Host.exe E (r i) (r l) ∧ ¬ E (r l)

open Classical in
/-- **The host where a run stands still at the place `l` of `r`.** The program has data at the addresses `B` and at `D`, `drain`'s entry, and these are entries of the library:

- at an address of `B` the answer is what the first host's own step gives; but at the state `r l` the run stays;
- at `D` it is the same, if the call is one that `r` makes at a place from `p` to `l`; another call has no answer.

So `drain`'s contract goes over, if `r l` is inside no dispatch (`standHost_drain`). -/
@[instance_reducible] noncomputable def standHost (H : Host) (B : Int64 → Prop) (D : Int64) (r : Nat → MachineState) (p l : Nat) : Host :=
  { H.mask (@AtBad H fun a ↦ B a ∨ a = D) with
    library :=
      { entry := fun a ↦ H.library.entry a ∨ B a ∨ a = D
        ans := fun s t ↦ if B s.pc then (if s = r l then t = s else @CanFollow H s t) else if s.pc = D then (∃ i, p ≤ i ∧ i ≤ l ∧ r i = s) ∧ @CanFollow H s t else H.library.ans s t
        off := fun k d hd hz he ↦ by
          rcases he with he | he
          · exact (H.mask (@AtBad H fun a ↦ B a ∨ a = D)).library.off k d hd hz he
          · rw [show (H.mask (@AtBad H fun a ↦ B a ∨ a = D)).prog[k]? = _ from maskProg_getElem? k] at hd
            obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
            have hz : 0 < H.layout.size k := by rwa [show (H.mask (@AtBad H fun a ↦ B a ∨ a = D)).layout.size k = _ from mask_size k] at hz
            have he : @AtBad H (fun a ↦ B a ∨ a = D) k := by
              unfold AtBad
              rwa [show ((H.mask (@AtBad H fun a ↦ B a ∨ a = D)).layout.apply (H.mask (@AtBad H fun a ↦ B a ∨ a = D)).prog).addrOf k = Host.addrOf k from mask_addr k] at he
            unfold maskAt
            rw [ite_eq_left ⟨he, hz⟩]
            trivial
        fs := fun s t h ↦ by
          split at h
          · split at h
            · rw [h]
            · exact h.1
          · split at h
            · exact h.2.1
            · exact H.library.fs s t h } }

end

public section

/-! ## The premises of `drain`'s contract go back to the first host -/

/-- The steps and the labels of the host `A` are some of those of `B`. -/
private structure Under (A B : Host) : Prop where
  labels : @instLabelsOfHost A = @instLabelsOfHost B
  refuses : B.refuses → A.refuses
  stepIn : ∀ {Rd Wr : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}, step1In (@Host.exe A) Rd Wr s P → step1In (@Host.exe B) Rd Wr s P
  step : ∀ {s : MachineState} {P : MachineState → Prop}, _root_.step1 (@Host.exe A) s P → _root_.step1 (@Host.exe B) s P
  atomic : ∀ {L : List (BitVec 64 × Nat)} {s : MachineState}, @AtomicAt (@instLabelsOfHost A) (@Host.exe A) L s → @AtomicAt (@instLabelsOfHost B) (@Host.exe B) L s

section
variable {A B : Host}

private theorem Under.because (h : Under A B) (short : Prop) : Under (@Host.because A short) (@Host.because B short) := ⟨h.labels, id, h.stepIn, h.step, h.atomic⟩

private theorem stepIn_imp {exe : Executable} {Rd Wr : BitVec 64 → Prop} {s : MachineState} {P Q : MachineState → Prop} (h : step1In exe Rd Wr s P) (hq : ∀ t, P t → Q t) : step1In exe Rd Wr s Q :=
  allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) hq _ h

variable {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {post : MachineState → Prop}

private theorem Under.mem (h : Under A B) (hc : @MemCallIn (@instLabelsOfHost A) rt Rd Wr st post) : @MemCallIn (@instLabelsOfHost B) rt Rd Wr st post := h.labels ▸ hc

private theorem Under.calloc (h : Under A B) (hc : @CallocIn A rt Rd Wr st post) : @CallocIn B rt Rd Wr st post := by
  unfold CallocIn at hc ⊢
  rw [h.labels] at hc
  obtain ⟨S, σ, h1, h2, h3, h4, h5, h6, h7⟩ := hc
  exact ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' ⟨a, b, ⟨σ', ⟨g1, g2, g3⟩, g5⟩, d⟩ ↦ h7 st' ⟨a, b, ⟨σ', ⟨g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, h.refuses g.2.2⟩, g3⟩, g5⟩, d⟩⟩

private theorem Under.step0 (h : Under A B) (hc : @step0In A (@Host.exe A) rt Rd Wr st post) : @step0In B (@Host.exe B) rt Rd Wr st post := hc.imp h.stepIn (Or.imp h.mem h.calloc)

private theorem Under.rtCall (h : Under A B) {stop : MachineState → Prop} (hc : @RtCallIn A rt tb Rd Wr stop st post) : @RtCallIn B rt tb Rd Wr stop st post := by
  unfold RtCallIn at hc ⊢
  rw [h.labels] at hc
  rcases hc with hc | hc | hc | hc | hc
  · exact .inl hc
  · obtain ⟨S, σ, h1, h2, h3, h4, hd, h5, h6, h7⟩ := hc
    exact .inr (.inl ⟨S, σ, h1, h2, h3, h4, hd, h5, h6, fun st' h' hr ↦ h7 st' h' (h.refuses hr)⟩)
  · obtain ⟨S, σ, h1, h2, h3, h4, h5, h6, h7⟩ := hc
    exact .inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' ⟨a, b, ⟨σ', g1, g3⟩, d⟩ ↦ h7 st' ⟨a, b, ⟨σ', g1.imp_right fun g ↦ ⟨g.1, g.2.1, g.2.2.1, h.refuses g.2.2.2⟩, g3⟩, d⟩⟩))
  · obtain ⟨S, σ, h1, h2, h3, h4, h5, h6, h7⟩ := hc
    exact .inr (.inr (.inr (.inl ⟨S, σ, h1, h2, h3, h4, h5, h6, fun st' ⟨a, b, ⟨σ', g1, g2, g3⟩, d⟩ ↦ h7 st' ⟨a, b, ⟨σ', g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, h.refuses g.2.2⟩, g3⟩, d⟩⟩)))
  · exact .inr (.inr (.inr (.inr (h.calloc hc))))

private theorem Under.realloc (h : Under A B) {post : (BitVec 64 → Prop) → MachineState → Prop} (hc : @ReallocIn A rt Rd Wr st post) : @ReallocIn B rt Rd Wr st post := by
  unfold ReallocIn at hc ⊢
  rw [h.labels] at hc
  obtain ⟨S, σ, n0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc
  exact ⟨S, σ, n0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun st' ⟨a, b, ⟨σ', g1, g3⟩, d⟩ ↦ h11 st' ⟨a, b, ⟨σ', g1.imp_left fun g ↦ ⟨g.1, g.2.1, g.2.2.1, h.refuses g.2.2.2⟩, g3⟩, d⟩⟩

private theorem Under.seg (h : Under A B) {stop : MachineState → Prop} {on : Option OnceRun} {oR oW held Sh : BitVec 64 → Prop} {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hc : @SegEnd A (@Host.exe A) rt tb on Rd Wr oR oW held Sh stop st G) : @SegEnd B (@Host.exe B) rt tb on Rd Wr oR oW held Sh stop st G := by
  rcases hc with hc | ⟨a, h1, h2, h3, h4⟩ | hc | hc | hc | hc | hc | hc | hc
  · exact .inl hc
  · exact .inr (.inl ⟨a, h1, h2, h.atomic h3, h4.imp (.imp_right h.step) h.stepIn⟩)
  · exact .inr (.inr (.inl (h.labels ▸ hc)))
  · exact .inr (.inr (.inr (.inl (h.realloc hc))))
  · exact .inr (.inr (.inr (.inr (.inl (h.rtCall hc)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (h.labels ▸ hc))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hc))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (h.labels ▸ hc))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (h.labels ▸ hc))))))))

private theorem Under.safe (h : Under A B) {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop} {fp : X → Conf → Nat → Foot} (hc : @Safe A D Post X Inv fp) : @Safe B D Post X Inv fp := by
  refine @Safe.mk B D Post X Inv fp (@Safe.init A _ _ _ _ _ hc) (h.labels ▸ @Safe.good A _ _ _ _ _ hc) (@Safe.start A _ _ _ _ _ hc) (fun x C w r k h1 h2 h3 ↦ ?_) (@Safe.ret A _ _ _ _ _ hc) (@Safe.fin A _ _ _ _ _ hc)
  have hm := @Safe.move A _ _ _ _ _ hc x C w r k h1 h2 h3
  rw [h.labels] at hm
  exact Eventually.of_imp (fun _ _ ↦ Or.imp_left h.stepIn) (Eventually.monoR hm fun _ h' ↦ h'.imp_right h.seg)

private theorem Under.opening (h : Under A B) {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop} {o : MachineState} {m : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hc : @QuietOpen (@instLabelsOfHost A) (@Host.exe A) rt S T wp σ slot priv o m J μ) : @QuietOpen (@instLabelsOfHost B) (@Host.exe B) rt S T wp σ slot priv o m J μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  refine @QuietOpen.mk (@instLabelsOfHost B) _ _ _ _ _ _ _ _ _ _ _ _ h1 (h.stepIn h2) h3 h4 h5 (h.labels ▸ h6) (fun st hJ ↦ ?_) (h.labels ▸ h8)
  rcases h7 st hJ with h' | ⟨a, g1, g2⟩ | ⟨a, g1, g2, g3⟩ | h'
  · exact .inl (h.labels ▸ h')
  · rw [h.labels] at g2
    exact .inr (.inl ⟨a, g1, h.stepIn g2⟩)
  · exact .inr (.inr (.inl ⟨a, g1, h.atomic g2, h.stepIn g3⟩))
  · exact .inr (.inr (.inr (h.labels ▸ h')))

private theorem Under.wait (h : Under A B) {p : BitVec 64} {slot : BitVec 64 → Prop} {m : MachineData} {J I : MachineState → Prop} {out : Int64} (hc : @QuietWait (@instLabelsOfHost A) (@Host.exe A) p slot m J out I) :
    @QuietWait (@instLabelsOfHost B) (@Host.exe B) p slot m J out I := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  exact @QuietWait.mk (@instLabelsOfHost B) _ _ _ _ _ _ _ (h.labels ▸ h1) h2 (fun st hI ↦ (h3 st hI).imp_right (Or.imp h.stepIn fun ⟨g1, g2⟩ ↦ ⟨h.atomic g1, h.stepIn g2⟩)) fun st hI hl ↦ Eventually.of_imp (fun _ _ ↦ h.step) (h4 st hI hl)

private theorem Under.premises (h : Under A B) {S off : Nat} {cell : BitVec 64} {x : DrainInstance} (hc : @DrainPremises A rt S cell off x) : @DrainPremises B rt S cell off x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hc
  refine @DrainPremises.mk B _ _ _ _ _ (h.labels ▸ h1) (h.labels ▸ h2) (h.labels ▸ h3) (h.labels ▸ h4) (h.labels ▸ h5) (h.labels ▸ h6) (h.labels ▸ h7) h8 h9 h10 (h.opening h11) (h.wait h12) (h.labels ▸ h13)
    fun short stk mem hp ↦ ?_
  have g := h14 short stk mem hp
  rw [h.labels] at g
  obtain ⟨g1, X, Inv, fp, g2⟩ := g
  exact ⟨g1, X, Inv, fp, (h.because short).safe g2⟩

end

section
variable {H : Host} {M : Nat → Prop} [DecidablePred M]

private theorem stepIn_at [Host] {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k) {m : MachineData} {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop} :
    step1In Host.exe Rd Wr ⟨m, Host.addrOf k⟩ Q ↔ AllIn Rd Wr Q (@Directives.interp (Kraken.Executable.labels Host.exe) [{directive := d, size := Host.layout.size k}] m (Host.addrOf k) fun pc s ↦ .done ⟨s, pc⟩) := by
  unfold step1In _root_.Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)]

/-- A confined step of the masked program is one of the program. -/
private theorem stepIn_unmask {Rd Wr : BitVec 64 → Prop} {st : MachineState} {Q : MachineState → Prop} (h : step1In (@Host.exe (H.mask M)) Rd Wr st Q) : step1In (@Host.exe H) Rd Wr st Q := by
  by_cases hx : ExitAt M st.pc
  · -- no code at this address, or masked code
    obtain ⟨m, a⟩ := st
    have hx : ExitAt M a := hx
    by_cases hk : ∃ k, k < Host.prog.length ∧ Host.addrOf k = a ∧ 0 < Host.layout.size k
    · obtain ⟨k, hl, rfl, hz⟩ := hk
      exact absurd (LibcWitness.allIn_all h) (mask_stuck hl hz (hx k hl rfl hz))
    · have h0 : ∀ k, k < Host.prog.length → Host.addrOf k = a → Host.layout.size k = 0 := fun k hl ha ↦ Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨k, hl, ha, hz⟩
      have hm : Q ⟨m, a⟩ := ((step_mask_raw (show _root_.step1 (@Host.exe (H.mask M)) ⟨m, a⟩ Q from LibcWitness.allIn_all h)).resolve_right fun h ↦ h.1 hx).2.1
      have hz : Kraken.ZeroSizePrefix (Host.exe.directivesAtAddress a) [] := ⟨_, (List.append_nil _).symm, fun c hc ↦ Nat.eq_zero_of_not_pos fun hp ↦ by
        obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress Host.prog hc
        exact absurd (h0 i i.isLt hi) (Nat.pos_iff_ne_zero.1 hp)⟩
      unfold step1In _root_.Executable.step
      dsimp only
      rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) hz]
      exact hm
  · obtain ⟨m, a⟩ := st
    obtain ⟨k, hl, ha, hz, hM⟩ : ∃ k, k < Host.prog.length ∧ Host.addrOf k = a ∧ 0 < Host.layout.size k ∧ ¬ M k :=
      Classical.byContradiction fun hn ↦ hx fun k hl ha hz ↦ Classical.byContradiction fun hM ↦ hn ⟨k, hl, ha, hz, hM⟩
    obtain rfl : Host.addrOf k = a := ha
    have hd : Host.prog[k]? = some Host.prog[k] := List.getElem?_eq_getElem hl
    have hd' : (H.mask M).prog[k]? = some Host.prog[k] := by rw [show (H.mask M).prog[k]? = _ from maskProg_getElem? k, hd, Option.map_some, maskAt, ite_eq_right fun h ↦ hM h.1]
    refine (stepIn_at hd hz).2 ?_
    rw [← mask_addrOf (M := M) k] at h
    have h' := (@stepIn_at (H.mask M) k _ hd' (by rw [show (H.mask M).layout.size k = _ from mask_size k]; exact hz) m Rd Wr Q).1 h
    rwa [mask_labels, show (H.mask M).layout.size k = _ from mask_size k, mask_addrOf] at h'

private theorem step_unmask {st : MachineState} {Q : MachineState → Prop} (h : _root_.step1 (@Host.exe (H.mask M)) st Q) : _root_.step1 (@Host.exe H) st Q := by
  rcases step_mask_raw h with ⟨hx, hq, -⟩ | h'
  · exact (step_none (a := st.pc) (m := st.data) fun k hl ha ↦ Nat.eq_zero_of_not_pos fun hz ↦ mask_stuck hl hz (hx k hl ha hz) (show _root_.step1 (@Host.exe (H.mask M)) ⟨st.data, Host.addrOf k⟩ Q by rw [ha]; exact h)).2 hq
  · exact h'.2

private theorem atomic_unmask {L : List (BitVec 64 × Nat)} {st : MachineState} (h : @AtomicAt (@instLabelsOfHost (H.mask M)) (@Host.exe (H.mask M)) L st) : AtomicAt (@Host.exe H) L st := by
  rw [mask_inst] at h
  obtain ⟨k, i, sz, h1, h2, h3, h4⟩ := h
  have e : ∀ n, (@Host.exe (H.mask M)).addrOf n = Host.exe.addrOf n := mask_addr
  rw [e] at h3
  rw [e, e] at h4
  refine ⟨k, i, sz, ?_, h2, h3, h4⟩
  rw [@Host.exe_getElem? (H.mask M), show (H.mask M).prog[k]? = _ from maskProg_getElem? k, show (H.mask M).layout.size k = _ from mask_size k] at h1
  rw [Host.exe_getElem?]
  cases hd : Host.prog[k]? with
  | none => rw [hd] at h1; cases h1
  | some d =>
    rw [hd] at h1
    simp only [Option.map_some, Option.some.injEq] at h1 ⊢
    have h2 := congrArg (·.size) h1
    have h1 := congrArg (·.directive) h1
    dsimp only at h1 h2
    rw [← h2]
    refine congrArg (Kraken.Sized.mk · _) ?_
    unfold maskAt at h1
    split at h1
    · cases h1
    · exact h1

end

/-! ## The steps of the host that stands still -/

section
variable {H : Host} {B : Int64 → Prop} {D : Int64} {r : Nat → MachineState} {p l : Nat} {s : MachineState} {P Q : MachineState → Prop}

theorem standHost_labels : @instLabelsOfHost (standHost H B D r p l) = @instLabelsOfHost H := mask_inst

theorem standHost_addrOf (k : Nat) : @Host.addrOf (standHost H B D r p l) k = @Host.addrOf H k := mask_addrOf k

/-- Code with no directive at the changed addresses is in the program. -/
theorem standHost_placed {F : List Directive} {k : Nat} (h : @Placed (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) F k) : @Placed (standHost H B D r p l) F k := h

private theorem stand_under : Under (standHost H B D r p l) H where
  labels := standHost_labels
  refuses := id
  stepIn := fun h ↦ stepIn_unmask (M := @AtBad H fun a ↦ B a ∨ a = D) h
  step := fun h ↦ step_unmask (M := @AtBad H fun a ↦ B a ∨ a = D) h
  atomic := fun h ↦ atomic_unmask (M := @AtBad H fun a ↦ B a ∨ a = D) h

/-- **A site's window at the host with data at some addresses is one at the first host.** -/
theorem opening_unmask {H : Host} {Bad : Int64 → Prop} {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop} {o : MachineState} {m : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hc : @QuietOpen (@instLabelsOfHost (H.mask (@AtBad H Bad))) (@Host.exe (H.mask (@AtBad H Bad))) rt S T wp σ slot priv o m J μ) : @QuietOpen (@instLabelsOfHost H) (@Host.exe H) rt S T wp σ slot priv o m J μ :=
  Under.opening ⟨mask_inst, id, fun h ↦ stepIn_unmask (M := @AtBad H Bad) h, fun h ↦ step_unmask (M := @AtBad H Bad) h, fun h ↦ atomic_unmask (M := @AtBad H Bad) h⟩ hc

/-- **Off the changed addresses the steps are those of the first host.** -/
theorem standHost_step (hB : ¬ B s.pc) (hD : s.pc ≠ D) : @Host.step (standHost H B D r p l) s Q ↔ @Host.step H s Q := by
  classical
  have hn : ¬ (B s.pc ∨ s.pc = D) := fun h ↦ h.elim hB hD
  have he : @Host.step (standHost H B D r p l) s Q ↔ @Host.step (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) s Q := by
    have h1 : (@Host.library (standHost H B D r p l)).entry s.pc ↔ H.library.entry s.pc := or_iff_left hn
    have h2 : ∀ t, (@Host.library (standHost H B D r p l)).ans s t ↔ H.library.ans s t := fun t ↦ by
      show (if B s.pc then _ else if s.pc = D then _ else _) ↔ _
      rw [ite_eq_right hB, ite_eq_right hD]
    exact or_congr (and_congr h1 (forall_congr' fun t ↦ imp_congr (h2 t) Iff.rfl)) (and_congr (not_congr h1) Iff.rfl)
  exact he.trans (step_shut (H := H) (Bad := fun a ↦ B a ∨ a = D) hn)

/-- **A step at one of the changed addresses**: what the first host's step gives, but the run stays at `r l`, and a call of `drain` that `r` does not make has no answer. -/
theorem standHost_at (h : B s.pc ∨ s.pc = D) (hs : s ≠ r l) (hQ : ∀ t, @CanFollow H s t → Q t) : @Host.step (standHost H B D r p l) s Q := by
  classical
  refine .inl ⟨.inr h, fun t ht ↦ ?_⟩
  change (if B s.pc then (if s = r l then t = s else @CanFollow H s t) else if s.pc = D then (∃ i, p ≤ i ∧ i ≤ l ∧ r i = s) ∧ @CanFollow H s t else H.library.ans s t) at ht
  by_cases hB : B s.pc
  · rw [ite_eq_left hB, ite_eq_right hs] at ht
    exact hQ t ht
  · rw [ite_eq_right hB, ite_eq_left (h.resolve_left hB)] at ht
    exact hQ t ht.2

/-- **A run of the host with data at the changed addresses is one of this host.** So a contract that holds there and is a run to an end goes over. -/
theorem run_standHost (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (h : Eventually (@NativeRustcX64.step1 (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) (@Host.exe (H.mask (@AtBad H fun a ↦ B a ∨ a = D)))) P s) :
    Eventually (@NativeRustcX64.step1 (standHost H B D r p l) (@Host.exe (standHost H B D r p l))) P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    by_cases hb : s.data.fsBase = H.tp
    swap
    · exact .step _ (fun _ ↦ False) (fun h ↦ absurd h hb) fun _ h ↦ h.elim
    by_cases hx : B s.pc ∨ s.pc = D
    · rcases h hb with h | h
      · exact absurd h.1 (hx.elim (hB _) fun e ↦ e ▸ hD)
      · exact ih s (second_still (K := H) (B := fun a ↦ B a ∨ a = D) hx h.2)
    · exact .step _ mid (fun _ ↦ (standHost_step (fun h ↦ hx (.inl h)) fun h ↦ hx (.inr h)).2 ((step_shut (H := H) (Bad := fun a ↦ B a ∨ a = D) hx).1 (h hb))) ih

end

/-! ## `drain`'s contract at that host -/

section
variable [H : Host] {B : Int64 → Prop} {D : Int64} {r : Nat → MachineState} {p l : Nat} {s : MachineState} {E : MachineState → Prop}

/-- A step, with what can follow it. -/
private theorem step_follow {Q : MachineState → Prop} (h : Host.step s Q) : Host.step s fun t ↦ Q t ∧ CanFollow s t ∧ (∃ R, Host.step s R) ∧ StepTo Host.exe s t :=
  stepOn_mono (fun _ h ↦ ⟨h.1.1, ⟨h.1.2, h.2.1, h.2.2⟩, h.2.1, h.2.2⟩) (stepOn_meet (stepOn_fs h))

/-- **From a state that a run from the call `r i` reaches with no state of `E`**: the run that goes on from no state of `O` to `G` is one of the host that stands still at `r l`, if no such run reaches `r l`. -/
private theorem run_on {O G : MachineState → Prop} {i : Nat} (hE : ∀ s, E s → O s ∨ G s) (hn : ¬ (RunsBy Host.exe E (r i) (r l) ∧ ¬ E (r l))) (h : Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G s) (hr : RunsBy Host.exe E (r i) s) :
    Eventually (fun s P ↦ ¬ O s ∧ @NativeRustcX64.step1 (standHost H B D r p l) (@Host.exe (standHost H B D r p l)) s P) G s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid hs _ ih =>
    by_cases hb : s.data.fsBase = Host.tp
    swap
    · exact .step _ (fun _ ↦ False) ⟨hs.1, fun h ↦ absurd h hb⟩ fun _ h ↦ h.elim
    by_cases hG : G s
    · exact .done _ hG
    have hEs : ¬ E s := fun h ↦ (hE s h).elim hs.1 hG
    have hl : s ≠ r l := fun e ↦ hn (e ▸ ⟨hr, hEs⟩)
    have hf := step_follow (hs.2 hb)
    refine .step _ (fun t ↦ mid t ∧ CanFollow s t ∧ (∃ R, Host.step s R) ∧ StepTo Host.exe s t) ⟨hs.1, fun _ ↦ ?_⟩ fun t ⟨h1, _, h3, h4⟩ ↦ ih t h1 (hr.trans (.step hEs h3 h4 (.refl t)))
    by_cases hx : B s.pc ∨ s.pc = D
    · exact standHost_at hx hl fun t ht ↦ ht.2.2 _ hf
    · exact (standHost_step (fun h ↦ hx (.inl h)) fun h ↦ hx (.inr h)).2 hf

omit H in
/-- A confined step of the program that moves is a step of the host: at an entry of the library the program stays. -/
private theorem step_moves {H : Host} {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} (h : step1In (@Host.exe H) Rd Wr s P) (hm : ¬ P s) : @Host.step H s P := by
  have ha := LibcWitness.allIn_all h
  refine .inr ⟨fun he ↦ hm ?_, ha⟩
  have ha : _root_.step1 Host.exe ⟨s.data, s.pc⟩ P := ha
  by_cases hk : ∃ k, k < Host.prog.length ∧ Host.addrOf k = s.pc ∧ 0 < Host.layout.size k
  · obtain ⟨k, hl, e, hz⟩ := hk
    have hd : Host.prog[k]? = some Host.prog[k] := List.getElem?_eq_getElem hl
    have hdt := Host.library.off k _ hd hz (by rw [show (Host.layout.apply Host.prog).addrOf k = Host.addrOf k from rfl, e]; exact he)
    rw [← e] at ha
    have h' := (step_at hd hz).1 ha
    unfold Kraken.Layout.size at hz
    rw [hd] at hz
    generalize Host.prog[k] = d at hdt hz h'
    cases d with
    | byteArray b =>
      have hne : b.isEmpty = false := by
        simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq]
        exact Nat.ne_of_gt hz
      simp only [Directives.interp, Directive.interp, hne, Bool.false_eq_true, ↓reduceIte] at h'
      exact h'.elim
    | word n c =>
      have hne : (n == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact Nat.ne_of_gt hz
      simp only [Directives.interp, Directive.interp, hne, Bool.false_eq_true, ↓reduceIte] at h'
      exact h'.elim
    | _ => exact hdt.elim
  · exact (step_none fun k hl e ↦ Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨k, hl, e, hz⟩).1 ha

omit B D r p l s E H in
/-- **How an instance ends, for the clause**: a set `O` from which the run does not go on, the contract's end `G`, and the window's end `E`. If no claim can panic they are those of `x`. -/
private theorem drain_ends [Host] {rt : Runtime} {S' : Nat} {cell : BitVec 64} {off : Nat} {x : DrainInstance} (P : DrainPremises rt S' cell off x) (C : DrainSpecMachine rt S' cell off) :
    ∃ O E G : MachineState → Prop, (∀ s, E s → O s ∨ G s) ∧ (∀ s, G s → E s) ∧ (∀ s, G s → DrainEnd x s) ∧
      (x.Aborts → O = DrainOver x ∧ G = DrainEnd x) ∧ (¬ x.Aborts ∧ G x.o ∨
        (∀ d t, x.J d → CanFollow x.o t → RunsBy Host.exe E t d → d.pc = Kraken.label! drainLabel → rspOf d.data = rspOf x.m → reg d.data .rdi = reg x.m .rdi → DrainCall rt S' cell off d E) ∧
          step1 Host.exe x.o (Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G)) := by
  classical
  by_cases ha : x.Aborts
  · have h := (drainSpec_iff.1 C x P).2 ha
    exact ⟨DrainOver x, DrainLeft x, DrainEnd x, fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl, fun _ h ↦ h.imp_right (·.1), fun _ h ↦ h, fun _ ↦ ⟨rfl, rfl⟩, .inr ⟨fun _ t h1 h2 h3 h4 h5 h6 ↦ ⟨x, t, P, h1, h2, h3, h4, h5, h6, .inl ⟨ha, rfl⟩⟩, h⟩⟩
  by_cases hp : x.Panics rt S' cell off
  · refine ⟨fun _ ↦ False, DrainEnd x, DrainEnd x, fun _ ↦ .inr, fun _ h ↦ h, fun _ h ↦ h, fun h ↦ absurd h ha, ?_⟩
    by_cases h0 : DrainEnd x x.o
    · exact .inl ⟨ha, h0⟩
    refine .inr ⟨fun _ t h1 h2 h3 h4 h5 h6 ↦ ⟨x, t, P, h1, h2, h3, h4, h5, h6, .inr ⟨hp, h0, rfl⟩⟩, ?_⟩
    have plain : ∀ s, Eventually (step1 Host.exe) (DrainEnd x) s → Eventually (fun s P ↦ ¬ False ∧ step1 Host.exe s P) (DrainEnd x) s := fun s h ↦ by
      induction h with
      | done _ h => exact .done _ h
      | step _ mid hs _ ih => exact .step _ mid ⟨id, hs⟩ ih
    cases (drainSpec_iff.1 C x P).1 with
    | done _ h => exact absurd h h0
    | step _ mid hs hm => exact fun hb ↦ stepOn_mono (fun t ht ↦ plain t (hm t ht)) (hs hb)
  · unfold DrainInstance.Panics at hp
    push Not at hp
    obtain ⟨stop', h1, h2, h3⟩ := hp
    have le : ∀ st, DrainStop stop' st → DrainStop x.stop st := fun _ ⟨short, g1, g2⟩ ↦ ⟨short, g1, h1 _ _ g2⟩
    have h := (drainSpec_iff.1 C _ h3).2 h2
    exact ⟨DrainOver x, DrainLeft { x with stop := stop' }, DrainEnd { x with stop := stop' }, fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl, fun _ h ↦ h.imp_right (·.1), fun _ h ↦ h.imp_left (le _), fun h ↦ absurd h ha,
      .inr ⟨fun _ t h1 h4 h5 h6 h7 h8 ↦ ⟨{ x with stop := stop' }, t, h3, h1, h4, h5, h6, h7, h8, .inl ⟨h2, rfl⟩⟩, h⟩⟩

/-- **`drain`'s contract holds at the host that stands still at `r l`**, if `r` is inside no dispatch there. Nothing is asked of the states that a dispatch passes. `hw`: the library's answers to a futex wake are as its contract says. -/
theorem standHost_drain {rt : Runtime} {S Sw S' : Nat} {cell : BitVec 64} {off : Nat} (hS : S ≤ S') (hS' : S' ≤ Sw) (C : DrainSpecMachine rt S' cell off) (hB : ∀ a, B a → ¬ Host.library.entry a) (hD : ¬ Host.library.entry (Kraken.label! drainLabel))
    (hBD : ¬ B (Kraken.label! drainLabel)) (he : Host.library.entry (Kraken.label! "syscall"))
    (hw : ∀ S', rt.budget ≤ S' → Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S' m ∧ CallRule m) fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false) (hn : ¬ InDispatch rt S Sw cell off r p l) :
    @DrainSpecMachine (standHost H B (Kraken.label! drainLabel) r p l) rt S' cell off := by
  refine (@drainSpec_iff (standHost H B (Kraken.label! drainLabel) r p l) _ _ _ _).2 fun x P' ↦ ?_
  have P := stand_under.premises P'
  obtain ⟨O, E, G, left, -, hGx, hA, ⟨ha, h0⟩ | ⟨call, hE⟩⟩ := drain_ends P C
  · exact ⟨.done _ (hGx _ h0), fun h ↦ absurd (by rwa [standHost_labels] at h) ha⟩
  -- the same way at this host
  suffices key : @NativeRustcX64.step1 (standHost H B (Kraken.label! drainLabel) r p l) (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l)) x.o (Eventually (fun s P ↦ ¬ O s ∧ @NativeRustcX64.step1 (standHost H B (Kraken.label! drainLabel) r p l) (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l)) s P) G) by
    have plain : ∀ s, Eventually (fun s P ↦ ¬ O s ∧ @NativeRustcX64.step1 (standHost H B (Kraken.label! drainLabel) r p l) (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l)) s P) G s → Eventually (@NativeRustcX64.step1 (standHost H B (Kraken.label! drainLabel) r p l) (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l))) (DrainEnd x) s := fun s h ↦ by
      induction h with
      | done _ h => exact .done _ (hGx _ h)
      | step _ mid hs _ ih => exact .step _ mid hs.2 ih
    refine ⟨.step _ _ key plain, fun ha ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := hA (by rwa [standHost_labels] at ha)
    exact key
  obtain ⟨hshut, hopens, -, -, -, -, hquiet, -⟩ := @DrainPremises.opening (standHost H B (Kraken.label! drainLabel) r p l) _ _ _ _ _ P'
  -- a confined step of this host, and the step of the first host from the same state
  have both : ∀ {s : MachineState} {Rd Wr : BitVec 64 → Prop} {P mid : MachineState → Prop}, step1In (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l)) Rd Wr s P → ¬ P s → Host.step s mid →
      @Host.step (standHost H B (Kraken.label! drainLabel) r p l) s fun t ↦ P t ∧ mid t ∧ (∃ R, Host.step s R) ∧ StepTo Host.exe s t := fun {s _ _ P mid} h hm hs ↦ by
    have hk := step_moves h hm
    have hx : ¬ (B s.pc ∨ s.pc = Kraken.label! drainLabel) := fun hx ↦ (hk.resolve_right fun h' ↦ h'.1 (.inr hx)).elim fun _ _ ↦
      hm (second_still (K := H) (B := fun a ↦ B a ∨ a = Kraken.label! drainLabel) hx (LibcWitness.allIn_all h))
    have hk' := (standHost_step (fun h ↦ hx (.inl h)) fun h ↦ hx (.inr h)).1 hk
    refine (standHost_step (fun h ↦ hx (.inl h)) fun h ↦ hx (.inr h)).2 (stepOn_mono (fun t ht ↦ ⟨ht.2.2.2 _ hk', ht.1, ht.2.2⟩) (step_follow hs))
  -- from a state of the site in the window
  have window : ∀ s, Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G s → x.J s → (∃ t, CanFollow x.o t ∧ RunsBy Host.exe E t s) →
      Eventually (fun s P ↦ ¬ O s ∧ @NativeRustcX64.step1 (standHost H B (Kraken.label! drainLabel) r p l) (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l)) s P) G s := fun s h ↦ by
    induction h with
    | done s h => exact fun _ _ ↦ .done _ h
    | step s mid hs hmid ih =>
      intro hJ ⟨t0, ht0, hR⟩
      by_cases hb : s.data.fsBase = Host.tp
      swap
      · exact .step _ (fun _ ↦ False) ⟨hs.1, fun h ↦ absurd h hb⟩ fun _ h ↦ h.elim
      by_cases hEs : G s
      · exact .done _ hEs
      have hL : ¬ E s := fun h ↦ (left s h).elim hs.1 hEs
      have go : ∀ {Rd Wr : BitVec 64 → Prop}, step1In (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l)) Rd Wr s (fun t ↦ x.J t ∧ x.μ t < x.μ s) →
          Eventually (fun s P ↦ ¬ O s ∧ @NativeRustcX64.step1 (standHost H B (Kraken.label! drainLabel) r p l) (@Host.exe (standHost H B (Kraken.label! drainLabel) r p l)) s P) G s := fun h ↦
        .step _ _ ⟨hs.1, fun _ ↦ both h (fun h ↦ absurd h.2 (Nat.lt_irrefl _)) (hs.2 hb)⟩ fun t ht ↦ ih t ht.2.1 ht.1.1 ⟨t0, ht0, hR.trans (.step hL ht.2.2.1 ht.2.2.2 (.refl t))⟩
      rcases hquiet s hJ with ⟨hpc, hsp, hdi⟩ | ⟨a, -, hs1⟩ | ⟨a, -, -, hs1⟩ | ⟨S1, g1, -, -, hpc, hfw, hcr, hret⟩
      · rw [standHost_labels] at hpc
        have hf := step_follow (hs.2 hb)
        refine .step _ (fun t ↦ (∃ i, p ≤ i ∧ i ≤ l ∧ r i = s) ∧ mid t ∧ CanFollow s t ∧ (∃ R, Host.step s R) ∧ StepTo Host.exe s t) ⟨hs.1, fun _ ↦ .inl ⟨.inr (.inr hpc), fun t ht ↦ ?_⟩⟩ fun t ⟨⟨i, i1, i2, i3⟩, t1, _, t3, t4⟩ ↦ ?_
        · classical
          change (if B s.pc then (if s = r l then t = s else CanFollow s t) else if s.pc = Kraken.label! drainLabel then (∃ i, p ≤ i ∧ i ≤ l ∧ r i = s) ∧ CanFollow s t else Host.library.ans s t) at ht
          rw [ite_eq_right (hpc ▸ hBD), ite_eq_left hpc] at ht
          exact ⟨ht.1, ht.2.2.2 _ hf⟩
        · subst i3
          exact run_on left (fun h ↦ hn ⟨i, i1, i2, S', _, hS, hS', call _ t0 hJ ht0 hR hpc hsp hdi, h⟩) (hmid t t1) (.step hL t3 t4 (.refl t))
      · exact go hs1
      · exact go hs1
      · rw [standHost_labels] at hpc
        have he' : Host.library.entry s.pc := hpc ▸ he
        have hx1 : ¬ B s.pc := fun h ↦ hB _ h he'
        have hx2 : s.pc ≠ Kraken.label! drainLabel := fun h ↦ hD (h ▸ he')
        refine .step _ (fun t ↦ (x.J t ∧ x.μ t < x.μ s) ∧ mid t ∧ (∃ R, Host.step s R) ∧ StepTo Host.exe s t) ⟨hs.1, fun _ ↦ (standHost_step hx1 hx2).2 ?_⟩ fun t ht ↦ ih t ht.2.1 ht.1.1 ⟨t0, ht0, hR.trans (.step hL ht.2.2.1 ht.2.2.2 (.refl t))⟩
        have hf := step_follow (hs.2 hb)
        refine .inl ⟨he', fun t ht ↦ ?_⟩
        have hm := (hf.resolve_right fun h ↦ h.1 he').2 t ht
        refine ⟨hret t ?_, hm.1, hm.2.2⟩
        obtain ⟨d, pc⟩ := s
        obtain rfl : pc = _ := hpc
        exact hw S1 g1 d ⟨hfw, hcr⟩ hb t ht
  -- the opening
  intro hb
  have hs := hE hb
  have go := both (mid := fun t ↦ Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G t ∧ CanFollow x.o t) hopens ?_ (stepOn_mono (fun _ h ↦ ⟨h.1, h.2.1⟩) (step_follow hs))
  · exact @stepOn_mono (standHost H B (Kraken.label! drainLabel) r p l) _ _ _ (fun t ht ↦ window t ht.2.1.1 ht.1.2 ⟨t, ht.2.1.2, .refl t⟩) _ go
  rintro ⟨h0, -⟩
  obtain ⟨v, hv, hv'⟩ := hshut
  obtain rfl : v = 0 := hv'.2.symm.trans h0.2
  exact absurd hv (by unfold entryClosed; decide)

/-! ## What the clause says -/

private theorem run_base {a b : MachineState} (h : RunsBy Host.exe E a b) : b.data.fsBase = a.data.fsBase := by
  induction h with
  | refl a => rfl
  | step _ h2 h3 _ ih => exact ih.trans (h2.elim fun _ h ↦ (h3 _ (stepOn_fs h)).2)

/-- On a run that met no state of `E`, a sure end is still to come. -/
private theorem still_ahead {O G : MachineState → Prop} (hE : ∀ s, G s → E s) {a b : MachineState} (hb : a.data.fsBase = Host.tp) (h : Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G a) (hr : RunsBy Host.exe E a b) :
    Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G b := by
  induction hr with
  | refl a => exact h
  | step h1 h2 h3 _ ih =>
    cases h with
    | done _ h => exact absurd (hE _ h) h1
    | step _ mid hs hm => exact ih ((h3 _ (stepOn_fs (hs.2 hb))).2.trans hb) (hm _ (h3 _ (hs.2 hb)))

/-- **Inside a dispatch its end is still to come**: each run from the state at `l` surely comes to a stop of a claim, or to a state where the site's wait is over and the job's `Post` holds; and if no claim can panic, the first state where the wait is over has `Post`. So a state past the wait is not inside the dispatch: the clause is no excuse for a wrong
arrival after it, also where the dispatch left a wrong result. `C`: `drain`'s contract. -/
theorem InDispatch.ahead {rt : Runtime} {S Sw : Nat} {cell : BitVec 64} {off : Nat} (h : InDispatch rt S Sw cell off r p l) (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (C : ∀ S', S ≤ S' → S' ≤ Sw → DrainSpecMachine rt S' cell off) :
    ∃ i, p ≤ i ∧ i ≤ l ∧ ∃ S' x E, DrainCall rt S' cell off (r i) E ∧ ¬ E (r l) ∧ (x.Aborts ∧ E = DrainLeft x ∧ Eventually (fun s P ↦ ¬ DrainOver x s ∧ step1 Host.exe s P) (DrainEnd x) (r l) ∨
      x.Panics rt S' cell off ∧ E = DrainEnd x ∧ Eventually (step1 Host.exe) (DrainEnd x) (r l)) := by
  obtain ⟨i, h1, h2, S', E, h3, h4, hc, h5, h6⟩ := h
  obtain ⟨x, t, P, a1, ht, hR, a2, a3, a4, hE⟩ := id hc
  refine ⟨i, h1, h2, S', x, E, hc, h6, ?_⟩
  have K := drainSpec_iff.1 (C S' h3 h4) x P
  -- the base is kept, so the opening has it too
  have ho : x.o.data.fsBase = Host.tp := ht.1.symm.trans ((run_base (hR.trans h5)).symm.trans ((hr.base l).trans hb))
  rcases hE with ⟨ha, rfl⟩ | ⟨ha, h0, rfl⟩
  · exact .inl ⟨ha, rfl, still_ahead (fun _ h ↦ h.imp_right (·.1)) (ht.1.trans ho) (ht.2.2 _ (K.2 ha ho)) (hR.trans h5)⟩
  · refine .inr ⟨ha, rfl, ?_⟩
    have plain : ∀ s, Eventually (step1 Host.exe) (DrainEnd x) s → Eventually (fun s P ↦ ¬ False ∧ step1 Host.exe s P) (DrainEnd x) s := fun s h ↦ by
      induction h with
      | done _ h => exact .done _ h
      | step _ mid hs _ ih => exact .step _ mid ⟨id, hs⟩ ih
    have back : ∀ s, Eventually (fun s P ↦ ¬ False ∧ step1 Host.exe s P) (DrainEnd x) s → Eventually (step1 Host.exe) (DrainEnd x) s := fun s h ↦ by
      induction h with
      | done _ h => exact .done _ h
      | step _ mid hs _ ih => exact .step _ mid hs.2 ih
    -- from the state after the opening
    have hx : Eventually (step1 Host.exe) (DrainEnd x) t := by
      cases K.1 with
      | done _ h => exact absurd h h0
      | step _ mid hs hm => exact hm t (ht.2.2 _ (hs ho))
    exact back _ (still_ahead (O := fun _ ↦ False) (fun _ h ↦ h) (ht.1.trans ho) (plain _ hx) (hR.trans h5))

/-! ## One dispatch on the execution -/

/-- A step of an execution is in each set that the step surely reaches. -/
private theorem trace_step (hr : Trace r) {n : Nat} {Q : MachineState → Prop} (h : Host.step (r n) Q) : Q (r (n + 1)) ∧ (∃ R, Host.step (r n) R) ∧ StepTo Host.exe (r n) (r (n + 1)) := by
  have h1 := (hr n).resolve_right fun h' ↦ h'.1 ⟨Q, h⟩
  exact ⟨h1.2 Q h, h1.1, h1.2⟩

/-- **The dispatch of the instance `x` on an execution `r` that is at its opening at the place `p`**: `r` comes to the end that `drain`'s contract names, and each place between is a state of the site's window (`x.J`), or is inside the dispatch. `hw`: the library's answers to a futex wake are as its contract says. -/
theorem dispatch_trace {rt : Runtime} {S Sw S' : Nat} {cell : BitVec 64} {off : Nat} {x : DrainInstance} (P : DrainPremises rt S' cell off x) (hS : S ≤ S') (hS' : S' ≤ Sw) (C : DrainSpecMachine rt S' cell off) (he : Host.library.entry (Kraken.label! "syscall"))
    (hw : ∀ S', rt.budget ≤ S' → Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S' m ∧ CallRule m) fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false) (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (hp : r p = x.o) :
    ∃ j, p ≤ j ∧ DrainEnd x (r j) ∧ ∀ l, p < l → l < j → x.J (r l) ∨ InDispatch rt S Sw cell off r p l := by
  have base : ∀ n, (r n).data.fsBase = Host.tp := fun n ↦ (hr.base n).trans hb
  obtain ⟨O, E, G, left, -, hGx, -, ⟨-, h0⟩ | ⟨call, hE⟩⟩ := drain_ends P C
  · exact ⟨p, Nat.le_refl _, hp ▸ hGx _ h0, fun l h1 h2 ↦ absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)⟩
  have shut : ¬ (WordAt x.o.data.dmem (reg x.m .rdi + BitVec.ofNat 64 poolEntry) 8 0 ∧ x.J x.o) := by
    rintro ⟨h0, -⟩
    obtain ⟨v, hv, hv'⟩ := P.opening.shut
    obtain rfl : v = 0 := hv'.2.symm.trans h0.2
    exact absurd hv (by unfold entryClosed; decide)
  have open_ : (x.J (r (p + 1)) ∧ Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G (r (p + 1))) ∧ (∃ R, Host.step (r p) R) ∧ StepTo Host.exe (r p) (r (p + 1)) := by
    have h1 := trace_step hr (n := p) (hp ▸ step_moves P.opening.opens shut)
    have h2 := trace_step hr (n := p) (hp ▸ hE (hp ▸ base p))
    exact ⟨⟨h1.1.2, h2.1⟩, h2.2⟩
  -- from the call of `drain` at the place `i`
  have inside : ∀ i, p ≤ i → DrainCall rt S' cell off (r i) E → ∀ s, Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G s → ∀ l, r l = s → i ≤ l → RunsBy Host.exe E (r i) s →
      ∃ j, l ≤ j ∧ G (r j) ∧ ∀ m, l ≤ m → m < j → InDispatch rt S Sw cell off r p m := fun i hi hc s h ↦ by
    induction h with
    | done s h => exact fun l e _ _ ↦ ⟨l, Nat.le_refl _, e ▸ h, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
    | step s mid hs _ ih =>
      rintro l rfl hl hR
      by_cases hx : G (r l)
      · exact ⟨l, Nat.le_refl _, hx, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
      have hL : ¬ E (r l) := fun h ↦ (left _ h).elim hs.1 hx
      obtain ⟨t1, t2, t3⟩ := trace_step hr (hs.2 (base l))
      obtain ⟨j, j1, j2, j3⟩ := ih _ t1 (l + 1) rfl (Nat.le_succ_of_le hl) (hR.trans (.step hL t2 t3 (.refl _)))
      refine ⟨j, Nat.le_of_succ_le j1, j2, fun m h1 h2 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact ⟨i, hi, hl, S', _, hS, hS', hc, hR, hL⟩
      · exact j3 m h1 h2
  -- in the site's window
  have window : ∀ s, Eventually (fun s P ↦ ¬ O s ∧ step1 Host.exe s P) G s → ∀ l, r l = s → p < l → x.J s → RunsBy Host.exe E (r (p + 1)) s →
      ∃ j, l ≤ j ∧ G (r j) ∧ ∀ m, l ≤ m → m < j → x.J (r m) ∨ InDispatch rt S Sw cell off r p m := fun s h ↦ by
    induction h with
    | done s h => exact fun l e _ _ _ ↦ ⟨l, Nat.le_refl _, e ▸ h, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
    | step s mid hs hmid ih =>
      rintro l rfl hl hJ hR
      by_cases hx : G (r l)
      · exact ⟨l, Nat.le_refl _, hx, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
      have hL : ¬ E (r l) := fun h ↦ (left _ h).elim hs.1 hx
      obtain ⟨t1, t2, t3⟩ := trace_step hr (hs.2 (base l))
      have next : x.J (r (l + 1)) → ∃ j, l ≤ j ∧ G (r j) ∧ ∀ m, l ≤ m → m < j → x.J (r m) ∨ InDispatch rt S Sw cell off r p m := fun h ↦ by
        obtain ⟨j, j1, j2, j3⟩ := ih _ t1 (l + 1) rfl (Nat.lt_succ_of_lt hl) h (hR.trans (.step hL t2 t3 (.refl _)))
        refine ⟨j, Nat.le_of_succ_le j1, j2, fun m h1 h2 ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact .inl hJ
        · exact j3 m h1 h2
      rcases P.opening.quiet (r l) hJ with ⟨hpc, hsp, hdi⟩ | ⟨a, -, hs1⟩ | ⟨a, -, -, hs1⟩ | ⟨S1, g1, -, -, hpc, hfw, hcr, hret⟩
      · obtain ⟨j, j1, j2, j3⟩ := inside l (Nat.le_of_lt hl) (call _ (r (p + 1)) hJ ⟨(hr.base (p + 1)).trans ((hr.base p).symm.trans (congrArg (·.data.fsBase) hp)), hp ▸ open_.2.1, hp ▸ open_.2.2⟩ hR hpc hsp hdi) _ (.step _ mid hs hmid) l rfl (Nat.le_refl _) (.refl _)
        exact ⟨j, j1, j2, fun m h1 h2 ↦ .inr (j3 m h1 h2)⟩
      · exact next (trace_step hr (step_moves hs1 fun h ↦ absurd h.2 (Nat.lt_irrefl _))).1.1
      · exact next (trace_step hr (step_moves hs1 fun h ↦ absurd h.2 (Nat.lt_irrefl _))).1.1
      · have he' : Host.library.entry (r l).pc := hpc ▸ he
        have ha : Host.library.ans (r l) (r (l + 1)) := t3 _ (.inl ⟨he', fun _ h ↦ h⟩)
        refine next (hret _ ?_).1
        have hbl := base l
        generalize r l = s at hpc hfw hcr ha hbl ⊢
        obtain ⟨d, pc⟩ := s
        obtain rfl : pc = _ := hpc
        exact hw S1 g1 d ⟨hfw, hcr⟩ hbl _ ha
  obtain ⟨j, j1, j2, j3⟩ := window _ open_.1.2 (p + 1) rfl (Nat.lt_succ_self p) open_.1.1 (.refl _)
  exact ⟨j, Nat.le_of_succ_le j1, hGx _ j2, fun l h1 h2 ↦ j3 l h1 h2⟩

/-! ## One dispatch on the execution -/

/-- A step of an execution is in each set that the step surely reaches. -/
private theorem trace_step (hr : Trace r) {n : Nat} {Q : MachineState → Prop} (h : Host.step (r n) Q) : Q (r (n + 1)) ∧ (∃ R, Host.step (r n) R) ∧ StepTo Host.exe (r n) (r (n + 1)) := by
  have h1 := (hr n).resolve_right fun h' ↦ h'.1 ⟨Q, h⟩
  exact ⟨h1.2 Q h, h1.1, h1.2⟩

/-- **The dispatch of the instance `x` on an execution `r` that is at its opening at the place `p`**: `r` comes to the end that `drain`'s contract names, and each place between is a state of the site's window (`x.J`), or is inside the dispatch. `hw`: the library's answers to a futex wake are as its contract says. -/
theorem dispatch_trace {rt : Runtime} {S Sw S' : Nat} {cell : BitVec 64} {off : Nat} {x : DrainInstance} (P : DrainPremises rt S' cell off x) (hS : S ≤ S') (hS' : S' ≤ Sw) (C : DrainSpecMachine rt S' cell off) (he : Host.library.entry (Kraken.label! "syscall"))
    (hw : ∀ S', rt.budget ≤ S' → Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S' m ∧ CallRule m) fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false) (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (hp : r p = x.o) :
    ∃ j, p ≤ j ∧ DrainEnd x (r j) ∧ ∀ l, p < l → l < j → x.J (r l) ∨ InDispatch rt S Sw cell off r p l := by
  have base : ∀ n, (r n).data.fsBase = Host.tp := fun n ↦ (hr.base n).trans hb
  have hE := drainSpec_iff.1 C x P
  -- from the call of `drain` at the place `i`
  have inside : ∀ i, p ≤ i → DrainCall rt S' cell off (r i) (DrainEnd x) → ∀ s, Eventually (step1 Host.exe) (DrainEnd x) s → ∀ l, r l = s → i ≤ l → RunsBy Host.exe (DrainEnd x) (r i) s →
      ∃ j, l ≤ j ∧ DrainEnd x (r j) ∧ ∀ m, l ≤ m → m < j → InDispatch rt S Sw cell off r p m := fun i hi hc s h ↦ by
    induction h with
    | done s h => exact fun l e _ _ ↦ ⟨l, Nat.le_refl _, e ▸ h, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
    | step s mid hs _ ih =>
      rintro l rfl hl hR
      by_cases hx : DrainEnd x (r l)
      · exact ⟨l, Nat.le_refl _, hx, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
      have hL : ¬ DrainEnd x (r l) := hx
      obtain ⟨t1, t2, t3⟩ := trace_step hr (hs (base l))
      obtain ⟨j, j1, j2, j3⟩ := ih _ t1 (l + 1) rfl (Nat.le_succ_of_le hl) (hR.trans (.step hL t2 t3 (.refl _)))
      refine ⟨j, Nat.le_of_succ_le j1, j2, fun m h1 h2 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact ⟨i, hi, hl, S', _, hS, hS', hc, hR, hL⟩
      · exact j3 m h1 h2
  -- in the site's window
  have window : ∀ s, Eventually (step1 Host.exe) (DrainEnd x) s → ∀ l, r l = s → p < l → x.J s → RunsBy Host.exe (DrainEnd x) x.o s →
      ∃ j, l ≤ j ∧ DrainEnd x (r j) ∧ ∀ m, l ≤ m → m < j → x.J (r m) ∨ InDispatch rt S Sw cell off r p m := fun s h ↦ by
    induction h with
    | done s h => exact fun l e _ _ _ ↦ ⟨l, Nat.le_refl _, e ▸ h, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
    | step s mid hs hmid ih =>
      rintro l rfl hl hJ hR
      by_cases hx : DrainEnd x (r l)
      · exact ⟨l, Nat.le_refl _, hx, fun m h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
      have hL : ¬ DrainEnd x (r l) := hx
      obtain ⟨t1, t2, t3⟩ := trace_step hr (hs (base l))
      have next : x.J (r (l + 1)) → ∃ j, l ≤ j ∧ DrainEnd x (r j) ∧ ∀ m, l ≤ m → m < j → x.J (r m) ∨ InDispatch rt S Sw cell off r p m := fun h ↦ by
        obtain ⟨j, j1, j2, j3⟩ := ih _ t1 (l + 1) rfl (Nat.lt_succ_of_lt hl) h (hR.trans (.step hL t2 t3 (.refl _)))
        refine ⟨j, Nat.le_of_succ_le j1, j2, fun m h1 h2 ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact .inl hJ
        · exact j3 m h1 h2
      rcases P.opening.quiet (r l) hJ with ⟨hpc, hsp, hdi⟩ | ⟨a, -, hs1⟩ | ⟨a, -, -, hs1⟩ | ⟨S1, g1, -, -, hpc, hfw, hcr, hret⟩
      · obtain ⟨j, j1, j2, j3⟩ := inside l (Nat.le_of_lt hl) ⟨x, P, hJ, hR, hpc, hsp, hdi, rfl⟩ _ (.step _ mid hs hmid) l rfl (Nat.le_refl _) (.refl _)
        exact ⟨j, j1, j2, fun m h1 h2 ↦ .inr (j3 m h1 h2)⟩
      · exact next (trace_step hr (step_moves hs1 fun h ↦ absurd h.2 (Nat.lt_irrefl _))).1.1
      · exact next (trace_step hr (step_moves hs1 fun h ↦ absurd h.2 (Nat.lt_irrefl _))).1.1
      · have he' : Host.library.entry (r l).pc := hpc ▸ he
        have ha : Host.library.ans (r l) (r (l + 1)) := t3 _ (.inl ⟨he', fun _ h ↦ h⟩)
        refine next (hret _ ?_).1
        have hbl := base l
        generalize r l = s at hpc hfw hcr ha hbl ⊢
        obtain ⟨d, pc⟩ := s
        obtain rfl : pc = _ := hpc
        exact hw S1 g1 d ⟨hfw, hcr⟩ hbl _ ha
  by_cases hEo : DrainEnd x x.o
  · exact ⟨p, Nat.le_refl _, hp ▸ hEo, fun l h1 h2 ↦ absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)⟩
  cases hE with
  | done _ h => exact absurd h hEo
  | step _ mid hs hmid =>
    have shut : ¬ (WordAt x.o.data.dmem (reg x.m .rdi + BitVec.ofNat 64 poolEntry) 8 0 ∧ x.J x.o) := by
      rintro ⟨h0, -⟩
      obtain ⟨v, hv, hv'⟩ := P.opening.shut
      obtain rfl : v = 0 := hv'.2.symm.trans h0.2
      exact absurd hv (by unfold entryClosed; decide)
    have h1 := trace_step hr (n := p) (hp ▸ step_moves P.opening.opens shut)
    have h2 := trace_step hr (n := p) (hp ▸ hs (hp ▸ base p))
    obtain ⟨j, j1, j2, j3⟩ := window _ (hmid _ h2.1) (p + 1) rfl (Nat.lt_succ_self p) h1.1.2 (hp ▸ .step (hp ▸ hEo) h2.2.1 h2.2.2 (.refl _))
    exact ⟨j, Nat.le_of_succ_le j1, j2, fun l h1 h2 ↦ j3 l h1 h2⟩

/-! ## The first arrival -/

omit H in
/-- An execution stays where the machine has no step. -/
private theorem stuck_last {H : Host} (hr : @Trace H r) {j : Nat} (h : ¬ ∃ Q, @Host.step H (r j) Q) (hjl : j ≤ l) : r l = r j := by
  induction l, hjl using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact ((hr n).resolve_left fun h' ↦ h (ih ▸ h'.1)).2.trans ih

omit H in
/-- **At the place `l` itself the host stands still.** -/
private theorem stand_last {H : Host} (hl : B (r l).pc) : (∃ Q, @Host.step (standHost H B D r p l) (r l) Q) ∧ ∀ Q : MachineState → Prop, @Host.step (standHost H B D r p l) (r l) Q → Q (r l) := by
  classical
  refine ⟨⟨fun _ ↦ True, .inl ⟨.inr (.inl hl), fun _ _ ↦ trivial⟩⟩, fun Q hQ ↦ (hQ.resolve_right fun h ↦ h.1 (.inr (.inl hl))).2 _ ?_⟩
  show if B (r l).pc then (if r l = r l then r l = r l else @CanFollow H (r l) (r l)) else _
  rw [ite_eq_left hl, ite_eq_left rfl]

omit H in
/-- **Before it each step of `r` is one of that host.** -/
private theorem stand_next {H : Host} (hr : @Trace H r) {j : Nat} (h1 : p ≤ j) (hjl : j < l) (hx : r j ≠ r l) :
    (∃ Q, @Host.step (standHost H B D r p l) (r j) Q) ∧ ∀ Q : MachineState → Prop, @Host.step (standHost H B D r p l) (r j) Q → Q (r (j + 1)) := by
  classical
  have hm : ∃ Q, @Host.step H (r j) Q := Classical.byContradiction fun h ↦ hx (stuck_last hr h (Nat.le_of_lt hjl)).symm
  have fol : @CanFollow H (r j) (r (j + 1)) := ⟨(hr.base (j + 1)).trans (hr.base j).symm, hm, ((hr j).resolve_right fun h ↦ h.1 hm).2⟩
  by_cases hc : B (r j).pc ∨ (r j).pc = D
  · refine ⟨⟨fun _ ↦ True, .inl ⟨.inr hc, fun _ _ ↦ trivial⟩⟩, fun Q hQ ↦ (hQ.resolve_right fun h ↦ h.1 (.inr hc)).2 _ ?_⟩
    show if B (r j).pc then (if r j = r l then _ else @CanFollow H (r j) _) else if (r j).pc = D then (∃ i, p ≤ i ∧ i ≤ l ∧ r i = r j) ∧ @CanFollow H (r j) _ else _
    by_cases hx1 : B (r j).pc
    · rw [ite_eq_left hx1, ite_eq_right hx]
      exact fol
    · rw [ite_eq_right hx1, ite_eq_left (hc.resolve_left hx1)]
      exact ⟨⟨j, h1, Nat.le_of_lt hjl, rfl⟩, fol⟩
  · have e := fun Q ↦ standHost_step (H := H) (r := r) (p := p) (l := l) (Q := Q) (fun h ↦ hc (.inl h)) fun h ↦ hc (.inr h)
    exact ⟨hm.imp fun Q ↦ (e Q).2, fun Q hQ ↦ fol.2.2 Q ((e Q).1 hQ)⟩

/-- What the host that stands still at `r l` surely reaches from a place of `r` up to `l`, `r` reaches by `l`. -/
private theorem stand_meets (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (hl : B (r l).pc) {G : MachineState → Prop} (h : Eventually (@NativeRustcX64.step1 (standHost H B D r p l) (@Host.exe (standHost H B D r p l))) G s) :
    ∀ j, p ≤ j → j ≤ l → r j = s → ∃ a, p ≤ a ∧ a ≤ l ∧ G (r a) := by
  induction h with
  | done s h => exact fun j h1 h2 e ↦ ⟨j, h1, h2, e ▸ h⟩
  | step s mid hs _ ih =>
    intro j h1 h2 e
    have hs := hs ((congrArg (·.data.fsBase) e).symm.trans ((hr.base j).trans hb))
    subst e
    by_cases hx : r j = r l
    · exact ih (r j) (by rw [hx] at hs ⊢; exact (stand_last hl).2 _ hs) j h1 h2 rfl
    have hjl : j < l := Nat.lt_of_le_of_ne h2 fun h ↦ hx (congrArg r h)
    exact ih (r (j + 1)) ((stand_next hr h1 hjl hx).2 _ hs) (j + 1) (Nat.le_succ_of_le h1) hjl rfl

omit H in
/-- **The execution that stands still from its first place `n` on with the state `r l`** is one of that host. -/
theorem standHost_trace {H : Host} (hr : @Trace H r) (hl : B (r l).pc) {n : Nat} (hn : n ≤ l) (e : r n = r l) (hf : ∀ j < n, r j ≠ r l) : @Trace (standHost H B D r 0 l) fun j ↦ r (min j n) := fun j ↦ by
  dsimp only
  rcases Nat.lt_or_ge j n with hj | hj
  · rw [Nat.min_eq_left (Nat.le_of_lt hj), Nat.min_eq_left hj]
    exact .inl (stand_next hr (Nat.zero_le _) (Nat.lt_of_lt_of_le hj hn) (hf j hj))
  · rw [Nat.min_eq_right hj, Nat.min_eq_right (Nat.le_succ_of_le hj), e]
    exact .inl (stand_last hl)

omit H in
/-- **A possible run of that host is one of the first host**: at a changed address it goes on as the first host does, or it stays. -/
theorem runsBy_stand {H : Host} {E : MachineState → Prop} {a b : MachineState} (h : @RunsBy (standHost H B D r p l) (@Host.exe (standHost H B D r p l)) E a b) : @RunsBy H (@Host.exe H) E a b := by
  classical
  induction h with
  | refl a => exact .refl a
  | @step a b c h1 h2 h3 _ ih =>
    by_cases hc : B a.pc ∨ a.pc = D
    · have ha : (@Host.library (standHost H B D r p l)).ans a b := h3 _ (.inl ⟨.inr hc, fun _ h ↦ h⟩)
      change (if B a.pc then (if a = r l then b = a else @CanFollow H a b) else if a.pc = D then (∃ i, p ≤ i ∧ i ≤ l ∧ r i = a) ∧ @CanFollow H a b else H.library.ans a b) at ha
      by_cases hx1 : B a.pc
      · rw [ite_eq_left hx1] at ha
        split at ha
        · exact ha ▸ ih
        · exact .step h1 ha.2.1 ha.2.2 ih
      · rw [ite_eq_right hx1, ite_eq_left (hc.resolve_left hx1)] at ha
        exact .step h1 ha.2.2.1 ha.2.2.2 ih
    · have e := fun Q ↦ standHost_step (H := H) (r := r) (p := p) (l := l) (Q := Q) (fun h ↦ hc (.inl h)) fun h ↦ hc (.inr h)
      exact .step h1 (h2.imp fun Q ↦ (e Q).1) (fun Q hQ ↦ h3 Q ((e Q).2 hQ)) ih

/-- **The first arrival, from a theorem for each host.** `G`: what the run from the place `p` of `r` surely reaches (`h`). If this holds too at each host that stands still at a place of `r` in `B` inside no dispatch (`T`), then `r` comes to a place with `G`, and each place before at an address of `B` is inside a dispatch. -/
theorem first_outside {rt : Runtime} {S Sw : Nat} {cell : BitVec 64} {off : Nat} {G : MachineState → Prop} (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (h : Eventually (step1 Host.exe) G (r p))
    (T : ∀ l, p ≤ l → B (r l).pc → ¬ InDispatch rt S Sw cell off r p l → Eventually (@NativeRustcX64.step1 (standHost H B D r p l) (@Host.exe (standHost H B D r p l))) G (r p)) :
    ∃ j, p ≤ j ∧ G (r j) ∧ ∀ l, p ≤ l → l < j → B (r l).pc → InDispatch rt S Sw cell off r p l := by
  classical
  have hex : ∃ j, p ≤ j ∧ G (r j) := h.along_trace hr hb rfl
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun l h1 h2 h3 ↦ by_contra fun hn ↦ ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := stand_meets hr hb h3 (T l h1 h3 hn) p (Nat.le_refl _) h1 rfl
  exact Nat.find_min hex (Nat.lt_of_le_of_lt a2 h2) ⟨a1, a3⟩

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.drainSpec_iff
#guard_axioms ProverX64V3Clmul.DispKit.standHost_drain
#guard_axioms ProverX64V3Clmul.DispKit.InDispatch.ahead
#guard_axioms ProverX64V3Clmul.DispKit.dispatch_trace
#guard_axioms ProverX64V3Clmul.DispKit.standHost_trace
#guard_axioms ProverX64V3Clmul.DispKit.runsBy_stand
#guard_axioms ProverX64V3Clmul.DispKit.first_outside
