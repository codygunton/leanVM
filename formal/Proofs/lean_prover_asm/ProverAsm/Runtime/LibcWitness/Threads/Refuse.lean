module

public import ProverAsm.Runtime.LibcWitness.Pinned.Host
public import ProverAsm.Runtime.LibcWitness.Threads.Spec
public import ProverAsm.Runtime.X64.PoolInit.TurnPool
public meta import ProverAsm.Runtime.X64.PoolInit.TurnAttrWalks
import ProverAsm.Runtime.RegsIn
import ProverAsm.Runtime.X64.PoolInit.TurnAttr
import ProverAsm.Runtime.X64.StopSite
import ProverAsm.Heavy

/-!
# After a refusal the pool's setup stops, on a host with stand-ins (x86-64)

The pinned closure goes on after a refusal of the C library. Three functions that it then calls, and a worker's start routine, have no
text in the package. On this host each of them is a jump to `abort` (`stopAt`):

- `start_stops`: `WorkerStartSpec`, for each set with the states at `abort`. The routine never gets to a wait;
- `ids_stop`: `IdExhaustedStops`;
- `create_fails`, `refused_twice`: `CreateFails` and `RefusedTwice`, by the closure's own code up to its call of the drop of the start block
  (`dropInitLabel`).

**What this shows**: the premises about pinned code that is not in the package can be met beside the pinned code that is. **It proves
nothing of the pinned functions behind these labels.**
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- The drop of a thread's start block, which the closure calls when no thread was made. -/
def dropInitLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtNtCs8ZKwes1zzDd_3std6thread9lifecycle10ThreadInitEEB1g_"

sym_walk f675 := run code jumpTargets [] 675 stopS
sym_walk f700 := run code jumpTargets [] 700 (slotS "pthread_attr_destroy" [])
sym_walk f703 := run code jumpTargets [706, 743] 703 raxS
sym_walk f706 := run code jumpTargets [] 706 stopS
sym_walk f743 := run code jumpTargets [] 743 stopS

end

public section

variable [Host] {rt : Runtime} {S Sw off k : Nat}

/-- **A function that jumps to `abort` gets there.** -/
theorem stopAt_run {l : Label} (hp : NativeRustcX64.Placed (stopAt l) k) {st : MachineState} (hpc : st.pc = Kraken.label! l) :
    Eventually (step1 Host.exe) AtStop st := by
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  exact (stopAt_spec hp (P := fun _ ↦ True) (Q := fun _ _ ↦ False) m trivial).mono fun _ h ↦ h.elim (fun h ↦ h.2.2.elim) id

/-- A thread whose code jumps to `abort`, in the thread's own steps. -/
theorem thread_stops {X : Type} {E : MachineState → Prop} {K : PthreadKeys} {tb : BitVec 64} {H : Hand X}
    {I : OneThread X → OneThread X → Prop} {End : OneThread X → Prop} {l : Label} (hp : NativeRustcX64.Placed (stopAt l) k)
    (hE : ∀ st : MachineState, st.pc = Kraken.label! "abort" → E st) {c : OneThread X} (hpc : c.st.pc = Kraken.label! l) :
    ThreadRun E rt K tb H I End c := by
  refine .step _ (fun _ ↦ False) ⟨⟨fun _ ↦ False, fun _ ↦ False⟩, fun _ h ↦ h.elim id id |>.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, ?_⟩
    fun _ h ↦ h.elim
  have hx : exec (stopAt l) (init []) = some (init [], .jump "abort") := rfl
  refine Eventually.of_imp (fun s P hs ↦ .inl (.inl (step1Acc_iff.mp hs)))
    (exec_atIn (Rd := fun _ ↦ False) (Wr := fun _ ↦ False) (env := Env.ofMachine c.st.data []) hp.1 hx (Env.wf_nil _).toWFRo
      (fun r b n h ↦ by simp [Env.ofMachine] at h) (fun _ h ↦ nomatch h) (hpc.trans (hp.label (j := 0) rfl)) (match_nil _)
      fun st _ hpc ↦ .done _ (.inl (hE _ hpc)))

/-- **A stand-in for a worker's start routine**: it ends at `abort`, however the others run. -/
theorem start_stops {E : MachineState → Prop} {K : PthreadKeys} (hp : NativeRustcX64.Placed (stopAt threadStartLabel) k)
    (hE : ∀ st : MachineState, st.pc = Kraken.label! "abort" → E st) : WorkerStartSpec E rt K S Sw off :=
  fun _ _ _ _ _ _ _ _ _ ↦ ⟨thread_stops hp hE rfl, thread_stops hp hE rfl⟩

theorem ids_stop (hp : NativeRustcX64.Placed (stopAt idExhaustedLabel) k) : IdExhaustedStops AtStop :=
  fun _ hpc _ _ _ ↦ stopAt_run hp hpc

section
variable {Sc T kd : Nat} {σ : RtState} {c P tb p wp : BitVec 64} {m : MachineData}

/-- **Where no thread was made** the closure calls the drop of the start block. -/
theorem create_fails (hp : NativeRustcX64.Placed code k) (hd : NativeRustcX64.Placed (stopAt dropInitLabel) kd)
    (h : ClosurePre rt Sc σ c P T m) : CreateFails k rt Sc σ c P tb off T m p wp refAttrs AtStop :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ st hpc hr a _ _ ↦ (StopSite.stop_call_to (d' := 680) hp f675 hpc
    (site8 h.rtp hr a.turn.fr.off) (Stp := fun st ↦ st.pc = Kraken.label! dropInitLabel) fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.mp hlf
      exact ⟨_, rfl, fun _ h _ ↦ h⟩).bind fun _ h ↦ stopAt_run hd h

omit [Host] in
theorem f700_ok : statesOk [] attrOs [f700.S0] = true := by decide +kernel
omit [Host] in
theorem f700_keep : ∀ S ∈ [f700.S0], ∀ r ∈ attrRegs, S.reg r = some (.reg r) := by decide +kernel
omit [Host] in
theorem f700_r13 : f700.S0.reg .r13 = some (.reg .r13) := by decide +kernel
omit [Host] in
theorem f700_regs : f700.S0.reg .rsp = some (.ptr 0 0) ∧ f700.S0.reg .rdi = some (.ptr 0 248) := by decide +kernel
omit [Host] in
theorem f703_rsp : f703.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- **Where the rounded stack size was refused too** the closure destroys the attributes, and then calls the drop of the start block or an
assertion's failure. -/
theorem refused_twice (hp : NativeRustcX64.Placed code k) (hd : NativeRustcX64.Placed (stopAt dropInitLabel) kd)
    (hdes : AttrDestroySpec rt refAttrs Sc) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) :
    RefusedTwice k rt Sc σ c P tb off T m p wp refAttrs AtStop := by
  intro i tbs t s f pk nm e l v x σ1 R st hpc hr a hv hI
  have hsl : SlotRead Sc σ c P tb m "pthread_attr_destroy" :=
    hs.image.slots _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [poolLibcSyms])))
  let env : Env := { Env.ofMachine st.data [(fb m, 744), (gotAddr "pthread_attr_destroy", 8)]
    (fun _ ↦ 0) (Host.addrOf (k + 703)).toBitVec with roRegions := [1] }
  refine Eventually.bind (attr_walk (x' := x) hp h hs hpc a f700 (env := env) (Us := [])
    (Rs := [(gotAddr "pthread_attr_destroy", 8)]) rfl rfl (fun _ ↦ rfl) (fun r h1 h2 ↦ ro_one (n := 1) h1 h2) nofun .nil
    (fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact hsl.1) (slot_match hsl a.turn hr trivial) (by
      intro lf hlf
      obtain rfl := List.mem_singleton.mp hlf
      trivial) rfl f700_ok f700_keep) fun st1 ⟨lf, hlf, hh, ha, hb, _⟩ ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have a1 := ha ((hh.1.regs _ _ f700_r13).trans a.r13)
  have hr1 : rspOf st1.data = fb m := (hh.1.regs _ _ f700_regs.1).trans (ptr0_eval env 0)
  have hdi : reg st1.data .rdi = fb m + BitVec.ofNat 64 248 := hh.1.regs _ _ f700_regs.2
  have hfo := a1.turn.frame_out h hr1 (o := 248) (n := 56) (by decide) (by decide) (by decide)
  refine Eventually.bind (Spec.apply (hdes σ1) hh.2.2.1 ⟨⟨(a1.turn.entry (take := []) h hs hr1).1, by
    rw [hdi]; exact hfo.1, by rw [hdi]; exact hfo.2, by rw [hdi]; exact fb_al h (by decide) (by decide)⟩, by
    rw [hdi]; exact refAttrs.init_frame _ _ _ hI hb⟩) fun st2 ⟨hpc2, hr2, σ2, ho, _⟩ ↦ ?_
  have hk2 : KeptOff σ.own m.dmem st2.data.dmem := fun q hq hm ↦ by
    have h1 := a1.turn.fr.off q hq hm
    exact ho.1.1.2 q (fun h ↦ h.elim (frame_own a1.turn.fr hm hq) id) h1
  have hr2' : rspOf st2.data = fb m + 8#64 := by rw [hr2, hr1]
  -- its result
  have hwf : (Env.ofMachine st2.data [(fb m, 744)] (fun _ ↦ reg st2.data .rax) 0).WFRo :=
    (Env.wf_of (env := Env.ofMachine st2.data [(fb m, 744)] (fun _ ↦ reg st2.data .rax) 0)
      ⟨⟨fb_mapped h.rtp hk2, fb_noWrap h.rtp⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  refine walk_cases hp f703 hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) (hpc2.trans hh.2.2.2) (match_ofMachine ⟨rfl, trivial⟩
      ⟨hr2'.trans (rsp8 rfl).symm, rfl, trivial⟩ trivial trivial trivial) fun lf hlf st3 hh3 ↦ ?_
  have hk3 : KeptOff σ.own m.dmem st3.data.dmem := fun q ho hq ↦ hh3.1.kept_ro hwf q (hk2 q ho hq)
  have hr3 := (hh3.1.regs .rsp (.ptr 0 8) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact f703_rsp)).trans (rsp8 rfl)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact StopSite.stop_call_to (d' := 748) hp f743 hh3.2.2 (site8 h.rtp hr3 hk3) fun lf hlf ↦ by
      obtain rfl := List.mem_singleton.mp hlf
      exact ⟨_, rfl, fun _ h _ ↦ ⟨_, by decide +kernel, h⟩⟩
  · exact (StopSite.stop_call_to (d' := 708) hp f706 hh3.2.2 (site8 h.rtp hr3 hk3)
      (Stp := fun st ↦ st.pc = Kraken.label! dropInitLabel) fun lf hlf ↦ by
        obtain rfl := List.mem_singleton.mp hlf
        exact ⟨_, rfl, fun _ h _ ↦ h⟩).bind fun _ h ↦ stopAt_run hd h

end

end

#guard_axioms start_stops
#guard_axioms ids_stop
#guard_axioms create_fails
#guard_axioms refused_twice

end ProverAsm.Runtime.LibcWitness.Threads
