module

public import ProverX64V3Clmul.Runtime.FirstOutLibrary
public import ProverX64V3Clmul.Runtime.OwnEndMask
public import ProverX64V3Clmul.Runtime.FirstArrival
public import ProverAsm.Runtime.X64.EnvLookup.Env
public import ProverAsm.Runtime.X64.Hrk.Bounds
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# The runtime of Prove at the host that stands still (x86-64)

`standHost` (`FirstOut.lean`) is the host at which a theorem is taken for the first arrival outside the dispatches. `FirstOutLibrary.lean` has the C library, `drain` and the setup of `POOL` there. Here is what a whole call of Prove takes more:

- **`standHost_contracts`**, **`standHost_df`**: the runtime's contracts (`RuntimeContracts`, `LibDf`);
- **`standHost_setups`**: the two setups with the ends of the calls that the execution `r` of the first host makes (`TopoOwn`, `PoolOwn`);
- **`standHost_random`**: the functions that give random bytes, on the execution that stands still: each call returns;
- `standHost_profile`: `getenv` of `DBG_PROF`.

**`PassesProve`** has the premises, all at the host with data at the addresses `A`: these parts pass no address of `A`. No dispatch of the pool is in them.

`TOPOLOGY`'s setup has ends that speak of an endless execution: a request that gets no answer, and a file that never ends. `TopoEndOff` is such an end whose execution never comes to `A`. So it is an end at each of the three hosts.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.Topo (TopologyInitDfIn findMountLabel)
open ProverX64V3Clmul.Execute.ExecOnce (eventually_of_off label_unmask)

@[expose] public section

/-- **An end of `TOPOLOGY`'s setup, where no code is at the addresses `A`.** It is an end of `TopologyInitEnd`; where that speaks of an endless execution, this one never comes to an address of `A`. -/
inductive TopoEndOff [H : Host] (A : Int64 → Prop) (st : MachineState) : Prop
  | stop (at_ : AtStop st)
  | request {l : Label} (mem : l ∈ topoRequests) (at_ : st.pc = Kraken.label! l) (number : l = "syscall" → reg st.data .rdi = 318#64 ∨ reg st.data .rdi = 332#64) (t : Nat → MachineState) (run : @Trace (H.mask (AtBad A)) t) (off : ∀ n, ¬ A (t n).pc) (start : t 0 = st)
      (no : (∀ j, 0 < j → ¬ BackFrom st.data (t j)) ∨ ∃ e, @ErrnoFrom (H.mask (AtBad A)) st.data e ∧ ∀ N, ∃ j, N ≤ j ∧ BackFrom st.data (t j) ∧ Hrk.Asks e l (t j).data)
  | mounts (at_ : st.pc = Kraken.label! findMountLabel) {k : Nat} (code : Host.prog[k]? = some (.label findMountLabel)) (t : Nat → MachineState) (run : @Trace (H.mask (AtBad A)) t) (off : ∀ n, ¬ A (t n).pc) (start : t 0 = st)
      (reads : ∀ N, ∃ j, N ≤ j ∧ (t j).pc = Kraken.label! "read" ∧ retOf (t j).data = Host.addrOf (k + 155) ∧ rspOf (t j).data + 656#64 = rspOf st.data)
  | mount (at_ : st.pc = Kraken.label! Topo.PathFwd.startsWithLabel)
      (noName : ∀ i < (reg st.data .rcx).toNat, ∃ c, st.data.dmem.get? (reg st.data .rdx + BitVec.ofNat 64 i) = some c ∧ (c = 47 ∨ c = 46))

/-- **What a call of Prove runs beside its own code and the pool's dispatches passes no address of `A`**: the contracts hold also at the host with data at `A`.

- `stub`, `pool`: the linkage table's entry of `__tls_get_addr`, and the setup of `POOL` (`PassesNot`);
- `topology`: the setup of `TOPOLOGY`;
- `profile`: `DBG_PROF` is not set, and `getenv` does not pass `A`;
- `random`: a call of the five functions for random bytes, which the execution `r` makes, returns as its contract says and passes no address of `A` before; or it does not return, and `r` is never at `A` from there on.

No dispatch to the pool is in these parts. -/
structure PassesProve [H : Host] (A : Int64 → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) (r : Nat → MachineState) (e : BitVec 64) (V : Hrk.Seen) : Prop extends PassesNot A rt tb off where
  topology : @TopologyInitDfIn (H.mask (AtBad A)) (TopoEndOff A) rt rt.budget tb
  profile : @GetenvDbgProfSpec (H.mask (AtBad A)) rt rt.budget
  random : @Hrk.HrkCallsWith (H.mask (AtBad A)) rt (CallOff A r) (fun _ _ _ _ ↦ True) rt.budget e V

end

public section

section
variable {H : Host} {A : Int64 → Prop} {st : MachineState}

/-- **It is an end at the first host.** -/
theorem TopoEndOff.here (h : @TopoEndOff H A st) : @TopologyInitEnd H AtStop st := by
  cases h with
  | stop h => exact .stop h
  | request mem at_ number t run off start no =>
    refine .request ⟨_, mem, at_, number, t, run.unshut off, start, no.imp_right fun ⟨e, h1, h2⟩ ↦ ⟨e, ?_, h2⟩⟩
    unfold ErrnoFrom at h1
    rw [mask_inst] at h1
    exact eventually_of_off (eventually_unmask h1)
  | mounts at_ code t run off start reads => exact .mounts at_ code t (run.unshut off) start reads
  | mount at_ noName => exact .mount at_ noName

variable {B : Int64 → Prop} {D : Int64} {r : Nat → MachineState} {p l : Nat}

/-- An execution of the host with data at the changed addresses that is never there is one of the host that stands still. -/
private theorem trace_stand {t : Nat → MachineState} (h : @Trace (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) t) (off : ∀ n, ¬ (B (t n).pc ∨ (t n).pc = D)) : @Trace (standHost H B D r p l) t := fun n ↦ by
  have e : ∀ Q, @Host.step (standHost H B D r p l) (t n) Q ↔ @Host.step (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) (t n) Q := fun Q ↦
    (standHost_step (H := H) (fun h ↦ off n (.inl h)) fun h ↦ off n (.inr h)).trans (step_shut (H := H) (Bad := fun a ↦ B a ∨ a = D) (off n)).symm
  exact (h n).imp (fun ⟨⟨Q, h1⟩, h2⟩ ↦ ⟨⟨Q, (e Q).2 h1⟩, fun Q hQ ↦ h2 Q ((e Q).1 hQ)⟩) fun ⟨h1, h2⟩ ↦ ⟨fun ⟨Q, h3⟩ ↦ h1 ⟨Q, (e Q).1 h3⟩, h2⟩

/-- **It is an end at the host that stands still.** -/
theorem TopoEndOff.stand (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (h : @TopoEndOff H (fun a ↦ B a ∨ a = D) st) : @TopologyInitEnd (standHost H B D r p l) (@AtStop (@instLabelsOfHost (standHost H B D r p l))) st := by
  have el : @instLabelsOfHost (standHost H B D r p l) = @instLabelsOfHost H := standHost_labels
  cases h with
  | stop h => exact @TopologyInitEnd.stop (standHost H B D r p l) _ _ (by rw [el]; exact h)
  | request mem at_ number t run off start no =>
    refine @TopologyInitEnd.request (standHost H B D r p l) _ _ ⟨_, mem, by rw [el]; exact at_, number, t, trace_stand run off, start, no.imp_right fun ⟨e, h1, h2⟩ ↦ ⟨e, ?_, h2⟩⟩
    unfold ErrnoFrom at h1 ⊢
    rw [mask_inst] at h1
    rw [el]
    exact run_standHost hB hD h1
  | @mounts at_ k code t run off start reads =>
    refine @TopologyInitEnd.mounts (standHost H B D r p l) _ _ (by rw [el]; exact at_) k ?_ t (trace_stand run off) start fun N ↦ ?_
    · show (H.mask (@AtBad H fun a ↦ B a ∨ a = D)).prog[k]? = _
      rw [show (H.mask (@AtBad H fun a ↦ B a ∨ a = D)).prog[k]? = _ from maskProg_getElem? k, code]
      have hz : Host.layout.size k = 0 := by simp [Kraken.Layout.size, code]
      unfold maskAt
      rw [Option.map_some, ite_eq_right fun h ↦ absurd h.2 (by rw [hz]; exact Nat.lt_irrefl 0)]
    · rw [el, standHost_addrOf]
      exact reads N
  | mount at_ noName => exact @TopologyInitEnd.mount (standHost H B D r p l) _ _ (by rw [el]; exact at_) noName

variable {rt : Runtime} {tb : BitVec 64} {off : Nat} {e : BitVec 64} {V : Hrk.Seen}

/-- `TOPOLOGY`'s setup at the host that stands still, with the ends `E`. -/
private theorem topology_stand {S : Nat} {E E' : MachineState → Prop} (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (hE : ∀ st, E st → E' st) (h : @TopologyInitDfIn (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) E rt S tb) : @TopologyInitDfIn (standHost H B D r p l) E' rt S tb := by
  unfold TopologyInitDfIn ProverAsm.Runtime.SpecOr at h ⊢
  rw [mask_inst] at h
  rw [standHost_labels]
  exact fun σ m hm ↦ eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_right (hE _)) (run_standHost hB hD (h σ m hm))

/-- **`bcmp` and the two setups return there with the direction flag clear.** -/
theorem standHost_df (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (L : @LibraryAnswers H rt rt.budget tb) (P : @PassesProve H (fun a ↦ B a ∨ a = D) rt tb off r e V) : @LibDf (standHost H B D r p l) rt rt.budget tb off :=
  @LibDf.mk (standHost H B D r p l) _ _ _ _ (@LibraryAnswers.contracts (standHost H B D r p l) _ _ _ (standHost_answers hB hD L) (standHost_stub hB hD P.stub)).2 (topology_stand hB hD (fun _ h ↦ TopoEndOff.stand hB hD h) P.topology) (standHost_pool hB hD L.record.entry P.pool)

/-- **The runtime's contracts there**, if `r` is inside no dispatch at `l`. `hO`: `Once::call` is placed there. -/
theorem standHost_contracts {Sw kO : Nat} {cell : BitVec 64} (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry (@Kraken.label! (@instLabelsOfHost H) drainLabel)) (hBD : ¬ B (@Kraken.label! (@instLabelsOfHost H) drainLabel)) (C : @RuntimeContracts H rt rt.budget Sw tb cell off)
    (hw : rt.budget ≤ Sw) (L : @LibraryAnswers H rt rt.budget tb) (P : @PassesProve H (fun a ↦ B a ∨ a = @Kraken.label! (@instLabelsOfHost H) drainLabel) rt tb off r e V) (hn : ¬ @InDispatch H rt rt.budget Sw cell off r p l)
    (hO : @NativeRustcX64.Placed (standHost H B (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) ProverX64V3Clmul.Isa.OnceCall.code kO) : @RuntimeContracts (standHost H B (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) rt rt.budget Sw tb cell off := by
  have F := standHost_df (p := p) (l := l) hB hD L P
  have A := (@LibraryAnswers.contracts (standHost H B (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) _ _ _ (standHost_answers hB hD L) (standHost_stub hB hD P.stub)).1
  obtain ⟨⟨f1, f2, -⟩, hdr, -⟩ := C
  have drain : ∀ S', rt.budget ≤ S' → S' ≤ Sw → @DrainSpec (standHost H B (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) rt S' cell off := fun S' h1 h2 ↦
    standHost_drain_of L h1 h2 (hdr S' h1 h2) hB hD hBD hn
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := A
  have el : @instLabelsOfHost (standHost H B (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) = @instLabelsOfHost H := standHost_labels
  let _ := standHost H B (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l
  have once : ∀ S', OnceCallSpec rt S' := fun _ ↦ ProverAsm.Runtime.OnceWalk.onceCall_spec hO
  refine ⟨⟨by rw [el]; exact f1, by rw [el]; exact f2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, F.topology.init.spec fun _ h ↦ h, ?_, drain _ (Nat.le_refl _) hw, once _⟩, drain, once⟩
  exact poolInitSpec_iff.2 fun σ T m hm ↦ (F.pool σ T m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

omit H in
/-- What the setup of `TOPOLOGY` asks beside its call speaks of labels and of memory. -/
theorem setupIn_labels {H H' : Host} (e : @instLabelsOfHost H' = @instLabelsOfHost H) {S : Nat} {σ : RtState} {m : MachineData} : @TopoSetupIn H' S σ tb m ↔ @TopoSetupIn H S σ tb m := by
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
    rw [e] at a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact @TopoSetupIn.mk H _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
    rw [← e] at a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact @TopoSetupIn.mk H' _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11

/-- **The two setups there end only in calls that `r` makes**, or off `r`, for the whole future of `r` at the first host. -/
theorem standHost_setups (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (hr : @Trace H r) (hb : (r 0).data.fsBase = H.tp) (F : @LibDf H rt rt.budget tb off) (P : @PassesProve H (fun a ↦ B a ∨ a = D) rt tb off r e V) :
    @SetupsEnd (standHost H B D r p l) (OrOff (@TopoOwn H r rt tb) r) (OrOff (@PoolOwn H r rt tb off) r) rt tb off := by
  have el : @instLabelsOfHost (standHost H B D r p l) = @instLabelsOfHost H := standHost_labels
  refine @SetupsEnd.mk (standHost H B D r p l) _ _ _ _ _ ?_ ?_
  · intro S Rd hS hRd _ _ σ m hm
    have hI := (setupIn_labels el).1 (hRd σ m hm)
    replace hm : @TopoInitPre H rt S Rd σ m := by unfold TopoInitPre at hm ⊢; rw [el] at hm; exact hm
    dsimp only [TopoInitPost]
    rw [el]
    let P' := fun (g : { S : Nat // rt.budget ≤ S } × RtState) ↦ TopoInitPre rt g.1.1 (fun σ m ↦ @TopoSetupIn H g.1.1 σ tb m) g.2
    let Q' := fun (g : { S : Nat // rt.budget ≤ S } × RtState) m m' ↦ (∃ σ' T, TopoInitPost rt g.1.1 (InStatics (topoStatics tb)) g.2 m m' σ' T) ∧ m'.df = false
    have hM : ∀ (g : { S : Nat // rt.budget ≤ S } × RtState) m, P' g m → Eventually (@step1 (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) (@Host.exe (H.mask (@AtBad H fun a ↦ B a ∨ a = D))))
        (fun st ↦ Returned (Q' g) m st ∨ @TopologyInitEnd H AtStop st) ⟨m, Kraken.label! topologyInitLabel⟩ := fun g m hm ↦ by
      have h := @topoSetupStops_df (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) _ _ _ _ (@TopologyInitDfIn.up (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) _ _ _ _ _ P.topology g.1.2) g.2 m (by
        unfold TopoInitPre
        rw [mask_inst]
        exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, (setupIn_labels mask_inst).2 hm.2.2.2.2.2.2.2⟩)
      dsimp only [TopoInitPost] at h
      rw [mask_inst] at h
      exact eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_right TopoEndOff.here) h
    have hR : ∀ g, CallOrEnd (fun _ ↦ @TopologyInitEnd H AtStop) (Kraken.label! topologyInitLabel) (P' g) (Q' g) := fun g ↦ TopoInitIn.of_df (F.topology.up g.1.2) (fun _ _ h ↦ h) (fun _ h ↦ h) g.2
    exact run_standHost hB hD (callOrStop_own_mask (E := fun _ ↦ @TopologyInitEnd H AtStop) hM (fun p g h1 h2 ↦ noReturn_of hr hb hR h1 h2) (⟨S, hS⟩, σ) m ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hI⟩)
  · intro S hS _ _
    have h := poolInit_own_mask hr hb F hS fun _ hS ↦ @PoolInitEnds.up (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) _ _ _ _ _ P.pool hS
    unfold PoolInitIn CallOrStop at h ⊢
    rw [mask_inst] at h
    rw [el]
    exact fun σ T m hm ↦ run_standHost hB hD (h σ T m hm)

/-- **`getenv` of `DBG_PROF` there.** -/
theorem standHost_profile (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (P : @PassesProve H (fun a ↦ B a ∨ a = D) rt tb off r e V) : @GetenvDbgProfSpec (standHost H B D r p l) rt rt.budget := by
  have h := P.profile
  unfold GetenvDbgProfSpec Spec at h ⊢
  rw [mask_inst] at h
  rw [standHost_labels]
  exact fun σ m hm ↦ run_standHost hB hD (h σ m hm)

/-- **The functions for random bytes, on the execution that stands still from its place `n` on, at an address of `B`**: each call returns as its contract says. -/
theorem standHost_random (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (P : @PassesProve H (fun a ↦ B a ∨ a = D) rt tb off r e V) {n : Nat} (hn : B (r n).pc) :
    @Hrk.HrkCallsWith (standHost H B D r p l) rt (fun st P ↦ ∀ i, r (min i n) = st → ∃ j, i < j ∧ P (r (min j n))) (fun _ _ _ _ ↦ True) rt.budget e V := by
  have el : @instLabelsOfHost (standHost H B D r p l) = @instLabelsOfHost H := standHost_labels
  obtain ⟨R0, R1, R2, R3, R4⟩ := P.random
  unfold Hrk.ErrnoLocationSpec Spec at R0
  unfold Hrk.CallSpec at R1 R2 R3 R4
  rw [mask_inst] at R0 R1 R2 R3 R4
  refine @Hrk.HrkCallsWith.mk (standHost H B D r p l) _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · unfold Hrk.ErrnoLocationSpec Spec
    rw [el]
    exact fun σ m hm ↦ run_standHost hB hD (R0 σ m hm)
  all_goals
    unfold Hrk.CallSpec
    rw [el]
  · exact fun σ m hm ↦ (R1 σ m hm).frozen (.inl hn)
  · exact fun σ m hm ↦ (R2 σ m hm).frozen (.inl hn)
  · exact fun σ m hm ↦ (R3 σ m hm).frozen (.inl hn)
  · exact fun σ m hm ↦ (R4 σ m hm).frozen (.inl hn)

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.standHost_contracts
#guard_axioms ProverX64V3Clmul.DispKit.standHost_setups
#guard_axioms ProverX64V3Clmul.DispKit.standHost_random
