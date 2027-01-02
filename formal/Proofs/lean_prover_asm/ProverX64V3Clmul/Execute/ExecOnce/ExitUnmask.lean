module

public import ProverX64V3Clmul.Runtime.FirstArrival
public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
import ProverAsm.Heavy

/-!
# What a host with masked code says of the first host (x86-64)

A theorem that is taken at the host with data at some addresses (`Host.mask`) names its ends there. Here are the ends of the two setups of the thread pool, back at the first host.

- **`placed_unmask`**: code with no data in it that is placed at the masked host is placed at the first one;
- **`poolInitEnd_unmask`**: an end of `POOL`'s setup is the same end at the first host: what leads to it is a run;
- **`topologyEnd_unmask`**: so is an end of `TOPOLOGY`'s setup, but for the ends that speak of an endless execution, `request` and `mounts`. At the masked host this execution may stand still at a masked address. So there is one more case, `RequestIn`: an execution of the first host from there comes to such an address
  before the request returns. The contracts of the files and of the processors' count do not exclude it: they say what holds if a request returns.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit

@[expose] public section

/-- **A request in `TOPOLOGY`'s setup that may come to the code `Bad`**: the machine is at a request to the system, or at the search of the mounts, and there is an execution from here that comes to an address in `Bad`, and before it there is no return of this call; or
this address is the call's return address, or `read`. -/
def RequestIn [Host] (Bad : Int64 → Prop) (st : MachineState) : Prop :=
  (st.pc = Kraken.label! Topo.findMountLabel ∨ ∃ l ∈ topoRequests, st.pc = Kraken.label! l) ∧ ∃ t : Nat → MachineState, Trace t ∧ t 0 = st ∧
    ∃ n, Bad (t n).pc ∧ ((∀ j, 0 < j → j < n → ¬ BackFrom st.data (t j)) ∨ (t n).pc = retOf st.data ∨ (t n).pc = Kraken.label! "read")

end

public section

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N]

/-- No directive is data. -/
@[expose] def noData (F : List Directive) : Bool := F.all fun
  | .byteArray _ => false
  | _ => true

/-- **Code with no data in it that is placed at a masked host is placed at the first one.** -/
theorem placed_unmask {F : List Directive} {k : Nat} (hF : noData F = true) (h : @Placed (H.mask N) F k) : Placed F k := by
  refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have h1 : (H.mask N).prog[k + i]? = some F[i] := List.isInfixAt_iff_getElem?.1 h.1 i hi
    rw [show (H.mask N).prog[k + i]? = _ from maskProg_getElem? (k + i)] at h1
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 h1
    unfold maskAt at e
    split at e
    · have hn := List.all_eq_true.1 hF F[i] (List.getElem_mem hi)
      rw [← e] at hn
      exact Bool.noConfusion (show false = true from hn)
    · rw [hd, e]
  · have h2 := h.2 j hj
    revert h2
    cases F[j] with
    | label l =>
      intro h2
      show Host.prog.findIdx? _ = _
      have h2 : (H.mask N).prog.findIdx? (· = .label l) = some (k + j) := h2
      rw [List.findIdx?_eq_some_iff_getElem] at h2 ⊢
      obtain ⟨hl, h3, h4⟩ := h2
      have hlen : (H.mask N).prog.length = Host.prog.length := maskProg_length
      have e : ∀ i (hi : i < Host.prog.length) (hi' : i < (H.mask N).prog.length), decide ((H.mask N).prog[i] = .label l) = decide (Host.prog[i] = .label l) := fun i hi hi' ↦ by
        have h5 : (H.mask N).prog[i] = maskAt N (Host.layout.size i) i Host.prog[i] := by
          have h6 : (H.mask N).prog[i]? = _ := maskProg_getElem? i
          rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.map_some] at h6
          exact Option.some.inj h6
        have h7 := mask_label (M := N) i _ l (List.getElem?_eq_getElem hi)
        rw [h5]
        exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, decide_eq_true_iff, ← Kraken.Directive.isLabel_iff, ← Kraken.Directive.isLabel_iff, h7])
      refine ⟨hlen ▸ hl, (e _ (hlen ▸ hl) hl).symm.trans h3, fun i hi ↦ ?_⟩
      exact fun h8 ↦ h4 i hi ((e i (Nat.lt_trans hi (hlen ▸ hl)) (Nat.lt_trans hi hl)).trans h8)
    | _ => exact fun _ ↦ trivial

omit H in
private theorem closure_noData : noData ProverX64V3Clmul.Pool.ParallelPoolClosure02.code = true := by decide +kernel

/-- **A possible run of the masked host is one of the first host.** -/
theorem runsBy_unmask {R : MachineState → Prop} {s s' : MachineState} (h : @RunsBy (H.mask N) (@Host.exe (H.mask N)) R s s') : RunsBy Host.exe R s s' := by
  induction h with
  | refl a => exact .refl a
  | step h1 h2 h3 _ ih =>
    obtain ⟨Q, hQ⟩ := h2
    rcases hQ with hL | ⟨hl, hQ⟩
    · exact .step h1 ⟨Q, .inl hL⟩ (fun Q' h' ↦ h3 Q' (.inl (h'.resolve_right fun h ↦ h.1 hL.1))) ih
    rcases step_mask_raw hQ with ⟨-, -, hs⟩ | hs
    · exact h3 (fun s ↦ RunsBy Host.exe R s _ → RunsBy Host.exe R _ _) (.inr ⟨hl, hs _ id⟩) ih
    · exact .step h1 ⟨Q, .inr ⟨hl, hs.2⟩⟩ (fun Q' h' ↦ h3 Q' (.inr ⟨hl, mask_step1 ⟨hs.1, (h'.resolve_left fun h ↦ hl h.1).2⟩⟩)) ih

/-- The handlers of a failed allocation are the same states. -/
theorem allocAbort_mask : @ProverX64V3Clmul.Runtime.AllocAbort (H.mask N) = @ProverX64V3Clmul.Runtime.AllocAbort H := by
  funext st
  unfold ProverX64V3Clmul.Runtime.AllocAbort
  rw [mask_inst]
  rfl

theorem reaches_unmask {s s' : MachineState} (h : @Reaches (H.mask N) s s') : Reaches s s' := by
  induction h with
  | refl a => exact .refl a
  | step h2 h3 _ ih =>
    obtain ⟨Q, hQ⟩ := h2
    rcases hQ with hL | ⟨hl, hQ⟩
    · exact .step ⟨Q, .inl hL⟩ (fun Q' h' ↦ h3 Q' (.inl (h'.resolve_right fun h ↦ h.1 hL.1))) ih
    rcases step_mask_raw hQ with ⟨-, -, hs⟩ | hs
    · exact h3 (fun s ↦ Reaches s _ → Reaches _ _) (.inr ⟨hl, hs _ id⟩) ih
    · exact .step ⟨Q, .inr ⟨hl, hs.2⟩⟩ (fun Q' h' ↦ h3 Q' (.inr ⟨hl, mask_step1 ⟨hs.1, (h'.resolve_left fun h ↦ hl h.1).2⟩⟩)) ih

theorem callsAt_unmask {s c : MachineState} {l : Label} {e : Int64} (h : @CallsAt (H.mask N) s l e c) : CallsAt s l e c := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [mask_inst] at h2
  exact ⟨reaches_unmask h1, h2, h3⟩

private theorem answered_unmask {s s' : MachineState} {l : Label} {e : Int64} {C : BitVec 32 → Prop} (h : @Answered (H.mask N) s l e C s') : Answered s l e C s' := by
  obtain ⟨c, r, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨c, r, callsAt_unmask h1, reaches_unmask h2, h3, h4, h5, reaches_unmask h6⟩

private theorem dtorNoMemory_unmask {m : MachineData} {s : MachineState} (h : @DtorNoMemory (H.mask N) m s) : DtorNoMemory m s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold LibAbort at h1
  rw [mask_inst] at h1 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **The named ends of `POOL`'s setup at the masked host are named ends at the first one.** -/
theorem poolInitEnd_unmask {s s' : MachineState} (h : @PoolInitEnd (H.mask N) s s') : PoolInitEnd s s' := by
  cases h with
  | alloc h => rw [mask_inst] at h; exact .alloc h
  | thread code h =>
    simp only [mask_addrOf] at h
    exact .thread (placed_unmask closure_noData code) (h.imp (.imp_right answered_unmask) (.imp_right answered_unmask))
  | attr code h =>
    simp only [mask_addrOf] at h
    exact .attr (placed_unmask closure_noData code) (h.imp (.imp_right answered_unmask) (.imp (.imp_right answered_unmask) (.imp_right answered_unmask)))
  | ids code h1 h2 h3 =>
    rw [mask_inst] at h1 h3
    rw [mask_addrOf] at h2
    exact .ids (placed_unmask closure_noData code) h1 h2 h3
  | start code h1 h2 =>
    rw [mask_addrOf] at h1
    rw [mask_inst] at h2
    exact .start (placed_unmask closure_noData code) (callsAt_unmask h1) h2
  | dtor call entry handle at_ =>
    rw [mask_inst] at entry handle
    exact .dtor (reaches_unmask call) entry handle (dtorNoMemory_unmask at_)
  | capacity h1 h2 h3 =>
    rw [mask_inst] at h1 h3
    exact .capacity h1 h2 h3

/-- A run by steps that are not at masked code is a run. -/
theorem eventually_of_off {M : Nat → Prop} {P : MachineState → Prop} {s : MachineState} (h : Eventually (stepOff M) P s) : Eventually (step1 Host.exe) P s := by
  induction h with
  | done s h => exact .done s h
  | step s mid hs _ ih => exact .step s mid (fun hb ↦ (hs hb).imp id fun h ↦ ⟨h.1, h.2.2⟩) ih

private theorem errnoFrom_unmask {m : MachineData} {e : BitVec 64} (h : @ErrnoFrom (H.mask N) m e) : ErrnoFrom m e := by
  unfold ErrnoFrom at h
  rw [mask_inst] at h
  exact eventually_of_off (eventually_unmask h)

/-- A label of the masked program is one of the program. -/
theorem label_unmask {N : Nat → Prop} [DecidablePred N] {k : Nat} {l : Label} (h : (Host.mask (H := H) N).prog[k]? = some (.label l)) : Host.prog[k]? = some (.label l) := by
  rw [show (H.mask N).prog[k]? = _ from maskProg_getElem? k] at h
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 h
  have h1 := mask_label (M := N) k d l hd
  rw [e, show (Kraken.Directive.label l).isLabel l = true from Kraken.Directive.isLabel_iff.2 rfl] at h1
  rw [hd, Kraken.Directive.isLabel_iff.1 h1.symm]

/-- **An end of `TOPOLOGY`'s setup at the host with data at `Bad`** is one at the first host, or an execution from there may come to `Bad`. -/
theorem topologyEnd_unmask {Bad : Int64 → Prop} (hL : ∀ a, Bad a → ¬ Host.library.entry a) (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) {Stp Stp' : MachineState → Prop} (hS : ∀ st, Stp st → Stp' st) {st : MachineState} (h : @TopologyInitEnd (H.mask (AtBad Bad)) Stp st) :
    TopologyInitEnd Stp' st ∨ RequestIn Bad st := by
  have addr : ∀ n, @Host.addrOf (H.mask (AtBad Bad)) n = Host.addrOf n := fun n ↦ mask_addrOf n
  cases h with
  | stop h => exact .inl (.stop (hS _ h))
  | request h =>
    obtain ⟨l, hl, hpc, hk, t, ht, h0, h⟩ := h
    rw [mask_inst] at hpc
    rcases Trace.of_exit hL hlv ht with ⟨-, ht'⟩ | ⟨n, u, hn, -, hu, e, hs⟩
    · exact .inl (.request ⟨l, hl, hpc, hk, t, ht', h0, h.imp_right fun ⟨e, he, h⟩ ↦ ⟨e, errnoFrom_unmask he, h⟩⟩)
    · refine .inr ⟨.inr ⟨l, hl, hpc⟩, u, hu, (e 0 (Nat.zero_le _)).trans h0, n, by rw [e n (Nat.le_refl _)]; exact hn, ?_⟩
      rcases h with h | ⟨_, _, h⟩
      · exact .inl fun j h1 h2 hb ↦ h j h1 (e j (Nat.le_of_lt h2) ▸ hb)
      · obtain ⟨j, hj, hb, _⟩ := h n
        rw [hs j hj, ← e n (Nat.le_refl _)] at hb
        exact .inr (.inl hb.1)
  | @mounts h k code t ht h0 hr =>
    rw [mask_inst] at h hr
    have code : Host.prog[k]? = some (.label Topo.findMountLabel) := label_unmask code
    simp only [addr] at hr
    rcases Trace.of_exit hL hlv ht with ⟨-, ht'⟩ | ⟨n, u, hn, -, hu, e, hs⟩
    · exact .inl (.mounts h code t ht' h0 hr)
    · obtain ⟨j, hj, hb, -⟩ := hr n
      rw [hs j hj, ← e n (Nat.le_refl _)] at hb
      exact .inr ⟨.inl h, u, hu, (e 0 (Nat.zero_le _)).trans h0, n, by rw [e n (Nat.le_refl _)]; exact hn, .inr (.inr hb)⟩
  | mount h hn =>
    rw [mask_inst] at h
    exact .inl (.mount h hn)

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolInitEnd_unmask
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.topologyEnd_unmask
