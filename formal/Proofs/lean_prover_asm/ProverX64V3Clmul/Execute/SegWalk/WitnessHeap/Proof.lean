module

public import ProverX64V3Clmul.Execute.SegWalk.BitsRoom
public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.HeapBase
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.PopCuts
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.LoopWalks
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): the contract proved

`to_chk`: from the entry (`entry_at`), the entry walk's two leaves: `a ≥ MAX_CELLS` (`oom_err`),
else `heap_base`'s call (`hb_at`, `hb_call`) and its return (`hb_ret`: its fault to the error exit
9580); at `hbOk` the run's test: `hb + lo + len > MAX_CELLS` (`run_err`), else the pop's `chk`
(`chk_at`). `spec`: then `WitnessStack.pop_run` over `WitnessHeap`'s pop and values' loop: the next hint, or
the pop failing at its `ExecError::new`'s return, which is the error exit 9849 itself (`err_at`).
The callees' contracts are hypotheses, as for `WitnessStack.spec`, and `heap_base`'s
(`HeapBaseE ρ`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run heapBaseS popStream)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH)
open WitnessStack (GhP WOn PC)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {ptr lo len : Nat}

/-- **The pop's fault's error exit 9849**: `ExecError::new` of the fault returns at the exit
itself, the error stored. -/
theorem err_at (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) {s1 : SegMem GPow}
    {tag b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH popAt.errP (PErr c s1 tag (GhP c r sp b len)) g st) :
    st.pc = Host.addrOf (k + 9849) ∧
      ErrOut c (fw c) WitnessStack.kept s1 (ErrStored c tag) st.data := by
  obtain ⟨hg, hdf, -, hbody⟩ := hA.p
  obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := popAt.errP) (d := st.data) H rfl
    (Or.inr ⟨rfl, hsid⟩) rfl hg.toGhR
  exact ⟨hA.pc, ErrOut.of_body (exit_endG H.toHFrame hA h0 rfl
    (fun x hx ↦ by simp only [WitnessStack.kept, List.mem_singleton] at hx; subst hx; rfl) hdf hd)
    hbody⟩

/-- **The destination's run is within `MAX_CELLS`**: the pointer's cell, `heap_base`'s exponent, and the run from it. -/
def RunFits (c : HCtx) (ptr lo len : Nat) : Prop :=
  c.fp + ptr < maxCells ∧ ∃ hb s1, heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) ∧ hb + lo + len ≤ maxCells

/-- **To the pop**: from the entry, any `R` that each stop, each error exit before the pop (the run does not fit) and the pop's `chk` give. -/
theorem to_chk (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S) (hcs : CacheSound c.s) (hHB : HeapBaseE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q ptr lo len)
    {R : MachineState → Prop} (hOut : ¬ RunFits c ptr lo len → ∀ st, SpecPost ρ k c r sp es ptr lo len st → R st) (hStop : ∀ st, ρ.Stp st → R st)
    (hPop : ∀ g st hb s1, len < 2 ^ 32 → c.fp + ptr < maxCells → heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1) →
      At2 k c.m0 8 (Out c) NoH popCode.chk (PC c r sp (hb + lo) len s1) g st → Eventually ρ.tr R st) :
    Eventually ρ.tr R ⟨c.m0, Host.addrOf (k + 582)⟩ := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (ptr := ptr) (lo := lo) (len := len) H.toHandlerPre
  obtain ⟨hfp, hpt, hlo, hl⟩ := nums H hh
  refine hp.walk hA (hp.cut3 hg.1.toGhR rfl rfl _) wEntry ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl1 ↦ ?_, fun st1 hl1 ↦ ?_, trivial⟩
  · -- `a < MAX_CELLS`: `heap_base`
    obtain ⟨hm, hc, hpc⟩ := hl1
    have hcell : c.fp + ptr < maxCells := by
      have h0 : cellC.eval (entry.envAt k (gE c r sp ptr lo len) c.m0) = true := hc.1
      rw [cellC_eval hg.1.fp hg.1.bs hfp hpt] at h0
      exact of_decide_eq_true h0
    have hA1 := hb_at H hh hm hpc hc.1
    refine hp.walk hA1 (hp.cut3 hA1.p.1.1.toGhR rfl rfl _) wHbCall ⟨rfl, trivial⟩ ⟨fun st2 hl2 ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl2
    refine (hb_call hp hcs hHB H hA1 hm2 hpc2).bindR fun st3 h3 ↦ ?_
    rcases h3 with hA3 | h3
    swap
    · exact .done _ (hStop _ h3)
    refine (hb_ret hp hE H hA3).bindR fun st4 h4 ↦ ?_
    rcases h4 with ⟨g4, hA4⟩ | ⟨hpc4, he, s', tag, hrows, htag, hout⟩ | h4
    · -- `heap_base`'s `Ok`: the run's test
      refine hp.walk hA4 (hp.cut3 hA4.p.1.1.toGhR rfl rfl _) wHbOk ⟨trivial, rfl, trivial⟩
        ⟨fun st5 hl5 ↦ ?_, fun st5 hl5 ↦ ?_, trivial⟩
      · obtain ⟨hm5, hc5, hpc5⟩ := hl5
        obtain ⟨hb, s1, hhb, hA5⟩ := chk_at hlo hl hA4 hm5 hpc5 hc5.1
        exact hPop _ _ hb s1 hl hcell hhb hA5
      · obtain ⟨hm5, hc5, hpc5⟩ := hl5
        exact (run_err hp hE H hlo hl hA4 hm5 hpc5 hc5.1).monoR fun _ h ↦
          h.elim (fun ⟨h1, hb, s1, hhb, hgt, h2⟩ ↦ hOut (fun ⟨_, _, _, he, hle⟩ ↦ by rw [hhb] at he; cases he; omega) _
            (.inr (.inr (.inr (.inr (.inl ⟨h1, hcell, hb, s1, hhb, hgt, h2⟩)))))) (hStop _)
    · exact .done _ (hOut (fun ⟨_, _, _, he', _⟩ ↦ by obtain ⟨e, he⟩ := he; rw [he] at he'; cases he') _
        (.inr (.inr (.inr (.inl ⟨hpc4, hcell, he, s', tag, hrows, htag, hout⟩)))))
    · exact .done _ (hStop _ h4)
  · -- `a ≥ MAX_CELLS`
    obtain ⟨hm, hc, hpc⟩ := hl1
    have h0 : cellC.eval (entry.envAt k (gE c r sp ptr lo len) c.m0) = false := hc.1
    rw [cellC_eval hg.1.fp hg.1.bs hfp hpt] at h0
    have hge : maxCells ≤ c.fp + ptr := by
      have := of_decide_eq_false h0
      omega
    exact (oom_err hp hE H hh hm hpc).monoR fun _ h ↦
      h.elim (fun h ↦ hOut (fun ⟨h, _⟩ ↦ by omega) _ (.inr (.inr (.inl ⟨h.1, hge, h.2⟩)))) (hStop _)

/-- **From the pop's end to the contract's ends**: a failed pop is at the error exit 9849. -/
theorem end_of_pop (H : WitnessPre c rd r sp es) {hb : Nat} {s1 : SegMem GPow} (hcell : c.fp + ptr < maxCells)
    (hhb : heapBaseS (M := SegMem GPow) (c.fp + ptr) c.s = .ok (hb, s1)) {st : MachineState}
    (h : WitnessStack.PopEnd ρ k c r sp es (hb + lo) len s1 popCode (fw c) st) : SpecPost ρ k c r sp es ptr lo len st := by
  rcases h with ⟨hpc6, hrun, vs, st0, hmod, hN⟩ | ⟨hsid, hrun, f, hmod, g', hA6⟩ | h6
  · exact .inl ⟨hpc6, hcell, hb, s1, hhb, hrun, vs, st0, hmod, hN⟩
  · obtain ⟨hpc6, hO6⟩ := err_at H hsid hA6
    exact .inr (.inl ⟨hpc6, hcell, hb, s1, hhb, hrun, f, hmod, hO6⟩)
  · exact .inr (.inr (.inr (.inr (.inr h6))))

/-- **`WitnessHeap`'s contract** (`Spec`), its code placed at `k`. -/
theorem spec (hp : WOn ρ k c rd sp) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S) (hcs : CacheSound c.s) (hHB : HeapBaseE ρ c.rt c.S)
    (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S)
    (hpop : PopE ρ) (hps : Pop.popFrame + 8 ≤ c.S) (hfail : PopFailE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) (hh : HintAt c.m0.dmem c.q ptr lo len) :
    Spec ρ k c r sp es ptr lo len := by
  exact to_chk hp hE hcs hHB H hh (fun _ _ h ↦ h) (fun _ h ↦ .inr (.inr (.inr (.inr (.inr h))))) fun _ _ hb s1 hl hcell hhb hA5 ↦
    (WitnessStack.pop_run hp hE hO hG hSp hpop hps hfail H hsid popCode loopCode rfl
      (ObsKit.heapBase_ranges hhb) (hroom.uses (n := 1) (r := 1) (j := 0) (heapBase_uses hhb)) hl (F := fw c) (fun _ h ↦ .inl h)
      (fun _ _ _ hsid hg h hp ↦ dirty_fw H rfl (Or.inr ⟨rfl, hsid⟩) rfl hg h hp) hA5).monoR fun _ h6 ↦ end_of_pop H hcell hhb h6

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
