module

public import Bridge.ProverAsm.Statement.Runtime.ThreadRun
public import Elf.X64.Sym.WalkIn
public import Elf.X64.Sym.Cfg.AccRo
public import ProverX64V3Clmul.Runtime.Register

/-!
# `register` in a new thread's steps

`register_spec` runs `register` with plain steps. A pool worker's start needs the same run in the steps of its thread
(`ThreadStep`): each instruction within a read and a write set, the call of `__cxa_thread_atexit_impl` one step of its
contract. This is the pattern for the other functions of the start:

1. the walk, with the regions that are not the thread's own read-only (`entryRo`), checked by one Boolean
   (`leaves_ok`) that does not name the leaves;
2. `walk_thenR` with `ThreadStep.of_acc`: the walk's steps are the thread's;
3. the library call: `Eventually.step` by the disjunct of `ThreadStep` that is its contract.

HELD, for `Runtime/ThreadRun.lean`.
-/

namespace ProverX64V3Clmul.Runtime.Register

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime.Register
open ProverX64V3Clmul.Calib

public section

/-- An instruction within `Rd` and `Wr` is a step of the thread. -/
theorem _root_.ProverAsm.Runtime.ThreadStep.of_acc [Kraken.Labels] {exe : Executable} {rt : Runtime}
    {Pk : PthreadKeys} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} (s : MachineState)
    (P : MachineState → Prop) (h : step1Acc Rd Wr exe s P) : ThreadStep exe rt Pk tb Rd Wr s P :=
  .inl (.inl (.inl (step1Acc_iff.mp h)))

end

@[expose] public section

/-- `entryS` with the GOT slot read-only. -/
def entryRo : SState := { entryS with roRegions := [1] }

/-- The slot is null: the branch to the fallback. -/
def nullSlot : SBool × Bool := (.cmp .eq .W64 (.label "__cxa_thread_atexit_impl") (.lit 0), true)

/-- A leaf of the walk: the slot was null, or the tail call of `__cxa_thread_atexit_impl`, the frame popped, only the
frame written and the callee-saved registers kept. -/
def leafOk (lf : Leaf) : Bool :=
  (match lf.stop with | .out _ => true | _ => false) &&
    (lf.conds.contains nullSlot || (lf.stop == .out "__cxa_thread_atexit_impl" &&
      lf.S.reg .rsp == some (.ptr 0 56) && keeps entryRo lf.S &&
      lf.S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 56)))

end

public section

theorem leaves_ok : ((run code [] [] b0Offset entryRo).any fun lv ↦ lv.all leafOk) = true := by
  decide +kernel

variable [Host] {k : Nat}

/-- **`register` in a new thread's steps**: from its entry, for a stack of `S + 56` bytes within `Rd` and `Wr` and
`__cxa_thread_atexit_impl`'s GOT slot within `Rd`, the thread returns as `RegisterPost` says. The host's own
`__cxa_thread_atexit_impl` is not run: the call is one step of its contract. -/
theorem register_thread (hp : NativeRustcX64.Placed code k) {rt : Runtime} {Pk : PthreadKeys} {S : Nat}
    {tb : BitVec 64} {σ : RtState} (hB : rt.Takes S σ) {m : MachineData}
    (hpre : RegisterPre rt S σ m) {Rd Wr : BitVec 64 → Prop}
    (hstk : ∀ q, scratchRet m (S + 56) q → Rd q ∧ Wr q)
    (hslot : ∀ i < 8, Rd (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 i)) :
    Eventually (ThreadStep Host.exe rt Pk tb Rd Wr) (RetOf (RegisterPost rt S σ) m)
      ⟨m, Kraken.label! entryLabel⟩ := by
  obtain ⟨hrt, hdf, hgot, hnz⟩ := hpre
  rw [hp.label entry_at, entry_eq]
  have hst := hrt.1
  have hS := hst.1
  have hr := (rspOf m).isLt
  have hst56 : StackOk m 56 := Runtime.StackOk.mono hst (by omega)
  have hgl : ("__cxa_thread_atexit_impl" : Label) ∈ ["__cxa_thread_atexit_impl"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, -⟩ := hgot.1 _ hgl
  have hfnw := frame_noWrap hst56
  have hfb := stackBelow_toNat (m0 := m) (F := 56) hst56.1
  have hrS : (rspOf m - BitVec.ofNat 64 (S + 56)).toNat = (rspOf m).toNat - (S + 56) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold NoWrap at hgnw hfnw
  unfold Apart at hgs
  rw [hrS] at hgs
  let env0 : Env := { frameEnv m m 56 [(gotAddr "__cxa_thread_atexit_impl", 8)] with roRegions := [1] }
  have hwf0 : env0.WF := by
    refine Env.wf_of ⟨⟨hst56.2.2, hfnw⟩, ⟨hgot.mapped hgl, hgnw⟩, trivial⟩ ?_
    refine .cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    rw [List.mem_singleton] at he
    subst he
    show Apart (stackBelow m 56) (56 + 8) (gotAddr "__cxa_thread_atexit_impl") 8
    unfold Apart
    rw [hfb]
    omega
  have hm0 : Match env0 entryS m := by
    have hb := match_ofMachine_ro (m := m) (ro := [1])
      (regions := [(stackBelow m 56, 56 + 8), (gotAddr "__cxa_thread_atexit_impl", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [64, 8])
      (known := [(.rsp, .ptr 0 56)]) (labels := [(gotLabel "__cxa_thread_atexit_impl", 1)]) (bounds := [])
      (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m) 56 0).trans (BitVec.add_zero _)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    apply hb.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "__cxa_thread_atexit_impl")
    intro i hi
    change m.dmem.get? (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.label! "__cxa_thread_atexit_impl").toBitVec i)
    simpa only [Nat.zero_add] using hgot.byte hgl hi
  let env : Env := { env0 with roRegions := [1] }
  have hwf : env.WF := ⟨hwf0.noWrap, hwf0.mapped, hwf0.disjoint⟩
  have hm : Match env entryRo m := hm0.withRo (ro := [1])
  obtain ⟨lv, hw, hlv⟩ : ∃ lv, run code [] [] b0Offset entryRo = some lv ∧ lv.all leafOk = true := by
    have h := leaves_ok
    cases hw : run code [] [] b0Offset entryRo with
    | none => rw [hw] at h; cases h
    | some lv => rw [hw] at h; exact ⟨lv, rfl, h⟩
  rw [List.all_eq_true] at hlv
  -- The regions are within the thread's sets.
  have hfr : ∀ i < 64, scratchRet m (S + 56) (stackBelow m 56 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold scratchRet InRange stackBelow
    generalize rspOf m = r at *
    bv_omega
  have hregs : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      (r = 0 ∧ b = stackBelow m 56 ∧ n = 64) ∨ (r = 1 ∧ b = gotAddr "__cxa_thread_atexit_impl" ∧ n = 8) := by
    intro r b n hb
    rcases r with _ | _ | r
    · cases hb; exact .inl ⟨rfl, rfl, rfl⟩
    · cases hb; exact .inr ⟨rfl, rfl, rfl⟩
    · cases hb
  refine Eventually.thenR (ThreadStep.of_acc (Rd := Rd) (Wr := Wr))
    (run_reachesAcc hp hw hwf.toWFRo (fun lf hlf ↦ ?_) hm (fun r b n hb i hi ↦ ?_) fun r b n hb hro i hi ↦ ?_)
    fun st2 ⟨lf, hlf, hm2, hc, hstop⟩ ↦ ?_
  · have h := hlv lf hlf
    unfold leafOk at h
    revert h
    cases lf.stop <;> simp [Stop.RetOk]
  · rcases hregs r b n hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact (hstk _ (hfr i hi)).1
    · exact hslot i hi
  · rcases hregs r b n hb with ⟨-, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · exact (hstk _ (hfr i hi)).2
    · exact absurd (List.mem_singleton_self 1) hro
  -- The slot is not null, so the leaf is the tail call.
  have h := hlv lf hlf
  unfold leafOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨-, h | ⟨⟨⟨hst2, hrsp⟩, hkeep⟩, hmem⟩⟩ := h
  · exfalso
    have hc' := mem_of_allOf hc (List.contains_iff_mem.mp h)
    simp only [nullSlot, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hc'
    exact hnz (by simpa using hc')
  rw [beq_iff_eq] at hst2 hrsp
  rw [List.all_eq_true] at hmem
  rw [hst2] at hstop
  have hpc2 : st2.pc = Kraken.label! "__cxa_thread_atexit_impl" := hstop
  -- What the pushes wrote: the 56 bytes below RSP.
  have hso : SameOutside m.dmem st2.data.dmem (InRange (rspOf m - 56#64) 56) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    have h3 := hmem w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    obtain ⟨h3, h4⟩ := h3
    rw [h3] at hbs
    cases hbs
    change (stackBelow m 56).toNat + w.off ≤ q.toNat at h1
    change q.toNat < (stackBelow m 56).toNat + w.off + w.n at h2
    unfold InRange
    unfold stackBelow at h1 h2
    generalize rspOf m = r at *
    bv_omega
  have hsv : Saved m st2.data := hm.saved hm2 hwf rfl hkeep
  have hrsp2 : rspOf st2.data = rspOf m := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    exact (frame_rsp (m := m) 56 0).trans (BitVec.add_zero _)
  have hpre2 : RtPre rt S σ st2.data := RtPre.of_frame (j := 56) hrt hrsp2 hsv.2 hso
  have hret : retOf st2.data = retOf m := retOf_congr hrsp2 fun j hj ↦ hso _ fun h ↦ by
    unfold InRange at h
    bv_omega
  have hsub : ∀ q, scratchRet st2.data S q → scratchRet m (S + 56) q := fun q hq ↦ by
    unfold scratchRet at hq ⊢
    rw [hrsp2] at hq
    clear hso hpre2 hgs hfb hrS hret
    generalize rspOf m = r at *
    unfold InRange at hq ⊢
    bv_omega
  -- The library call, one step.
  refine .step _ (RetOf (RegisterPost rt S σ) m) (.inr (.inl (.inr (.inl ⟨S, σ, hB, hpc2, hpre2,
    (hm2.df.trans hm.df.symm).trans hdf, fun q hq ↦ hstk q (hsub q hq),
    fun st3 ⟨h1, h2, ⟨σ', hpost, hlive, hhk⟩, hdf3⟩ ↦ ⟨?_, ?_, ⟨σ', ?_, hlive, ?_⟩, hdf3⟩⟩)))) fun _ h ↦ .done _ h
  · rw [h1, hret]
  · rw [h2, hrsp2]
  · exact RtPost.of_frame hpost hsv (by omega) hrsp2 hso
  · exact (HoleKept.of_sameOutside hso fun q hq ↦ hst56.isSome_of_scratch le_rfl hq).trans hhk

end

end ProverX64V3Clmul.Runtime.Register
