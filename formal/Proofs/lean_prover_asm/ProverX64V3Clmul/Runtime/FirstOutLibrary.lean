module

public import ProverX64V3Clmul.Runtime.FirstOut
public import ProverX64V3Clmul.Runtime.LibraryAnswers
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The library and the pool at the host that stands still (x86-64)

`standHost` (`FirstOut.lean`) is the host at which a theorem is taken for the first arrival outside the dispatches. Here are the contracts there:

- **`standHost_answers`**: the C library's, from its answers (`LibraryAnswers`), with no further premise;
- **`standHost_drain_of`**: `drain`'s, from the one at the first host and the answers to a futex wake;
- **`standHost_pool`**: the setup of `POOL`, from the one at the host with data at the addresses `B` and at `drain`'s entry. The setup calls no `drain`, so this is a fact on its own code, the library's and a new thread's start;
- `standHost_stub`: the linkage table's entry of `__tls_get_addr`, which is code of the linked file, in the same way.

**`PassesNot`** has the last two as one premise.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Cause

@[expose] public section

/-- **The setup of `POOL` and the stub of `__tls_get_addr` pass no address of `B`**: their contracts hold also at the host with data at `B`. Both are code of the program. No dispatch to the pool is in them. -/
structure PassesNot [H : Host] (B : Int64 → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop where
  stub : @PltJmp (H.mask (AtBad B)) "__tls_get_addr"
  pool : @PoolInitEnds (H.mask (AtBad B)) rt rt.budget tb off

end

public section

section
variable {H : Host} {B : Int64 → Prop} {D : Int64} {r : Nat → MachineState} {p l : Nat} {rt : Runtime} {S : Nat} {tb : BitVec 64} {off : Nat}

/-- Off the changed addresses the answers are the first library's. -/
private theorem stand_iff (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) {s t : MachineState} (he : H.library.entry s.pc) : (@Host.library (standHost H B D r p l)).ans s t ↔ H.library.ans s t := by
  classical
  change (if B s.pc then (if s = r l then t = s else @CanFollow H s t) else if s.pc = D then (∃ i, p ≤ i ∧ i ≤ l ∧ r i = s) ∧ @CanFollow H s t else H.library.ans s t) ↔ _
  rw [ite_eq_right fun h ↦ hB _ h he, ite_eq_right fun (h : s.pc = D) ↦ hD (h ▸ he)]

private theorem stand_ans (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) {s t : MachineState} (he : H.library.entry s.pc) (h : (@Host.library (standHost H B D r p l)).ans s t) : H.library.ans s t := (stand_iff hB hD he).1 h

private theorem answers_stand (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (he : H.library.entry e) (h : @Answers H e P Q) :
    @Answers (standHost H B D r p l) e P Q := fun m hm hb t ht ↦ h m hm hb t (stand_ans hB hD he ht)

/-- **The C library's answers there.** -/
theorem standHost_answers (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (L : @LibraryAnswers H rt S tb) : @LibraryAnswers (standHost H B D r p l) rt S tb := by
  have g : ∀ {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}, H.library.entry e → @Answers H e P Q → @Answers (standHost H B D r p l) e P Q := answers_stand hB hD
  have a := L.alloc
  have e := L.entries
  refine @LibraryAnswers.mk (standHost H B D r p l) _ _ _ (@AllocAnswers.mk (standHost H B D r p l) _ _ ?_ ?_ ?_ ?_ ?_ ?_) (@RecordAnswers.mk (standHost H B D r p l) _ _ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [standHost_labels]
  · exact fun l hl ↦ .inl (a.entries l hl)
  · exact a.apart
  · exact fun σ ↦ g (a.entries _ (by simp)) (a.malloc σ)
  · exact fun σ ↦ g (a.entries _ (by simp)) (a.calloc σ)
  · exact fun σ n ↦ g (a.entries _ (by simp)) (a.realloc σ n)
  · exact fun σ ↦ g (a.entries _ (by simp)) (a.memalign σ)
  · exact .inl L.record.entry
  · exact fun σ m h1 h2 h3 h4 t ht ↦ L.record.ans σ m h1 h2 h3 h4 t (stand_ans hB hD L.record.entry ht)
  · intro s t ht h
    refine L.cause s t (stand_ans hB hD ?_ ht) h
    rcases h with ⟨h | h | h | h, -⟩ | h
    · exact h.1 ▸ a.entries _ (by simp)
    · exact h.1 ▸ a.entries _ (by simp)
    · exact h.1 ▸ a.entries _ (by simp)
    · exact h.1 ▸ a.entries _ (by simp)
    · exact h.1 ▸ L.record.entry
  · exact fun l hl ↦ .inl (e l hl)
  · exact g (e _ (by simp)) L.memcpy
  · exact g (e _ (by simp)) L.memmove
  · exact g (e _ (by simp)) L.memset
  · exact g (e _ (by simp)) L.bcmp
  · exact fun σ n ↦ g (e _ (by simp)) (L.free σ n)
  · exact g (e _ (by simp)) L.wake
  · exact fun σ ↦ g (e _ (by simp)) (L.tls σ)
  · exact g (e _ (by simp)) L.log10

/-- **The stub of `__tls_get_addr` there.** -/
theorem standHost_stub (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (h : @PltJmp (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) "__tls_get_addr") : @PltJmp (standHost H B D r p l) "__tls_get_addr" := by
  unfold PltJmp at h ⊢
  rw [standHost_labels]
  rw [mask_inst] at h
  exact fun m hm ↦ run_standHost hB hD (h m hm)

/-! ## The setup of `POOL` -/

private theorem reaches_stand {s s' : MachineState} (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (h : @Reaches (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) s s') : @Reaches (standHost H B D r p l) s s' := by
  induction h with
  | refl a => exact @Reaches.refl (standHost H B D r p l) a
  | @step a b c h2 h3 _ ih =>
    by_cases hx : B a.pc ∨ a.pc = D
    · -- the masked machine stands still there
      obtain ⟨Q, hQ⟩ := h2
      have hl : ¬ H.library.entry a.pc := hx.elim (hB _) fun e ↦ e ▸ hD
      have hQ := (hQ.resolve_left fun h ↦ hl h.1).2
      have hs : _root_.step1 (@Host.exe (H.mask (@AtBad H fun a ↦ B a ∨ a = D))) a (· = a) := by
        rcases step_mask_raw hQ with ⟨-, -, h⟩ | h
        · exact h _ rfl
        · exact absurd (fun k _ e _ ↦ by show B (Host.addrOf k) ∨ Host.addrOf k = D; rwa [e]) h.1
      obtain rfl : b = a := h3 _ (.inr ⟨hl, hs⟩)
      exact ih
    · have e : ∀ Q, @Host.step (standHost H B D r p l) a Q ↔ @Host.step (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) a Q := fun Q ↦
        (standHost_step (fun h ↦ hx (.inl h)) fun h ↦ hx (.inr h)).trans (step_shut (H := H) (Bad := fun a ↦ B a ∨ a = D) hx).symm
      exact @Reaches.step (standHost H B D r p l) a b c (h2.imp fun Q h ↦ (e Q).2 h) (fun Q h ↦ h3 Q ((e Q).1 h)) ih

private theorem poolEnd_stand {s s' : MachineState} (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (hx : H.library.entry (@Kraken.label! (@instLabelsOfHost H) "__cxa_thread_atexit_impl")) (h : @PoolInitEnd (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) s s') : @PoolInitEnd (standHost H B D r p l) s s' := by
  have hr : ∀ {s s'}, @Reaches (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) s s' → @Reaches (standHost H B D r p l) s s' := reaches_stand hB hD
  have hl : @instLabelsOfHost (standHost H B D r p l) = @instLabelsOfHost (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) := rfl
  have hc : ∀ {s c : MachineState} {f : Label} {e : Int64}, @CallsAt (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) s f e c → @CallsAt (standHost H B D r p l) s f e c := fun ⟨h1, h2, h3⟩ ↦ ⟨hr h1, h2, h3⟩
  have ha : ∀ {s s' : MachineState} {f : Label} {e : Int64} {C : BitVec 32 → Prop}, @Answered (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) s f e C s' → @Answered (standHost H B D r p l) s f e C s' :=
    fun ⟨c, x, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨c, x, hc h1, hr h2, h3, h4, h5, hr h6⟩
  cases h with
  | alloc h => exact @PoolInitEnd.alloc (standHost H B D r p l) _ _ h
  | thread code h => exact @PoolInitEnd.thread (standHost H B D r p l) _ _ _ code (h.imp (.imp_right ha) (.imp_right ha))
  | attr code h => exact @PoolInitEnd.attr (standHost H B D r p l) _ _ _ code (h.imp (.imp_right ha) (.imp (.imp_right ha) (.imp_right ha)))
  | ids code h1 h2 h3 => exact @PoolInitEnd.ids (standHost H B D r p l) _ _ _ code h1 h2 h3
  | start code h1 h2 => exact @PoolInitEnd.start (standHost H B D r p l) _ _ _ _ code (hc h1) h2
  | dtor call entry handle at_ => exact @PoolInitEnd.dtor (standHost H B D r p l) _ _ _ (hr call) entry handle ⟨at_.1, at_.2.1, at_.2.2.1, (stand_iff hB hD (show H.library.entry (@Kraken.label! (@instLabelsOfHost (H.mask (@AtBad H fun a ↦ B a ∨ a = D))) "__cxa_thread_atexit_impl") by rw [mask_inst]; exact hx)).2 at_.2.2.2⟩
  | capacity h1 h2 h3 => exact @PoolInitEnd.capacity (standHost H B D r p l) _ _ _ h1 h2 h3

/-- **The setup of `POOL` there**, with its named ends. -/
theorem standHost_pool (hB : ∀ a, B a → ¬ H.library.entry a) (hD : ¬ H.library.entry D) (hx : H.library.entry (@Kraken.label! (@instLabelsOfHost H) "__cxa_thread_atexit_impl")) (h : @PoolInitEnds (H.mask (@AtBad H fun a ↦ B a ∨ a = D)) rt S tb off) : @PoolInitEnds (standHost H B D r p l) rt S tb off :=
  fun σ T m hm ↦ eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_right (poolEnd_stand hB hD hx)) (run_standHost hB hD (h σ T m hm))

end

/-! ## `drain` -/

/-- A futex wake on a smaller stack. -/
private theorem wake_up [Host] {S S' : Nat} (hle : S ≤ S') (h : Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S m ∧ CallRule m) fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false) :
    Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S' m ∧ CallRule m) fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false := fun m ⟨⟨a, hm⟩, hc⟩ hb t ht ↦
  have ⟨h1, h2, ⟨so, sv⟩, hd⟩ := h m ⟨⟨StackOk.down a hle, hm⟩, hc⟩ hb t ht
  ⟨h1, h2, ⟨ProverAsm.Runtime.SameOutside.mono so fun _ ↦ scratch_mono' a hle, sv⟩, hd⟩

/-- **`drain`'s contract at the host that stands still at a place in no dispatch**, from the one at the first host and the library's answers. -/
theorem standHost_drain_of [H : Host] {B : Int64 → Prop} {r : Nat → MachineState} {p l : Nat} {rt : Runtime} {Sw S' : Nat} {cell tb : BitVec 64} {off : Nat} (L : LibraryAnswers rt rt.budget tb) (hS : rt.budget ≤ S') (hS' : S' ≤ Sw) (C : DrainSpec rt S' cell off)
    (hB : ∀ a, B a → ¬ Host.library.entry a) (hD : ¬ Host.library.entry (Kraken.label! drainLabel)) (hBD : ¬ B (Kraken.label! drainLabel)) (hn : ¬ InDispatch rt rt.budget Sw cell off r p l) :
    @DrainSpec (standHost H B (Kraken.label! drainLabel) r p l) rt S' cell off :=
  standHost_drain hS hS' C hB hD hBD (L.entries _ (by simp)) (fun _ h ↦ wake_up h L.wake) hn

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.standHost_answers
#guard_axioms ProverX64V3Clmul.DispKit.standHost_pool
#guard_axioms ProverX64V3Clmul.DispKit.standHost_drain_of
