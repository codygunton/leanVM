module

public import ProverAsm.Runtime.OnceFree
import ProverAsm.Heavy

/-!
# A `Once` word goes only forward while claims run

The word at `a` is in one of three phases (`OncePhase a C n`): INCOMPLETE with no open call on it (`0`), RUNNING with
one claim that has the call open (`1`), COMPLETE with no open call on it (`2`).

- `OncePhase.step`: the end of a segment keeps the phase, or goes from `0` to `1`, or from `1` to `2`.
- `Stays`: a property of the states that each start, move and return of a job keeps, with the job's own invariant.
- `Safe.once_stays`: "the phase is at least `p`" is such a property, for each `p`. So a COMPLETE word stays COMPLETE,
  and after the first begin no second one comes: a begin needs phase `0`.
- `Safe.once_phase`: from an entry where the word is INCOMPLETE or COMPLETE, each state of the job has a phase.

The machine does not give three premises, and each theorem names them:

- `hl`: the word is shared (`Disp.Local`). `Safe.once_phase` also asks that it is not in `RtMem` at the entry;
- `hW`: no claim's write set has a byte of the word. The begin, the publication and the return of `Once::call` do not
  ask for the word in a footprint (`OnceBeginIn`, `OnceEndIn`, `OnceDoneIn`), so a real job can meet this;
- `hend`: where a segment ends, no atomic write is on the word. It is a clause beside the job's own `move`, because it
  speaks of the state that the claim gets to. An atomic load of the word is admitted.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- Worker `w`'s claim has a call of `Once::call` open on the word at `a`. -/
def CallOpen (C : Conf) (a : BitVec 64) (w : Nat) : Prop :=
  ∃ r o, C.thr w = some r ∧ r.once = some o ∧ reg o.m .rdi = a

/-- **The phase of the `Once` word at `a`**: `0` INCOMPLETE, `1` RUNNING with one open call, `2` COMPLETE. -/
inductive OncePhase (a : BitVec 64) (C : Conf) : Nat → Prop
  | fresh (h : WordAt C.mem a 4 3) (no : ∀ v, ¬ CallOpen C a v) : OncePhase a C 0
  | run (h : OnceRunning C.mem a) (one : ∃ w, ∀ v, CallOpen C a v ↔ v = w) : OncePhase a C 1
  | done (h : WordAt C.mem a 4 0) (no : ∀ v, ¬ CallOpen C a v) : OncePhase a C 2

theorem OncePhase.word {a : BitVec 64} {C : Conf} {n : Nat} (h : OncePhase a C n) :
    ∃ u, u < 256 ∧ WordAt C.mem a 4 u := by
  cases h with
  | fresh h _ => exact ⟨3, by decide, h⟩
  | run h _ =>
    obtain ⟨u, -, hu, h⟩ := h.word
    exact ⟨u, hu, h⟩
  | done h _ => exact ⟨0, by decide, h⟩

/-- The phase depends on the word and on the open calls alone. -/
theorem OncePhase.same {a : BitVec 64} {C C' : Conf} {n : Nat} (h : OncePhase a C n) (hw : WordKept a C.mem C'.mem)
    (ho : ∀ v, CallOpen C' a v ↔ CallOpen C a v) : OncePhase a C' n := by
  cases h with
  | fresh h no => exact .fresh (h.kept hw) fun v hv ↦ no v ((ho v).1 hv)
  | run h one =>
    obtain ⟨w, one⟩ := one
    exact .run (h.kept hw) ⟨w, fun v ↦ (ho v).trans (one v)⟩
  | done h no => exact .done (h.kept hw) fun v hv ↦ no v ((ho v).1 hv)

section
variable {D : Disp} {C C' : Conf} {a : BitVec 64} {w n : Nat} {x : Option Running} {d : DataMem} {γ : Ghost}

/-- A move changes no other claim's open calls. -/
theorem callOpen_other (hC : C.Moved D w x d γ n C') {v : Nat} (hv : v ≠ w) : CallOpen C' a v ↔ CallOpen C a v := by
  obtain ⟨h1, h2⟩ := hC.2.2.2.2 v hv
  constructor
  · rintro ⟨r, o, hr, ho, he⟩
    cases e : C.thr v with
    | none =>
      rw [h1 e] at hr
      cases hr
    | some r₀ =>
      obtain ⟨M, hM, -⟩ := h2 r₀ e
      obtain rfl := Option.some.inj (hM.symm.trans hr)
      exact ⟨r₀, o, e, ho, he⟩
  · rintro ⟨r₀, o, hr, ho, he⟩
    obtain ⟨M, hM, -⟩ := h2 r₀ hr
    exact ⟨_, o, hM, ho, he⟩

/-- A move of a worker that has no open call before it and none after it changes no open calls. -/
theorem callOpen_idle (hC : C.Moved D w x d γ n C') (h0 : ∀ r, C.thr w = some r → r.once = none)
    (hx : ∀ r, x = some r → r.once = none) (v : Nat) : CallOpen C' a v ↔ CallOpen C a v := by
  by_cases hv : v = w
  · subst hv
    constructor
    · rintro ⟨r, o, hr, ho, -⟩
      rw [hx r (hC.2.2.2.1.symm.trans hr)] at ho
      cases ho
    · rintro ⟨r, o, hr, ho, -⟩
      rw [h0 r hr] at ho
      cases ho
  · exact callOpen_other hC hv

/-- A move changes a shared word to what the mover's memory has. -/
theorem moved_word (hC : C.Moved D w x d γ n C') (hl : ∀ q, InRange a 4 q → ¬ D.Local q) : WordKept a d C'.mem :=
  fun q hq ↦ (hC.2.2.1 q).1 (hl q hq)

/-- **The phase after the end of a segment** is the same or later. `d₀` is the mover's memory where the segment ends,
and it has the word as the shared memory has it (`hd`). -/
theorem OncePhase.step {Sh : BitVec 64 → Prop} {p k : Nat} {r : Running} {st' : MachineState} {on : Option OnceRun}
    {d₀ : DataMem} (h : OncePhase a C p) (hr : C.thr w = some r)
    (hC : C.Moved D w (some { r with left := k, st := st', once := on }) st'.data.dmem γ n C')
    (hl : ∀ q, InRange a 4 q → ¬ D.Local q) (hd : WordKept a C.mem d₀)
    (hL : LockStep (fun b ↦ b = a) Sh r.once on d₀ st'.data.dmem) : ∃ p', p ≤ p' ∧ OncePhase a C' p' := by
  have hv := moved_word hC hl
  have oth : ∀ v, v ≠ w → (CallOpen C' a v ↔ CallOpen C a v) := fun v hv ↦ callOpen_other hC hv
  have new : CallOpen C' a w ↔ ∃ o, on = some o ∧ reg o.m .rdi = a := by
    constructor
    · rintro ⟨r₁, o, h1, h2, h3⟩
      obtain rfl := Option.some.inj (hC.2.2.2.1.symm.trans h1)
      exact ⟨o, h2, h3⟩
    · rintro ⟨o, h2, h3⟩
      exact ⟨_, o, hC.2.2.2.1, h2, h3⟩
  have old : CallOpen C a w ↔ ∃ o, r.once = some o ∧ reg o.m .rdi = a := by
    constructor
    · rintro ⟨r₁, o, h1, h2, h3⟩
      obtain rfl := Option.some.inj (hr.symm.trans h1)
      exact ⟨o, h2, h3⟩
    · rintro ⟨o, h2, h3⟩
      exact ⟨r, o, hr, h2, h3⟩
  have keep : WordKept a d₀ st'.data.dmem → (CallOpen C' a w ↔ CallOpen C a w) → ∃ p', p ≤ p' ∧ OncePhase a C' p' :=
    fun h1 h2 ↦ by
      refine ⟨p, Nat.le_refl _, h.same (fun q hq ↦ (hv q hq).trans ((h1 q hq).trans (hd q hq))) fun v ↦ ?_⟩
      by_cases e : v = w
      · rw [e]
        exact h2
      · exact oth v e
  have back : WordKept a d₀ C.mem := fun q hq ↦ (hd q hq).symm
  rcases hL with ⟨e, hk⟩ | ⟨o, h1, h2, -, h3, h4, hk⟩ | ⟨o, h1, h2, h3, h4, hk⟩
  · refine keep (hk a rfl) (new.trans (Iff.trans ?_ old.symm))
    rw [e]
  · by_cases e : reg o.m .rdi = a
    · rw [e] at h3 h4
      have h5 : WordAt C.mem a 4 3 := h3.kept back
      cases h with
      | fresh _ no =>
        refine ⟨1, by omega, .run (h4.kept hv) ⟨w, fun v ↦ ?_⟩⟩
        by_cases ev : v = w
        · rw [ev]
          exact ⟨fun _ ↦ rfl, fun _ ↦ new.2 ⟨o, h2, e⟩⟩
        · exact ⟨fun h ↦ absurd ((oth v ev).1 h) (no v), fun h ↦ absurd h ev⟩
      | run h _ => exact absurd (h.val h5) (by decide)
      | done h _ => exact absurd (h.2.symm.trans h5.2) (by decide)
    · refine keep (hk a rfl (Ne.symm e)) ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨o', h5, h6⟩ := new.1 h
        obtain rfl := Option.some.inj (h2.symm.trans h5)
        exact absurd h6 e
      · obtain ⟨o', h5, -⟩ := old.1 h
        rw [h1] at h5
        cases h5
  · by_cases e : reg o.m .rdi = a
    · rw [e] at h3 h4
      have h5 : OnceRunning C.mem a := h3.kept back
      cases h with
      | fresh h _ => exact absurd (h5.val h) (by decide)
      | run _ one =>
        obtain ⟨u, one⟩ := one
        have hu : w = u := (one w).1 (old.2 ⟨o, h1, e⟩)
        refine ⟨2, by omega, .done (h4.kept hv) fun v h ↦ ?_⟩
        by_cases ev : v = w
        · rw [ev] at h
          obtain ⟨o', h6, -⟩ := new.1 h
          rw [h2] at h6
          cases h6
        · exact ev (((one v).1 ((oth v ev).1 h)).trans hu.symm)
      | done h _ => exact absurd (h5.val h) (by decide)
    · refine keep (hk a rfl (Ne.symm e)) ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨o', h5, -⟩ := new.1 h
        rw [h2] at h5
        cases h5
      · obtain ⟨o', h5, h6⟩ := old.1 h
        obtain rfl := Option.some.inj (h1.symm.trans h5)
        exact absurd h6 e

end

section
variable [Host]

/-- **The end of a segment of `Safe.move`**: worker `w`'s claim, `r` at `C` with `k + 1` segments left, is at `st`. This
is the field's own text. -/
def MoveEnd (D : Disp) {X : Type} (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot) (x : X) (C : Conf) (w : Nat)
    (r : Running) (k : Nat) (st : MachineState) : Prop :=
  SegEnd Host.exe (D.rt.at C.gh.rt) (D.tbs w) r.once (fp x C w).rd (fp x C w).wr (C.othRd (fp x C) w)
    (C.othWr (fp x C) w) (C.held w) (C.Shared D) D.stop st fun fr on st' ↦ ∃ γ,
      GhostStep w C.gh γ r.st.data.dmem st'.data.dmem ∧ (∀ q, fr q → γ.gone q) ∧
      ∀ C', C.Moved D w (some { r with left := k, st := st', once := on }) st'.data.dmem γ C.next C' →
        ∃ x', Inv x' C' ∧ ∀ v, v ≠ w → (∀ q, (fp x C v).rd q → (fp x' C' v).rd q) ∧
          ∀ q, (fp x C v).wr q → (fp x' C' v).wr q

/-- **Each start, move and return of the job keeps `P`**: the clauses of `Safe` that make a new state, with `P` before
and after. -/
structure Stays (D : Disp) {X : Type} (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot) (P : Conf → Prop) :
    Prop where
  start : ∀ x C c m0, Inv x C → P C → C.thr c.worker = none → ClaimOf D.T D.job.tasks c → c.start = C.next →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) → D.View C.mem m0.dmem →
    ∃ n, ∀ C', C.Moved D c.worker (some ⟨c, m0, n, ⟨m0, D.job.entry⟩, none⟩) C.mem C.gh c.stop C' →
      ∃ x', (Inv x' C' ∧ P C') ∧ ∀ v, v ≠ c.worker → (∀ q, (fp x C v).rd q → (fp x' C' v).rd q) ∧
        ∀ q, (fp x C v).wr q → (fp x' C' v).wr q
  move : ∀ x C w r k, Inv x C → P C → C.thr w = some r → r.left = k + 1 →
    Eventually (RunStepIn Host.exe D.rt (fp x C w).rd (fp x C w).wr)
      (fun st ↦ D.stop st ∨ MoveEnd D (fun x C ↦ Inv x C ∧ P C) fp x C w r k st) r.st
  ret : ∀ x C w r, Inv x C → P C → C.thr w = some r → r.left = 0 →
    ∀ C', C.Moved D w none C.mem C.gh C.next C' →
      ∃ x', (Inv x' C' ∧ P C') ∧ ∀ v, v ≠ w → (∀ q, (fp x C v).rd q → (fp x' C' v).rd q) ∧
        ∀ q, (fp x C v).wr q → (fp x' C' v).wr q

variable {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop} {fp : X → Conf → Nat → Foot}

/-- What each move keeps and the entry has, each state of the job has. -/
theorem Stays.safe {P : Conf → Prop} (hP : Stays D Inv fp P) (h : Safe D Post Inv fp)
    (h0 : ∀ x C, Inv x C → C.mem = D.mem → C.gh = ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ →
      (∀ w, C.thr w = none) → P C) : Safe D Post (fun x C ↦ Inv x C ∧ P C) fp where
  init C h1 h2 h3 h4 := by
    obtain ⟨x, hx⟩ := h.init C h1 h2 h3 h4
    exact ⟨x, hx, h0 x C hx h1 h2 h4⟩
  good x C hx := h.good x C hx.1
  start x C c m0 hx := hP.start x C c m0 hx.1 hx.2
  move x C w r k hx := hP.move x C w r k hx.1 hx.2
  ret x C w r hx hr hl := ⟨(h.ret x C w r hx.1 hr hl).1, hP.ret x C w r hx.1 hx.2 hr hl⟩
  fin x C hx := h.fin x C hx.1

/-- **The phase of the word at `a` never goes back.** For each `p`, "the phase is at least `p`, and the word is off the
runtime" stays along the job. With `p = 2`: a COMPLETE word stays COMPLETE, and no claim opens a call on it. With
`p = 1`: after the first begin the word is not INCOMPLETE again, so there is no second begin. -/
theorem Safe.once_stays (h : Safe D Post Inv fp) {a : BitVec 64} (hl : ∀ q, InRange a 4 q → ¬ D.Local q)
    (hW : ∀ x C w r, Inv x C → C.thr w = some r → ∀ q, InRange a 4 q → ¬ (fp x C w).wr q)
    (hend : ∀ x C w r k, Inv x C → C.thr w = some r → r.left = k + 1 →
      Eventually (RunStepIn Host.exe D.rt (fp x C w).rd (fp x C w).wr)
        (fun st ↦ D.stop st ∨ (MoveEnd D Inv fp x C w r k st ∧
          ∀ y, AtomicWrite Host.exe y st → ∀ q, InRange a 4 q → ¬ InRange y.1 y.2 q)) r.st) (p : Nat) :
    Stays D Inv fp fun C ↦ RtOff D (InRange a 4) C ∧ ∃ n, p ≤ n ∧ OncePhase a C n where
  start x C c m0 hx hP hi hc hn hp hs hid hv := by
    obtain ⟨hoff, n₀, hn₀, hat⟩ := hP
    obtain ⟨n, hn'⟩ := h.start x C c m0 hx hi hc hn hp hs hid hv
    refine ⟨n, fun C' hC ↦ ?_⟩
    obtain ⟨x', hi', hf⟩ := hn' C' hC
    refine ⟨x', ⟨hi', hoff.moved hl hC (fun r hr ↦ ?_) hoff.free, n₀, hn₀,
      hat.same (moved_word hC hl) (callOpen_idle hC (fun r hr ↦ ?_) fun r hr ↦ ?_)⟩, hf⟩
    · obtain rfl := Option.some.inj hr
      exact ⟨hc.2.2, fun q hq ↦ (hv q).1 (hl q hq)⟩
    · rw [hi] at hr
      cases hr
    · obtain rfl := Option.some.inj hr
      rfl
  move x C w r k hx hP hr hk := by
    obtain ⟨hoff, n₀, hn₀, hat⟩ := hP
    have hw := hoff.worker w r hr
    have hv : WordKept a C.mem r.st.data.dmem := fun q hq ↦ hoff.view w r hr q hq
    refine (run_writes (hend x C w r k hx hr hk)).monoR fun st ⟨hst, hso⟩ ↦ ?_
    rcases hst with hst | ⟨hst, hno⟩
    · exact .inl hst
    have hd : WordKept a C.mem st.data.dmem := fun q hq ↦ (hso q (hW x C w r hx hr q hq)).trans (hv q hq)
    obtain ⟨u, hu, hword⟩ := hat.word
    refine .inr ?_
    unfold MoveEnd at hst ⊢
    refine SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) ?_
      (SegEnd.lockStep_writes (K := fun b ↦ b = a) (fun b (hb : b = a) ↦ ?_)
        (fun y hy _ b (hb : b = a) ↦ by subst hb; exact hno y hy) hst)
    · rintro fr on st' ⟨⟨γ, h1, h2, h3⟩, hL⟩
      refine ⟨γ, h1, h2, fun C' hC ↦ ?_⟩
      obtain ⟨x', hi', hf⟩ := h3 C' hC
      obtain ⟨n', h4, h5⟩ := hat.step hr hC hl hd hL
      refine ⟨x', ⟨hi', hoff.moved hl hC (fun r₁ hr₁ ↦ ?_) fun q hq ↦ ?_, n', Nat.le_trans hn₀ h4, h5⟩, hf⟩
      · obtain rfl := Option.some.inj hr₁
        exact ⟨hw, fun _ _ ↦ rfl⟩
      · have hg := (h.good x' C' hi').1.2.1 w hw
        rw [hC.1] at hg
        refine h1.free hw hg ?_
        rw [hoff.view w r hr q hq]
        exact hoff.free q hq
    · subst hb
      exact ⟨⟨u, hu, hword.kept hd⟩, fun q hq ↦ ⟨hW x C w r hx hr q hq, (hoff.free q hq).2.1⟩⟩
  ret x C w r hx hP hr hk C' hC := by
    obtain ⟨hoff, n₀, hn₀, hat⟩ := hP
    obtain ⟨h1, h2⟩ := h.ret x C w r hx hr hk
    obtain ⟨x', hi', hf⟩ := h2 C' hC
    refine ⟨x', ⟨hi', hoff.moved hl hC (fun _ h ↦ by cases h) hoff.free, n₀, hn₀,
      hat.same (moved_word hC hl) (callOpen_idle hC (fun r₁ hr₁ ↦ ?_) fun _ h ↦ by cases h)⟩, hf⟩
    obtain rfl := Option.some.inj (hr.symm.trans hr₁)
    exact h1.1

/-- **Each state of the job has a phase of the word**, if the word is INCOMPLETE or COMPLETE at the entry, and is shared
and not in the memory from which blocks can come. -/
theorem Safe.once_phase (h : Safe D Post Inv fp) {a : BitVec 64}
    (hZ : ∀ q, InRange a 4 q → ¬ D.Local q ∧ ¬ RtMem D.σ D.T D.lines D.mem q)
    (h0 : WordAt D.mem a 4 3 ∨ WordAt D.mem a 4 0)
    (hW : ∀ x C w r, Inv x C → C.thr w = some r → ∀ q, InRange a 4 q → ¬ (fp x C w).wr q)
    (hend : ∀ x C w r k, Inv x C → C.thr w = some r → r.left = k + 1 →
      Eventually (RunStepIn Host.exe D.rt (fp x C w).rd (fp x C w).wr)
        (fun st ↦ D.stop st ∨ (MoveEnd D Inv fp x C w r k st ∧
          ∀ y, AtomicWrite Host.exe y st → ∀ q, InRange a 4 q → ¬ InRange y.1 y.2 q)) r.st) :
    Safe D Post (fun x C ↦ Inv x C ∧ RtOff D (InRange a 4) C ∧ ∃ n, 0 ≤ n ∧ OncePhase a C n) fp := by
  refine (h.once_stays (fun q hq ↦ (hZ q hq).1) hW hend 0).safe h fun _ C _ h1 h2 h3 ↦ ?_
  have no : ∀ w, ¬ CallOpen C a w := by
    rintro w ⟨r, _, hr, -⟩
    rw [h3 w] at hr
    cases hr
  refine ⟨RtOff.entry hZ h1 h2 h3, ?_⟩
  rcases h0 with h0 | h0
  · exact ⟨0, Nat.le_refl _, .fresh (by rw [h1]; exact h0) no⟩
  · exact ⟨2, Nat.zero_le _, .done (by rw [h1]; exact h0) no⟩

end

end

#guard_axioms OncePhase.step
#guard_axioms Stays.safe
#guard_axioms Safe.once_stays
#guard_axioms Safe.once_phase

end ProverAsm.Runtime
