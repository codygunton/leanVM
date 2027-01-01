import ProverX64V3Clmul.Runtime.Threads.Pool.Site0

/-!
# Where thread 0 stands at a dispatch site, out of `drain` (threads, step 2)

Thread 0's footprint in the window (`Pool/Site0.lean`) holds at each state of the site's walks, `QuietOpen`'s `J`
from the opening to `drain`'s call and `QuietWait`'s `I` from `drain`'s return to the wait's end. Here is that thread 0
stays in those states along the run: its own steps by the walks' posts (`own_step`: a `step1In` step, read on the
thread's view, ends on its view after the step), the others' moves by the contracts' `others` clauses, given what
the others do to its view (`OthersOpen`, `OthersWait`): that is thread 0's rely `Rq` at `site_keeps`.

- `own_step`: a thread whose own state on its view steps within `Rd` and `Wr` (`step1In`, no place of the library)
  stands after its step, on its view, in a state of the step's post, and adds only entries on `Wr`;
- `OpenPos`, `open_next`: thread 0 in `J` on its view, its buffer naming only the opening's stores to `exited` and the
  entry word and what it wrote since the window's start (`OpenW`), stays so at the next moment, unless it stands at
  `drain`'s entry or at the futex wake;
- `WaitPos`, `wait_next`: thread 0 in `I` on its view, its buffer naming only `E` (what `drain` left in it) and the
  entry word, stays so at the next moment unless it stands at its `out`;
- `openPos_foot`, `waitPos_foot`: their footprints (`foot_open`, `foot_wait`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

include hsys hsp in
/-- **A thread's own step from a state of the sequential proofs**: at no place of the library, its own state on its
view steps within `Rd` and `Wr` (`step1In`) to `P`; its step adds only entries on `Wr` (`QuietAt` off `Wr`), and after
it the thread stands, on its view, in a state of `P`. -/
theorem own_step {i m : Nat} {t : Thr MachineState} {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hs : step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) i)) P) (hIS : IS r i m) :
    Lift.QuietAt r i (fun q ↦ ¬ Wr q) m ∧ ∃ l, (r.s (m + 1)).thr i = some { t with st := l } ∧
      P (view l ((r.s (m + 1)).view (arch lib Call Spawn) i)) := by
  have hA : Lift.StepAt lib Call Spawn t.tb (fun q ↦ ¬ Wr q) (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True)
      (view t.st ((r.s m).view (arch lib Call Spawn) i)) P :=
    Lift.stepAt_any hl fun d hd ↦ by
      subst hd
      refine stepS.mono ?_ (stepS_of_step1Acc (step1Acc_frame (NativeRustcX64.Sym.step1Acc_iff.mpr hs)))
      rintro st _ ws ⟨⟨hP, hso⟩, hsp'⟩
      exact ⟨⟨hP, rfl, fun q hq ↦ hso q hq, fun sp hs' a ha hF ↦ hF (hsp' sp hs' a (mem_addrs ha).1 (mem_addrs ha).2)⟩,
        changed_of _ fun a _ _ ↦ Site.mem_allAddrs a⟩
  have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
      (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
  obtain ⟨hq, l, m₁, hl', hP, ⟨hv, he⟩, -⟩ := stepAt_run hsys hsp ht hr hat hA hIS
  refine ⟨hq, l, hl', ?_⟩
  rw [hv, he]
  exact hP

/-! ## From the opening to `drain`'s call -/

/-- **What thread 0 may have in its buffer or write in the opening, at the move `m`** of the window from `a`: the
opening's stores to `exited` and to the entry word, and what it may write (`OpenWr`) at a move of the window up to
`m`, at its view there. -/
def OpenW [Kraken.Labels] (r : Run (arch lib Call Spawn)) (T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop)
    (mc : MachineData) (a m : Nat) (q : BitVec 64) : Prop :=
  InRange (reg mc .rdi + BitVec.ofNat 64 poolExited) 8 q ∨ InRange (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
    ∃ m', a ≤ m' ∧ m' ≤ m ∧ OpenWr T wp priv mc ((r.s m').view (arch lib Call Spawn) 0) q

theorem OpenW.mono [Kraken.Labels] {T : Nat} {wp : BitVec 64} {priv : BitVec 64 → Prop} {mc : MachineData}
    {a m m' : Nat} (hm : m ≤ m') {q : BitVec 64} (h : OpenW r T wp priv mc a m q) : OpenW r T wp priv mc a m' q :=
  h.imp id (Or.imp id fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, h1, Nat.le_trans h2 hm, h3⟩)

/-- **Thread 0 in the opening at `m`**: running, its own state on its view in `J`, its buffer naming only `OpenW`. -/
def OpenPos [Kraken.Labels] (r : Run (arch lib Call Spawn)) (T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop)
    (mc : MachineData) (J : MachineState → Prop) (a m : Nat) : Prop :=
  ∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run ∧ J (view t.st ((r.s m).view (arch lib Call Spawn) 0)) ∧
    BufIn r 0 m (OpenW r T wp priv mc a m)

include hsys hsp in
/-- **Thread 0 stays in the opening**: in `OpenPos` at a move `m` of the window (`a ≤ m`), neither at `drain`'s entry
nor at a place of the library (the futex wake), it is in `OpenPos` at `m + 1` when, if the move is not its step, the
others keep its view as `OthersOpen` says (its rely). Its own step is one of the walk's (`QuietOpen.quiet`). -/
theorem open_next {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {a m : Nat} (ham : a ≤ m)
    (h : OpenPos r T wp priv mc J a m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel ∧ ¬ lib t.st.pc)
    (hR : ¬ IS r 0 m → OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc) (fun q ↦ slot q ∨ priv q ∨
      scratchRet mc (S + drainFrame) q ∨ InRange (reg mc .rdi) 8 q ∨
        InRange (reg mc .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1)
      ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) :
    OpenPos r T wp priv mc J a (m + 1) := by
  obtain ⟨t, ht, hr, hJ, hb⟩ := h
  have hb' : BufIn r 0 m (OpenW r T wp priv mc a (m + 1)) := hb.mono fun _ h ↦ h.mono (Nat.le_succ m)
  by_cases hIS : IS r 0 m
  · obtain ⟨hd, hl⟩ := hpc t ht
    -- the step's writes are within `OpenWr` at the view of `m`
    have hstep : ∀ {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop},
        step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) 0)) P → (∀ s, P s → J s) →
        (∀ q, Wr q → OpenWr T wp priv mc ((r.s m).view (arch lib Call Spawn) 0) q) →
        OpenPos r T wp priv mc J a (m + 1) := fun hs hPJ hWr ↦ by
      obtain ⟨hq, l, hl', hP⟩ := own_step hsys hsp ht hr hl hs hIS
      refine ⟨_, hl', hr, hPJ _ hP, bufIn_next hb' fun _ e he ↦ (hq.2 e he).imp id fun h y hy ↦ ?_⟩
      exact .inr (.inr ⟨m, ham, Nat.le_succ m, hWr _ (Classical.byContradiction (h y hy))⟩)
    rcases hQ.quiet _ hJ with ⟨hpc', -⟩ | ⟨a', -, hs⟩ | ⟨a', ha', -, hs⟩ | ⟨_, -, -, -, hpc', -⟩
    · exact absurd hpc' hd
    · exact hstep hs (fun _ h ↦ h.1) fun q hq ↦ hq.elim (fun h ↦ .inl h) fun h ↦ .inr (.inl h)
    · refine hstep hs (fun _ h ↦ h.1) fun q hq ↦ ?_
      rcases ha' with rfl | ⟨i, h0, hi, hw, rfl⟩
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr ⟨i, h0, hi, hw, hq⟩))
    · exact absurd (hpc' ▸ hsys) hl
  · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
    exact ⟨t, ht', hr, (hQ.others (view t.st ((r.s m).view (arch lib Call Spawn) 0)) _ hJ (hR hIS)).1,
      bufIn_next hb' fun h ↦ absurd h hIS⟩

include hsys hsp in
/-- **Thread 0 in the opening is within its footprint**: in `OpenPos` at `m`, at no place of the library and not at
`drain`'s entry, it reads only `OpenRd` and writes only `OpenW` at `m`. -/
theorem openPos_foot {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {a m : Nat} (ham : a ≤ m)
    (h : OpenPos r T wp priv mc J a m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel ∧ ¬ lib t.st.pc) :
    FootAt r 0 m (OpenW r T wp priv mc a m)
      (OpenRd T wp slot priv mc ((r.s m).view (arch lib Call Spawn) 0)) := by
  obtain ⟨t, ht, hr, hJ, hb⟩ := h
  exact foot_open hsys hsp hQ ht hr (hpc t ht).2 (hpc t ht).1 hJ hb (fun _ h ↦ h)
    fun q hq ↦ .inr (.inr ⟨m, ham, Nat.le_refl m, hq⟩)

/-! ## From `drain`'s return to the wait's end -/

/-- **Thread 0 in its wait at `m`**: running, its own state on its view in `I`, its buffer naming only `E` (what
`drain` left in it) and the entry word. -/
def WaitPos (r : Run (arch lib Call Spawn)) (p : BitVec 64) (I : MachineState → Prop) (E : BitVec 64 → Prop)
    (m : Nat) : Prop :=
  ∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run ∧ I (view t.st ((r.s m).view (arch lib Call Spawn) 0)) ∧
    BufIn r 0 m fun q ↦ E q ∨ InRange (p + BitVec.ofNat 64 poolEntry) 8 q

include hsys hsp in
/-- **Thread 0 stays in its wait**: in `WaitPos` at `m`, not at its `out` and at no place of the library, it is in
`WaitPos` at `m + 1` when, if the move is not its step, the others keep its view as `OthersWait` says (its rely). -/
theorem wait_next {p : BitVec 64} {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop}
    {out : Int64} {I : MachineState → Prop} (hQ : QuietWait Host.exe p slot mc J out I) {E : BitVec 64 → Prop}
    {m : Nat} (h : WaitPos r p I E m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out ∧ ¬ lib t.st.pc)
    (hR : ¬ IS r 0 m → OthersWait p slot ((r.s m).view (arch lib Call Spawn) 0)
      ((r.s (m + 1)).view (arch lib Call Spawn) 0)) :
    WaitPos r p I E (m + 1) := by
  obtain ⟨t, ht, hr, hI, hb⟩ := h
  by_cases hIS : IS r 0 m
  · obtain ⟨hout, hl⟩ := hpc t ht
    have hstep : ∀ {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop},
        step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) 0)) P → (∀ s, P s → I s) →
        (∀ q, Wr q → InRange (p + BitVec.ofNat 64 poolEntry) 8 q) → WaitPos r p I E (m + 1) := fun hs hPI hWr ↦ by
      obtain ⟨hq, l, hl', hP⟩ := own_step hsys hsp ht hr hl hs hIS
      exact ⟨_, hl', hr, hPI _ hP, bufIn_next hb fun _ e he ↦ (hq.2 e he).imp id fun h y hy ↦
        .inr (hWr _ (Classical.byContradiction (h y hy)))⟩
    rcases hQ.quiet _ hI with ⟨hpc', -⟩ | hs | ⟨-, hs⟩
    · exact absurd hpc' hout
    · exact hstep hs (fun _ h ↦ h) fun _ h ↦ h.elim
    · exact hstep hs (fun _ h ↦ h.1) fun _ h ↦ h
  · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
    exact ⟨t, ht', hr, hQ.others (view t.st ((r.s m).view (arch lib Call Spawn) 0)) _ hI (hR hIS),
      bufIn_next hb fun h ↦ absurd h hIS⟩

include hsys hsp in
/-- **Thread 0 in its wait is within its footprint**: in `WaitPos` at `m`, not at its `out` and at no place of the
library, it reads only its slots and the pool's counts and writes only `E` and the entry word. -/
theorem waitPos_foot {p : BitVec 64} {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop}
    {out : Int64} {I : MachineState → Prop} (hQ : QuietWait Host.exe p slot mc J out I) {E : BitVec 64 → Prop}
    {m : Nat} (h : WaitPos r p I E m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out ∧ ¬ lib t.st.pc) :
    FootAt r 0 m (fun q ↦ E q ∨ InRange (p + BitVec.ofNat 64 poolEntry) 8 q) (fun q ↦ slot q ∨ Counts p q) := by
  obtain ⟨t, ht, hr, hI, hb⟩ := h
  exact foot_wait hsys hsp hQ ht hr (hpc t ht).2 (hpc t ht).1 hI hb (fun _ h ↦ h) fun _ h ↦ .inr h

end

end ProverAsm.Threads.Pool
