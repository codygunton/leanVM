import ProverX64V3Clmul.Runtime.Threads.Start.Theorem
import ProverX64V3Clmul.Runtime.Threads.Start.OnceSegsR
import ProverX64V3Clmul.Runtime.Threads.Pool.Rely

/-!
# A worker's start and its record: the helpers (threads, a thread's start)

For `once_mem`, `once_buf` (`Start/OnceTrace.lean`): while worker `i` starts, its record's `Once` word at
`onceAddr wp num` and handle word at `wp + 24 * num` change on memory only as `Woken` allows the others to see.
Before the `xchgl` of COMPLETE
(`Once::call`'s 78) the word is not `0` on memory; from the moment after it, the word is `0`, the handle word the
handle `tp`, and the thread's buffer names neither word.

The proof runs the start with the record in `F` (`F ∪ RecW`): no stage but `OnceLock::initialize`'s call writes the
record (`StartWrO`, `rec_off`), and in that call only the `lock cmpxchgl` (30) and the `xchgl` (78) write the `Once`
word (`Start/OnceWalksR.lean`). Both drain the buffer. So:

- up to the `lock cmpxchgl`, the thread's steps keep the record on its view and buffer no entry naming it, the others
  keep it on its view (`StartKept`), and its view is memory there: the word is `3`;
- from it to the `xchgl`, the same with the `Once` word alone (`F ∪ once`, the runs re-anchored after the step): the
  word is `1`;
- after the `xchgl`, the same with the record again (`F ∪ RecW`): the word is `0` and the handle word `tp`.

`keep_span` is the span lemma; `lock_upto` a drained step at a known moment; `trace_pre`, `trace_post` the trace
(`OnceTrace`) before the `lock cmpxchgl` and after the `xchgl`; `buf_new` the empty buffer at a thread's first moment.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Pool (BufIn bufIn_next view_eq)

/-- **The worker's record lies off its stack**: no byte of the record's handle and `Once` words (`RecW`) is in
`L.stack i`. A premise of `once_mem`, owed by the pool's setup (`drafts/live/SETUP-OWED.md`): the records are a block
`malloc` handed at the setup, whose bytes were the library's before (`Handed`), and no state of the library owns a
byte of a thread's stack (`OwnApart (ThreadsOwn L)`). `rec_off` needs all of `L.stack i`, as `StartWrO` does. -/
def RecOffStack [Kraken.Labels] (L : PoolLayout) (i : Nat) (wp : BitVec 64) (num : Nat) : Prop :=
  ∀ q, RecW wp num q → ¬ InRange (L.stack i).1 (L.stack i).2 q

/-! ## A thread's first moment -/

section
variable {Lx Mx Bx Gx : Type} {A : Arch Lx Mx Bx Gx}

/-- **A thread that a step makes has an empty buffer**: no step but a spawn makes a thread, and the spawn gives it an
empty buffer (`Step.spawn`). -/
theorem step_new {j i : Nat} {S S' : Sys Lx Mx Bx Gx} (h : Step A j S S') (h0 : S.thr i = none) {t : Thr Lx}
    (h1 : S'.thr i = some t) : S'.buf i = [] := by
  cases h <;> simp only [Sys.set] at h1 ⊢ <;> split_ifs at h1 ⊢ <;> simp_all

/-- A flush makes no thread. -/
theorem flush_thr {j : Nat} {S S' : Sys Lx Mx Bx Gx} (h : Flush A j S S') : S'.thr = S.thr := by
  cases h with
  | head => unfold Sys.pop; split <;> rfl
  | pass => rfl

/-- **A thread's buffer is empty at its first moment**: none at `k`, a thread at `k + 1`. -/
theorem buf_new (r : Run A) {i k : Nat} (h0 : (r.s k).thr i = none) {t : Thr Lx}
    (h1 : (r.s (k + 1)).thr i = some t) : (r.s (k + 1)).buf i = [] := by
  rcases r.next k with h | h | ⟨-, -, h⟩
  · exact step_new h h0 h1
  · rw [flush_thr h, h0] at h1
    cases h1
  · rw [h, h0] at h1
    cases h1

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop} {r : Run (arch lib Call Spawn)} {i : Nat}

/-! ## Moving `F` and the anchor -/

/-- Steps that keep more keep less. -/
theorem quiet_anti {F' : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {a b : Nat} (h : Lift.Quiet r i F' a b) :
    Lift.Quiet r i F a b :=
  fun j h1 h2 hj ↦ DrainWalk.quietAt_anti r i hF (h j h1 h2 hj)

/-- A position whose steps kept more is one whose steps kept less. -/
theorem SPos.anti {F' Rd : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {n : Nat} {tb : BitVec 64} {s : MachineState}
    {m : Nat} (h : SPos r i n tb F' Rd R s m) : SPos r i n tb F Rd R s m :=
  let ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := h
  ⟨⟨⟨hn, quiet_anti hF hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩

/-- **A position, its history forgotten**: the run re-anchored at the position's moment, for any `F₂`. -/
theorem SPos.restart {F₂ Rd : BitVec 64 → Prop} {n : Nat} {tb : BitVec 64} {s : MachineState} {m : Nat}
    (h : SPos r i n tb F Rd R s m) : SPos r i m tb F₂ Rd R s m :=
  let ⟨⟨⟨_, _, t, ht, htb, hr, hat⟩, _, _⟩, _⟩ := h
  ⟨⟨⟨Nat.le_refl _, DrainWalk.quiet_nil, t, ht, htb, hr, hat⟩, ⟨Nat.le_refl _, .inl rfl⟩, Lift.AtomOn.nil⟩,
    Lift.ReadOn.nil⟩

theorem CountOn.anti {F' : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {tp : BitVec 64} {o : Nat → Nat} {n M : Nat}
    (h : CountOn r i F tp o n M) : CountOn r i F' tp o n M :=
  fun k h1 h2 hq ↦ h k h1 h2 (quiet_anti hF hq)

/-- `CountOn` re-anchored at `m`, for a larger `F₂`. -/
theorem CountOn.restart {F₂ : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q) {tp : BitVec 64} {o : Nat → Nat}
    {n m M : Nat} (hnm : n ≤ m) (h : CountOn r i F tp o n M) (hq : Lift.Quiet r i F n m) :
    CountOn r i F₂ tp o m M :=
  fun k h1 h2 hq' ↦ h k (by omega) h2 (DrainWalk.quiet_restart r i n hF hq hq')

theorem BoxOn.anti {F' : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {sp box : BitVec 64} {n M : Nat}
    (h : BoxOn r i F sp box n M) : BoxOn r i F' sp box n M :=
  fun k h1 h2 hq ↦ h k h1 h2 (quiet_anti hF hq)

theorem DtorsOthers.anti {F' : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {K : G → Nat → Prop} {n M : Nat}
    (h : DtorsOthers r i F K n M) : DtorsOthers r i F' K n M :=
  ⟨h.1, fun k h1 h2 hq ↦ h.2 k h1 h2 (quiet_anti hF hq)⟩

theorem BoxOthers.anti {F' : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {sp box : BitVec 64}
    {B : G → BitVec 64 → Nat → Prop} {n M : Nat} (h : BoxOthers r i F sp box B n M) : BoxOthers r i F' sp box B n M :=
  ⟨h.1, fun k h1 h2 hq ↦ h.2 k h1 h2 (quiet_anti hF hq)⟩

theorem StartNoRead.anti {F' : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {L : PoolLayout} {box : BitVec 64}
    {n M : Nat} (h : StartNoRead r i F L box n M) : StartNoRead r i F' L box n M :=
  fun k h1 h2 hIS hq ↦ h k h1 h2 hIS (quiet_anti hF hq)

theorem KeepOn.anti {F' : BitVec 64 → Prop} (hF : ∀ q, F q → F' q) {n a b : Nat} (h : Lift.KeepOn r i F R n a b) :
    Lift.KeepOn r i F' R n a b :=
  fun k h1 h2 hIS hq ↦ h k h1 h2 hIS (quiet_anti hF hq)

/-- Steps kept to `b` and none after it to `c`: kept to `c`. -/
theorem quiet_upto {F₂ : BitVec 64 → Prop} {a b c : Nat} (h : Lift.Quiet r i F₂ a b)
    (hno : ∀ j, b ≤ j → j < c → ¬ Lift.IS r i j) : Lift.Quiet r i F₂ a c := fun j h1 h2 hj ↦
  (Nat.lt_or_ge j b).elim (fun h' ↦ h j h1 h' hj) fun h' ↦ absurd hj (hno j h' h2)

/-- **The view at a position holds the kept bytes of the position's state** (`StartHyp.keep` of `Lift.At`'s rely). -/
theorem view_kept {tp : BitVec 64} {K W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W) {n : Nat}
    {tb : BitVec 64} {Rd : BitVec 64 → Prop} {s : MachineState} {m : Nat} (hp : SPos r i n tb F Rd R s m)
    {q : BitVec 64} (hq : K q) : ((r.s m).view (arch lib Call Spawn) i).get? q = s.data.dmem.get? q :=
  let ⟨⟨⟨_, _, _, _, _, _, hat⟩, _, _⟩, _⟩ := hp
  hy.keep _ _ hat.2 q hq

/-- **`DTORS` stays set over a wait and a step that keeps it**: the others' rely keeps a set key
(`StartHyp.dtors`), the step keeps `X ⊇ DTORS`. -/
theorem dtors_step {tp : BitVec 64} {K W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W)
    {d₀ d₁ d₂ : DataMem} {X : BitVec 64 → Prop} (hw : R d₀ d₁) (hkp : Lift.Keeps X d₁ d₂)
    (hX : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → X q) (hd : ¬ WordAt d₀ (addrOf dtorsKeyLabel) 8 0) :
    ¬ WordAt d₂ (addrOf dtorsKeyLabel) 8 0 := fun h ↦
  hy.dtors _ _ hw hd (DrainWalk.wordAt_tr h fun x hx ↦ (hkp _ (hX _ (inRange_ofNat hx (by decide)))).symm)

/-- **The count over a wait and one step that keeps its word**: the others hold `o` of its references, the step
keeps the word and `o`. -/
theorem count_lock {tp : BitVec 64} {o : Nat → Nat} {n M : Nat} (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) {X : BitVec 64 → Prop}
    {m m' : Nat} (hnm : n ≤ m) (hm' : m ≤ m') (hm'M : m' < M) (hq : Lift.Quiet r i F n (m' + 1))
    (hno : ∀ j, m ≤ j → j < m' → ¬ Lift.IS r i j) (hIS : Lift.IS r i m')
    (hkp : Lift.Keeps X ((r.s m').view (arch lib Call Spawn) i) ((r.s (m' + 1)).view (arch lib Call Spawn) i))
    (hX : ∀ q, InRange tp 8 q → X q) {v : Nat} (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) tp 8 (v + o (m' + 1)) := by
  have hxm : WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') := by
    have h := count_keep r i n hcnt (F₂ := InRange tp 8) (fun _ h ↦ h) hown hnm v hc (m' - m) (by omega)
      (hq.mono (by omega)) fun j h1 h2 hj ↦ absurd hj (hno j h1 (by omega))
    rwa [show m + (m' - m) = m' by omega] at h
  rw [(hcnt m' (by omega) hm'M (hq.mono (by omega))).2.1 hIS]
  exact DrainWalk.wordAt_tr hxm fun x hx ↦ hkp _ (hX _ (inRange_ofNat hx (by decide)))

/-! ## The view on bytes the buffer does not name -/

/-- A thread's view agrees with memory at a byte its buffer does not name. -/
theorem view_off {m : Nat} {X : BitVec 64 → Prop} (h : BufIn r i m fun q ↦ ¬ X q) {q : BitVec 64} (hq : X q) :
    ((r.s m).view (arch lib Call Spawn) i).get? q = (r.s m).mem.get? q := by
  rw [view_eq]
  refine Lift.get_apply_nmem q _ _ fun hm ↦ ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hy
  exact h e he y hy hq

/-- A word of bytes the buffer does not name is on memory as on the view. -/
theorem wordAt_mem {m : Nat} {X : BitVec 64 → Prop} (h : BufIn r i m fun q ↦ ¬ X q) {a : BitVec 64} {w v : Nat}
    (hX : ∀ q, InRange a w q → X q) (hw : w ≤ 2 ^ 64) (hv : WordAt ((r.s m).view (arch lib Call Spawn) i) a w v) :
    WordAt (r.s m).mem a w v :=
  wa_tr hv hw fun q hq ↦ (view_off h (hX q hq)).symm

/-- An empty buffer names nothing. -/
theorem bufIn_nil {m : Nat} {B : BitVec 64 → Prop} (h : (r.s m).buf i = []) : BufIn r i m B := by
  intro e he
  rw [h] at he
  simp at he

/-- **Bytes kept over a span**: from `a` to `b`, thread `i`'s steps keeping `F₂ ⊇ X` and the others keeping the bytes
of `K ⊇ X` on its view (`KeepOn`, `StartHyp.keep`), a buffer naming no byte of `X` at `a` names none up to `b`, and
the view holds at each moment the bytes of `X` it held at `a`. -/
theorem keep_span {X F₂ : BitVec 64 → Prop} {tp : BitVec 64} {K W : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp K W) (hXK : ∀ q, X q → K q) (hXF : ∀ q, X q → F₂ q) {M : Nat}
    (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) {n : Nat} (hk : Lift.KeepOn r i F R n n M) {a b : Nat} (hna : n ≤ a)
    (hbM : b ≤ M) (hqF : Lift.Quiet r i F n b) (hq : Lift.Quiet r i F₂ a b) (hb0 : BufIn r i a fun q ↦ ¬ X q) :
    ∀ k, a ≤ k → k ≤ b → BufIn r i k (fun q ↦ ¬ X q) ∧
      ∀ q, X q → ((r.s k).view (arch lib Call Spawn) i).get? q = ((r.s a).view (arch lib Call Spawn) i).get? q := by
  intro k hak
  induction k, hak using Nat.le_induction with
  | base => exact fun _ ↦ ⟨hb0, fun _ _ ↦ rfl⟩
  | succ k hak ih =>
    intro hk1
    obtain ⟨hbk, hvk⟩ := ih (by omega)
    refine ⟨bufIn_next hbk fun hIS e he ↦ ((hq k hak (by omega) hIS).2 e he).imp id
      fun h y hy hx ↦ h y hy (hXF _ hx), fun q hx ↦ ?_⟩
    refine Eq.trans ?_ (hvk q hx)
    by_cases hIS : Lift.IS r i k
    · exact (hq k hak (by omega) hIS).1 q ⟨hXF q hx, hy.not_own (hLg (k + 1) (by omega)) (hXK q hx)⟩
    · exact hy.keep _ _ (hk k (by omega) (by omega) hIS (hqF.mono (by omega))) q (hXK q hx)

/-! ## A drained step at a known moment -/

/-- **A step that drains the buffer, up to `M`** (`cas_upto` for any step from a directive that drains: a locked
instruction or `xchg` with memory, `FlushAt`): the thread waits from `m` without a step to `M`, running there; or it
waits to `m'` and steps there, its buffer empty before and after, to a successor `s'` of the step at `m' + 1`. -/
theorem lock_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {tp : BitVec 64} {K W' : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W') {n M : Nat}
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) {tb : BitVec 64} {W Rd : BitVec 64 → Prop}
    {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    (hs : StepP lib Call Spawn tb F W Rd R Lg Ok Inv s mid) {F₂ : BitVec 64 → Prop}
    (hs₂ : Lift.StepAt lib Call Spawn tb F₂ R Lg s mid) (hl : ¬ lib s.pc)
    (hfl : ∀ st : MachineState, st.pc = s.pc → FlushAt Host.exe st)
    {m : Nat} (hps : SPos r i n tb F Rd R s m) (hmM : m ≤ M) (hnr : Lift.NoReadOn r i F W n m M) :
    (RunsOk r i n F Rd Ok M ∧ ∀ j, m ≤ j → j < M → ¬ Lift.IS r i j) ∨
    ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      (∀ j, m ≤ j → j < m' → ¬ Lift.IS r i j) ∧ Lift.IS r i m' ∧
      (r.s m').buf i = [] ∧ (r.s (m' + 1)).buf i = [] ∧
      R ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i) ∧
      Lift.Keeps (fun q ↦ F₂ q ∧ ¬ Call.own (r.s (m' + 1)).lib q) ((r.s m').view (arch lib Call Spawn) i)
        ((r.s (m' + 1)).view (arch lib Call Spawn) i) := by
  have htr := hy.trans
  obtain ⟨⟨⟨hn0, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hps
  have hG' : Guard r i F R Lg Inv n m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]; exact hG.mono hn0 (Nat.le_refl _)
  have hnr' : Lift.NoReadOn r i F W n m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
  rcases step_upto_g hsys hsp r i htr n n hs.1 hs.2.2 (M - m) m t hn0 hfr hq ht htb hr hat hG' hnr' with
    ⟨hte, hate, hqM, haM, hrM, hnoM⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, htm, hatm, l, m₁, hl', -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM hnoM
    exact .inl ⟨runsOk_of hsys hsp r i n hG (by omega) hqM (ha.trans haM) (hrd.trans hrM) hte htb hr hate hs.2.1
      hs.2.2 hs.1, hnoM⟩
  have hpct : t.st.pc = s.pc := at_pc hatm
  obtain ⟨hb0, hb1⟩ := DrainWalk.step_drains hsys hsp hIS.2 htm hr (by rw [hpct]; exact hl) (hfl _ hpct)
  have hstw : ∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j := fun j h1 h2 ↦
    stands_wait r i hG.onView ht hr hat hs.2.2 h1 fun j' h1' h2' ↦ hno' j' h1' (by omega)
  have hwait : R ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i) := by
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · exact hy.refl _
    · have hk : Lift.KeepOn r i F R n m m' := fun k h1 h2 hIS' hq' ↦
        hG.keep k (by omega) (by omega) hIS' hq' (hstw k h1 (by omega))
      have hc := Lift.keep_chain htr hk (Lift.Quiet.mono (c := m') hq1 (by omega)) (Nat.le_refl m)
        (m' - m - 1) (by omega) fun j h1 h2 ↦ hno' j h1 (by omega)
      rwa [show m + (m' - m - 1) + 1 = m' by omega] at hc
  have hLg1 : Lg (r.s (m' + 1)).lib := hG.next m' (by omega) (by omega) (hstw m' hm' (Nat.le_refl _))
  obtain ⟨l₂, hl₂, -, -, hkeep⟩ := (Lift.can_step hsys hsp htm htb hr hatm
    (hG.now m' (by omega) (by omega) (hstw m' hm' (Nat.le_refl _))) hs₂).2 _ hIS.2 hLg1
  exact .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, hq1, _, hl', htb, hr, Lift.at_end hag₁ heq₁⟩, Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩,
      hrd.trans hr1⟩, hno', hIS, hb0, hb1, hwait, hkeep⟩

/-- **`xchg` with memory drains the buffer** (`FlushAt`, as `flush_lock_at`). -/
theorem flush_xchg_at {code : List Directive} {k j : Nat} (hp : Placed code k) {as ow e src}
    (hj : code[j]? = some (.instr (.regular as ow (.xchg (.mem e) src)))) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) : FlushAt Host.exe st := by
  have hk := Sym.Cfg.placed_infix hp hj
  refine ⟨k + j, .regular as ow (.xchg (.mem e) src), Host.layout.size (k + j),
    by rw [Host.exe_getElem?, hk.cons.1]; rfl, ?_, hpc.symm, .inl ⟨_, _, rfl, rfl⟩⟩
  unfold Kraken.Layout.size
  rw [hk.cons.1]
  exact Host.layout.instrSize_pos _

/-- **One step off the library's places, reading kept bytes and writing the thread's own, is a step of the start**
(`eventually_stepP_ok` for one step): its reads `Rd` kept by the rely (`K`), its writes `Wr` the thread's, off
`DTORS` and off `F`; read within `StartRd`. -/
theorem stepP_one {tp : BitVec 64} {K : BitVec 64 → Prop} {L : PoolLayout}
    {box dp p wp np : BitVec 64} {nl num : Nat}
    (hy : StartHyp Call Lg R tp K (StartWr L i box tp wp num)) (hKi : ∀ q, K q → StartKeptB L i box tp dp p wp np nl num q)
    {Rd Wr : BitVec 64 → Prop} (hK : ∀ q, Rd q ∨ Wr q → K q) (hW : ∀ q, Wr q → StartWr L i box tp wp num q)
    (hD : ∀ q, Wr q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) (hF : ∀ q, F q → ¬ Wr q) {tb : BitVec 64}
    {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc) (hok : StartPlace lib s.pc)
    (h : Sym.step1Acc Rd Wr Host.exe s P) :
    StepP lib Call Spawn tb F (fun _ ↦ False) (StartRd L i box tp dp p wp np nl num) R Lg (StartPlace lib)
      (fun _ ↦ True) s P :=
  StepP.mono (fun _ h ↦ h) (fun _ h ↦ h) (fun q h ↦ .inl (hKi q (hK q (.inl h)))) (fun _ h ↦ h)
    ⟨Lift.stepA_of_acc (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q hq)).symm)
      (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr hW (DtorsWhole.apart hD) d₁ d₂ e₁ e₂ hR h₁ h₂
        fun q hq ↦ (hag q (.inr hq)).symm)
      (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) (fun q _ ↦ Site.mem_allAddrs q) hF hl h, hok, trivial⟩

/-! ## The record on memory -/

/-- The record's `Once` word is not `0` on memory at `k` (before the `xchgl`). -/
def RecPre (r : Run (arch lib Call Spawn)) (wp : BitVec 64) (num k : Nat) : Prop :=
  ¬ WordAt (r.s k).mem (onceAddr wp num) 4 0

/-- After the `xchgl`, at `k`: on memory the `Once` word is `0` and the handle word `tp`, and thread `i`'s buffer
names no byte of the record. -/
def RecPost (r : Run (arch lib Call Spawn)) (i : Nat) (wp tp : BitVec 64) (num k : Nat) : Prop :=
  WordAt (r.s k).mem (onceAddr wp num) 4 0 ∧
    WordAt (r.s k).mem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat ∧
    BufIn r i k fun q ↦ ¬ RecW wp num q

/-- **The record's trace from `n` to `M`**: up to some moment `x` (the `xchgl`'s, or `M`) the `Once` word is not `0`
on memory; after it, `RecPost`. -/
def OnceTrace (r : Run (arch lib Call Spawn)) (i : Nat) (wp tp : BitVec 64) (num n M : Nat) : Prop :=
  ∃ x, (∀ k, n ≤ k → k ≤ M → k ≤ x → RecPre r wp num k) ∧ ∀ k, x < k → k ≤ M → RecPost r i wp tp num k

section
variable {L : PoolLayout} {box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- The record's bytes are kept by the others (`StartKept`). -/
theorem rec_kept {q : BitVec 64} (h : RecW wp num q) : StartKept L i box tp dp p wp np nl num q :=
  h.elim (fun h ↦ .inr (.inr (.inr (.inr (.inl h))))) fun h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))

/-- **The `Once` word not `0` over a span**: from `a` to `b`, the word `v ≠ 0` on the view at `a`, the buffer naming no
byte of `X ⊇` the word at `a`, the thread's steps keeping `F₂ ⊇ X` and the others the kept bytes. -/
theorem pre_span {X F₂ : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hXo : ∀ q, InRange (onceAddr wp num) 4 q → X q) (hXK : ∀ q, X q → RecW wp num q) (hXF : ∀ q, X q → F₂ q)
    {M : Nat} (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) {n : Nat} (hk : Lift.KeepOn r i F R n n M) {a b : Nat}
    (hna : n ≤ a) (hbM : b ≤ M) (hqF : Lift.Quiet r i F n b) (hq : Lift.Quiet r i F₂ a b)
    (hb0 : BufIn r i a fun q ↦ ¬ X q) {v : Nat} (hv : v ≠ 0)
    (hva : WordAt ((r.s a).view (arch lib Call Spawn) i) (onceAddr wp num) 4 v) :
    ∀ k, a ≤ k → k ≤ b → RecPre r wp num k := fun k h1 h2 h0 ↦ by
  obtain ⟨hbk, hvk⟩ := keep_span hy (fun q h ↦ rec_kept (hXK q h)) hXF hLg hk hna hbM hqF hq hb0 k h1 h2
  have hm := wordAt_mem hbk hXo (by decide) (wa_tr hva (by decide) fun q hq ↦ hvk q (hXo q hq))
  exact hv (hm.2.symm.trans h0.2)

/-- **`RecPost` over a span**: from `a` to `b`, the word `0` and the handle word `tp` on the view at `a`, the buffer
naming no byte of the record at `a`, the thread's steps keeping `F₂ ⊇` the record and the others the kept bytes. -/
theorem post_span {F₂ : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hXF : ∀ q, RecW wp num q → F₂ q) {M : Nat} (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) {n : Nat}
    (hk : Lift.KeepOn r i F R n n M) {a b : Nat} (hna : n ≤ a) (hbM : b ≤ M) (hqF : Lift.Quiet r i F n b)
    (hq : Lift.Quiet r i F₂ a b) (hb0 : BufIn r i a fun q ↦ ¬ RecW wp num q)
    (h0 : WordAt ((r.s a).view (arch lib Call Spawn) i) (onceAddr wp num) 4 0)
    (ht : WordAt ((r.s a).view (arch lib Call Spawn) i) (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8
      tp.toNat) :
    ∀ k, a ≤ k → k ≤ b → RecPost r i wp tp num k := fun k h1 h2 ↦ by
  obtain ⟨hbk, hvk⟩ := keep_span hy (fun q h ↦ rec_kept h) hXF hLg hk hna hbM hqF hq hb0 k h1 h2
  exact ⟨wordAt_mem hbk (fun q h ↦ .inr h) (by decide) (wa_tr h0 (by decide) fun q hq ↦ hvk q (.inr hq)),
    wordAt_mem hbk (fun q h ↦ .inl h) (by decide) (wa_tr ht (by decide) fun q hq ↦ hvk q (.inl hq)), hbk⟩

/-- **The trace before the `lock cmpxchgl`**: from `n` to `b`, the thread's steps keeping `F₁ ⊇ F ∪ RecW`, the `Once`
word `3` on the view and the buffer naming no byte of the record at `n`: the word is not `0` on memory up to `b`. -/
theorem trace_pre {F₁ : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hF1 : ∀ q, F q → F₁ q) (hF1R : ∀ q, RecW wp num q → F₁ q) {M : Nat} (hLg : ∀ k, k ≤ M → Lg (r.s k).lib)
    {n : Nat} (hk : Lift.KeepOn r i F R n n M) {b : Nat} (hbM : b ≤ M) (hq : Lift.Quiet r i F₁ n b)
    (hb0 : BufIn r i n fun q ↦ ¬ RecW wp num q)
    (hv0 : WordAt ((r.s n).view (arch lib Call Spawn) i) (onceAddr wp num) 4 3) : OnceTrace r i wp tp num n b :=
  ⟨b, fun k h1 h2 _ ↦ pre_span hy (X := RecW wp num) (fun q h ↦ .inr h) (fun _ h ↦ h) hF1R hLg hk (Nat.le_refl n)
    hbM (quiet_anti hF1 hq) hq hb0 (by decide) hv0 k h1 h2, fun k h1 h2 ↦ absurd h2 (by omega)⟩

/-- **The trace after the `xchgl`**: the word not `0` on memory before `c`, and from `c` to `b` the thread's steps
keeping `F₁ ⊇ F ∪ RecW`, the buffer naming no byte of the record, the `Once` word `0` and the handle word `tp` on
the view at `c`: the trace to `b`, switching at `c - 1`. -/
theorem trace_post {F₁ : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hF1 : ∀ q, F q → F₁ q) (hF1R : ∀ q, RecW wp num q → F₁ q) {M : Nat} (hLg : ∀ k, k ≤ M → Lg (r.s k).lib)
    {n : Nat} (hk : Lift.KeepOn r i F R n n M) {c b : Nat} (hnc : n < c) (hbM : b ≤ M)
    (hpre : ∀ k, n ≤ k → k < c → RecPre r wp num k) (hqc : Lift.Quiet r i F n c) (hq : Lift.Quiet r i F₁ c b)
    (hb0 : BufIn r i c fun q ↦ ¬ RecW wp num q)
    (h0 : WordAt ((r.s c).view (arch lib Call Spawn) i) (onceAddr wp num) 4 0)
    (ht : WordAt ((r.s c).view (arch lib Call Spawn) i) (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8
      tp.toNat) :
    OnceTrace r i wp tp num n b :=
  ⟨c - 1, fun k h1 _ h3 ↦ hpre k h1 (by omega), fun k h1 h2 ↦ post_span hy hF1R hLg hk (Nat.le_of_lt hnc) hbM
    (DrainWalk.quiet_restart r i n hF1 hqc hq) hq hb0 h0 ht k (by omega) h2⟩

end
end

end ProverAsm.Threads.Start
