import ProverX64V3Clmul.Runtime.Threads.Start.Run

/-!
# The switch at the box's `free` (threads, a thread's start)

The start's stages before the box's `free` (`thread_start` 66) run within `boxRel box R`, the rely that also keeps the
box, from the library's states that own none of it (`LgBox`). The others keep both only while the thread stands where
its box is live (`BoxOn`, `BoxNotLib`), so the stages take them under the guard `BoxInv sp`: the box live and the
thread not at `free`'s entry (`box_guard`). `BoxInv` is a guard the stages can use (`boxInv_ok`: `thread_start`'s
directives before the free, and the library's entries at the calls before it).

The free itself is the switch (`free_upto`, by `Lift.step_upto3`): the thread waits at `free`'s entry within `boxRel`
and reads the box atomically there; the step is within `boxRel` from the library's states of `Lg` where the box is a
live block (`BoxOthers` from the block at its entry, what `free`'s contract asks), and its end is within `R`, after
which the stages run within `R` again.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tb : BitVec 64} {F : BitVec 64 → Prop}

/-- **The guard of the stages before the box's `free`**: the box is live (`BoxLive`) and the thread is not at
`free`'s entry, whose step hands the box back to the allocator. -/
def BoxInv (sp : BitVec 64) (st : MachineState) : Prop :=
  BoxLive sp st ∧ st.pc ≠ Kraken.label! glibcAlloc.free

/-- `BoxInv` reads no memory. -/
theorem boxInv_view (sp : BitVec 64) : ∀ st d, BoxInv sp (view st d) ↔ BoxInv sp st := fun _ _ ↦ Iff.rfl

variable (Call) in
/-- **The library's states that own no byte of the box** (at `box`, 24 bytes). -/
abbrev LgBox (Lg : G → Prop) (box : BitVec 64) (g : G) : Prop :=
  Lg g ∧ ∀ q, InRange box 24 q → ¬ Call.own g q

/-- **`BoxInv` is a guard the stages before the free can use**: at `thread_start`'s directives before the free the box
is live and no library place is there (`not_lib_codePc`, from the library's text); at a library's entry other than
`free`'s, or at the placed stub `__tls_get_addr@PLT` (not a place of the library, so not `free`'s), RSP in the 160
bytes below `sp`, the box is live. -/
theorem boxInv_ok (hlib : TextOk lib) (hR : RegTail lib) (hfree : lib (Kraken.label! glibcAlloc.free))
    (sp : BitVec 64) : InvOk lib sp (BoxInv sp) where
  code s h := by
    have hc := h.code
    obtain ⟨k, j, hp, -, hr, he⟩ := h
    exact ⟨.inr (.inl ⟨k, j, hp, hr, he⟩), fun e ↦ not_lib_codePc hlib hR hc (e ▸ hfree)⟩
  lazy s h := by
    have hc := h.code
    obtain ⟨k, j, hp, hj, he⟩ := h
    exact ⟨.inr (.inr (.inl ⟨k, j, hp, hj, he⟩)), fun e ↦ not_lib_codePc hlib hR hc (e ▸ hfree)⟩
  call _ hl hne hrsp := ⟨.inr (.inr (.inr ⟨.inl fun hc ↦ not_lib_codePc hlib hR hc hl, hrsp⟩)), hne⟩
  stub _ s hstub hpc hrsp := ⟨.inr (.inr (.inr ⟨.inr hpc, hrsp⟩)), fun e ↦
    not_lib_stub hlib hstub (by rw [← hpc, e]; exact hfree)⟩

/-- **The guard of the stages before the free, from `StartSafe`'s premises**: while thread `i` stands at a state of
`BoxInv`, the others keep `R` (`KeepOn`) and the box (`BoxOn`), and the library's state, in `Lg`, owns no byte of the
box there and just after its step (`BoxNotLib`: the step is not `free`'s). -/
theorem box_guard {r : Run (arch lib Call Spawn)} {i n M : Nat} {sp box : BitVec 64}
    (hk : Lift.KeepOn r i F R n n M) (hg : ∀ k, k ≤ M → Lg (r.s k).lib) (hbo : BoxOn r i F sp box n M)
    (hbl : BoxNotLib r i sp box n M) : Guard r i F (boxRel box R) (LgBox Call Lg box) (BoxInv sp) n n M :=
  ⟨boxInv_view sp,
    fun k h1 h2 hIS hq ⟨t, ht, hinv⟩ ↦ ⟨hk k h1 h2 hIS hq, hbo k h1 h2 hq hIS ⟨t, ht, hinv.1⟩⟩,
    fun k h1 h2 ⟨t, ht, hinv⟩ ↦ ⟨hg k h2, hbl k h1 h2 (.inl ⟨t, ht, hinv.1⟩)⟩,
    fun k h1 h2 ⟨t, ht, hinv⟩ ↦ ⟨hg (k + 1) h2, hbl (k + 1) (by omega) (by omega)
      (.inr ⟨by omega, t, by simpa using ht, hinv.1, hinv.2⟩)⟩⟩

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (r : Run (arch lib Call Spawn)) (i n : Nat)

include hsys hsp in
/-- **The box's `free`, the switch** (`Lift.step_upto3`, as `call_upto`): thread `i` stands at `free`'s entry at the
fresh moment `m`, a position within `boxRel box R`, its box live there (`BoxLive`) and a live block of 24 bytes of
the library's state (`B`). It waits within `boxRel` (`BoxOn`), the others keeping the box a live block while it waits
there (`BoxOthers`, with `box_span`), and reads the box atomically there
(`AtomAt` within `boxRel`, from the states of `Lg` where the box is a block of `B`). Its step, `free`'s, is within
`boxRel` from those states and keeps `F₂` (`StepAt`), and its end is within `R`, which ignores the bytes of the
library's states of `Lg` (`hRo`), the state after it being one (`hg`). It runs at `M` from a place of `Ok`, or it took
the step at some `m' < M` and stands at the step's end at `m' + 1`, a position within `R`, every byte of `K` (which
`R` keeps, never the library's) and of `F₂` on its view as at `m`; a byte of `F₂` that `R` keeps mapped and no
library state owns stays mapped. The thread stood where its box is live from `m` to `m'`. -/
theorem free_upto {sp box : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    (htr : ∀ a b c, boxRel box R a b → boxRel box R b c → boxRel box R a c) {M : Nat}
    (hk : Lift.KeepOn r i F R n n M) (hg : ∀ k, k ≤ M → Lg (r.s k).lib) (hbo : BoxOn r i F sp box n M)
    (hbx : BoxOthers r i F sp box B n M)
    (hRo : ∀ g', Lg g' → ∀ d₁ d₂ d₃, R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃)
    {F₂ K W Rd : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    (hK : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q) (hno : ∀ g, Lg g → ∀ q, K q → ¬ Call.own g q)
    {Ok : Int64 → Prop} {s : MachineState} {mid : MachineState → Prop}
    (hS : Lift.StepAt lib Call Spawn tb F₂ (boxRel box R) (fun g ↦ Lg g ∧ B g box 24) s mid)
    (hA : Lift.AtomAt lib Call tb W Rd (boxRel box R) (fun g ↦ Lg g ∧ B g box 24) s) (hok : Ok s.pc)
    (hlive : BoxLive sp s) {m : Nat} (hp : SPos r i n tb F Rd (boxRel box R) s m) (hmM : m ≤ M)
    (hB0 : B (r.s m).lib box 24) (hnr : Lift.NoReadOn r i F W n m M) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      Lift.Quiet r i F₂ m (m' + 1) ∧
      (∀ q, K q → F₂ q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
        ((r.s m).view (arch lib Call Spawn) i).get? q) ∧
      (∀ q, (∀ d d', R d d' → (d.get? q).isSome → (d'.get? q).isSome) → (∀ g, Lg g → ¬ Call.own g q) → F₂ q →
        (((r.s m).view (arch lib Call Spawn) i).get? q).isSome →
        (((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q).isSome) ∧
      ∀ j, m ≤ j → j ≤ m' → StandsAt r i (BoxLive sp) j := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hp
  -- until its step the thread stands at `free`'s entry, where the box is live
  have hlv : ∀ k, m ≤ k → (∀ j, m ≤ j → j < k → ¬ Lift.IS r i j) → StandsAt r i (BoxLive sp) k :=
    fun k h1 h2 ↦ stands_wait r i (fun _ _ ↦ Iff.rfl) ht hr hat hlive h1 h2
  have hk2 : ∀ k, m ≤ k → k < m + (M - m) → (∀ j, m ≤ j → j < k → ¬ Lift.IS r i j) → ¬ Lift.IS r i k →
      Lift.Quiet r i F₂ m k → boxRel box R ((r.s k).view (arch lib Call Spawn) i)
        ((r.s (k + 1)).view (arch lib Call Spawn) i) := fun k h1 h2 hno hIS hq' ↦
    have hq'' := DrainWalk.quiet_restart r i n hF hq hq'
    ⟨hk k (by omega) (by omega) hIS hq'', hbo k (by omega) (by omega) hq'' hIS (hlv k h1 hno)⟩
  have hnr2 : Lift.NoReadOn r i F₂ W m m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]
    exact DrainWalk.noReadOn_restart r i n hF hnr hq
  -- while it stands there, the box is a block of the library's state
  have hgB : ∀ k, m ≤ k → k ≤ M → (∀ j, m ≤ j → j < k → ¬ Lift.IS r i j) → Lg (r.s k).lib ∧ B (r.s k).lib box 24 :=
    fun k h1 h2 hno ↦ ⟨hg k h2, by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact box_span hbx hn h2 (quiet_wait hq hno) (fun k' h1' h2' hIS ↦ absurd hIS (hno k' h1' h2'))
        (fun j h1' h2' ↦ hlv j h1' fun j' a b ↦ hno j' a (by omega)) hB0 e (Nat.le_refl _)⟩
  rcases Lift.step_upto3 hsys hsp r i htr m n (R₀ := boxRel box R) (R' := R) (Lg₂ := Lg) (fun _ _ h ↦ h)
      (fun _ _ h ↦ h.1) hS hA (fun _ g' hg₂ ↦ hRo g' hg₂) (M - m) m t
      (fun k h1 h2 hno ↦ hgB k h1 (by omega) hno) (fun k h1 h2 _ ↦ hg k (by omega))
      (fun k h1 h2 hno ↦ hgB k h1 (by omega) hno)
      (Nat.le_refl _) hfr DrainWalk.quiet_nil ht htb hr hat hk2 hnr2 with
    ⟨hte, hate, hqM, haM, hrM, hnoM⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, -, -, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM hnoM
    exact .inl ⟨⟨DrainWalk.quiet_restart r i n hF hq hqM, ha.trans haM, t, hte, hr, fun hb ↦
        (Lift.can_step hsys hsp hte htb hr hate (hgB M hmM (Nat.le_refl _) hnoM) hS).1 (.inl hb)⟩,
      hrd.trans hrM, t, hte, by rw [at_pc hate]; exact hok⟩
  -- the step kept `F₂` outside the library's bytes
  have h1 : ∀ q, F₂ q → ¬ Call.own (r.s (m' + 1)).lib q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
      ((r.s m').view (arch lib Call Spawn) i).get? q := fun q hqF ho ↦
    (hq1 m' hm' (by omega) hIS).1 q ⟨hqF, ho⟩
  -- the others kept `boxRel` from `m` up to `m'`
  have hc : m < m' → R ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i) := fun hlt ↦ by
    have hkk : Lift.KeepOn r i F₂ (boxRel box R) m m m' := fun k h1 h2 hIS' hq' ↦
      hk2 k h1 (by omega) (fun j h1' h2' ↦ hno' j h1' (by omega)) hIS' hq'
    have hc := Lift.keep_chain htr hkk (Lift.Quiet.mono (c := m') hq1 (by omega)) (Nat.le_refl m)
      (m' - m - 1) (by omega) fun j h1 h2 ↦ hno' j h1 (by omega)
    rw [show m + (m' - m - 1) + 1 = m' by omega] at hc
    exact hc.1
  refine .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, DrainWalk.quiet_restart r i n hF hq hq1, _, hl, htb, hr, Lift.at_end hag₁ heq₁⟩,
      Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩, hrd.trans hr1⟩, hq1, fun q hqK hqF ↦ ?_,
    fun q hmR hnoq hqF hm ↦ ?_, fun j h1 h2 ↦ hlv j h1 fun j' h1' h2' ↦ hno' j' h1' (by omega)⟩
  · rw [h1 q hqF (hno _ (hg _ (by omega)) q hqK)]
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · rfl
    · exact hK _ _ (hc hlt) q hqK
  · rw [h1 q hqF (hnoq _ (hg _ (by omega)))]
    rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
    · exact hm
    · exact hmR _ _ (hc hlt) hm

end

end ProverAsm.Threads.Start
