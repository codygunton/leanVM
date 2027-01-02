module

public import ProverAsm.Runtime.X64.CauseDispatch
public import ProverAsm.Runtime.Bytes

/-!
# A job whose workers add their tasks into a slot with blocks (x86-64)

`map_reduce_with_state` gives each worker a slot of fixed size. The worker's first claim fills it: an empty slot has the word `-1` at its start, a full
one has the pointers of the blocks that this claim allocated. Each task then adds into the slot's state. The three layer jobs of `prove_layer` are such jobs.

- `WSlot`: a slot's place, its blocks as its words point, what it holds (`Holds`), and a task's step on the state. `WSlot.val`: the state after some
  claims, each task in order. `WSlot.slots`: the same as `Slots`.
- `WSlot.Ok`: what such a job shows of its bytes, where a claim also writes the bytes `O c` outside the slots. `WSlot.Ok.use`: then the claims share nothing but
  their worker's slot (`SlotUse`).
- `WSlot.dispatch`: from the claims' walk to the end of the site's wait: each claim has done its part (`Q`), each worker's slot is empty if it ran no claim and else holds
  the state after its claims, and the slots' blocks are live blocks, apart from the memory at the dispatch's start.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The first word of an empty slot. -/
abbrev emptyWord : Nat := 2 ^ 64 - 1

/-- **A job's slots**, each of `size` bytes: slot `w` is at `at_ w`, its blocks are `blocks w d` in the memory `d`, and `Holds w v d` says that it has the state `v`.
A task `t` takes the state `v` to `step v t`; the first one starts from `zero`. -/
structure WSlot (α : Type) where
  at_ : Nat → BitVec 64
  size : Nat
  blocks : Nat → DataMem → List (BitVec 64 × Nat)
  Holds : Nat → α → DataMem → Prop
  zero : α
  step : α → Nat → α

namespace WSlot
variable {α : Type} (s : WSlot α)

/-- The state after claim `c`, from `v`. -/
def claim (v : α) (c : Claim) : α := (List.range' c.start (c.stop - c.start)).foldl s.step v

/-- **The state after the claims `ks`**, from a new slot. -/
def val (ks : List Claim) : α := ks.foldl s.claim s.zero

/-- The bytes of slot `w`. -/
def Line (w : Nat) (q : BitVec 64) : Prop := InRange (s.at_ w) s.size q

/-- Slot `w` in the memory `d` after the claims `ks` of its worker. -/
def After (w : Nat) (ks : List Claim) (d : DataMem) : Prop :=
  if ks = [] then wordOf d (s.at_ w) 8 = emptyWord else wordOf d (s.at_ w) 8 ≠ emptyWord ∧ s.Holds w (s.val ks) d

/-- The slots, as `ClaimRunSlots` takes them. -/
def slots : Slots where
  V := s.Line
  H w d := if wordOf d (s.at_ w) 8 = emptyWord then [] else s.blocks w d
  I := s.After

/-- What claim `c` writes: its worker's slot, and the bytes `O c`. -/
def Wr (O : Claim → BitVec 64 → Prop) (c : Claim) (q : BitVec 64) : Prop := s.Line c.worker q ∨ O c q

/-- **What such a job shows of its bytes**, with `T` workers and `n` tasks: `J` the job's bytes, `R` those that every claim reads besides its slot, `e` the memory at the
dispatch's start, `Q c d` what claim `c` leaves in its bytes `O c`. -/
structure Ok (T n : Nat) (J R : BitVec 64 → Prop) (O : Claim → BitVec 64 → Prop) (Q : Claim → DataMem → Prop) (e : DataMem) : Prop where
  word : 8 ≤ s.size
  apart : ∀ w w', w < T → w' < T → w ≠ w' → ∀ q, s.Line w q → ¬ s.Line w' q
  line : ∀ w q, w < T → s.Line w q → J q ∧ ¬ R q
  out : ∀ c q, ClaimOf T n c → O c q → ¬ R q ∧ ∀ w < T, ¬ s.Line w q
  outApart : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, O c q → ¬ O c' q
  post : ∀ c d d', ClaimOf T n c → Q c d → (∀ q, O c q → d'.get? q = d.get? q) → Q c d'
  blocks : ∀ w d d', (∀ q, s.Line w q → d'.get? q = d.get? q) → s.blocks w d' = s.blocks w d
  holds : ∀ w v d d', s.Holds w v d → (∀ q, s.Line w q ∨ InWords (s.blocks w d) q → d'.get? q = d.get? q) → s.Holds w v d'
  init : ∀ w < T, wordOf e (s.at_ w) 8 = emptyWord

end WSlot

end

public section

namespace WSlot
variable {α : Type} {s : WSlot α} {T n : Nat} {J R : BitVec 64 → Prop} {O : Claim → BitVec 64 → Prop} {Q : Claim → DataMem → Prop} {e : DataMem}

theorem val_append (ks : List Claim) (c : Claim) : s.val (ks ++ [c]) = s.claim (s.val ks) c := by simp [val]

/-- The first word of a slot is read from its line. -/
theorem first_eq (h8 : 8 ≤ s.size) {w : Nat} {d d' : DataMem} (h : ∀ q, s.Line w q → d'.get? q = d.get? q) :
    wordOf d' (s.at_ w) 8 = wordOf d (s.at_ w) 8 :=
  wordOf_congr fun i hi ↦ h _ (by
    show InRange _ _ _
    unfold InRange
    rw [show s.at_ w + BitVec.ofNat 64 i - s.at_ w = BitVec.ofNat 64 i by rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))

/-- The slot's line tells its blocks. -/
theorem Ok.held (h : s.Ok T n J R O Q e) (w : Nat) (d d' : DataMem) (hd : ∀ q, s.Line w q → d'.get? q = d.get? q) : s.slots.H w d' = s.slots.H w d := by
  show (if _ then _ else _) = if _ then _ else _
  rw [first_eq h.word hd, h.blocks w d d' hd]

/-- **The claims share nothing but their worker's slot.** -/
theorem Ok.use (h : s.Ok T n J R O Q e) : SlotUse T n J s.slots (fun _ ↦ R) (s.Wr O) (fun c _ ↦ Q c) e where
  apart c c' hc hc' ha q hW hq := by
    rcases hW with hW | hW
    · rcases hq with (hq | hq) | hq
      · by_cases hw : c.worker = c'.worker
        · exact ⟨hw, hW⟩
        · exact absurd hq (h.apart _ _ hc.2.2 hc'.2.2 hw q hW)
      · exact absurd hW ((h.out c' q hc' hq).2 _ hc.2.2)
      · exact absurd hq (h.line _ q hc.2.2 hW).2
    · rcases hq with (hq | hq) | hq
      · exact absurd hq ((h.out c q hc hW).2 _ hc'.2.2)
      · exact absurd hq (h.outApart c c' hc hc' ha q hW)
      · exact absurd hq (h.out c q hc hW).1
  mine c w q hc hw hW hV := by
    rcases hW with hW | hW
    · exact Classical.byContradiction fun hne ↦ h.apart _ _ hc.2.2 hw hne q hW hV
    · exact absurd hV ((h.out c q hc hW).2 w hw)
  sub _ _ _ hq := .inl hq
  slot w q hw hq := (h.line w q hw hq).1
  frame c _ d d' hc hQ hd := h.post c d d' hc hQ fun q hq ↦ hd q (.inl ⟨.inr (.inr hq), (h.out c q hc hq).2 _ hc.2.2⟩)
  blocks w d d' hd := h.held w d d' fun q hq ↦ hd q (.inl hq)
  stay := Slots.stays h.held
  keep w ks d d' hI hd := by
    have hw := first_eq (w := w) h.word fun q hq ↦ hd q (.inl hq)
    show s.After w ks d'
    have hI : s.After w ks d := hI
    unfold After at hI ⊢
    by_cases hk : ks = []
    · rw [ite_eq_left hk] at hI ⊢
      rw [hw]; exact hI
    · rw [ite_eq_right hk] at hI ⊢
      refine ⟨by rw [hw]; exact hI.1, h.holds w _ d d' hI.2 fun q hq ↦ hd q (hq.imp_right fun hq ↦ ?_)⟩
      show InWords (if _ then _ else _) q
      rwa [ite_eq_right hI.1]
  init w hw := ⟨ite_eq_left (h.init w hw), by show s.After w [] e; unfold After; rw [ite_eq_left rfl]; exact h.init w hw⟩

section
variable [Host] {rt : Runtime} {S off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- **What a dispatch of claims on their workers' slots leaves**, where the claims leave the workers' scratches alone: the slots after a tiling of the tasks; a slot's blocks are live,
lie in memory that the runtime could hand out at the dispatch's start, and are neither another slot's nor the workers' scratch lines. -/
theorem _root_.ProverAsm.Runtime.SlotReal.outS [Kraken.Labels] {D : Disp} {A : Prop} {K : Slots} {W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost} {M : DataMem}
    (h : SlotReal D False A K W Q γ M) : ∃ cs, Tiles D.T D.first D.job.tasks cs ∧
      (∀ w < D.T, K.I w (cs.filter (·.worker == w)) M ∧ ∀ b ∈ K.H w M, b ∈ γ.rt.live ∧ (∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.m.dmem q) ∧
        (∀ w' < D.T, w' ≠ w → b ∉ K.H w' M) ∧ ∀ w' < D.T, b ∉ lineTok (D.lines w')) ∧ LocalReal D False W Q γ M := by
  obtain ⟨cs, gs, h1, h2, h3, h4⟩ := h
  refine ⟨cs, h1, ?_, h3.mono fun _ _ h ↦ h.1, h4⟩
  obtain ⟨ks, gs', l, k1, k2, k3, k4, -⟩ := h3
  obtain rfl := k1.eq_of_subset h1 fun c hc ↦ (k2 c hc).1.2.1
  refine fun w hw ↦ ⟨(h2 w hw).1, fun b hb ↦ ?_⟩
  obtain ⟨⟨c, hc, hcw, hbc⟩, b1, b2⟩ := (h2 w hw).2 b hb
  rw [← (k2 c hc).1.2.2] at hbc
  refine ⟨b1, b2, fun w' hw' hne hb' ↦ ?_, fun w' hw' hl ↦ ((k2 c hc).2 b hbc).2.1 w' hw' (by rw [(k4 id).1 w' hw']; exact hl)⟩
  obtain ⟨⟨c', hc', hcw', hbc'⟩, -⟩ := (h2 w' hw').2 b hb'
  rw [← (k2 c' hc').1.2.2] at hbc'
  exact k3 c hc c' hc' (fun e ↦ hne (by rw [← hcw, ← hcw', e])) b hbc hbc'

/-- **The dispatch of such a job**, from its opening to the end of the site's wait: a claim stops, or the site is at `out` in a state of `I`, the wait over. Then there are
claims `cs` that tile the tasks; each has done its part; worker `w`'s slot is empty if it ran none of them and else holds the state after its own, in their order; and its
blocks are live and lie in memory that the runtime could hand out at the dispatch's start. -/
theorem Ok.dispatch (hd : DrainSpecMachine rt S cell off) (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) {ids : Prop}
    {N : Claim → Nat} (h : s.Ok T job.tasks J R O Q m.dmem)
    (hrun : EachCause (fun h s' ↦ @ClaimRunSlots h rt S T tbs ids job cell J s.slots (fun _ ↦ R) (s.Wr O) (fun c _ ↦ Q c) N s' m.dmem) stop)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J (fun _ ↦ R) (s.Wr O))
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ cs γ, Tiles T 0 job.tasks cs ∧ (∀ c ∈ cs, Q c st.data.dmem) ∧
        (∀ w < T, s.After w (cs.filter (·.worker == w)) st.data.dmem ∧ ∀ b ∈ s.slots.H w st.data.dmem, b ∈ γ.rt.live ∧
          ∀ q, InRange b.1 b.2 q → RtMem σ T lines m.dmem q) ∧
        LocalReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False (s.Wr O) (fun c _ ↦ Q c) γ st.data.dmem) o := by
  refine (ClaimRunSlots.dispatch_each hd hA hrun h.use hJ hhu hnw).mono fun st hs ↦ hs.imp_right fun ⟨h1, h2, h3, γ, h4⟩ ↦ ⟨h1, h2, h3, ?_⟩
  obtain ⟨cs, gs, h5, h6, h7, h8⟩ := h4.out
  exact ⟨cs, γ, h5, h6, fun w hw ↦ ⟨(h7 w hw).1, fun b hb ↦ ((h7 w hw).2 b hb).2⟩, h8⟩

#guard_axioms Ok.dispatch

end

end WSlot

end

end ProverX64V3Clmul.KeccakGkr.Layer
