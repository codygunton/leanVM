module

public import ProverAsm.Runtime.OnceCell
public import ProverAsm.Runtime.Placed
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.X64.CallRule

/-! # Jobs whose claims share a `Once` cell

`OnceJob`: a `LocalJob` whose claims also share an `OnceCell`. Claims share nothing else that one of them writes. The cell's phase (`OncePh`) is the auxiliary state of
`CodeStepsG`: `cold` (the word INCOMPLETE, the value's bytes as at the dispatch's start), `run c` (claim `c` has the call of `Once::call` open and runs the
initializer), `built o hs` (the word COMPLETE, the value built, its blocks `hs`; claim `o` built it, or it was built before the dispatch).

**The transfer.** While claim `c` runs the initializer, the value's bytes are in its footprint and its blocks in its hands. At the publication both go to every
claim that sees the word COMPLETE: from then on they are in no claim's written bytes, so they stay as they are. For the memory's account the bytes count as claim
`c`'s written bytes (`OncePh.W`), and the blocks as blocks that claim `c` keeps at its return (`OncePh.Q`); so `SlotJob`'s lemmas on one segment apply.

`OnceJob.safe`: such a job is safe on the machine. At its END (`CellPost`) no call is open: the cell is as it was, or built. -/

namespace ProverAsm.Runtime

open NativeRustcX64 LocalJob

@[expose] public section

/-- The bytes of the cell: its word and its value's. -/
def OnceCell.A (O : OnceCell) (q : BitVec 64) : Prop := InRange O.a 4 q ∨ O.V q

/-- The bytes of the cell and the job's bytes `O.Z`: no block of a claim has one. -/
def OnceCell.B (O : OnceCell) (q : BitVec 64) : Prop := O.A q ∨ O.Z q

/-- Data memory at the dispatch's start off what the pool and the runtime use. -/
def Free [Kraken.Labels] (D : Disp) (q : BitVec 64) : Prop := ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
  ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

/-- The bytes of the published value with the blocks `hs`. -/
def OnceCell.Val (O : OnceCell) (hs : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := InRange O.a 4 q ∨ O.V q ∨ InWords hs q

/-- **The phase of the cell** (see the module's docstring). -/
inductive OncePh where
  | cold
  | run (c : Claim)
  | built (o : Option Claim) (hs : List (BitVec 64 × Nat))

namespace OncePh

/-- The claim that built the value or builds it. -/
def owner : OncePh → Option Claim
  | cold => none
  | run c => some c
  | built o _ => o

/-- The blocks of the published value that still count as in claim `c`'s hands. -/
def kept (g : OncePh) (c : Claim) : List (BitVec 64 × Nat) :=
  match g with
  | built (some c') hs => if c' = c then hs else []
  | _ => []

/-- The bytes that count as written by claim `c`. -/
def W (g : OncePh) (O : OnceCell) (W : Claim → BitVec 64 → Prop) (c : Claim) (q : BitVec 64) : Prop := W c q ∨ g.owner = some c ∧ O.A q

/-- What claim `c` leaves at its return with the blocks `bs`, those of the value that it published among them and none of its own `bs'`. -/
def Q (g : OncePh) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (c : Claim) (bs : List (BitVec 64 × Nat)) (M : DataMem) : Prop :=
  ∃ bs', bs = bs' ++ g.kept c ∧ (∀ b ∈ bs', b ∉ g.kept c) ∧ Q c bs' M

/-- What claim `c` may read besides its stack, its worker's number and its blocks. -/
def rd (g : OncePh) (O : OnceCell) (R : Claim → BitVec 64 → Prop) (c : Claim) (q : BitVec 64) : Prop :=
  R c q ∨ ∃ o hs, g = built o hs ∧ O.Val hs q

/-- What it may write besides its stack and its blocks. -/
def wr (g : OncePh) (O : OnceCell) (W : Claim → BitVec 64 → Prop) (c : Claim) (q : BitVec 64) : Prop := W c q ∨ g = run c ∧ O.V q

/-- The ghost state without the published blocks in the hands of `c`'s worker. -/
def trim (g : OncePh) (c : Claim) (γ : Ghost) : Ghost :=
  { γ with tok := fun v ↦ if v = c.worker then (γ.tok v).filter (fun b ↦ decide (b ∉ g.kept c)) else γ.tok v }

/-- The mode of claim `c` fits the phase. -/
def Fits (g : OncePh) (O : OnceCell) (c : Claim) : OnceMode → Prop
  | .closed => g ≠ run c
  | .run o => g = run c ∧ reg o.m .rdi = O.a
  | .seen hs => ∃ o, g = built o hs

/-- A segment of claim `c` leaves the phase, opens the call, or publishes. -/
def Move (c : Claim) (g g' : OncePh) : Prop := g' = g ∨ g = cold ∧ g' = run c ∨ ∃ hs, g = run c ∧ g' = built (some c) hs

/-- **What a phase says** of memory `M`, the ghost state `γ` and the counts `s` of the claims' segments. A block that was published during the dispatch is live, made
of memory that blocks come from, and in the hands of its builder's worker until the builder has returned. -/
def Ok [Kraken.Labels] (D : Disp) (U : Prop) (O : OnceCell) (W : Claim → BitVec 64 → Prop) (n : Claim → Nat) (M : DataMem) (γ : Ghost) (s : Claim → Nat) :
    OncePh → Prop
  | cold => WordAt M O.a 4 3 ∧ ∀ q, O.V q → M.get? q = D.mem.get? q
  | run c => OnceRunning M O.a ∧ ClaimOf D.T D.job.tasks c ∧ s c ≠ 0 ∧ s c < n c
  | built none hs => O.Built hs M ∧ O.Built hs D.mem ∧ ∀ q, InWords hs q → Free D q ∧ ∀ c, ClaimOf D.T D.job.tasks c → ¬ W c q
  | built (some c) hs => O.Built hs M ∧ ClaimOf D.T D.job.tasks c ∧ s c ≠ 0 ∧ ∀ b ∈ hs, b ∈ γ.rt.live ∧ (∀ q, InRange b.1 b.2 q → S0 D q) ∧
      (U ∨ b ∉ lineTok (D.lines c.worker)) ∧ ∀ v < D.T, b ∈ γ.tok v → v = c.worker ∧ s c < n c

end OncePh

/-- **The bytes of a job with an `Once` cell**: the claims' own bytes, which are apart from each other (`SlotShape` without slots) and from the cell; the cell is
data memory off what the pool and the runtime use, that no part of the pool's code reads; its word is `3`, or `0` with the value built, at the dispatch's start; `read`:
the blocks and the value are read from the value's bytes and blocks. `errno`: the GOT slot that `Once::call`'s prologue loads. -/
structure OnceShape [Kraken.Labels] (D : Disp) (O : OnceCell) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat) : Prop extends SlotShape D .none R W Q n where
  cell : ∀ q, O.A q → Free D q
  cellFixed : ∀ q, O.A q → ¬ D.Fixed q
  cellOff : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → ¬ O.A q
  word : ∀ q, InRange O.a 4 q → ¬ O.V q
  noWrap : NoWrap O.a 4
  align : O.a.toNat % 4 = 0
  errno : Mapped D.mem (gotAddr "__errno_location") 8 ∧ NoWrap (gotAddr "__errno_location") 8 ∧ Apart O.a 4 (gotAddr "__errno_location") 8 ∧
    ∀ q, InRange (gotAddr "__errno_location") 8 q → ¬ D.Stacks q ∧ ¬ RtMem D.σ D.T D.lines D.mem q
  read : ∀ d d', (∀ q, O.V q ∨ InWords (O.H d) q → d'.get? q = d.get? q) → O.H d' = O.H d ∧ (O.I d → O.I d')
  entry : WordAt D.mem O.a 4 3 ∨ O.Built (O.H D.mem) D.mem ∧ ∀ q, InWords (O.H D.mem) q → Free D q ∧
    GotApart q 1 ∧ ∀ c, ClaimOf D.T D.job.tasks c → ¬ W c q ∧ ¬ R c q
  other : ∀ q, O.Z q → Free D q
  entryOff : O.Built (O.H D.mem) D.mem → ∀ q, InWords (O.H D.mem) q → ¬ O.Z q

section
variable [Kraken.Labels] {D : Disp} {U A : Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {M : DataMem} {γ : Ghost} {g : OncePh}

omit [Kraken.Labels] in
theorem OncePh.trim_nil {c : Claim} (h : g.kept c = []) : g.trim c γ = γ := by
  obtain ⟨rt, tok, gone⟩ := γ
  unfold OncePh.trim
  rw [h]
  congr 1
  funext v
  split <;> simp

omit [Kraken.Labels] in
theorem OncePh.trim_sub {c : Claim} {v : Nat} {b : BitVec 64 × Nat} (h : b ∈ (g.trim c γ).tok v) : b ∈ γ.tok v := by
  simp only [OncePh.trim] at h
  split at h
  · exact (List.mem_filter.1 h).1
  · exact h

omit [Kraken.Labels] in
theorem OncePh.trim_tok {c : Claim} {b : BitVec 64 × Nat} : b ∈ (g.trim c γ).tok c.worker ↔ b ∈ γ.tok c.worker ∧ b ∉ g.kept c := by
  simp [OncePh.trim, List.mem_filter]

omit [Kraken.Labels] in
theorem OncePh.trim_other {c : Claim} {v : Nat} (h : v ≠ c.worker) : (g.trim c γ).tok v = γ.tok v := by
  simp [OncePh.trim, h]

omit [Kraken.Labels] in
/-- The blocks that count as in a claim's hands are the published ones. -/
theorem OncePh.of_kept {c : Claim} {b : BitVec 64 × Nat} (h : b ∈ g.kept c) : ∃ hs, g = .built (some c) hs ∧ b ∈ hs := by
  unfold OncePh.kept at h
  split at h
  · split at h
    · next e => exact ⟨_, by rw [e], h⟩
    · cases h
  · cases h

omit [Kraken.Labels] in
theorem OncePh.kept_self {c : Claim} {hs : List (BitVec 64 × Nat)} : (OncePh.built (some c) hs).kept c = hs := by simp [OncePh.kept]

omit [Kraken.Labels] in
theorem OncePh.kept_other {c c' : Claim} {g' : OncePh} (hm : OncePh.Move c' g g') (hne : c ≠ c') : g'.kept c = g.kept c := by
  rcases hm with rfl | ⟨rfl, rfl⟩ | ⟨hs, rfl, rfl⟩ <;> simp [OncePh.kept, Ne.symm hne]

/-- A claim that has taken no step published nothing. -/
theorem OncePh.kept_zero {s : Claim → Nat} (h : g.Ok D U O W n M γ s) {c : Claim} (hs : s c = 0) : g.kept c = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun b hb ↦ ?_
  obtain ⟨hs', rfl, -⟩ := OncePh.of_kept hb
  exact h.2.2.1 hs

/-- **At each phase the job's bytes are apart as without a cell**: the cell's bytes are those of the claim that built the value. -/
theorem OnceShape.at (J : OnceShape D O R W Q n) (g : OncePh) : SlotShape D .none R (g.W O W) (g.Q Q) n where
  pos := J.pos
  apart c c' hc hc' hra q h h' := by
    rcases h with h | ⟨h, ha⟩
    · rcases h' with (h' | ⟨-, ha⟩) | h'
      · exact J.apart c c' hc hc' hra q h (.inl h')
      · exact absurd ha (J.cellOff c q hc (.inr h))
      · exact J.apart c c' hc hc' hra q h (.inr h')
    · rcases h' with (h' | ⟨h', -⟩) | h'
      · exact absurd ha (J.cellOff c' q hc' (.inr h'))
      · exact absurd (Option.some.inj (h.symm.trans h')) (ne_of_apart hc.1 hc'.1 hra)
      · exact absurd ha (J.cellOff c' q hc' (.inl h'))
  mine _ _ _ _ _ _ h := h.elim
  bytes c q hc h := by
    rcases h with h | h | ⟨-, h⟩
    · exact J.bytes c q hc (.inl h)
    · exact J.bytes c q hc (.inr h)
    · exact J.cell q h
  slot _ _ _ h := h.elim
  fixed c q hc h := h.elim (J.fixed c q hc) fun h ↦ J.cellFixed q h.2
  frame c bs d d' hc h he := by
    obtain ⟨bs', rfl, hn, h⟩ := h
    refine ⟨bs', rfl, hn, J.frame c bs' d d' hc h fun q hq ↦ he q ?_⟩
    rcases hq with ⟨hq, hv⟩ | ⟨b, hb, hb', hq⟩
    · exact .inl ⟨hq.imp_right .inl, hv⟩
    · exact .inr ⟨b, List.mem_append_left _ hb, hb', hq⟩
  blocks := J.blocks
  keep := J.keep
  init := J.init

/-- A phase holds in each memory with the same bytes of the cell and of the published blocks. -/
theorem OncePh.Ok.congr (J : OnceShape D O R W Q n) {s : Claim → Nat} (h : g.Ok D U O W n M γ s) {M' : DataMem}
    (he : ∀ q, O.A q ∨ (∃ o hs, g = .built o hs ∧ InWords hs q) → M'.get? q = M.get? q) : g.Ok D U O W n M' γ s := by
  have word : ∀ {v}, WordAt M O.a 4 v → WordAt M' O.a 4 v := fun h ↦ wordAt_congr h fun i hi ↦
    he _ (.inl (.inl (inRange_add0 hi (by decide))))
  have bl : ∀ {hs}, (∀ q, InWords hs q → M'.get? q = M.get? q) → O.Built hs M → O.Built hs M' := by
    rintro hs hh ⟨h1, rfl, h3⟩
    obtain ⟨e1, e2⟩ := J.read M M' fun q hq ↦ hq.elim (fun hq ↦ he q (.inl (.inr hq))) (hh q)
    exact ⟨word h1, e1, e2 h3⟩
  match g, h, he with
  | .cold, h, he => exact ⟨word h.1, fun q hq ↦ (he q (.inl (.inr hq))).trans (h.2 q hq)⟩
  | .run c, h, he => exact ⟨h.1.imp word word, h.2⟩
  | .built none hs, h, he => exact ⟨bl (fun q hq ↦ he q (.inr ⟨_, _, rfl, hq⟩)) h.1, h.2⟩
  | .built (some c) hs, h, he => exact ⟨bl (fun q hq ↦ he q (.inr ⟨_, _, rfl, hq⟩)) h.1, h.2⟩

/-- The footprint of a claim at the phase `g`. -/
def oWr (D : Disp) (U : Prop) (O : OnceCell) (W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (g : OncePh) : BitVec 64 → Prop :=
  jWr D U (g.wr O W) c m0 (g.trim c γ)
def oRd (D : Disp) (U : Prop) (O : OnceCell) (R W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (g : OncePh) : BitVec 64 → Prop :=
  jRd D U (g.rd O R) (g.wr O W) c m0 (g.trim c γ)

omit [Kraken.Labels] in
theorem oWr_le {c : Claim} {m0 : MachineData} {q : BitVec 64} (h : oWr D U O W c m0 γ g q) : jWr D U (g.W O W) c m0 γ q := by
  rcases h with (h | ⟨rfl, h⟩) | h | h | ⟨b, hb, h⟩
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨rfl, .inr h⟩)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨b, OncePh.trim_sub hb, h⟩))

omit [Kraken.Labels] in
theorem oRd_le {c : Claim} {m0 : MachineData} {q : BitVec 64} (h : oRd D U O R W c m0 γ g q) :
    jRd D U R (g.W O W) c m0 γ q ∨ ∃ o hs, g = .built o hs ∧ O.Val hs q := by
  rcases h with (h | h) | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (oWr_le h)))

/-- The bytes of a claim's own count as written by more claims, and its fact as another one, where no claim that returned is concerned. -/
theorem SlotJob.Rep.phase {K : Slots} {W' : Claim → BitVec 64 → Prop} {Q' : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    {s : DataMem × (Claim → Nat)} (h : SlotJob.Rep D U A K R W Q n M γ s) (hW : ∀ c q, W c q → W' c q)
    (hQ : ∀ c bs, s.2 c = n c → Q c bs M → Q' c bs M) : SlotJob.Rep D U A K R W' Q' n M γ s := by
  obtain ⟨L, gs, h1, h2, h3, h4, h5, h6, h7⟩ := h.kept
  exact ⟨h.ghost, h.local_, h.gone, fun q hq ↦ h.same q fun h' ↦ hq (h'.imp_right (Or.imp_right (Or.imp_right fun ⟨c, a, b, e⟩ ↦ ⟨c, a, b, hW c q e⟩))),
    h.mono, h.unused, L, gs, h1, h2, h3, h4, h5, fun c hc hn ↦ hQ c _ hn (h6 c hc hn), h7⟩

end

section
variable [Host] {D : Disp} {U A : Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {M : DataMem} {γ : Ghost} {g : OncePh}

/-- The shared memory, the ghost state and the phase after the segments that `s` counts. `new`: but for a value built before the dispatch, the word was INCOMPLETE
at its start. -/
structure ORep (D : Disp) (U A : Prop) (O : OnceCell) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop)
    (n : Claim → Nat) (M : DataMem) (γ : Ghost) (g : OncePh) (s : DataMem × (Claim → Nat)) : Prop where
  rep : SlotJob.Rep D U A .none R (g.W O W) (g.Q Q) n M γ s
  new : (∀ hs, g ≠ .built none hs) → WordAt D.mem O.a 4 3
  ok : g.Ok D U O W n M γ s.2

/-- Claim `c` runs alone on its worker. -/
def Sole (D : Disp) (n s : Claim → Nat) (c : Claim) : Prop := ∀ x, ClaimOf D.T D.job.tasks x → x.worker = c.worker → x ≠ c → s x ≠ 0 → s x = n x

variable {s : DataMem × (Claim → Nat)} {c : Claim} {m0 : MachineData}

/-- Data memory at the entry off what the pool and the runtime use stays so. -/
theorem ORep.plain (h : ORep D U A O R W Q n M γ g s) {q : BitVec 64} (hm : (D.mem.get? q).isSome) (hr : ¬ RtMem D.σ D.T D.lines D.mem q) :
    (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ∀ w < D.T, ¬ InWords (γ.tok w) q := h.rep.plain (fun h ↦ hr (src_iff.1 h)) hm

/-- **The published value is there to read**: data memory that nobody else uses. -/
theorem ORep.val (E : LocalJob.EntryOk D) (J : OnceShape D O R W Q n) (h : ORep D U A O R W Q n M γ g s) {o : Option Claim} {hs : List (BitVec 64 × Nat)}
    (hg : g = .built o hs) {q : BitVec 64} (hq : O.Val hs q) : (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧ ¬ D.Local q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  have stat : Free D q → (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧ ¬ D.Local q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := fun ⟨a1, a2, a3, a4, a5⟩ ↦
    let p := h.plain a2 a3
    ⟨p.1, p.2.1, p.2.2.1, a4, a1, a5⟩
  subst hg
  rcases hq with hq | hq | hq
  · exact stat (J.cell q (.inl hq))
  · exact stat (J.cell q (.inr hq))
  · have ok := h.ok
    match o, ok with
    | none, ok => exact stat (ok.2.2 q hq).1
    | some c, ok =>
      obtain ⟨b, hb, hq⟩ := hq
      obtain ⟨h1, h2, -⟩ := ok.2.2.2 b hb
      obtain ⟨b1, b2, b3⟩ := SlotJob.live_plain h.rep.ghost h1 hq
      exact ⟨b1, b2, b3, fun h ↦ (E.bar q h).2.2.1 (src_iff.1 (h2 q hq)), fun h ↦ E.loc_src h (h2 q hq), fun w hw h ↦ E.cell_src hw h (h2 q hq)⟩

/-- **No claim writes the cell**, but the one that runs the initializer, which writes the value's bytes. -/
theorem ORep.cell_off (J : OnceShape D O R W Q n) (h : ORep D U A O R W Q n M γ g s) (hc : ClaimOf D.T D.job.tasks c)
    (hstk : rspOf m0 = D.stk c.worker) {q : BitVec 64} (hq : O.A q) (hV : g = .run c → ¬ O.V q) : ¬ oWr D U O W c m0 γ g q := by
  obtain ⟨a1, a2, a3, -, a5⟩ := J.cell q hq
  rintro ((h1 | ⟨h1, h2⟩) | h1 | ⟨-, h1⟩ | ⟨b, hb, -, h1⟩)
  · exact J.cellOff c q hc (.inr h1) hq
  · exact hV h1 h2
  · exact a1 (scratch_local hstk hc h1)
  · exact a5 _ hc.2.2 h1
  · exact (h.plain a2 a3).2.2.2 _ hc.2.2 ⟨b, OncePh.trim_sub hb, h1⟩

/-- **While the value is not published no claim touches the word.** -/
theorem ORep.word_off (J : OnceShape D O R W Q n) (h : ORep D U A O R W Q n M γ g s) (hc : ClaimOf D.T D.job.tasks c)
    (hstk : rspOf m0 = D.stk c.worker) (hg : ∀ o hs, g ≠ .built o hs) {q : BitVec 64} (hq : InRange O.a 4 q) :
    ¬ oRd D U O R W c m0 γ g q ∧ ¬ oWr D U O W c m0 γ g q := by
  have hw := h.cell_off J (U := U) (m0 := m0) hc hstk (.inl hq) fun _ ↦ J.word q hq
  refine ⟨?_, hw⟩
  rintro ((h1 | ⟨o, hs, h1, -⟩) | h1 | h1)
  · exact J.cellOff c q hc (.inl h1) (.inl hq)
  · exact hg o hs h1
  · exact (J.cell q (.inl hq)).1 (.inr (.inl (.inr ⟨h1.1, _, hc.2.2, h1.2⟩)))
  · exact hw h1

/-- **No claim writes the published value.** -/
theorem ORep.val_off (E : LocalJob.EntryOk D) (J : OnceShape D O R W Q n) (h : ORep D U A O R W Q n M γ g s) (hc : ClaimOf D.T D.job.tasks c)
    (hstk : rspOf m0 = D.stk c.worker) (hso : Sole D n s.2 c) {o : Option Claim} {hs : List (BitVec 64 × Nat)} (hg : g = .built o hs)
    {q : BitVec 64} (hq : O.Val hs q) : ¬ oWr D U O W c m0 γ g q := by
  have hA : O.A q → ¬ oWr D U O W c m0 γ g q := fun h' ↦ h.cell_off J (U := U) (m0 := m0) hc hstk h' fun e ↦ by rw [hg] at e; cases e
  subst hg
  rcases hq with hq | hq | hq
  · exact hA (.inl hq)
  · exact hA (.inr hq)
  · have ok := h.ok
    match o, ok, h with
    | none, ok, h =>
      obtain ⟨⟨a1, a2, a3, -, a5⟩, a6⟩ := ok.2.2 q hq
      rintro ((h1 | ⟨h1, -⟩) | h1 | ⟨-, h1⟩ | ⟨b, hb, -, h1⟩)
      · exact a6 c hc h1
      · cases h1
      · exact a1 (scratch_local hstk hc h1)
      · exact a5 _ hc.2.2 h1
      · exact (h.plain a2 a3).2.2.2 _ hc.2.2 ⟨b, OncePh.trim_sub hb, h1⟩
    | some c', ok, h =>
      obtain ⟨b, hb, hq⟩ := hq
      obtain ⟨b1, b2, -, b4⟩ := ok.2.2.2 b hb
      rintro ((h1 | ⟨h1, -⟩) | h1 | ⟨-, h1⟩ | ⟨b', hb', -, h1⟩)
      · exact (J.bytes c q hc (.inr h1)).2.2.1 (src_iff.1 (b2 q hq))
      · cases h1
      · exact E.loc_src (scratch_local hstk hc h1) (b2 q hq)
      · exact E.cell_src hc.2.2 h1 (b2 q hq)
      · obtain ⟨h2, h3⟩ := OncePh.trim_tok.1 hb'
        obtain rfl := live_eq h.rep.ghost b1 (h.rep.ghost.2.1 _ hc.2.2 b' h2) hq h1
        obtain ⟨e1, e2⟩ := b4 _ hc.2.2 h2
        have e : c' = c := Classical.byContradiction fun hne ↦ by
          have := hso c' ok.2.1 e1.symm hne ok.2.2.1
          omega
        subst e
        exact h3 (by rw [OncePh.kept_self]; exact hb)

end

/-! ## The job -/

/-- What a segment of claim `c` did up to the call or the load at its end: it wrote its own bytes, and unmapped none. -/
def OwnRun (D : Disp) (U : Prop) (W' : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (d d' : DataMem) : Prop :=
  SameOutside d d' (fun q ↦ jWr D U W' c m0 γ q ∧ ¬ D.Id q) ∧ Kept d d'

/-- **The published blocks `hs` are apart from what is claim `c`'s own**, with the blocks `tk` in its worker's hands: data memory in `d`, in none of the claims'
stacks, of the claim's bytes, of its blocks, of the runtime's GOT slots or of the job's bytes `O.Z`. -/
def OnceSeen [Kraken.Labels] (D : Disp) (O : OnceCell) (R W : Claim → BitVec 64 → Prop) (c : Claim) (tk : List (BitVec 64 × Nat)) (d : DataMem) (hs : List (BitVec 64 × Nat)) : Prop :=
  ∀ q, InWords hs q → (d.get? q).isSome ∧ ¬ D.Local q ∧ ¬ R c q ∧ ¬ W c q ∧ ¬ InWords tk q ∧ GotApart q 1 ∧ ¬ O.Z q

/-- **A segment that ends at the cell**, at `st₁`, of a claim at its boundary `i` in the mode `md` with the blocks `tk` in its worker's hands; `Rd`, `Wr` are its
footprint, `Seen` what it is told of the blocks of a value that it finds published. `next` is its next boundary. -/
inductive OnceAt [Host] (D : Disp) (O : OnceCell) (U : Prop) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat))
    (Seen : List (BitVec 64 × Nat) → Prop) (Rd Wr : BitVec 64 → Prop) (next : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop) (st₁ : MachineState) : OnceMode → Prop where
  | load (at_ : AtomicAt Host.exe [(O.a, 4)] st₁)
      (step : step1In Host.exe (fun q ↦ Rd q ∨ InRange O.a 4 q) Wr st₁ fun st' ↦ st'.data.dmem = st₁.data.dmem ∧
        (∀ v, (v = 3 ∨ v = 1 ∨ v = 5) → WordAt st₁.data.dmem O.a 4 v → next tk .closed st') ∧
        ∀ hs, Seen hs → O.Built hs st₁.data.dmem → next tk (.seen hs) st') : OnceAt D O U c m0 tk Seen Rd Wr next st₁ .closed
  | call {S : Nat} {f : Int64} (pc : st₁.pc = Kraken.label! onceCallLabel) (budget : D.rt.budget ≤ S) (stack : StackOk st₁.data (S + onceFrame))
      (sub : ∀ q, scratchRet st₁.data (S + onceFrame) q → scratchRet m0 D.S q) (df : st₁.data.df = false) (align : (rspOf st₁.data).toNat % 16 = 8)
      (cell : reg st₁.data .rdi = O.a) (vt : WordAt st₁.data.dmem (reg st₁.data .rdx + 32#64) 8 f.toBitVec.toNat)
      (vtNoWrap : NoWrap (reg st₁.data .rdx + 32#64) 8)
      (vtOwn : ∀ q, InRange (reg st₁.data .rdx + 32#64) 8 q → Rd q ∧ ¬ scratchRet st₁.data (S + onceFrame) q ∧ ¬ InRange O.a 4 q)
      (own : ∀ q, scratchRet m0 D.S q → Rd q ∧ Wr q)
      (begin : ∀ σ m1, OnceCallback D.rt S σ st₁.data m1 → next tk (.run ⟨S, st₁.data, m1⟩) ⟨m1, f⟩)
      (done : ∀ hs st', Seen hs → O.Built hs st'.data.dmem → RetOf (fun m m' ↦ (∀ g, calleeSaved g = true → m'.regs.get64 g = m.regs.get64 g) ∧ m'.df = false ∧
        Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (scratch m (S + onceFrame)) ∧ HoleKept m m') st₁.data st' → next tk (.seen hs) st') :
      OnceAt D O U c m0 tk Seen Rd Wr next st₁ .closed
  | publish {o : OnceRun} {hs : List (BitVec 64 × Nat)} (budget : D.rt.budget ≤ o.S) (pc : st₁.pc = retOf o.m1) (rsp : rspOf st₁.data = rspOf o.m1 + 8#64)
      (regs : ∀ g, calleeSaved g = true → st₁.data.regs.get64 g = o.m1.regs.get64 g) (df : st₁.data.df = false)
      (frame : ∀ q, InRange (rspOf o.m1) ((rspOf o.m - rspOf o.m1).toNat + 8) q → st₁.data.dmem.get? q = o.m1.dmem.get? q)
      (sub : ∀ q, scratchRet o.m (o.S + onceFrame) q → scratchRet m0 D.S q) (own : ∀ q, scratchRet m0 D.S q → Rd q ∧ Wr q)
      (blocks : O.H st₁.data.dmem = hs) (value : O.I st₁.data.dmem) (mine : ∀ b ∈ hs, b ∈ tk ∧ (U ∨ b ∉ lineTok (D.lines c.worker)))
      (back : ∀ st', st'.pc = retOf o.m → rspOf st'.data = rspOf o.m + 8#64 →
        (∀ g, calleeSaved g = true → st'.data.regs.get64 g = o.m.regs.get64 g) → st'.data.df = false → Kept st₁.data.dmem st'.data.dmem →
        O.Built hs st'.data.dmem → SameOutside st₁.data.dmem st'.data.dmem (fun p ↦ InRange O.a 4 p ∨ scratch o.m (o.S + onceFrame) p) →
        next (tk.filter fun b ↦ decide (b ∉ hs)) (.seen hs) st') : OnceAt D O U c m0 tk Seen Rd Wr next st₁ (.run o)

/-- **A job whose claims share an `Once` cell and nothing else that one of them writes**, by the boundaries `B c m0 i tk md` of claim `c` as in `LocalJob`, `md` what
the claim knows of the cell. In `walk` the claim's footprint may be larger than it asks (`R'`, `W'`), and `tk` has no published block. -/
structure OnceJob [Host] (D : Disp) (U A : Prop) (O : OnceCell) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → OnceMode → MachineState → Prop) : Prop extends OnceShape D O R W Q n where
  start : ∀ c m0 tk, ClaimOf D.T D.job.tasks c →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 → rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) → (∀ q, R c q ∨ W c q → m0.dmem.get? q = D.mem.get? q) →
    KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem m0.dmem → (∃ line, ScratchAt m0.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line) →
    B c m0 0 tk .closed ⟨m0, D.job.entry⟩
  stable : ∀ c m0 i tk md st M', ClaimOf D.T D.job.tasks c → B c m0 i tk md st → (∀ b ∈ tk, Mapped M' b.1 b.2) →
    KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M' →
    (∀ q, D.Local q ∨ R c q ∨ W c q ∨ Scr D.tbs D.off c.worker tk q ∨ O.Rd md (fun _ ↦ False) q → M'.get? q = st.data.dmem.get? q) →
    B c m0 i tk md ⟨{ st.data with dmem := M' }, st.pc⟩
  walk : ∀ c m0 i γ md st (R' W' : Claim → BitVec 64 → Prop), ClaimOf D.T D.job.tasks c → i < n c → B c m0 i (γ.tok c.worker) md st →
    GhostOk D.rt D.T γ st.data.dmem → rspOf m0 = D.stk c.worker →
    (∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q) →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    (¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ.tok c.worker) → (∀ p, InHole p → (D.mem.get? p).isNone → (st.data.dmem.get? p).isNone) →
    (∀ q, O.Rd md (R c) q → R' c q ∨ W' c q) → (∀ q, O.Wr md (W c) q → W' c q) →
    (∀ q, O.Rd md (fun _ ↦ False) q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok c.worker) q) →
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨ OwnRun D U W' c m0 γ st.data.dmem st₁.data.dmem ∧ i + 1 < n c ∧
          OnceAt D O U c m0 (γ.tok c.worker) (OnceSeen D O R W c (γ.tok c.worker) st.data.dmem) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) (B c m0 (i + 1)) st₁ md ∨
        SegPost D U A W' Q n (fun c m0 i tk ↦ B c m0 i tk md) c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn (D.rt.at γ.rt) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) st₁ (SegPost D U A W' Q n (fun c m0 i tk ↦ B c m0 i tk md) c m0 i γ st) ∨
        ReallocIn (D.rt.at γ.rt) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) st₁ (SegPost D U A W' Q n (fun c m0 i tk ↦ B c m0 i tk md) c m0 i γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R' W' c m0 γ) (jWr D U W' c m0 γ) D.stop st₁
          (SegPost D U A W' Q n (fun c m0 i tk ↦ B c m0 i tk md) c m0 i γ st fun _ ↦ False)) st
  done : ∀ c m0 tk md st, ClaimOf D.T D.job.tasks c → B c m0 (n c) tk md st →
    md.open? = none ∧ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line

/-- Claim `c` at its boundary `i`, at the phase `g`. -/
structure OAt [Host] (D : Disp) (U A : Prop) (O : OnceCell) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → OnceMode → MachineState → Prop) (c : Claim) (m0 : MachineData) (i : Nat) (γ : Ghost) (g : OncePh)
    (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → Nat)) : Prop where
  of : ClaimOf D.T D.job.tasks c
  le : i ≤ n c
  cnt : s.2 c = i
  stk : rspOf m0 = D.stk c.worker
  apart : ∀ c', s.2 c' ≠ 0 → c' = c ∨ RangesApart c c'
  past : ∃ ks, SlotJob.Past D n s.2 c ks
  held : i < n c → ∀ b ∈ g.kept c, b ∈ γ.tok c.worker
  mode : ∃ md, on = md.open? ∧ g.Fits O c md ∧ B c m0 i ((g.trim c γ).tok c.worker) md st
  rep : ORep D U A O R W Q n st.data.dmem γ g s

/-- What a claim that waits needs unchanged. -/
def OPriv (D : Disp) (O : OnceCell) (R W : Claim → BitVec 64 → Prop) (c : Claim) (γ : Ghost) (g : OncePh) (q : BitVec 64) : Prop :=
  ClaimOf D.T D.job.tasks c ∧ ((R c q ∨ g.wr O W c q ∨ Scr D.tbs D.off c.worker (γ.tok c.worker) q) ∨ ∃ o hs, g = .built o hs ∧ O.Val hs q)

/-- **The next boundary of claim `c`**, after a segment from `st` to `st'`: what `CodeStepsG.seg` asks. -/
def Reach [Host] (D : Disp) (U A : Prop) (O : OnceCell) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → OnceMode → MachineState → Prop) (c : Claim) (m0 : MachineData) (i : Nat) (γ : Ghost) (g : OncePh)
    (d : DataMem) (s : DataMem × (Claim → Nat)) (fr : BitVec 64 → Prop) (on' : Option OnceRun) (st' : MachineState) : Prop :=
  ∃ γ' g', OAt D U A O R W Q n B c m0 (i + 1) γ' g' on' st' (runSteps ([tick].map (liftStep c)) s) ∧ GhostStep c.worker γ γ' d st'.data.dmem ∧
    g.Move c g' ∧ (∀ q, fr q → γ'.gone q) ∧ (A → Kept d st'.data.dmem) ∧
    (∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ d w → AtRest D.tbs D.off γ' st'.data.dmem w) ∧
    ∀ c', RangesApart c c' → c.worker ≠ c'.worker → ∀ q, OPriv D O R W c' γ g q → st'.data.dmem.get? q = d.get? q

section
variable [Host] {D : Disp} {U A : Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → OnceMode → MachineState → Prop}
  {γ : Ghost} {g : OncePh} {s : DataMem × (Claim → Nat)} {c : Claim} {m0 : MachineData} {i : Nat} {on : Option OnceRun} {st : MachineState}

theorem OAt.sole (h : OAt D U A O R W Q n B c m0 i γ g on st s) : Sole D n s.2 c := fun x hx hw hne hs ↦ by
  obtain ⟨ks, -, h2, h3⟩ := h.past
  exact (h3 x ((h2 x).2 ⟨hx, hw, hne, hs⟩)).1

/-- **One segment of claim `c`**, from its ghost clauses, the phase's facts after it, and its next boundary. -/
theorem OAt.adv (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) (h : OAt D U A O R W Q n B c m0 i γ g on st s) (hi : i < n c) {γ' : Ghost} {g' : OncePh}
    {md' : OnceMode} {bs : List (BitVec 64 × Nat)} {st' : MachineState} {fr : BitVec 64 → Prop} (hmv : g.Move c g') (hmode : g'.Fits O c md')
    (hB : B c m0 (i + 1) ((g'.trim c γ').tok c.worker) md' st') (hkt : i + 1 < n c → ∀ b ∈ g'.kept c, b ∈ γ'.tok c.worker)
    (hg : GhostOk D.rt D.T γ' st'.data.dmem) (hgs : GhostStep c.worker γ γ' st.data.dmem st'.data.dmem) (hfr : ∀ q, fr q → γ'.gone q)
    (huse : ¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ'.tok c.worker) (hmono : A → Kept st.data.dmem st'.data.dmem)
    (hgone : ∀ q, γ'.gone q → γ.gone q ∨ InWords (γ.tok c.worker) q)
    (hnew : ∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker → b ∈ bs ∨ b ∈ γ'.tok c.worker)
    (hbs : ∀ b ∈ bs, b ∈ γ'.rt.live ∧ b ∉ γ'.tok c.worker ∧ (b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker))
    (hhole : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone)
    (hsame : SameOutside st.data.dmem st'.data.dmem (fun q ↦ (jWr D U (g'.W O W) c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone))
    (hQ : if i + 1 = n c then g'.Q Q c bs st'.data.dmem else bs = [])
    (hval : ∀ o hs, g = .built o hs → ∀ q, O.Val hs q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hok : g'.Ok D U O W n st'.data.dmem γ' (runSteps ([tick].map (liftStep c)) s).2) :
    Reach D U A O R W Q n B c m0 i γ g st.data.dmem s fr md'.open? st' := by
  have hc := h.of
  have hgW : ∀ x q, g.W O W x q → g'.W O W x q := by
    rintro x q (h1 | ⟨h1, h2⟩)
    · exact .inl h1
    · refine .inr ⟨?_, h2⟩
      rcases hmv with rfl | ⟨rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
      · exact h1
      · cases h1
      · exact h1
  have hr := h.rep.rep.phase (Q' := g'.Q Q) hgW fun x bs hx ⟨bs', e, h1⟩ ↦ (⟨bs', by
    rw [OncePh.kept_other hmv (c := x) fun e ↦ by rw [e, h.cnt] at hx; omega]; exact ⟨e, h1⟩⟩ : g'.Q Q x bs st.data.dmem)
  have hh : SlotJob.Held D .none c m0 γ := fun _ hb ↦ absurd hb List.not_mem_nil
  have hH : ∀ b ∈ Slots.none.H c.worker m0.dmem, b ∈ Slots.none.H c.worker st.data.dmem := fun _ hb ↦ hb
  have hsame' : SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ (jWr D U (Slots.none.Wr (g'.W O W) m0) c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone) := by
    rw [Slots.wr_none]; exact hsame
  obtain ⟨ks, hks⟩ := h.past
  have hrep := hr.step E (J.at g') hc hi h.cnt h.stk h.apart hh hH (fun _ _ hb ↦ absurd hb List.not_mem_nil) ⟨ks, hks, trivial⟩ hg hgs huse hmono hgone hnew hbs
    hhole hsame' (by rw [Slots.done_none]; exact hQ)
  refine ⟨γ', g', ⟨hc, hi, by rw [run_tick, ite_eq_left rfl, h.cnt], h.stk, fun c' h' ↦ ?_, ⟨ks, hks.congr fun x _ hx ↦ by rw [run_tick, ite_eq_right hx]⟩, hkt,
    ⟨md', rfl, hmode, hB⟩, hrep, fun hn ↦ h.rep.new fun hs e ↦ ?_, hok⟩, hgs, hmv, hfr, hmono, fun w hwT hne ⟨line, h1, h2⟩ ↦ ⟨line, ?_, by rw [hgs.2.1 w hne]; exact h2⟩, fun c' hra hne q ⟨hc', hq⟩ ↦ ?_⟩
  · by_cases e : c' = c
    · exact .inl e
    · rw [run_tick, ite_eq_right e] at h'; exact h.apart c' h'
  · subst e
    rcases hmv with rfl | ⟨e, -⟩ | ⟨_, e, -⟩
    · exact hn hs rfl
    · cases e
    · cases e
  · exact scratchAt_congr h1 (fun q hq ↦ hr.cell_same E (J.at g') hc h.stk hH hsame' hwT hne hq) (mapped_line (γ := γ') (by rw [hgs.2.1 w hne]; exact h2)
      fun b hb ↦ (hg.1.2.1.2.2 b (hg.2.1 w hwT b hb)).1)
  · rcases hq with hq | ⟨o, hs, e, hq⟩
    · refine hr.same_other E (J.at g') hc h.stk hh hH hsame' (m0' := m0) hc' hne hra (fun _ hb ↦ hb) ?_
      rw [Slots.wr_none]
      refine hq.imp_right (Or.imp_left fun h1 ↦ hgW c' q ?_)
      rcases h1 with h1 | ⟨rfl, h1⟩
      · exact .inl h1
      · exact .inr ⟨rfl, .inr h1⟩
    · exact hval o hs e q hq

/-- The ghost state without the published blocks is one too. -/
theorem OncePh.trim_ok {rt : Runtime} {T : Nat} {d : DataMem} (h : GhostOk rt T γ d) : GhostOk rt T (g.trim c γ) d :=
  ⟨h.1, fun v hv b hb ↦ h.2.1 v hv b (trim_sub hb), fun v hv v' hv' hne b hb hb' ↦ h.2.2.1 v hv v' hv' hne b (trim_sub hb) (trim_sub hb'), h.2.2.2⟩

/-- What claim `c` writes at the phase `g` is mapped, not the runtime's, and in no GOT slot. -/
theorem OAt.wr_free (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) (h : OAt D U A O R W Q n B c m0 i γ g on st s) {q : BitVec 64}
    (hq : oWr D U O W c m0 γ g q) : (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
      (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ ¬ D.Fixed q := by
  have hf := h.rep.rep.foot E (J.at g) (m0 := m0) h.of h.stk (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ hb ↦ hb) (q := q)
  rw [Slots.wr_none] at hf
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf (.inr (oWr_le hq))
  exact ⟨h1, h2, h3, h4, h5, h6 (oWr_le hq)⟩

/-- No byte of a GOT slot of the runtime is one that a claim may write. -/
theorem got_of_free {q : BitVec 64} (h : ¬ D.Fixed q) : GotApart q 1 :=
  Classical.byContradiction fun hn ↦ h (.inr (.inr (.inr (.inr (.inr (.inl hn))))))

/-- **The phase holds after a segment that leaves it**, and the published value is as it was. -/
theorem OAt.ok_step (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) (h : OAt D U A O R W Q n B c m0 i γ g on st s) {d' : DataMem} {γ' : Ghost}
    (hsame : SameOutside st.data.dmem d' (fun q ↦ (oWr D U O W c m0 γ g q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone))
    (hlive : ∀ b ∈ γ.rt.live, b ∈ γ'.rt.live ∨ b ∈ (g.trim c γ).tok c.worker)
    (htok : ∀ b ∈ γ'.tok c.worker, b ∈ γ.tok c.worker ∨ b ∉ γ.rt.live) (hoth : ∀ v, v ≠ c.worker → γ'.tok v = γ.tok v)
    (hrun : g = .run c → i + 1 < n c) (hend : i + 1 = n c → ∀ b ∈ g.kept c, b ∉ γ'.tok c.worker) (hi : i < n c) :
    g.Ok D U O W n d' γ' (runSteps ([tick].map (liftStep c)) s).2 ∧
      ∀ o hs, g = .built o hs → ∀ q, O.Val hs q → d'.get? q = st.data.dmem.get? q := by
  have hc := h.of
  have sm : ∀ q, (st.data.dmem.get? q).isSome → ¬ γ.rt.own q → ¬ oWr D U O W c m0 γ g q → d'.get? q = st.data.dmem.get? q := by
    refine fun q h1 h2 h3 ↦ hsame q ?_
    rintro (h4 | h4 | h4)
    · exact h3 h4.1
    · exact h2 h4
    · rw [← Option.not_isSome, h1] at h4; cases h4
  have cellS : ∀ q, O.A q → (g = .run c → ¬ O.V q) → d'.get? q = st.data.dmem.get? q := fun q hq hV ↦
    have p := h.rep.plain (J.cell q hq).2.1 (J.cell q hq).2.2.1
    sm q p.1 p.2.1 (h.rep.cell_off J.toOnceShape hc h.stk hq hV)
  have valS : ∀ o hs, g = .built o hs → ∀ q, O.Val hs q → d'.get? q = st.data.dmem.get? q := fun o hs e q hq ↦
    have p := h.rep.val E J.toOnceShape e hq
    sm q p.1 p.2.1 (h.rep.val_off E J.toOnceShape hc h.stk h.sole e hq)
  refine ⟨?_, valS⟩
  have hcnt := h.cnt
  have wordS : (∀ {v}, WordAt st.data.dmem O.a 4 v → WordAt d' O.a 4 v) := fun hw ↦ wordAt_congr hw fun j hj ↦
    have hq := inRange_add0 (a := O.a) hj (by decide)
    cellS _ (.inl hq) fun _ ↦ J.word _ hq
  have ok := h.rep.ok
  have cong : (∀ q, O.A q → d'.get? q = st.data.dmem.get? q) → g.Ok D U O W n d' γ s.2 := fun hA ↦
    ok.congr J.toOnceShape fun q hq ↦ hq.elim (hA q) fun ⟨o, hs, e, hq⟩ ↦ valS o hs e q (.inr (.inr hq))
  match g, ok, cong, cellS, hrun, hend, hlive, h with
  | .cold, ok, _, cellS, _, _, _, _ => exact ⟨wordS ok.1, fun q hq ↦ (cellS q (.inr hq) fun e ↦ nomatch e).trans (ok.2 q hq)⟩
  | .run c', ok, _, _, hrun, _, _, _ =>
    refine ⟨ok.1.imp wordS wordS, ok.2.1, ?_, ?_⟩
    · rw [run_tick]; split
      · exact Nat.succ_ne_zero _
      · exact ok.2.2.1
    · rw [run_tick]; split
      · next e => subst e; rw [hcnt]; exact hrun rfl
      · exact ok.2.2.2
  | .built none hs, _, cong, cellS, _, _, _, _ => exact cong fun q hq ↦ cellS q hq fun e ↦ nomatch e
  | .built (some c') hs, _, cong, cellS, _, hend, hlive, h =>
    obtain ⟨k1, k2, k3, k4⟩ := cong fun q hq ↦ cellS q hq fun e ↦ nomatch e
    refine ⟨k1, k2, ?_, fun b hb ↦ ?_⟩
    · rw [run_tick]; split
      · exact Nat.succ_ne_zero _
      · exact k3
    obtain ⟨b1, b2, b3, b4⟩ := k4 b hb
    have same : b ∈ γ.tok c.worker → c' = c := fun hbt ↦ Classical.byContradiction fun hne ↦ by
      obtain ⟨e1, e2⟩ := b4 _ hc.2.2 hbt
      have := h.sole c' k2 e1.symm hne k3
      omega
    refine ⟨(hlive b b1).resolve_right fun hbt ↦ ?_, b2, b3, fun v hv hbt ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := OncePh.trim_tok.1 hbt
      obtain rfl := same h1
      exact h2 (by rw [OncePh.kept_self]; exact hb)
    · by_cases e : v = c.worker
      · subst e
        have h1 := (htok b hbt).resolve_right fun h ↦ h b1
        obtain rfl := same h1
        refine ⟨rfl, ?_⟩
        rw [run_tick, ite_eq_left rfl, hcnt]
        have : ¬ i + 1 = n c' := fun e ↦ hend e b (by rw [OncePh.kept_self]; exact hb) hbt
        omega
      · rw [hoth v e] at hbt
        obtain ⟨e1, e2⟩ := b4 v hv hbt
        refine ⟨e1, ?_⟩
        rw [run_tick, ite_eq_right fun e' ↦ e (e1.trans (congrArg _ e'))]
        exact e2

/-- **A segment that leaves the phase**, told without the published blocks. -/
theorem OAt.lift (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) (h : OAt D U A O R W Q n B c m0 i γ g on st s) (hi : i < n c) {md : OnceMode}
    {st' : MachineState} {fr : BitVec 64 → Prop} (hf : g.Fits O c md)
    (hS : SegPost D U A (g.wr O W) Q n (fun c m0 i tk ↦ B c m0 i tk md) c m0 i (g.trim c γ) st fr st') :
    Reach D U A O R W Q n B c m0 i γ g st.data.dmem s fr md.open? st' := by
  obtain ⟨γ₁, bs, hB, hg, hgs, hfr, huse, hA, hgone, hnew, hbs, hhole, hsame, hQ⟩ := hS
  have hc := h.of
  have hG := h.rep.rep.ghost
  have hK := h.held hi
  have hKl : ∀ b ∈ g.kept c, b ∈ γ.rt.live := fun b hb ↦ hG.2.1 _ hc.2.2 b (hK b hb)
  have hKn : ∀ b ∈ g.kept c, b ∉ (g.trim c γ).tok c.worker := fun b hb h' ↦ (OncePh.trim_tok.1 h').2 hb
  have hK1 : ∀ b ∈ g.kept c, b ∉ γ₁.tok c.worker := fun b hb h' ↦ (hgs.2.2.2.2.2.1 b h').elim (hKn b hb) fun h' ↦ h' (hKl b hb)
  have hKl1 : ∀ b ∈ g.kept c, b ∈ γ₁.rt.live := fun b hb ↦ (hgs.2.2.1 b (hKl b hb)).resolve_right (hKn b hb)
  have words : ∀ q, InWords ((g.trim c γ).tok c.worker) q → InWords (γ.tok c.worker) q := fun q ⟨b, hb, hq⟩ ↦ ⟨b, OncePh.trim_sub hb, hq⟩
  -- The published blocks stay in the worker's hands up to the last segment, which leaves them.
  obtain ⟨ex, bk, e1, e2⟩ : ∃ ex bk, (i + 1 = n c → ex = [] ∧ bk = g.kept c) ∧ (i + 1 ≠ n c → ex = g.kept c ∧ bk = []) := by
    by_cases e : i + 1 = n c
    · exact ⟨[], g.kept c, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd e h⟩
    · exact ⟨g.kept c, [], fun h ↦ absurd h e, fun _ ↦ ⟨rfl, rfl⟩⟩
  have exK : ∀ b ∈ ex, b ∈ g.kept c := fun b hb ↦ by
    by_cases e : i + 1 = n c
    · rw [(e1 e).1] at hb; cases hb
    · exact (e2 e).1 ▸ hb
  have bkK : ∀ b ∈ bk, b ∈ g.kept c ∧ i + 1 = n c := fun b hb ↦ by
    by_cases e : i + 1 = n c
    · exact ⟨(e1 e).2 ▸ hb, e⟩
    · rw [(e2 e).2] at hb; cases hb
  have split : ∀ b ∈ g.kept c, b ∈ bk ∨ b ∈ ex := fun b hb ↦ by
    by_cases e : i + 1 = n c
    · exact .inl ((e1 e).2 ▸ hb)
    · exact .inr ((e2 e).1 ▸ hb)
  let γ' : Ghost := ⟨γ₁.rt, fun v ↦ if v = c.worker then γ₁.tok v ++ ex else γ₁.tok v, γ₁.gone⟩
  have tokc : γ'.tok c.worker = γ₁.tok c.worker ++ ex := ite_eq_left rfl
  have toko : ∀ v, v ≠ c.worker → γ'.tok v = γ.tok v := fun v hv ↦ (ite_eq_right hv).trans ((hgs.2.1 v hv).trans (OncePh.trim_other hv))
  have etrim : (g.trim c γ').tok c.worker = γ₁.tok c.worker := by
    show (if c.worker = c.worker then (γ'.tok c.worker).filter _ else _) = _
    have f1 : (γ₁.tok c.worker).filter (fun b ↦ decide (b ∉ g.kept c)) = γ₁.tok c.worker :=
      List.filter_eq_self.2 fun b hb ↦ decide_eq_true fun h ↦ hK1 b h hb
    have f2 : ex.filter (fun b ↦ decide (b ∉ g.kept c)) = [] := List.filter_eq_nil_iff.2 fun b hb ↦ by simp [exK b hb]
    rw [ite_eq_left rfl, tokc, List.filter_append, f1, f2, List.append_nil]
  have hlast : g = .run c → i + 1 < n c := fun e ↦ Classical.byContradiction fun hn ↦ by
    have e' : i + 1 = n c := by omega
    have hd := (J.done c m0 _ md st' hc (e' ▸ hB)).1
    cases md with
    | closed => exact hf e
    | run o => cases hd
    | seen hs => obtain ⟨o, e'⟩ := hf; rw [e] at e'; cases e'
  have htok : ∀ b ∈ γ'.tok c.worker, b ∈ γ.tok c.worker ∨ b ∉ γ.rt.live := fun b hb ↦ by
    rw [tokc] at hb
    exact (List.mem_append.1 hb).elim (fun hb ↦ (hgs.2.2.2.2.2.1 b hb).imp OncePh.trim_sub id) fun hb ↦ .inl (hK b (exK b hb))
  obtain ⟨hok, hval⟩ := h.ok_step E J (γ' := γ') hsame hgs.2.2.1 htok toko hlast (fun e b hb hb' ↦ by
    rw [tokc, (e1 e).1, List.append_nil] at hb'; exact hK1 b hb hb') hi
  refine h.adv E J hi (γ' := γ') (g' := g) (bs := bs ++ bk) (.inl rfl) hf (by rw [etrim]; exact hB) (fun hn b hb ↦ ?_) ⟨hg.1, fun v hv b hb ↦ ?_,
    fun v hv v' hv' hne b hb hb' ↦ ?_, hg.2.2.2⟩ ⟨fun p hp ↦ hgs.1 p fun h' ↦ hp (h'.imp id (words p)), toko, fun b hb ↦ (hgs.2.2.1 b hb).imp id OncePh.trim_sub,
      fun q hq ↦ (hgs.2.2.2.1 q hq).imp id (Or.imp id (words q)), fun b hb hn q hq ↦ (hgs.2.2.2.2.1 b hb hn q hq).imp id (Or.imp id (words q)), htok,
      hgs.2.2.2.2.2.2.1, hgs.2.2.2.2.2.2.2⟩ hfr (fun hu b hb ↦ ?_) hA (fun q hq ↦ (hgone q hq).imp id (words q)) (fun b hb hb' ↦ ?_) (fun b hb ↦ ?_) hhole
    (fun q hq ↦ hsame q fun h' ↦ hq (h'.imp_left fun h' ↦ ⟨oWr_le h'.1, h'.2⟩)) ?_ hval hok
  · rw [tokc, (e2 (by omega)).1]; exact List.mem_append_right _ hb
  · by_cases e : v = c.worker
    · subst e; rw [tokc] at hb
      exact (List.mem_append.1 hb).elim (hg.2.1 _ hv b) fun hb ↦ hKl1 b (exK b hb)
    · exact hg.2.1 v hv b (by rwa [show γ'.tok v = γ₁.tok v from ite_eq_right e] at hb)
  · have key : ∀ w < D.T, w ≠ c.worker → b ∈ γ'.tok c.worker → b ∈ γ'.tok w → False := fun w hw hne h1 h2 ↦ by
      rw [tokc] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · exact hg.2.2.1 _ hc.2.2 w hw (Ne.symm hne) b h1 (by rwa [show γ'.tok w = γ₁.tok w from ite_eq_right hne] at h2)
      · rw [toko w hne] at h2
        exact hG.2.2.1 _ hc.2.2 w hw (Ne.symm hne) b (hK b (exK b h1)) h2
    by_cases e : v = c.worker
    · subst e; exact key v' hv' (Ne.symm hne) hb hb'
    · by_cases e' : v' = c.worker
      · subst e'; exact key v hv e hb' hb
      · rw [show γ'.tok v = γ₁.tok v from ite_eq_right e] at hb
        rw [show γ'.tok v' = γ₁.tok v' from ite_eq_right e'] at hb'
        exact hg.2.2.1 v hv v' hv' hne b hb hb'
  · rw [tokc]; exact List.mem_append_left _ (huse hu b hb)
  · rw [tokc]
    by_cases hk : b ∈ g.kept c
    · exact (split b hk).imp (List.mem_append_right _) (List.mem_append_right _)
    · exact (hnew b hb (hb'.imp id fun h' ↦ OncePh.trim_tok.2 ⟨h', hk⟩)).imp (List.mem_append_left _) (List.mem_append_left _)
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨h1, h2, h3⟩ := hbs b hb
      have e : i + 1 = n c := Classical.byContradiction fun e ↦ by rw [ite_eq_right e] at hQ; rw [hQ] at hb; cases hb
      exact ⟨h1, by rw [tokc, (e1 e).1, List.append_nil]; exact h2, h3.imp id OncePh.trim_sub⟩
    · obtain ⟨h1, h2⟩ := bkK b hb
      exact ⟨hKl1 b h1, by rw [tokc, (e1 h2).1, List.append_nil]; exact hK1 b h1, .inr (hK b h1)⟩
  · by_cases e : i + 1 = n c
    · rw [ite_eq_left e] at hQ ⊢
      exact ⟨bs, by rw [(e1 e).2], fun b hb h' ↦ (hbs b hb).2.2.elim (fun h ↦ h (hKl b h')) (hKn b h'), hQ⟩
    · rw [ite_eq_right e] at hQ ⊢
      rw [hQ, (e2 e).2]; rfl

/-- A worker's own line is in its hands, if its claims do not use it. -/
theorem OAt.lines (h : OAt D U A O R W Q n B c m0 i γ g on st s) (hu : ¬ U) {b : BitVec 64 × Nat} (hb : b ∈ lineTok (D.lines c.worker)) :
    b ∈ (g.trim c γ).tok c.worker := by
  refine OncePh.trim_tok.2 ⟨(h.rep.rep.unused hu).1 _ h.of.2.2 b hb, fun hk ↦ ?_⟩
  obtain ⟨hs, rfl, h1⟩ := OncePh.of_kept hk
  exact (h.rep.ok.2.2.2 b h1).2.2.1.elim hu fun h' ↦ h' hb

/-- The published value in another memory with the same bytes. -/
theorem OnceShape.built (J : OnceShape D O R W Q n) {hs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : O.Built hs d)
    (he : ∀ q, O.Val hs q → d'.get? q = d.get? q) : O.Built hs d' := by
  obtain ⟨h1, rfl, h3⟩ := h
  obtain ⟨e1, e2⟩ := J.read d d' fun q hq ↦ he q (.inr hq)
  exact ⟨wordAt_congr h1 fun i hi ↦ he _ (.inl (inRange_add0 hi (by decide))), e1, e2 h3⟩

/-- A claim's segment that called nothing is one with the same ghost state. -/
theorem OAt.same (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) (h : OAt D U A O R W Q n B c m0 i γ g on st s) (hin : i + 1 < n c) {md : OnceMode}
    {st' : MachineState} (hrun : OwnRun D U (g.wr O W) c m0 (g.trim c γ) st.data.dmem st'.data.dmem) (hf : g.Fits O c md)
    (hB : B c m0 (i + 1) ((g.trim c γ).tok c.worker) md st') : Reach D U A O R W Q n B c m0 i γ g st.data.dmem s (fun _ ↦ False) md.open? st' := by
  obtain ⟨hso, hk⟩ := hrun
  have hw : ∀ q, jWr D U (g.wr O W) c m0 (g.trim c γ) q → _ := fun q hq ↦ h.wr_free E J (q := q) hq
  have hr := h.rep.rep
  refine h.lift E J (by omega) (md := md) hf ⟨g.trim c γ, [], hB, OncePh.trim_ok (ghostOk_congr hr.ghost (fun q hq ↦ hso q fun h' ↦ (hw q h'.1).2.1 hq) hk
      fun l hl j hj ↦ hso _ fun h' ↦ got_of_free (hw _ h'.1).2.2.2.2.2 l hl j hj (BarFix.self _)),
    ⟨fun q _ hq ↦ hk q hq, fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, fun _ hb hn ↦ absurd hb hn, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, rfl, rfl⟩,
    fun _ h ↦ h.elim, fun hu b hb ↦ h.lines hu hb, fun _ ↦ hk, fun _ hq ↦ .inl hq, fun _ hb hb' ↦ .inr (hb'.resolve_left fun h ↦ h hb),
    fun _ hb ↦ absurd hb List.not_mem_nil, fun p _ hn ↦ ?_, fun q hq ↦ hso q fun h' ↦ hq (.inl h'), by rw [ite_eq_right (by omega)]⟩
  rw [hso p fun h' ↦ ?_]
  · exact hn
  · rw [← Option.not_isSome, (hw p h'.1).1] at hn; cases hn

omit [Host] in
/-- The frame of `Once::call` is on the caller's stack. -/
theorem onceFrame_sub {S : Nat} {m : MachineData} {q : BitVec 64} (hq : onceFrameAt m q) :
    scratchRet m (S + onceFrame) q := by
  unfold onceFrameAt InRange at hq
  unfold scratchRet InRange
  simp only [onceFrame] at *
  bv_omega

/-- No worker holds a published block among those that count as its claim's. -/
theorem ORep.val_tok (J : OnceShape D O R W Q n) (h : ORep D U A O R W Q n st.data.dmem γ g s) (hc : ClaimOf D.T D.job.tasks c) (hso : Sole D n s.2 c)
    {o : Option Claim} {hs : List (BitVec 64 × Nat)} (hg : g = .built o hs) {q : BitVec 64} (hq : O.Val hs q) : ¬ InWords ((g.trim c γ).tok c.worker) q := by
  have out : ∀ q, InWords ((g.trim c γ).tok c.worker) q → InWords (γ.tok c.worker) q := fun q ⟨b, hb, hq⟩ ↦ ⟨b, OncePh.trim_sub hb, hq⟩
  have stat : Free D q → ¬ InWords ((g.trim c γ).tok c.worker) q := fun a h' ↦ (h.plain a.2.1 a.2.2.1).2.2.2 _ hc.2.2 (out q h')
  rcases hq with hq | hq | hq
  · exact stat (J.cell q (.inl hq))
  · exact stat (J.cell q (.inr hq))
  subst hg
  have ok := h.ok
  match o, ok, h, stat with
  | none, ok, _, stat => exact stat (ok.2.2 q hq).1
  | some c', ok, h, _ =>
    obtain ⟨b, hb, hq⟩ := hq
    obtain ⟨b1, -, -, b4⟩ := ok.2.2.2 b hb
    rintro ⟨b', hb', h1⟩
    obtain ⟨h2, h3⟩ := OncePh.trim_tok.1 hb'
    obtain rfl := live_eq h.rep.ghost b1 (h.rep.ghost.2.1 _ hc.2.2 b' h2) hq h1
    obtain ⟨e1, e2⟩ := b4 _ hc.2.2 h2
    have e : c' = c := Classical.byContradiction fun hne ↦ by
      have := hso c' ok.2.1 e1.symm hne ok.2.2.1
      omega
    subst e
    exact h3 (by rw [OncePh.kept_self]; exact hb)

/-- **The published blocks are apart from the claim's own bytes and blocks.** -/
theorem ORep.seen (E : LocalJob.EntryOk D) (J : OnceShape D O R W Q n) (h : ORep D U A O R W Q n st.data.dmem γ g s) (hc : ClaimOf D.T D.job.tasks c)
    (hso : Sole D n s.2 c) {o : Option Claim} {hs : List (BitVec 64 × Nat)} (hg : g = .built o hs) :
    OnceSeen D O R W c ((g.trim c γ).tok c.worker) st.data.dmem hs := by
  intro q hq
  have a := h.val E J hg (.inr (.inr hq))
  have b := h.val_tok J hc hso hg (.inr (.inr hq))
  refine ⟨a.1, a.2.2.2.2.1, fun h1 ↦ ?_, fun h1 ↦ ?_, b, ?_, fun h1 ↦ ?_⟩ <;> clear a b <;> subst hg <;> have ok := h.ok
  · match o, ok with
    | none, ok =>
      rcases J.entry with h3 | h3
      · have := h3.2.symm.trans ok.2.1.1.2
        omega
      · exact ((h3.2 q (ok.2.1.2.1 ▸ hq)).2.2 c hc).2 h1
    | some c', ok =>
      obtain ⟨b, hb, hq⟩ := hq
      exact (J.bytes c q hc (.inl h1)).2.2.1 (src_iff.1 ((ok.2.2.2 b hb).2.1 q hq))
  · match o, ok with
    | none, ok => exact (ok.2.2 q hq).2 c hc h1
    | some c', ok =>
      obtain ⟨b, hb, hq⟩ := hq
      exact (J.bytes c q hc (.inr h1)).2.2.1 (src_iff.1 ((ok.2.2.2 b hb).2.1 q hq))
  · match o, ok with
    | none, ok =>
      rcases J.entry with h3 | h3
      · have := h3.2.symm.trans ok.2.1.1.2
        omega
      · exact (h3.2 q (ok.2.1.2.1 ▸ hq)).2.1
    | some c', ok =>
      obtain ⟨b, hb, hq⟩ := hq
      exact fun l hl i hi hin ↦ h.rep.ghost.1.2.2.2.1 b (ok.2.2.2 b hb).1 l hl i hi (by rw [BarFix.one hin]; exact hq)
  · match o, ok with
    | none, ok =>
      have e := ok.2.1.2.1
      exact J.entryOff (e.symm ▸ ok.2.1) q (e.symm ▸ hq) h1
    | some c', ok =>
      obtain ⟨b, hb, hq⟩ := hq
      exact (J.other q h1).2.2.1 (src_iff.1 ((ok.2.2.2 b hb).2.1 q hq))

/-- **The end of a segment at the cell**, for each phase: `Once::call` begins on an INCOMPLETE word, returns on a COMPLETE one, and waits on a RUNNING one, whose holder
runs; the initializer's return publishes. -/
theorem OAt.once_end (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) (h : OAt D U A O R W Q n B c m0 i γ g on st s) (hin : i + 1 < n c) {md : OnceMode}
    {st₁ : MachineState} (hon : on = md.open?) (hf : g.Fits O c md) (hrun : OwnRun D U (g.wr O W) c m0 (g.trim c γ) st.data.dmem st₁.data.dmem)
    (ho : OnceAt D O U c m0 ((g.trim c γ).tok c.worker) (OnceSeen D O R W c ((g.trim c γ).tok c.worker) st.data.dmem) (oRd D U O R W c m0 γ g) (oWr D U O W c m0 γ g) (B c m0 (i + 1)) st₁ md)
    {oR oW held Sh : BitVec 64 → Prop} (hoR : (∀ o hs, g ≠ .built o hs) → ∀ q, InRange O.a 4 q → ¬ oR q) (hoW : ∀ q, InRange O.a 4 q → Sh q ∧ ¬ oW q)
    (hheld : ∀ c', g = .run c' → c' ≠ c → held O.a) :
    SegEnd Host.exe (D.rt.at γ.rt) (D.tbs c.worker) on (oRd D U O R W c m0 γ g) (oWr D U O W c m0 γ g) oR oW held Sh D.stop st₁
      (Reach D U A O R W Q n B c m0 i γ g st.data.dmem s) := by
  have hc := h.of
  have hr := h.rep.rep
  have hwf := fun q ↦ h.wr_free E J (q := q)
  have hi : i < n c := by omega
  obtain ⟨hso, hk⟩ := id hrun
  have sm : ∀ q, ¬ oWr D U O W c m0 γ g q → st₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun h' ↦ hq h'.1
  have wordS : ∀ q, InRange O.a 4 q → st₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    sm q (h.rep.cell_off J.toOnceShape hc h.stk (.inl hq) fun _ ↦ J.word q hq)
  have word1 : ∀ {v}, WordAt st.data.dmem O.a 4 v → WordAt st₁.data.dmem O.a 4 v := fun hw ↦ wordAt_congr hw fun j hj ↦ wordS _ (inRange_add0 hj (by decide))
  have ok1 : (∀ c', g ≠ .run c') → g.Ok D U O W n st₁.data.dmem γ s.2 := fun hg ↦ h.rep.ok.congr J.toOnceShape fun q hq ↦ by
    rcases hq with hq | ⟨o, hs, e, hq⟩
    · exact sm q (h.rep.cell_off J.toOnceShape hc h.stk hq fun e ↦ absurd e (hg c))
    · exact sm q (h.rep.val_off E J.toOnceShape hc h.stk h.sole e (.inr (.inr hq)))
  have hg1 : GhostOk D.rt D.T γ st₁.data.dmem := ghostOk_congr hr.ghost (fun q hq ↦ sm q fun h' ↦ (hwf q h').2.1 hq) hk
    fun l hl j hj ↦ sm _ fun h' ↦ got_of_free (hwf _ h').2.2.2.2.2 l hl j hj (BarFix.self _)
  have stkW : ∀ q, scratchRet m0 D.S q → oWr D U O W c m0 γ g q := fun q hq ↦ .inr (.inl hq)
  have gotA : ∀ q, InRange O.a 4 q → GotApart q 1 := fun q hq ↦ got_of_free (J.cellFixed q (.inl hq))
  have cellP := fun q (hq : InRange O.a 4 q) ↦ h.rep.plain (J.cell q (.inl hq)).2.1 (J.cell q (.inl hq)).2.2.1
  have holeS : ∀ {d' : DataMem} {X : BitVec 64 → Prop}, SameOutside st.data.dmem d' X → (∀ q, X q → (st.data.dmem.get? q).isSome) →
      ∀ p, InHole p → (st.data.dmem.get? p).isNone → (d'.get? p).isNone := fun hs hX p _ hn ↦ by
    rw [hs p fun h' ↦ by rw [← Option.not_isSome, hX p h'] at hn; cases hn]; exact hn
  cases ho with
  | load at_ step =>
    subst hon
    refine .inr (.inl ⟨(O.a, 4), fun a ha ↦ ?_, hoW, at_, .inr (allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun st' ⟨hd, h1, h2⟩ ↦ ?_) _ step)⟩)
    · rw [List.mem_singleton.1 ha]; exact ⟨.inr (.inr (.inl rfl)), J.align⟩
    have hrun' : OwnRun D U (g.wr O W) c m0 (g.trim c γ) st.data.dmem st'.data.dmem := by rw [hd]; exact hrun
    have ok := h.rep.ok
    cases g with
    | cold => exact h.same E J hin (md := .closed) hrun' hf (h1 3 (.inl rfl) (word1 ok.1))
    | run c' =>
      exact h.same E J hin (md := .closed) hrun' hf (ok.1.elim (fun hw ↦ h1 1 (.inr (.inl rfl)) (word1 hw)) fun hw ↦ h1 5 (.inr (.inr rfl)) (word1 hw))
    | built o hs =>
      have hb : O.Built hs st₁.data.dmem := by
        have := ok1 fun _ e ↦ nomatch e
        cases o <;> exact this.1
      exact h.same E J hin (md := .seen hs) hrun' ⟨o, rfl⟩ (h2 hs (h.rep.seen E J.toOnceShape hc h.sole rfl) hb)
  | @call S f pc budget stack sub df align cell vt vtNoWrap vtOwn own begin done =>
    subst hon
    have scrW : ∀ q, scratchRet st₁.data (S + onceFrame) q → oWr D U O W c m0 γ g q := fun q hq ↦ stkW q (sub q hq)
    have scrOff : ∀ q, scratchRet st₁.data (S + onceFrame) q → D.Local q := fun q hq ↦ scratch_local h.stk hc (sub q hq)
    have hpre : (WordAt st₁.data.dmem O.a 4 3 ∨ WordAt st₁.data.dmem O.a 4 0) → OncePre (D.rt.at γ.rt) S γ.rt f st₁.data := fun hw ↦ by
      obtain ⟨e1, e2, e3, e4⟩ := J.errno
      refine ⟨⟨stack, hg1.1.1, hg1.1.2.1, fun q hq ↦ (hwf q (scrW q hq)).2.1, hg1.1.2.2, fun l hl j hj hs ↦
          got_of_free (hwf _ (scrW _ hs)).2.2.2.2.2 l hl j hj (BarFix.self _)⟩, df, align, by rw [cell]; exact hw, by rw [cell]; exact J.noWrap,
        fun p hp ↦ ?_, fun l hl j hj hin ↦ ?_, vt, vtNoWrap, fun p hp ↦ ⟨(vtOwn p hp).2.1, by rw [cell]; exact (vtOwn p hp).2.2⟩,
        ⟨fun j hj ↦ ?_, e2, fun j hj hs ↦ (e4 _ (inRange_add0 hj (by decide))).1 (.inl ⟨_, hc.2.2, scratch_stk h.stk (sub _ hs)⟩)⟩, by rw [cell]; exact e3⟩
      · rw [cell] at hp
        exact ⟨(cellP p hp).2.1, fun hs ↦ (J.cell p (.inl hp)).1 (scrOff p hs)⟩
      · rw [cell] at hin
        exact gotA _ hin l hl j hj (BarFix.self _)
      · have hq := inRange_add0 (a := gotAddr "__errno_location") hj (by decide)
        exact hk _ (h.rep.plain (e1 j hj) (e4 _ hq).2).1
    have rdS : ∀ q, InRange (reg st₁.data .rdx + 32#64) 8 q ∨ scratchRet st₁.data (S + onceFrame) q → oRd D U O R W c m0 γ g q := fun q hq ↦
      hq.elim (fun hq ↦ (vtOwn q hq).1) fun hq ↦ .inr (.inr (scrW q hq))
    have wrS : ∀ q, scratch st₁.data (S + onceFrame) q → oWr D U O W c m0 γ g q := fun q hq ↦ scrW q (BarFix.toRet hq)
    have ok := h.rep.ok
    cases g with
    | cold =>
      have w3 := word1 ok.1
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, by rw [cell]; exact hoW, by rw [cell]; exact hoR fun _ _ e ↦ (nomatch e), S, γ.rt, f, pc, ⟨rfl, hpre (.inl w3)⟩,
        by rw [cell]; exact w3, rdS, wrS, fun m1 hcb hrn ↦ ?_⟩)))))
      obtain ⟨-, -, -, -, hk1, hso1, -⟩ := id hcb
      rw [cell] at hrn hso1
      have hX : ∀ q, oWr D U O W c m0 γ .cold q ∨ InRange O.a 4 q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 := fun q hq ↦ hq.elim
        (fun hq ↦ ⟨(hwf q hq).1, (hwf q hq).2.1, got_of_free (hwf q hq).2.2.2.2.2⟩) fun hq ↦ ⟨(cellP q hq).1, (cellP q hq).2.1, gotA q hq⟩
      have hs1 : SameOutside st.data.dmem m1.dmem fun q ↦ oWr D U O W c m0 γ .cold q ∧ ¬ D.Id q ∨ InRange O.a 4 q := fun q hq ↦
        (hso1 q fun h' ↦ hq (h'.imp (fun h' ↦ ⟨scrW q (onceFrame_sub h'), fun hid ↦ E.cell q hid (.inl ⟨_, hc.2.2, scratch_stk h.stk
          (sub q (onceFrame_sub h'))⟩)⟩) id)).trans (hso q fun h' ↦ hq (.inl h'))
      have t1 : (OncePh.cold.trim c γ) = γ := OncePh.trim_nil rfl
      have t2 : ((OncePh.run c).trim c γ) = γ := OncePh.trim_nil rfl
      have hB := begin γ.rt m1 hcb
      rw [t1] at hB
      refine h.adv E J hi (γ' := γ) (g' := .run c) (md' := .run ⟨S, st₁.data, m1⟩) (bs := []) (st' := ⟨m1, f⟩) (.inr (.inl ⟨rfl, rfl⟩)) ⟨rfl, cell⟩ (by rw [t2]; exact hB)
        (fun _ b hb ↦ nomatch hb) (ghostOk_congr hr.ghost (fun q hq ↦ hs1 q fun h' ↦ (hX q (h'.imp_left And.left)).2.1 hq) (fun q hq ↦ hk1 q (hk q hq))
          fun l hl j hj ↦ hs1 _ fun h' ↦ (hX _ (h'.imp_left And.left)).2.2 l hl j hj (BarFix.self _))
        ⟨fun q _ hq ↦ hk1 q (hk q hq), fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, fun _ hb hn ↦ absurd hb hn, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, rfl, rfl⟩
        (fun _ h ↦ h.elim) (fun hu b hb ↦ (hr.unused hu).1 _ hc.2.2 b hb) (fun _ q hq ↦ hk1 q (hk q hq)) (fun _ hq ↦ .inl hq)
        (fun _ hb hb' ↦ .inr (hb'.resolve_left fun h ↦ h hb)) (fun _ hb ↦ absurd hb List.not_mem_nil)
        (holeS hs1 fun q hq ↦ (hX q (hq.imp_left And.left)).1) (fun q hq ↦ hs1 q fun h' ↦ hq (.inl ?_)) (by rw [ite_eq_right (by omega)]) (fun _ _ e ↦ nomatch e)
        ⟨hrn, hc, by rw [run_tick, ite_eq_left rfl]; omega, by rw [run_tick, ite_eq_left rfl, h.cnt]; exact hin⟩
      rcases h' with ⟨h1, h2⟩ | h1
      · refine ⟨?_, h2⟩
        rcases oWr_le h1 with (h1 | ⟨h1, -⟩) | h1
        · exact .inl (.inl h1)
        · cases h1
        · exact .inr h1
      · exact ⟨.inl (.inr ⟨rfl, .inl h1⟩), fun hid ↦ (J.cell q (.inl h1)).1 (.inr (.inl hid))⟩
    | run c' =>
      have hne : c' ≠ c := fun e ↦ hf (by rw [e])
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, by rw [cell]; exact hheld c' rfl hne, by rw [cell]; exact hoW, pc, by
        rw [cell]; exact ok.1.imp word1 word1⟩)))))))
    | built o hs =>
      have hb : O.Built hs st₁.data.dmem := by
        have := ok1 fun _ e ↦ nomatch e
        cases o <;> exact this.1
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by rw [cell]; exact hoW, S, γ.rt, f, pc, ⟨rfl, hpre (.inr hb.1)⟩, by rw [cell]; exact hb.1, rdS, wrS,
        fun st' hret ↦ ?_⟩)))))))
      refine h.same E J hin (md := .seen hs) ⟨fun q hq ↦ ?_, fun q hq ↦ hret.2.2.2.2.1 q (hk q hq)⟩ ⟨o, rfl⟩ (done hs st' (h.rep.seen E J.toOnceShape hc h.sole rfl) (J.built hb fun q hq ↦ hret.2.2.2.2.2.1 q fun h' ↦
        (h.rep.val E J.toOnceShape rfl hq).2.2.2.2.1 (scrOff q (BarFix.toRet h'))) hret)
      refine (hret.2.2.2.2.2.1 q fun h' ↦ hq ⟨wrS q h', fun hid ↦ E.cell q hid (.inl ⟨_, hc.2.2, scratch_stk h.stk (sub q (BarFix.toRet h'))⟩)⟩).trans
        (hso q hq)
  | @publish o hs budget pc rsp regs df frame sub own blocks value mine back =>
    subst hon
    obtain ⟨rfl, hrdi⟩ := hf
    have ok := h.rep.ok
    have t1 : ((OncePh.run c).trim c γ) = γ := OncePh.trim_nil rfl
    rw [t1] at mine back
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, rfl, by rw [hrdi]; exact hoW, by rw [hrdi]; exact hoR fun _ _ e ↦ (nomatch e), by rw [hrdi]; exact J.align, pc, rsp, regs, df, frame,
      by rw [hrdi]; exact ok.1.imp word1 word1, fun q hq ↦ .inr (.inr (stkW q (sub q hq))), fun q hq ↦ stkW q (sub q (BarFix.toRet hq)),
      fun st' a1 a2 a3 a4 a5 a6 a7 a8 ↦ ?_⟩))))))
    rw [hrdi] at a7 a8
    have srcB : ∀ b ∈ hs, ∀ q, InRange b.1 b.2 q → S0 D q := fun b hb q hq ↦ hr.tok hc.2.2 ⟨b, (mine b hb).1, hq⟩
    have scrL : ∀ q, scratch o.m (o.S + onceFrame) q → D.Local q := fun q hq ↦ scratch_local h.stk hc (sub q (BarFix.toRet hq))
    have hb : O.Built hs st'.data.dmem := by
      have hsv : ∀ q, O.V q ∨ InWords (O.H st₁.data.dmem) q → st'.data.dmem.get? q = st₁.data.dmem.get? q := fun q hq ↦ a8 q (by
        rcases hq with hq | ⟨b, hb, hq⟩ <;> rintro (h' | h')
        · exact J.word q h' hq
        · exact (J.cell q (.inr hq)).1 (scrL q h')
        · exact (J.cell q (.inl h')).2.2.1 (src_iff.1 (srcB b (blocks ▸ hb) q hq))
        · exact E.loc_src (scrL q h') (srcB b (blocks ▸ hb) q hq))
      obtain ⟨e1, e2⟩ := J.read _ _ hsv
      exact ⟨a7, e1.trans blocks, e2 value⟩
    have hX : ∀ q, oWr D U O W c m0 γ (.run c) q ∨ InRange O.a 4 q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 := fun q hq ↦ hq.elim
      (fun hq ↦ ⟨(hwf q hq).1, (hwf q hq).2.1, got_of_free (hwf q hq).2.2.2.2.2⟩) fun hq ↦ ⟨(cellP q hq).1, (cellP q hq).2.1, gotA q hq⟩
    have hs1 : SameOutside st.data.dmem st'.data.dmem fun q ↦ oWr D U O W c m0 γ (.run c) q ∧ ¬ D.Id q ∨ InRange O.a 4 q := fun q hq ↦
      (a8 q fun h' ↦ hq (h'.elim .inr fun h' ↦ .inl ⟨stkW q (sub q (BarFix.toRet h')), fun hid ↦ E.cell q hid (.inl ⟨_, hc.2.2, scratch_stk h.stk
        (sub q (BarFix.toRet h'))⟩)⟩)).trans (hso q fun h' ↦ hq (.inl h'))
    have t2 : ((OncePh.built (some c) hs).trim c γ).tok c.worker = (γ.tok c.worker).filter fun b ↦ decide (b ∉ hs) := by
      simp only [OncePh.trim, OncePh.kept_self, ite_true]
    refine h.adv E J hi (γ' := γ) (g' := .built (some c) hs) (md' := .seen hs) (bs := []) (.inr (.inr ⟨hs, rfl, rfl⟩)) ⟨_, rfl⟩
      (by rw [t2]; exact back st' a1 a2 a3 a4 a5 hb a8) (fun _ b hb ↦ (mine b (by rwa [OncePh.kept_self] at hb)).1)
      (ghostOk_congr hr.ghost (fun q hq ↦ hs1 q fun h' ↦ (hX q (h'.imp_left And.left)).2.1 hq) (fun q hq ↦ a5 q (hk q hq))
        fun l hl j hj ↦ hs1 _ fun h' ↦ (hX _ (h'.imp_left And.left)).2.2 l hl j hj (BarFix.self _))
      ⟨fun q _ hq ↦ a5 q (hk q hq), fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, fun _ hb hn ↦ absurd hb hn, fun _ hb ↦ .inl hb, fun _ hq ↦ .inl hq, rfl, rfl⟩
      (fun _ h ↦ h.elim) (fun hu b hb ↦ (hr.unused hu).1 _ hc.2.2 b hb) (fun _ q hq ↦ a5 q (hk q hq)) (fun _ hq ↦ .inl hq)
      (fun _ hb hb' ↦ .inr (hb'.resolve_left fun h ↦ h hb)) (fun _ hb ↦ absurd hb List.not_mem_nil)
      (holeS hs1 fun q hq ↦ (hX q (hq.imp_left And.left)).1) (fun q hq ↦ hs1 q fun h' ↦ hq (.inl ?_)) (by rw [ite_eq_right (by omega)]) (fun _ _ e ↦ nomatch e)
      ⟨hb, hc, by rw [run_tick, ite_eq_left rfl]; omega, fun b hb ↦ ⟨hr.ghost.2.1 _ hc.2.2 b (mine b hb).1, srcB b hb, (mine b hb).2, fun v hv hbt ↦ ?_⟩⟩
    · rcases h' with ⟨h1, h2⟩ | h1
      · exact ⟨oWr_le (g := .run c) h1, h2⟩
      · exact ⟨.inl (.inr ⟨rfl, .inl h1⟩), fun hid ↦ (J.cell q (.inl h1)).1 (.inr (.inl hid))⟩
    · refine ⟨Classical.byContradiction fun e ↦ hr.ghost.2.2.1 _ hc.2.2 v hv (Ne.symm e) b (mine b hb).1 hbt, ?_⟩
      rw [run_tick, ite_eq_left rfl, h.cnt]; exact hin

/-! ## The job is safe -/

/-- What claim `c` leaves at its return at the phase `g`, and it is one of the claims `cs`. -/
def OncePh.QIn (g : OncePh) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (cs : List Claim) (c : Claim) (bs : List (BitVec 64 × Nat))
    (M : DataMem) : Prop := g.Q Q c bs M ∧ c ∈ cs

/-- **The cell at the END**: as it was at the dispatch's start, or built; a block published during the dispatch is live and in nobody's hands. No call is open. -/
def OncePh.Left (D : Disp) (O : OnceCell) (W : Claim → BitVec 64 → Prop) (M : DataMem) (γ : Ghost) : OncePh → Prop
  | .cold => WordAt M O.a 4 3 ∧ ∀ q, O.V q → M.get? q = D.mem.get? q
  | .run _ => False
  | .built none hs => O.Built hs M ∧ O.Built hs D.mem ∧ ∀ q, InWords hs q → Free D q ∧ ∀ c, ClaimOf D.T D.job.tasks c → ¬ W c q
  | .built (some c) hs => O.Built hs M ∧ ClaimOf D.T D.job.tasks c ∧ ∀ b ∈ hs, b ∈ γ.rt.live ∧ (∀ q, InRange b.1 b.2 q → S0 D q) ∧ ∀ v < D.T, b ∉ γ.tok v

/-- **What an `OnceJob` leaves** at the machine's END: `LocalPost`, where the claim that built the value also wrote the cell and
kept the value's blocks. The claims are the `cs` of `LocalPost` (`Tiles.eq_of_subset`). -/
def CellPost (D : Disp) (U A : Prop) (O : OnceCell) (W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost)
    (M : DataMem) : Prop := ∃ (g : OncePh) (cs : List Claim), Tiles D.T D.first D.job.tasks cs ∧ (∀ c, g.owner = some c → c ∈ cs) ∧
  ((∀ hs, g ≠ .built none hs) → WordAt D.mem O.a 4 3) ∧ g.Left D O W M γ ∧
  LocalPost D U A (g.W O W) (g.QIn Q cs) γ M

/-- The memory that a job starts from. -/
theorem _root_.ProverAsm.Runtime.SlotJob.Rep.start {K : Slots} (E : LocalJob.EntryOk D) (J : SlotShape D K R W Q n) :
    SlotJob.Rep D U A K R W Q n D.mem ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ (D.mem, fun _ ↦ 0) := by
  have hg : GhostOk D.rt D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem := by
    refine ⟨E.rt, fun w hw b hb ↦ ?_, fun w hw w' hw' hne b hb hb' ↦ ?_, fun _ h ↦ h.elim⟩
    · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
      exact (E.tls w hw).2.1 h
    · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
      obtain ⟨e, -⟩ := mem_lineTok.1 hb'
      have h0 : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 (lineBlock (D.lines w)).1 := by
        simp [InRange, lineBlock, lineBytes]; omega
      exact (E.tls w hw).2.2.1 w' hw' hne _ (.inr h0) (.inr (e ▸ h0))
  refine ⟨hg, fun q hq ↦ (E.loc q hq).2, fun _ h ↦ h.elim, fun _ _ ↦ rfl, fun _ _ h ↦ h, fun _ ↦ ⟨fun _ _ _ h ↦ h, fun _ _ _ _ ↦ rfl⟩, [], fun _ ↦ [],
    Since.refl _ _ _, ?_, ?_, fun _ _ _ _ hb ↦ (nomatch hb), fun _ _ hb ↦ (nomatch hb), ?_, ?_⟩
  · intro b hb; cases hb
  · intro b hb; cases hb
  · intro c _ hn
    have := J.pos c
    exact absurd hn.symm (by show n c ≠ 0; omega)
  · intro w hw
    obtain ⟨h1, h2⟩ := J.init w hw
    rw [h1]
    exact ⟨fun _ hb ↦ (nomatch hb), fun _ ↦ ⟨fun _ hb ↦ (nomatch hb), [], ⟨.nil, fun x ↦ ⟨fun hx ↦ (nomatch hx), fun hx ↦
      absurd rfl hx.2.2⟩⟩, h2⟩⟩

/-- **Such a job realizes its count of segments**, with the cell's phase. -/
theorem OnceJob.codeSteps (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) : ∃ g0,
    CodeStepsG D A g0 (fun c ↦ List.replicate (n c) tick) (fun _ ↦ 0) (fun _ ↦ True) (fun _ _ ↦ True) (CellPost D U A O W Q)
      (ORep D U A O R W Q n) (fun c _ _ γ g _ _ ↦ OPriv D O R W c γ g) (fun c m0 _ γ g _ ↦ oRd D U O R W c m0 γ g)
      (fun c m0 _ γ g _ ↦ oWr D U O W c m0 γ g) (fun c ↦ List.replicate (n c) [tick]) (OAt D U A O R W Q n B) (fun _ _ _ _ ↦ False)
      (fun c _ _ _ s ↦ ClaimOf D.T D.job.tasks c ∧ s.2 c = n c) (fun c _ g _ _ g' ↦ g.Move c g') := by
  obtain ⟨g0, hn0, h0⟩ : ∃ g0 : OncePh, ((∀ hs, g0 ≠ .built none hs) → WordAt D.mem O.a 4 3) ∧
      g0.Ok D U O W n D.mem ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ fun _ ↦ 0 := by
    rcases J.entry with h | h
    · exact ⟨.cold, fun _ ↦ h, h, fun _ _ ↦ rfl⟩
    · exact ⟨.built none (O.H D.mem), fun hn ↦ absurd rfl (hn _), h.1, h.1, fun q hq ↦ ⟨(h.2 q hq).1, fun c hc ↦ ((h.2 q hq).2.2 c hc).1⟩⟩
  have none_held : ∀ {c m0 γ}, SlotJob.Held D .none c m0 γ := fun _ hb ↦ absurd hb List.not_mem_nil
  refine ⟨g0, ?_⟩
  constructor
  case init => exact ⟨SlotJob.Rep.start E (J.at g0), hn0, h0⟩
  case ghost => exact fun M γ g s h ↦ ⟨h.rep.ghost, h.rep.local_⟩
  case pool =>
    intro M M' γ g s h hv
    obtain ⟨h1, h2⟩ := h.rep.view E (J.at g) hv
    refine ⟨⟨h1, h.new, h.ok.congr J.toOnceShape fun q hq ↦ (hv q).1 ?_⟩, h2⟩
    rcases hq with hq | ⟨o, hs, e, hq⟩
    · exact (J.cell q hq).1
    · exact (h.val E J.toOnceShape e (.inr (.inr hq))).2.2.2.2.1
  case flat => intro c; simp
  case start =>
    intro c m0 γ g s hc _ hcp hstk hid hrep ⟨line, h1, h2⟩ hs _ _ hap
    obtain ⟨L, gs, -, k2, -, -, k3, -, k4⟩ := hrep.rep.kept
    obtain ⟨-, ks, ⟨k6, k7⟩, -⟩ := (k4 _ hc.2.2).2 fun x _ hxw hxs ↦ ((hap x hxs).2 hxw).2
    have hk0 : g.kept c = [] := OncePh.kept_zero hrep.ok hs
    refine ⟨hc, Nat.zero_le _, hs, hstk, fun c' h ↦ .inr (.inr (hap c' h).1), ⟨ks, k6, fun x ↦ (k7 x).trans ?_, fun x hx ↦ ?_⟩, fun _ b hb ↦ ?_,
      ⟨.closed, rfl, fun e ↦ ?_, ?_⟩, hrep⟩
    · exact ⟨fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, fun e ↦ a3 (by rw [e]; exact hs), a3⟩, fun ⟨a1, a2, _, a3⟩ ↦ ⟨a1, a2, a3⟩⟩
    · obtain ⟨-, a2, a3⟩ := (k7 x).1 hx
      exact ⟨((hap x a3).2 a2).2, (hap x a3).1⟩
    · rw [hk0] at hb; cases hb
    · subst e; exact hrep.ok.2.2.1 hs
    · rw [OncePh.trim_nil hk0]
      refine J.start c m0 _ hc hcp hstk hid (fun q hq ↦ ?_) hrep.rep.keptOff ⟨line, h1, h2⟩
      obtain ⟨a1, -, a3, -, a4⟩ := J.bytes c q hc hq
      refine hrep.rep.same q ?_
      rintro (h3 | h3 | ⟨w, hw, h3⟩ | ⟨c', h3, h4, h5⟩)
      · exact a1 h3
      · exact a3 h3
      · exact a4 w hw h3
      · exact ((J.at g).apart c' c h3 hc (.inl (hap c' h4).1) q h5 (hq.elim .inr fun h ↦ .inl (.inl h))).2
  case rep => exact fun c m0 i γ g on st s h ↦ h.rep
  case foot =>
    intro c m0 i γ g on st s q h hq
    have hw := fun h' ↦ (h.wr_free E J (q := q) h').2.2.2.2.2
    have hf := h.rep.rep.foot E (J.at g) (m0 := m0) h.of h.stk none_held (fun _ hb ↦ hb) (q := q)
    rw [Slots.wr_none] at hf
    rcases oRd_le (hq.elim id fun h' ↦ .inr (.inr h')) with h1 | ⟨o, hs, e, h1⟩
    · obtain ⟨a1, a2, a3, a4, a5, -⟩ := hf (.inl h1)
      exact ⟨a1, a2, a3, a4, a5, hw⟩
    · obtain ⟨a1, a2, a3, a4, a5, -⟩ := h.rep.val E J.toOnceShape e h1
      exact ⟨a1, a2, a3, a4, fun h ↦ absurd h a5, hw⟩
  case seg =>
    intro c m0 i γ g on st s held hi h _ hothers
    have hi' : i < n c := by simpa using hi
    have hc := h.of
    have hr := h.rep.rep
    obtain ⟨md, hon, hf, hB⟩ := h.mode
    rw [getD_rep hi']
    refine Eventually.monoR (J.walk c m0 i (g.trim c γ) md st (g.rd O R) (g.wr O W) hc hi' hB (OncePh.trim_ok hr.ghost) h.stk
      (fun q hm hn ↦ let p := h.rep.plain hm hn; ⟨p.1, p.2.1, p.2.2.1⟩)
      (fun q ⟨b, hb, hq⟩ ↦ src_iff.1 (hr.tok hc.2.2 ⟨b, OncePh.trim_sub hb, hq⟩)) (fun hu b hb ↦ h.lines hu hb) (let ⟨_, _, hk, _⟩ := hr.kept; hk.hole)
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ ?_) fun st₁ hs₁ ↦ hs₁.imp id fun hs₁ ↦ ?_
    · cases md with
      | closed => exact .inl (.inl (hq.resolve_right id))
      | run o => exact hq.elim (fun h1 ↦ .inl (.inl h1)) fun h1 ↦ .inr (.inr ⟨hf.1, h1⟩)
      | seen hs => obtain ⟨o, e⟩ := hf; exact .inl (hq.imp_right fun h1 ↦ ⟨o, hs, e, h1⟩)
    · rcases hq with hq | ⟨h1, hq⟩
      · exact .inl hq
      · cases md with
        | run o => exact .inr ⟨hf.1, hq⟩
        | _ => cases h1
    · cases md with
      | closed => exact (hq.elim id id).elim
      | run o =>
        have a := J.cell q (.inr (hq.resolve_left id))
        have p := h.rep.plain a.2.1 a.2.2.1
        exact ⟨p.1, p.2.1, fun ⟨b, hb, hq⟩ ↦ p.2.2.2 _ hc.2.2 ⟨b, OncePh.trim_sub hb, hq⟩⟩
      | seen hs =>
        obtain ⟨o, e⟩ := hf
        have a := h.rep.val E J.toOnceShape e (hq.resolve_left id)
        exact ⟨a.1, a.2.1, h.rep.val_tok J.toOnceShape hc h.sole e (hq.resolve_left id)⟩
    refine SegEnd.mono (G := Reach D U A O R W Q n B c m0 i γ g st.data.dmem s) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
      (fun fr on' st' ⟨γ', g', k1, k2, k3, k4, k5, k6, k7⟩ ↦
        ⟨γ', g', k1, k2, k3, k4, k5, k6, fun c' hra q _ hq ↦ (hq.resolve_right id).elim fun hne ⟨_, _, _, _, _, _, hq⟩ ↦ k7 c' hra hne q hq⟩) ?_
    rcases hs₁ with ⟨hrun, hin, ho⟩ | hs₁
    · refine h.once_end E J hin hon hf hrun ho (fun hg q hq ↦ ?_) (fun q hq ↦ ⟨?_, ?_⟩) fun c' e hne ↦ ?_
      · rintro ⟨c', m0', i', on', st₂, -, h', -, h1⟩
        exact (h'.rep.word_off J.toOnceShape h'.of h'.stk hg hq).1 h1
      · obtain ⟨a1, a2, a3, a4, -⟩ := J.cell q (.inl hq)
        have p := h.rep.plain a2 a3
        exact ⟨a1, p.1, p.2.1, p.2.2.1, a4, J.cellFixed q (.inl hq)⟩
      · rintro ⟨c', m0', i', on', st₂, -, h', -, h1⟩
        exact h'.rep.cell_off J.toOnceShape h'.of h'.stk (.inl hq) (fun _ ↦ J.word q hq) h1
      · have ok := h.rep.ok
        rw [e] at ok
        rcases hothers c' ok.2.2.1 with e' | ⟨-, e'⟩ | ⟨m0', i', on', st₂, -, h', h1⟩
        · exact absurd e' hne
        · have := ok.2.2.2; omega
        · obtain ⟨md', rfl, hf', -⟩ := h'.mode
          cases md' with
          | closed => exact absurd e hf'
          | run o => exact hf'.2 ▸ h1 o rfl
          | seen hs => obtain ⟨o, e'⟩ := hf'; rw [e] at e'; cases e'
    · rw [hon]
      exact segEnd_of (fun fr st' hG ↦ h.lift E J hi' hf hG) hs₁
  case excl =>
    intro c c' m0 m0' i i' γ g on on' st st' s q ⟨hne, hra⟩ h h' _ hq hl
    have key : ¬ oRd D U O R W c' m0' γ g q := fun h1 ↦ by
      rcases oRd_le h1 with h1 | ⟨o, hs, e, h1⟩
      · have := h.rep.rep.apart E (J.at g) (m0 := m0) (m0' := m0') hne hra h.of h'.of h.stk h'.stk none_held none_held (fun _ hb ↦ hb) (fun _ hb ↦ hb) (q := q)
        rw [Slots.wr_none, Slots.wr_none] at this
        exact this (oWr_le hq) hl h1
      · exact h.rep.val_off E J.toOnceShape h.of h.stk h.sole e h1 hq
    exact ⟨key, fun h ↦ key (.inr (.inr h))⟩
  case held =>
    intro c c' m0 m0' i i' γ g o on st st' s q _ h h' hq
    obtain ⟨md, e, hf, -⟩ := h.mode
    cases md with
    | run o' =>
      cases e
      rw [hf.2] at hq
      exact h'.rep.word_off J.toOnceShape h'.of h'.stk (fun _ _ e ↦ by rw [hf.1] at e; cases e) hq
    | _ => cases e
  case keep =>
    intro c c' m0 i γ γ' g g' on st s s' q h ⟨hc', hra, _⟩ hmv _ ht
    have hcc := ne_of_apart h.of.1 hc'.1 hra
    have tr : (g'.trim c γ').tok c.worker = (g.trim c γ).tok c.worker := by
      simp only [OncePh.trim, ite_true, ht, OncePh.kept_other hmv hcc]
    have hr : ∀ q, g.rd O R c q → g'.rd O R c q := fun q hq ↦ hq.imp_right fun ⟨o, hs, e, h1⟩ ↦ by
      rcases hmv with rfl | ⟨rfl, -⟩ | ⟨_, rfl, -⟩
      · exact ⟨o, hs, e, h1⟩
      · cases e
      · cases e
    have hw : ∀ q, g.wr O W c q → g'.wr O W c q := fun q hq ↦ hq.imp_right fun ⟨e, h1⟩ ↦ by
      rcases hmv with rfl | ⟨rfl, -⟩ | ⟨_, rfl, -⟩
      · exact ⟨e, h1⟩
      · cases e
      · cases e; exact absurd rfl hcc
    unfold oRd oWr jRd jWr
    rw [tr]
    exact ⟨Or.imp (hr q) (Or.imp_right (Or.imp_left (hw q))), Or.imp_left (hw q)⟩
  case stable =>
    rintro c c' m0 i γ γ' g g' on st s s' M' h ⟨hc', hra, j, rfl⟩ _ hmv hne hrep hgs _ hsame
    have ht : γ'.tok c.worker = γ.tok c.worker := hgs.2.1 _ hne
    have hcc := ne_of_apart h.of.1 hc'.1 hra
    have hrun : ∀ x, x ≠ c' → (runSteps (((List.replicate (n c') [tick]).getD j []).map (liftStep c')) s).2 x = s.2 x := fun x hx ↦ runLift_other hx _ s
    obtain ⟨ks, hks⟩ := h.past
    obtain ⟨md, hon, hf, hB⟩ := h.mode
    have tr : (g'.trim c γ').tok c.worker = (g.trim c γ).tok c.worker := by
      simp only [OncePh.trim, ite_true, ht, OncePh.kept_other hmv hcc]
    refine ⟨h.of, h.le, (hrun c hcc).trans h.cnt, h.stk, fun x hx ↦ ?_, ⟨ks, hks.congr fun x hx _ ↦ hrun x fun e ↦ hne (hx.symm.trans (congrArg Claim.worker e))⟩,
      fun hi b hb ↦ ?_, ⟨md, hon, ?_, ?_⟩, hrep⟩
    · by_cases e : x = c'
      · exact .inr (e ▸ hra)
      · exact h.apart x (by rwa [hrun x e] at hx)
    · rw [ht]; exact h.held hi b (by rwa [OncePh.kept_other hmv hcc] at hb)
    · cases md with
      | closed =>
        rcases hmv with rfl | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact hf
        · exact fun e ↦ hcc (OncePh.run.inj e).symm
        · exact fun e ↦ nomatch e
      | run o =>
        obtain ⟨rfl, h2⟩ := hf
        rcases hmv with rfl | ⟨e, -⟩ | ⟨_, e, -⟩
        · exact ⟨rfl, h2⟩
        · cases e
        · exact absurd (OncePh.run.inj e) hcc
      | seen hs =>
        obtain ⟨o, rfl⟩ := hf
        rcases hmv with rfl | ⟨e, -⟩ | ⟨_, e, -⟩
        · exact ⟨o, rfl⟩
        · cases e
        · cases e
    · rw [tr]
      refine J.stable c m0 i _ md st M' h.of hB (fun b hb ↦ ?_) hrep.rep.keptOff fun q hq ↦ hsame q (hq.imp id fun hq ↦ ⟨h.of, ?_⟩)
      · exact (hrep.rep.ghost.1.2.1.2.2 b (hrep.rep.ghost.2.1 _ h.of.2.2 b (ht ▸ OncePh.trim_sub hb))).1
      · rcases hq with hq | hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inl (.inr (.inl (.inl hq)))
        · exact .inl (.inr (.inr (hq.imp_right fun ⟨b, hb, hq⟩ ↦ ⟨b, OncePh.trim_sub hb, hq⟩)))
        · replace hq := hq.resolve_left id
          cases md with
          | closed => exact hq.elim
          | run o => exact .inl (.inr (.inl (.inr ⟨hf.1, hq⟩)))
          | seen hs => obtain ⟨o, e⟩ := hf; exact .inr ⟨o, hs, e, hq⟩
  case done =>
    intro c m0 γ g on st s h
    rw [List.length_replicate] at h
    obtain ⟨md, rfl, -, hB⟩ := h.mode
    obtain ⟨h0, h1, h2, h3, h4, line, h5, h6⟩ := J.done c m0 _ md st h.of hB
    refine ⟨⟨h0, h1, h2, h3, h4, line, h5, ?_⟩, h.of, h.cnt⟩
    rw [← h6]
    show _ = if c.worker = c.worker then (γ.tok c.worker).filter (fun b ↦ decide (b ∉ g.kept c)) else _
    rw [ite_eq_left rfl]
    have key : ∀ b ∈ γ.tok c.worker, b ∉ g.kept c := fun b hb hk ↦ by
      obtain ⟨hs, rfl, h7⟩ := OncePh.of_kept hk
      have := ((h.rep.ok.2.2.2 b h7).2.2.2 _ h.of.2.2 hb).2
      have := h.cnt
      omega
    exact (List.filter_eq_self.2 fun b hb ↦ decide_eq_true (key b hb)).symm
  case finView => exact fun c M M' γ g s _ h _ ↦ h
  case finStable =>
    rintro c c' γ γ' g g' M M' s s' ⟨hc, h1⟩ _ ⟨hc', hra, j, rfl⟩ _ _ _ _ _
    exact ⟨hc, (runLift_other (ne_of_apart hc.1 hc'.1 hra) _ s).trans h1⟩
  case final =>
    intro M γ g s cs hr hrest hcell ht hfin hran _
    obtain ⟨_, _, hp⟩ := hr.rep.final E (J.at g) hrest hcell ht hfin hran
    have ok := hr.ok
    refine ⟨g, cs, ht, fun c hc ↦ ?_, hr.new, ?_, hp.mono fun _ _ h ↦ ⟨h.1, h.2.1⟩⟩
    · cases g with
      | cold => cases hc
      | run c' => cases hc; exact hran c ok.2.2.1
      | built o hs => cases hc; exact hran c ok.2.2.1
    match g, ok with
    | .cold, ok => exact ok
    | .run c, ok => exact absurd (hfin c (hran c ok.2.2.1)).2 (by have := ok.2.2.2; omega)
    | .built none hs, ok => exact ok
    | .built (some c) hs, ok =>
      refine ⟨ok.1, ok.2.1, fun b hb ↦ ?_⟩
      obtain ⟨b1, b2, -, b4⟩ := ok.2.2.2 b hb
      refine ⟨b1, b2, fun v hv hbt ↦ ?_⟩
      have := (b4 v hv hbt).2
      have := (hfin c (hran c ok.2.2.1)).2
      omega

/-- **A job whose claims share an `Once` cell is safe on the machine**, with `CellPost` at its END. -/
theorem OnceJob.safe (E : LocalJob.EntryOk D) (J : OnceJob D U A O R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (CellPost D U A O W Q) Inv fp := by
  obtain ⟨g0, h⟩ := J.codeSteps E
  obtain ⟨Q', h⟩ := h.safe (Pre := fun _ ↦ True)
    ⟨fun _ ↦ True, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩
    trivial (fun _ _ _ ↦ trivial) fun w hw ↦ ⟨D.lines w, (E.tls w hw).1, rfl⟩
  exact ⟨_, _, _, h⟩

/-! ## The job in the real memory -/

/-- **What an `OnceJob` leaves in the real memory when the site's wait is over**: the cell as it was, or built, and `LocalReal`, where the claim `c` that built the
value during the dispatch, one of the claims `cs`, also wrote the cell and kept the value's blocks, which are live. -/
def CellReal (D : Disp) (U : Prop) (O : OnceCell) (W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost)
    (M : DataMem) : Prop := ∃ (g : OncePh) (cs : List Claim), Tiles D.T D.first D.job.tasks cs ∧ (∀ c, g.owner = some c → c ∈ cs) ∧
  ((∀ hs, g ≠ .built none hs) → WordAt D.m.dmem O.a 4 3) ∧ (match g with
    | .cold => WordAt M O.a 4 3 ∧ ∀ q, O.V q → M.get? q = D.m.dmem.get? q
    | .run _ => False
    | .built none hs => O.Built hs M ∧ O.Built hs D.m.dmem
    | .built (some c) hs => O.Built hs M ∧ ClaimOf D.T D.job.tasks c ∧ ∀ b ∈ hs, b ∈ γ.rt.live ∧ ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.m.dmem q) ∧
  LocalReal D U (g.W O W) (g.QIn Q cs) γ M

/-- **An `OnceJob` for the contract**, for one place of the stacks: at the end of the site's wait `CellReal` holds of the real memory. -/
theorem OnceJob.dispatch (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (J : OnceJob D U A O R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem D.S D.T D.stk D.m j M d → ∀ σ' d', Late D.rt D.T D.wp D.tbs γ.rt d σ' d' →
        CellReal D U O W Q { γ with rt := σ' } d') Inv fp := by
  obtain ⟨X, Inv, fp, h⟩ := J.safe (E.ok P)
  refine ⟨X, Inv, fp, h.post_mono fun γ M ⟨g, cs, ht, hcs, hn, hg, hp⟩ j _ d hd σ' d' hl ↦ ?_⟩
  have f : ∀ c bs d d', ClaimOf D.T D.job.tasks c → g.QIn Q cs c bs d → (∀ q, R c q ∨ g.W O W c q ∨ InWords bs q → d'.get? q = d.get? q) →
      g.QIn Q cs c bs d' := fun c bs d d' hc h he ↦ ⟨(J.at g).frame c bs d d' hc h.1 fun q hq ↦ he q (by
      rcases hq with ⟨h | h, -⟩ | ⟨b, hb, -, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨b, hb, h⟩)), h.2⟩
  have hm := hp.real E P (J.at g).bytes f hd
  have free : ∀ q, Free D q → d'.get? q = M.get? q := fun q ⟨a1, a2, a3, a4, _⟩ ↦
    (hm.late_free E P hl a1 a2 a3 a4).trans (hd.eq (fun h' ↦ a1 (.inl (.inl h'))) fun h' ↦ a4 (.inl (.inl (counts_pool h'))))
  have start : ∀ q, Free D q → D.mem.get? q = D.m.dmem.get? q := fun q h ↦ P.eq fun h' ↦ h.1 (.inl (.inl h'))
  refine ⟨g, cs, ht, hcs, fun h ↦ wordAt_congr (hn h) fun i hi ↦ (start _ (J.cell _ (.inl (inRange_add0 hi (by decide))))).symm, ?_,
    hm.late E P (J.at g).bytes f hl⟩
  match g, hg with
  | .cold, hg =>
    exact ⟨wordAt_congr hg.1 fun i hi ↦ free _ (J.cell _ (.inl (inRange_add0 hi (by decide)))), fun q hq ↦
      ((free q (J.cell q (.inr hq))).trans (hg.2 q hq)).trans (start q (J.cell q (.inr hq)))⟩
  | .built none hs, hg =>
    have fr : ∀ q, O.Val hs q → Free D q := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact J.cell q (.inl hq)
      · exact J.cell q (.inr hq)
      · exact (hg.2.2 q hq).1
    exact ⟨J.built hg.1 fun q hq ↦ free q (fr q hq), J.built hg.2.1 fun q hq ↦ (start q (fr q hq)).symm⟩
  | .built (some c) hs, hg =>
    refine ⟨J.built hg.1 fun q hq ↦ ?_, hg.2.1, fun b hb ↦ ?_⟩
    · rcases hq with hq | hq | ⟨b, hb, hq⟩
      · exact free q (J.cell q (.inl hq))
      · exact free q (J.cell q (.inr hq))
      · obtain ⟨b1, b2, -⟩ := hg.2.2 b hb
        have hs := src_iff.1 (b2 q hq)
        exact (hm.late_blk E hl b1 (P.rtMem hs) hq).trans (hd.src E P hs)
    · obtain ⟨b1, b2, -⟩ := hg.2.2 b hb
      exact ⟨by show b ∈ σ'.live; rw [hl.live]; exact b1, fun q hq ↦ P.rtMem (src_iff.1 (b2 q hq))⟩

#guard_axioms OnceJob.safe
#guard_axioms OnceJob.dispatch

end

end

end ProverAsm.Runtime
