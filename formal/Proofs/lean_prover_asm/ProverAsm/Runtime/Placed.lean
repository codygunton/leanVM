module

public import ProverAsm.Runtime.LocalJob

/-! # From the site's memory to the machine's, and back

The machine of a dispatch starts from the entry's memory with the claims' stacks at any legal place (`Placed`), and ends in one
without them (`EndMem`). A client states its facts of the real entry `D.m` (`EntryAt`): `EntryAt.ok` gives them for the machine's
start, `LocalEnd.real` takes the job's result back to the real memory, and `drain_of_local` is the whole step for a `LocalJob`.
Nothing here is trusted. -/

namespace ProverAsm.Runtime

open NativeRustcX64 LocalJob

@[expose] public section

/-- A legal choice exists for each memory and each number of workers: the running thread's own stack, for all. -/
theorem Placed.own {S T : Nat} {σ : RtState} {m : MachineData} (hs : StackOk m (S + drainFrame))
    (ha : (rspOf m).toNat % 16 = 8) (hm : ∀ q, scratch m (S + drainFrame) q → (m.dmem.get? q).isSome) :
    Placed S T (fun _ ↦ rspOf m - 16#64) σ m m.dmem := by
  have h1 : ∀ q, InRange (rspOf m - 16#64 - BitVec.ofNat 64 S) (S + 8) q → scratch m (S + drainFrame) q := by
    intro q hq
    unfold StackOk drainFrame at hs
    unfold scratch
    unfold InRange drainFrame at *
    have := (rspOf m).isLt
    bv_omega
  refine ⟨fun w _ ↦ ?_, fun w _ q hq ↦ ⟨hm q (h1 q hq), .inl (h1 q hq)⟩, fun _ _ ↦ rfl⟩
  unfold StackOk drainFrame at hs
  have := (rspOf m).isLt
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-- What `drain`'s precondition says of the real entry (`DrainSpecMachine`), and that the pool's memory and what the pool's code
reads are off `drain`'s stack, the runtime's memory and the scratches. -/
structure EntryAt [Kraken.Labels] (D : Disp) : Prop where
  rt : RtAt D.rt D.σ D.m.dmem
  tls : TlsScratch D.σ D.T D.tbs D.off D.lines D.m.dmem
  loc : ∀ q, scratch D.m (D.S + drainFrame) q ∨ D.Id q ∨ D.Ctr q →
    OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.m.dmem.get? q).isSome
  cell : ∀ q, D.Id q → ¬ scratch D.m (D.S + drainFrame) q
  bar : ∀ q, D.Barred q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧
    ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fix : ∀ q, D.Fixed q → ¬ scratch D.m (D.S + drainFrame) q ∧
    ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  counts : ∀ q, Counts (reg D.m .rdi) q → GotApart q 1

theorem not_isSome {α : Type} {o : Option α} (h : o.isNone = true) : ¬ o.isSome = true := by
  cases o <;> simp_all

section
variable {D : Disp}

/-- A claim's stack is unmapped at the entry, or in `drain`'s scratch stack. -/
theorem Placed.stk (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (h : ∃ w < D.T, D.Stk w q) :
    (D.mem.get? q).isSome ∧
      (scratch D.m (D.S + drainFrame) q ∨ (D.m.dmem.get? q).isNone ∧ ¬ D.σ.own q ∧ ¬ InHole q) := by
  obtain ⟨w, hw, hq⟩ := h
  exact P.new w hw q hq

theorem Placed.eq (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (h : ¬ ∃ w < D.T, D.Stk w q) :
    D.mem.get? q = D.m.dmem.get? q := P.same q fun w hw hq ↦ h ⟨w, hw, hq⟩

/-- What is data memory at the entry and off `drain`'s scratch stack is in no claim's stack. -/
theorem Placed.off (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (hm : (D.m.dmem.get? q).isSome)
    (hs : ¬ scratch D.m (D.S + drainFrame) q) : ¬ ∃ w < D.T, D.Stk w q := fun h ↦
  (P.stk h).2.elim hs fun h' ↦ not_isSome h'.1 hm

theorem Placed.mapped (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (hm : (D.m.dmem.get? q).isSome) :
    (D.mem.get? q).isSome := by
  by_cases h : ∃ w < D.T, D.Stk w q
  · exact (P.stk h).1
  · rw [P.eq h]; exact hm

/-- The machine's start has no more memory from which blocks can come. -/
theorem Placed.rtMem (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (h : RtMem D.σ D.T D.lines D.mem q) :
    RtMem D.σ D.T D.lines D.m.dmem q := by
  refine h.imp id (Or.imp (fun h ↦ ?_) id)
  cases e : (D.m.dmem.get? q).isSome with
  | true => exact absurd (P.mapped e) (not_isSome h)
  | false => rw [← Option.not_isSome, e]; rfl

/-- Such memory at the entry, off the claims' stacks, is so at the machine's start. -/
theorem Placed.rtMem' (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (hs : ¬ ∃ w < D.T, D.Stk w q)
    (h : RtMem D.σ D.T D.lines D.m.dmem q) : RtMem D.σ D.T D.lines D.mem q :=
  h.imp id (Or.imp (fun h ↦ by rw [P.eq hs]; exact h) id)

theorem counts_pool {p q : BitVec 64} (h : Counts p q) : InRange p poolBytes q := by
  unfold Counts poolEntry poolExited at h
  unfold poolBytes
  unfold InRange at *
  bv_omega

/-- The bytes of the pool's counts are data memory when the wait is over. -/
theorem Waited.mapped {p : BitVec 64} {j : Nat} {d : DataMem} (h : Waited p j d) {q : BitVec 64} (hq : Counts p q) :
    (d.get? q).isSome := hq.elim (fun h' ↦ mapped_at (fun i hi ↦ h.1.1 i hi) h') fun h' ↦ mapped_at (fun i hi ↦ h.2.1 i hi) h'

variable {j : Nat} {M d : DataMem}

theorem EndMem.eq (h : EndMem D.S D.T D.stk D.m j M d) {q : BitVec 64} (h1 : ¬ ∃ w < D.T, D.Stk w q)
    (h2 : ¬ Counts (reg D.m .rdi) q) : d.get? q = M.get? q := h.2.2 q h1 h2

/-- What stays data memory in the machine stays so. -/
theorem EndMem.mapped (h : EndMem D.S D.T D.stk D.m j M d) {q : BitVec 64} (hm : (D.m.dmem.get? q).isSome)
    (hM : (M.get? q).isSome) : (d.get? q).isSome := by
  by_cases h1 : ∃ w < D.T, D.Stk w q
  · exact (h.1 q h1).trans hm
  · by_cases h2 : Counts (reg D.m .rdi) q
    · exact h.2.1.mapped h2
    · rw [h.eq h1 h2]; exact hM

variable [Host]

/-- The runtime's state in another memory: the same bytes where the runtime owns them and in the GOT slots, blocks mapped. -/
theorem rtAt_congr {rt : Runtime} {σ : RtState} {d d' : DataMem} (h : RtAt rt σ d)
    (ho : ∀ q, σ.own q → d'.get? q = d.get? q) (hb : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → (d'.get? q).isSome)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ d' := by
  obtain ⟨hi, ⟨hl1, hl2, hl3⟩, hg1, hg2⟩ := h
  refine ⟨rt.inv_frame _ _ _ hi ho, ⟨hl1, hl2, fun b hb' ↦ ⟨fun i hi ↦ hb b hb' _ ?_, (hl3 b hb').2⟩⟩,
    fun l hl ↦ ⟨wordAt_congr (hg1 l hl).1 (hg l hl), (hg1 l hl).2⟩, hg2⟩
  have := (hl3 b hb').2.1
  unfold NoWrap at this
  unfold InRange
  bv_omega

/-- The runtime's GOT slots are data memory. -/
theorem got_mapped {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : (d.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := (h.2.2.1 l hl).1.1 i hi

/-- A live block's bytes are data memory. -/
theorem live_mapped {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : (d.get? q).isSome := mapped_at (h.2.1.2.2 b hb).1 hq

theorem EntryAt.cell_mapped (E : EntryAt D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : (D.m.dmem.get? q).isSome :=
  mapped_at (E.tls w hw).1.2.2.2.2.2.2.2.2.1 h

/-- A line's bytes are data memory. -/
theorem EntryAt.line_mapped (E : EntryAt D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 q) : (D.m.dmem.get? q).isSome :=
  live_mapped E.rt ((E.tls w hw).2.1 (line_pos h)) h

/-- **The real entry's facts, for the machine's start.** -/
theorem EntryAt.ok (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) : EntryOk D := by
  have off : ∀ q, OffRt D.σ D.T D.tbs D.off D.lines q → scratch D.m (D.S + drainFrame) q → True := fun _ _ _ ↦ trivial
  have cellEq : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → D.mem.get? q = D.m.dmem.get? q :=
    fun w hw q hq ↦ P.eq (P.off (E.cell_mapped hw hq) fun hs ↦ (E.loc q (.inl hs)).1.2.2 w hw (.inl hq))
  have nst : ∀ q, ¬ scratch D.m (D.S + drainFrame) q → (D.m.dmem.get? q).isSome → ¬ D.Stacks q :=
    fun q hs hm ↦ not_or.2 ⟨P.off hm hs, hs⟩
  have som : ∀ q, ¬ RtMem D.σ D.T D.lines D.m.dmem q → (D.m.dmem.get? q).isSome := fun q h ↦ by
    cases e : (D.m.dmem.get? q).isSome with
    | true => rfl
    | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) h
  constructor
  case rt =>
    refine rtAt_congr E.rt (fun q hq ↦ P.eq fun h ↦ ?_) (fun b hb q hq ↦ P.mapped (live_mapped E.rt hb hq)) fun l hl i hi ↦
      P.eq (P.off (got_mapped E.rt hl hi) fun hs ↦ (E.loc _ (.inl hs)).1.2.1 l hl i hi (by simp [InRange]))
    exact (P.stk h).2.elim (fun hs ↦ (E.loc q (.inl hs)).1.1 hq) fun h ↦ h.2.1 hq
  case tls =>
    intro w hw
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := E.tls w hw
    refine ⟨scratchAt_congr h1 (cellEq w hw) fun i hi ↦ P.mapped (h1.2.2.2.2.2.2.2.1 i hi), h2, h3, h4, h5, fun p hp ↦ ?_, h7⟩
    obtain ⟨h8, h9⟩ := h6 p hp
    exact ⟨P.mapped h8, h9⟩
  case loc =>
    intro q hq
    have key : scratch D.m (D.S + drainFrame) q ∨ D.Id q ∨ D.Ctr q →
        OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.mem.get? q).isSome := fun h ↦ ⟨(E.loc q h).1, P.mapped (E.loc q h).2⟩
    rcases hq with (h | h) | h
    · obtain ⟨h1, h2 | ⟨h2, h3, -⟩⟩ := P.stk h
      · exact key (.inl h2)
      · refine ⟨⟨h3, fun l hl i hi hin ↦ not_isSome h2 ?_, fun w hw ↦ ?_⟩, h1⟩
        · have e : gotAddr l + BitVec.ofNat 64 i = q := by
            unfold InRange at hin
            bv_omega
          exact e ▸ got_mapped E.rt hl hi
        · rintro (h4 | h4)
          · exact not_isSome h2 (E.cell_mapped hw h4)
          · exact not_isSome h2 (E.line_mapped hw h4)
    · exact key (.inl h)
    · exact key (.inr h)
  case cell => exact fun q hq ↦ nst q (E.cell q hq) (E.loc q (.inr (.inl hq))).2
  case bar =>
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := E.bar q hq
    exact ⟨nst q h1 (som q h3), h2, fun h ↦ h3 (P.rtMem h), h4⟩
  case fix =>
    intro q hq
    obtain ⟨h1, h3, h4⟩ := E.fix q hq
    exact ⟨nst q h1 (som q h3), fun h ↦ h3 (P.rtMem h), h4⟩

/-! ## The real memory when the wait is over -/

/-- The memory from which blocks can come is as in the machine. -/
theorem EndMem.src (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (h : EndMem D.S D.T D.stk D.m j M d)
    {q : BitVec 64} (hq : RtMem D.σ D.T D.lines D.mem q) : d.get? q = M.get? q := by
  refine h.eq (fun h1 ↦ ?_) fun h2 ↦ (E.bar q (.inl (counts_pool h2))).2.2.1 (P.rtMem hq)
  exact (E.ok P).loc_src (.inl (.inl h1)) (src_iff.2 hq)

/-- **The runtime's step, on the real memory.** -/
theorem EndMem.rtStep (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (h : EndMem D.S D.T D.stk D.m j M d)
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hs : RtStep D.rt D.T D.tbs D.off D.σ D.lines σ' lines' D.ent { D.ent with dmem := M }) :
    RtStep D.rt D.T D.tbs D.off D.σ D.lines σ' lines' D.m { D.m with dmem := d } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have cellEq : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → d.get? q = M.get? q :=
    fun w hw q hq ↦ h.eq (P.off (E.cell_mapped hw hq) fun hs ↦ (E.loc q (.inl hs)).1.2.2 w hw (.inl hq)) fun hc ↦
      (E.bar q (.inl (counts_pool hc))).2.2.2 w hw hq
  refine ⟨rtAt_congr h1 (fun q hq ↦ h.src E P (h5 q hq)) (fun b hb q hq ↦ ?_) fun l hl i hi ↦ h.eq ?_ fun hc ↦ ?_,
    fun w hw ↦ ?_, fun w hw q hq ↦ P.rtMem (h3 w hw q hq), h4, fun q hq ↦ P.rtMem (h5 q hq),
    fun b hb hb' q hq ↦ P.rtMem (h6 b hb hb' q hq), h7⟩
  · by_cases h0 : b ∈ D.σ.live
    · exact h.mapped (live_mapped E.rt h0 hq) (live_mapped h1 hb hq)
    · rw [h.src E P (h6 b hb h0 q hq)]; exact live_mapped h1 hb hq
  · exact P.off (got_mapped E.rt hl hi) fun hs ↦ (E.loc _ (.inl hs)).1.2.1 l hl i hi (by simp [InRange])
  · exact E.counts _ hc l hl i hi (by simp [InRange])
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h2 w hw
    refine ⟨scratchAt_congr k1 (cellEq w hw) fun i hi ↦ ?_, k2, k3, k4, k5, fun p hp ↦ ?_, k7⟩
    · have hin : InRange (lineBlock (lines' w)).1 (lineBlock (lines' w)).2 ((lines' w).1 + BitVec.ofNat 64 i) := by
        have hb := (h1.2.1.2.2 _ (k2 (by unfold lineBytes at hi; omega))).2.1
        unfold lineBlock at hb ⊢
        unfold NoWrap at hb
        unfold InRange
        simp only at hb ⊢
        bv_omega
      rw [h.src E P (h3 w hw _ hin)]
      exact k1.2.2.2.2.2.2.2.1 i hi
    · obtain ⟨k8, k9⟩ := k6 p hp
      exact ⟨h.mapped ((E.tls w hw).2.2.2.2.2.1 p hp).1 k8, k9⟩

/-- **What a `LocalJob` leaves, in the real memory.** -/
theorem LocalEnd.real {U A : Prop} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {γ : Ghost} (E : EntryAt D)
    (P : Placed D.S D.T D.stk D.σ D.m D.mem) (J : LocalJob D U A R W Q n B) (hp : LocalPost D U A W Q γ M)
    (h : EndMem D.S D.T D.stk D.m j M d) : LocalReal D U A W Q γ d := by
  obtain ⟨cs, gs, lines', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp
  have job : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → d.get? q = M.get? q := fun c q hc hq ↦ by
    obtain ⟨a1, -, -, a4, -⟩ := J.bytes c q hc hq
    exact h.eq (fun h' ↦ a1 (.inl (.inl h'))) fun h' ↦ a4 (.inl (counts_pool h'))
  refine ⟨cs, gs, lines', h1, fun c hc ↦ ⟨J.frame c _ _ _ (h1.claimOf c hc) (h2 c hc).1 fun q hq ↦ ?_, (h2 c hc).2⟩, h3, fun hu ↦
    ⟨(h4 hu).1, fun w hw q hq ↦ ?_⟩, h.rtStep E P h5, h6, fun q hq hn ↦ ?_, fun q hq hm ↦ ?_, fun ha q hm ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq | ⟨b, hb, hq⟩
    · exact job c q (h1.claimOf c hc) (.inl hq)
    · exact job c q (h1.claimOf c hc) (.inr hq)
    · refine h.src E P ?_
      obtain ⟨b1, -, b3 | ⟨w, hw, b3⟩⟩ := (h2 c hc).2 b hb
      · exact h5.2.2.2.2.2.1 b b1 b3 q hq
      · obtain ⟨rfl, -⟩ := mem_lineTok.1 b3
        exact .inr (.inr ⟨w, hw, hq⟩)
  · have hs := P.off (E.cell_mapped hw hq) fun hs ↦ (E.loc q (.inl hs)).1.2.2 w hw (.inl hq)
    rw [h.eq hs fun hc ↦ (E.bar q (.inl (counts_pool hc))).2.2.2 w hw hq, (h4 hu).2 w hw q hq]
    exact P.eq hs
  · by_cases hs : ∃ w < D.T, D.Stk w q
    · rw [← Option.not_isSome, h.1 q hs, Option.not_isSome]; exact hn
    · have hc : ¬ Counts (reg D.m .rdi) q := fun hc ↦
        (E.bar q (.inl (counts_pool hc))).2.2.1 (.inr (.inl hn))
      show (d.get? q).isNone
      rw [h.eq hs hc]
      exact h7 q hq (by show (D.mem.get? q).isNone; rw [P.eq hs]; exact hn)
  · exact h.mapped hm (h8 q (fun h' ↦ hq (P.rtMem h')) (P.mapped hm))
  · exact h.mapped hm (h9 ha q (P.mapped hm))
  · simp only [not_or] at hq
    obtain ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩ := hq
    have hs : ¬ ∃ w < D.T, D.Stk w q := fun hs ↦ (P.stk hs).2.elim q1 fun h' ↦ q4 (.inr (.inl h'.1))
    rw [h.eq hs q3, h10 q ?_]
    · exact P.eq hs
    · rintro ((h' | h') | h' | h' | h')
      · exact h'.elim hs q1
      · exact q2 h'
      · exact q4 (P.rtMem h')
      · exact q5 h'
      · exact q6 h'

end

theorem Safe.post_mono [Host] {D : Disp} {Post Post' : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
    {fp : X → Conf → Nat → Foot} (h : Safe D Post Inv fp) (hp : ∀ γ M, Post γ M → Post' γ M) : Safe D Post' Inv fp :=
  ⟨h.init, h.good, h.start, h.move, h.ret, fun x C hI hw hn M hv hid ↦ hp _ _ (h.fin x C hI hw hn M hv hid)⟩

/-- **A `LocalJob` for the contract**: what `DrainSpecMachine` asks of the job, for one place of the stacks. -/
theorem LocalJob.dispatch [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (E : EntryAt D)
    (P : Placed D.S D.T D.stk D.σ D.m D.mem) (J : LocalJob D U A R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (fun γ M ↦ ∀ j < D.T, ∀ d, EndMem D.S D.T D.stk D.m j M d → LocalReal D U A W Q γ d) Inv fp := by
  obtain ⟨X, Inv, fp, h⟩ := J.safe (E.ok P)
  exact ⟨X, Inv, fp, h.post_mono fun _ _ h' _ _ _ hd ↦ h'.real E P J hd⟩

/-- The dispatch of `DrainSpecMachine` at the entry `m`, for one place of the claims' stacks. -/
abbrev dispFor [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (c : Nat) (m : MachineData) (slot : BitVec 64 → Prop) (stop : MachineState → Prop)
    (stk : Nat → BitVec 64) (mem : DataMem) : Disp :=
  ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
    WorkerIdsOk S T tbs off cell σ lines m, slot, stop⟩

/-- **`drain` runs a `LocalJob`**: from the entry's facts, the wait of the site and the job at each legal place of the stacks, the
machine reaches a stop that the claims may reach, or the end of the site's wait with the job's post in the real memory. The
place in the post's `Disp` does not matter: `LocalReal` does not read it. -/
theorem LocalJob.drain [Host] {rt : Runtime} {S T off c : Nat} {cell : BitVec 64} {job : Job} {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {slot : BitVec 64 → Prop} {out : Int64} {I stop : MachineState → Prop} {m : MachineData}
    {U A : Prop} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    (hd : DrainSpec rt S cell off) (hgot : CellsGot T tbs off) (hpre : DrainPre S T job cell c 0 m) (hcell : cell = tbs 0 + addrOf workerIdDtpoffLabel)
    (hctr : ∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p → ¬ scratchRet m (S + drainFrame) p ∧ ¬ InRange cell 8 p)
    (hret : ∀ p, InRange (rspOf m) 8 p → OffRt σ T tbs off lines p ∧ ¬ InRange cell 8 p) (hroom : CounterRoom T job.tasks c)
    (hen : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0) (hex : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0)
    (hwait : QuietWait Host.exe (reg m .rdi) slot m out I) (hstop : StopsOk stop)
    (E : ∀ stk mem, EntryAt (dispFor rt S T tbs off job cell σ lines c m slot stop stk mem))
    (hslot : ∀ stk mem, (dispFor rt S T tbs off job cell σ lines c m slot stop stk mem).SlotsOk)
    (J : ∀ stk mem, Placed S T stk σ m mem → ∃ B, LocalJob (dispFor rt S T tbs off job cell σ lines c m slot stop stk mem) U A R W Q n B)
    (stk₀ : Nat → BitVec 64) (mem₀ : DataMem) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j < T, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, LocalReal (dispFor rt S T tbs off job cell σ lines c m slot stop stk₀ mem₀) U A W Q γ st.data.dmem)
      ⟨m, Kraken.label! drainLabel⟩ := by
  have E0 := E stk₀ mem₀
  have split : ∀ p, scratchRet m (S + drainFrame) p → scratch m (S + drainFrame) p ∨ InRange (rspOf m) 8 p := fun p hp ↦ by
    have hs : StackOk m (S + drainFrame) := hpre.1
    unfold StackOk at hs
    unfold scratchRet InRange at hp
    unfold scratch InRange
    have := (rspOf m).isLt
    bv_omega
  refine hd T job c σ tbs lines
    (fun γ M ↦ LocalReal (dispFor rt S T tbs off job cell σ lines c m slot stop stk₀ mem₀) U A W Q γ M) slot out I stop m hpre hcell
    E0.rt E0.tls hgot (fun p hp ↦ ?_) hctr (fun p hp hs ↦ ?_) hroom hen hex hwait hstop fun stk mem hP ↦ ⟨hslot stk mem, ?_⟩
  · rcases hp with hp | hp | hp
    · exact (split p hp).elim (fun h ↦ (E0.loc p (.inl h)).1) fun h ↦ (hret p h).1
    · exact (E0.loc p (.inr (.inr hp))).1
    · exact (E0.loc p (.inr (.inl (.inl hp)))).1
  · exact (split p hs).elim (E0.cell p (.inl hp)) fun h ↦ (hret p h).2 hp
  · obtain ⟨B, hB⟩ := J stk mem hP
    exact LocalJob.dispatch (E stk mem) hP hB

end

end ProverAsm.Runtime
