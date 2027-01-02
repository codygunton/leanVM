module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Contract
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Claims

/-!
# `Round::pass`'s dispatch, from its claims' walk (x86-64)

- `PassModel.at_le`, `PassModel.at_apart`: the tasks' rows are rows of the table, and two tasks have none in common.
- `PassIn.ok`: the claims share nothing but their worker's slot.
- `pass_dispatch`: from the walk `PassRun` to the end of the site's wait: every task's rows are in the table, and the workers' slots hold the sums of the claims that
  tile the tasks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

/-! ## The tasks' rows -/

section
variable {M : PassModel} {task task' : Nat}

theorem PassModel.pos (ht : task < M.nTasks) : 0 < M.tasks := Nat.pos_of_ne_zero fun h ↦ by unfold nTasks at ht; rw [h, Nat.mul_zero] at ht; omega

theorem PassModel.seg_lt (ht : task < M.nTasks) : M.seg task < M.segments := Nat.div_lt_of_lt_mul (by unfold nTasks at ht; rwa [Nat.mul_comm] at ht)

/-- A task's rows are among its segment's `live`. -/
theorem PassModel.r0_le (hg : 0 < M.group) (hT : M.tasks = (M.live + M.group - 1) / M.group) (ht : task < M.nTasks) :
    M.r0 task < M.live ∧ M.r0 task + M.n task ≤ M.live ∧ 0 < M.n task := by
  have h := Nat.mod_lt task (M.pos ht)
  have h1 : M.group * (task % M.tasks + 1) ≤ M.live + M.group - 1 := by
    rw [hT] at h ⊢
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le _ _)
  rw [Nat.mul_add, Nat.mul_one] at h1
  unfold n r0
  omega

theorem PassModel.at_le (hg : 0 < M.group) (hT : M.tasks = (M.live + M.group - 1) / M.group) (ht : task < M.nTasks) :
    M.at_ task 0 + M.n task ≤ M.live * M.segments := by
  have h1 := M.r0_le hg hT ht
  have h2 : M.live * (M.seg task + 1) ≤ M.live * M.segments := Nat.mul_le_mul_left _ (M.seg_lt ht)
  rw [Nat.mul_add, Nat.mul_one] at h2
  unfold at_
  omega

/-- **The rows of an earlier task come before those of a later one.** -/
theorem PassModel.at_apart (hg : 0 < M.group) (hT : M.tasks = (M.live + M.group - 1) / M.group) (hlt : task < task') (ht : task' < M.nTasks) :
    M.at_ task 0 + M.n task ≤ M.at_ task' 0 := by
  have h1 := M.r0_le hg hT (Nat.lt_trans hlt ht)
  have hs : M.seg task ≤ M.seg task' := Nat.div_le_div_right (Nat.le_of_lt hlt)
  rcases Nat.lt_or_eq_of_le hs with hs | hs
  · have h2 : M.live * (M.seg task + 1) ≤ M.live * M.seg task' := Nat.mul_le_mul_left _ hs
    rw [Nat.mul_add, Nat.mul_one] at h2
    unfold at_
    omega
  · have hm : task % M.tasks < task' % M.tasks := by
      have e1 := Nat.div_add_mod task M.tasks
      have e2 := Nat.div_add_mod task' M.tasks
      unfold seg at hs
      rw [hs] at e1
      omega
    have h2 : M.group * (task % M.tasks + 1) ≤ M.group * (task' % M.tasks) := Nat.mul_le_mul_left _ hm
    rw [Nat.mul_add, Nat.mul_one] at h2
    have h3 : M.n task ≤ M.group := Nat.min_le_right _ _
    unfold at_ r0
    rw [hs]
    omega

end

section
variable [Host] {E : PassEnv} {L : PassLay} {M : PassModel} {R : RoundPtrs} {WInv : DataMem → Prop} {WRd : BitVec 64 → Prop} {d : DataMem}

theorem PassIn.dstNw (h : PassIn E L M R WInv WRd d) : NoWrap L.dst (rowBytes * (M.live * M.segments)) := h.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem PassIn.slotsNw (h : PassIn E L M R WInv WRd d) : NoWrap L.slots (slotStride * M.T) := h.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A task's rows' bytes, as numbers. -/
theorem PassIn.taskOut_iff (h : PassIn E L M R WInv WRd d) {task : Nat} (ht : task < M.nTasks) {q : BitVec 64} : TaskOut L M task q ↔
    L.dst.toNat + rowBytes * M.at_ task 0 ≤ q.toNat ∧ q.toNat < L.dst.toNat + rowBytes * (M.at_ task 0 + M.n task) := by
  have h1 := h.dstNw
  have h2 : rowBytes * (M.at_ task 0 + M.n task) ≤ rowBytes * (M.live * M.segments) := Nat.mul_le_mul_left _ (M.at_le h.group.1 h.tasks ht)
  have h3 : 0 < rowBytes * M.n task := Nat.mul_pos (by decide) (M.r0_le h.group.1 h.tasks ht).2.2
  unfold NoWrap at h1
  rw [Nat.mul_add] at h2 ⊢
  have e : (L.dst + BitVec.ofNat 64 (rowBytes * M.at_ task 0)).toNat = L.dst.toNat + rowBytes * M.at_ task 0 := Sym.toNat_add_ofNat _ _ (by omega)
  unfold TaskOut
  rw [Sym.inRange_iff (by rw [e]; omega), e]
  omega

theorem PassIn.taskOut_dst (h : PassIn E L M R WInv WRd d) {task : Nat} (ht : task < M.nTasks) {q : BitVec 64} (hq : TaskOut L M task q) :
    InRange L.dst (dstBytes M) q := by
  have h2 : rowBytes * (M.at_ task 0 + M.n task) ≤ rowBytes * (M.live * M.segments) := Nat.mul_le_mul_left _ (M.at_le h.group.1 h.tasks ht)
  have := (h.taskOut_iff ht).1 hq
  refine (Sym.inRange_iff h.dstNw).2 ?_
  omega

/-- A slot's line, as numbers. -/
theorem PassIn.line_iff (h : PassIn E L M R WInv WRd d) {w : Nat} (hw : w < M.T) {q : BitVec 64} : (passSlot L M).Line w q ↔
    L.slots.toNat + 640 * w ≤ q.toNat ∧ q.toNat < L.slots.toNat + 640 * w + 640 := by
  have h1 : L.slots.toNat + 640 * M.T ≤ 2 ^ 64 := h.slotsNw
  have e : (slotAddr L w).toNat = L.slots.toNat + 640 * w := Sym.toNat_add_ofNat _ _ (show L.slots.toNat + 640 * w < 2 ^ 64 by omega)
  show InRange (slotAddr L w) 640 q ↔ _
  rw [Sym.inRange_iff (by rw [e]; omega), e]

theorem PassIn.line_slots (h : PassIn E L M R WInv WRd d) {w : Nat} (hw : w < M.T) {q : BitVec 64} (hq : (passSlot L M).Line w q) :
    InRange L.slots (slotStride * M.T) q := by
  have := (h.line_iff hw).1 hq
  refine (Sym.inRange_iff h.slotsNw).2 ?_
  unfold slotStride
  omega

omit [Host] in
/-- A word of a slot is in its line. -/
theorem slotAt_line {i o j : Nat} (ho : o + j < 640) : (passSlot L M).Line i (slotAt L i o + BitVec.ofNat 64 j) := by
  show InRange (slotAddr L i) 640 _
  unfold InRange slotAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ho

/-- **The claims share nothing but their worker's slot.** -/
theorem PassIn.ok (h : PassIn E L M R WInv WRd d) (hL : L.rowsOff = 0 ∨ L.rowsOff = 24) :
    (passSlot L M).Ok M.T M.nTasks (PassJ E L M R WRd) (PassRd E R WRd) (RowsOut L M) (rowsQ L M) d where
  word := by show 8 ≤ 640; decide
  apart w w' hw hw' hne q h1 h2 := by
    have h1 := (h.line_iff hw).1 h1
    have h2 := (h.line_iff hw').1 h2
    omega
  line w q hw hq := ⟨.inr (.inl (h.line_slots hw hq)), (h.slotsApart q (h.line_slots hw hq)).1⟩
  out c q hc := fun ⟨t, _, h2, h3⟩ ↦ by
    have hq := h.taskOut_dst (Nat.lt_of_lt_of_le h2 hc.2.1) h3
    exact ⟨h.dstApart q hq, fun w hw hl ↦ (h.slotsApart q (h.line_slots hw hl)).2 hq⟩
  outApart c c' hc hc' ha q := fun ⟨t, h1, h2, h3⟩ ⟨t', h1', h2', h3'⟩ ↦ by
    have b1 := Nat.lt_of_lt_of_le h2 hc.2.1
    have b2 := Nat.lt_of_lt_of_le h2' hc'.2.1
    have h3 := (h.taskOut_iff b1).1 h3
    have h3' := (h.taskOut_iff b2).1 h3'
    rcases ha with ha | ha
    · have : rowBytes * (M.at_ t 0 + M.n t) ≤ rowBytes * M.at_ t' 0 := Nat.mul_le_mul_left _ (M.at_apart h.group.1 h.tasks (by omega) b2)
      omega
    · have : rowBytes * (M.at_ t' 0 + M.n t') ≤ rowBytes * M.at_ t 0 := Nat.mul_le_mul_left _ (M.at_apart h.group.1 h.tasks (by omega) b1)
      omega
  post c d1 d2 hc hQ hd t h1 h2 j hj w hw := by
    refine (hQ t h1 h2 j hj w hw).of_agree fun i hi ↦ hd _ ⟨t, h1, h2, ?_⟩
    have ht := Nat.lt_of_lt_of_le h2 hc.2.1
    have hb := h.dstNw
    have hl := M.at_le h.group.1 h.tasks ht
    have h5 : rowBytes * (M.at_ t 0 + j + 1) ≤ rowBytes * (M.at_ t 0 + M.n t) := Nat.mul_le_mul_left _ (by omega)
    have h6 : rowBytes * (M.at_ t 0 + M.n t) ≤ rowBytes * (M.live * M.segments) := Nat.mul_le_mul_left _ hl
    have e : M.at_ t j = M.at_ t 0 + j := rfl
    have hw : w < 4800 := hw
    unfold NoWrap at hb
    refine (h.taskOut_iff ht).2 ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, e, Sym.toNat_add_ofNat _ _ (by unfold rowBytes at *; omega)]
    unfold rowBytes at *
    omega
  blocks w d1 d2 hd := by
    show [(slotBuf d2 L w, bufBytes M)] = [(slotBuf d1 L w, bufBytes M)]
    unfold slotBuf Skip.wordAt
    rw [wordOf_congr fun i hi ↦ hd _ (slotAt_line (by omega))]
  holds w v d1 d2 hv hd := by
    obtain ⟨h1, h2, h3, h4⟩ := hv
    have hp : 8 * (preWords L).length ≤ 24 := by unfold preWords; split <;> simp
    have ag : ∀ {o : Nat}, o + 8 ≤ 640 → ∀ i < 8, d2.get? (slotAt L w o + BitVec.ofNat 64 i) = d1.get? (slotAt L w o + BitVec.ofNat 64 i) :=
      fun ho i hi ↦ hd _ (.inl (slotAt_line (by omega)))
    refine ⟨fun j hj ↦ (h1 j hj).of_agree (ag (by omega)), h2.of_agree (ag (by omega)), h3.of_agree (ag (by omega)), fun n hn ↦ (h4 n hn).of_agree fun i hi ↦ ?_⟩
    have e : sumsAddr L w + BitVec.ofNat 64 (8 * n) = slotAt L w (L.rowsOff + 24 + 8 * n) := by
      unfold sumsAddr slotAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact ag (by omega) i hi
  init w hw := h.empty w hw

end

section
variable [Host] {E : PassEnv} {L : PassLay} {M : PassModel} {R : RoundPtrs} {WInv : DataMem → Prop} {WRd : BitVec 64 → Prop}
  {rt : Runtime} {S off : Nat} {tbs : Nat → BitVec 64} {vt : BitVec 64} {entry : Int64} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- Where the job's bytes lie: mapped, off what the pool and the runtime own, and the slots and the table not in what the dispatch keeps fixed. -/
@[expose] def PassPlace (E : PassEnv) (L : PassLay) (M : PassModel) (R : RoundPtrs) (WRd : BitVec 64 → Prop) (D : Disp) : Prop :=
  (∀ q, PassJ E L M R WRd q → (D.m.dmem.get? q).isSome ∧ ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q) ∧
    ∀ q, InRange L.slots (slotStride * M.T) q ∨ InRange L.dst (dstBytes M) q → ¬ D.Fixed q

/-- **What the pass leaves** in the memory `d` when the site's wait is over, for the dispatch `D`: every task's rows are in the table; and there are claims `cs` that tile the
tasks, so that worker `w`'s slot is empty if it ran none of them, and else holds the sums of the tasks of its own, in their order. The full slots' buffers are live blocks
in memory that the runtime could hand out at the dispatch's start. -/
@[expose] def PassLeft (L : PassLay) (M : PassModel) (D : Disp) (d : DataMem) : Prop :=
  (∀ t < M.nTasks, RowsAt L M t d) ∧ ∃ cs γ, Tiles D.T 0 M.nTasks cs ∧
    (∀ w < D.T, (passSlot L M).After w (cs.filter (·.worker == w)) d ∧ ∀ b ∈ (passSlot L M).slots.H w d, b ∈ γ.rt.live ∧
      ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.m.dmem q) ∧
    LocalReal D False ((passSlot L M).Wr (RowsOut L M)) (fun c _ ↦ rowsQ L M c) γ d

/-- The job's memory does not name the cause of a refused request. -/
theorem PassIn.because {e : DataMem} (h : PassIn E L M R WInv WRd e) (short : Prop) : @PassIn (Host.because short) E L M R WInv WRd e := by
  because_of h at short

/-- **The pass's dispatch**: a claim stops, or the site is at `out` in a state of `I`, the wait over, and the pass is done (`PassLeft`). -/
theorem pass_dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S M.T tbs off (passJob E M vt entry) cell σ lines wp o m slot priv out J₀ I stop) {N : Claim → Nat}
    (h : PassIn E L M R WInv WRd m.dmem) (hL : L.rowsOff = 0 ∨ L.rowsOff = 24) (hrun : EachCause (fun h s ↦ @PassRun h rt S tbs cell E L M R vt entry WRd N s m.dmem) stop)
    (hJ : ∀ stk mem, PassPlace E L M R WRd (dispOf rt S M.T tbs off (passJob E M vt entry) cell σ lines 0 m slot priv stop stk mem))
    (hhu : HoleUnmapped m.dmem) (hnw : ∀ w < M.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      PassLeft L M (dispOf rt S M.T tbs off (passJob E M vt entry) cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) st.data.dmem) o := by
  refine ((h.ok hL).dispatch hd hA hrun (fun stk mem ↦ ?_) hhu fun _ ↦ hnw).mono fun st hs ↦ hs.imp_right fun ⟨h1, h2, h3, cs, γ, h4, h5, h6, h7⟩ ↦
    ⟨h1, h2, h3, fun t ht ↦ ?_, cs, γ, h4, h6, h7⟩
  · obtain ⟨P1, P2⟩ := hJ stk mem
    refine ⟨fun q hq ↦ (P1 q hq).1, fun q hq ↦ (P1 q hq).2, fun _ q _ hq ↦ .inl (.inl hq), fun c q hc hq ↦ ?_⟩
    rcases hq with hq | ⟨t, _, h2, h3⟩
    · have := h.line_slots hc.2.2 hq
      exact ⟨.inr (.inl this), P2 q (.inl this)⟩
    · have := h.taskOut_dst (Nat.lt_of_lt_of_le h2 hc.2.1) h3
      exact ⟨.inr (.inr this), P2 q (.inr this)⟩
  · obtain ⟨c, hc, h8, h9⟩ := OpenFolds.tiles_cover h4 (Nat.zero_le t) ht
    exact h5 c hc t h8 h9

#guard_axioms pass_dispatch

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
