module

public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.ClaimAlloc
import ProverAsm.Heavy

/-!
# A function that a claim calls, and that allocates

`AllocGo` is the walk of a claim that allocates: from the claim's entry, over the claim's own bytes. A claim's code calls
functions of the prover that allocate too (`Plan::new`'s closure: `next`, `reserve_rehash`, `grow_one`). The walk of such a
function is stated from the function's own entry `m'`, over the bytes `R'` and `W'` that it uses and the blocks `cs` that it may
free or move (`AllocFn`). `AllocFn.call` takes it as a part of the caller's walk.

- `CallIn`: the callee's bytes are among the caller's. A block of the caller that the callee only writes in is in `rest`, its
  bytes in `W'`: the callee cannot free it.
- `Framed`: what the callee leaves of the caller's own bytes and of `rest`: all but `W'` and the callee's stack.
- `AllocGo.bind`: a walk, then the rest of the walk.
- `AllocGo.callee`: a callee's walk is a walk of the caller's.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **A callee's bytes are the caller's**: `S'` bytes of stack at the callee's entry `m'` are on the caller's stack, what it reads
the caller reads, and what it writes the caller may write, with the blocks `rest`. -/
structure CallIn (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (rest : List (BitVec 64 × Nat))
    (S' : Nat) (R' W' : BitVec 64 → Prop) (m' : MachineData) : Prop where
  rd : ∀ q, R' q → R q
  wr : ∀ q, W' q → AllocWr S W m rest q
  stack : ∀ q, scratchRet m' S' q → scratchRet m S q

/-- **What a callee leaves** from memory `d0` to `d` while it holds the blocks `cs`: the caller's own bytes and those of `rest`, but for
`W'` and the callee's stack; `cs` lies off all of them. -/
structure Framed [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (rest : List (BitVec 64 × Nat))
    (S' : Nat) (W' : BitVec 64 → Prop) (m' : MachineData) (d0 : DataMem) (cs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  same : ∀ q, AllocRd S R W m rest q → ¬ W' q → ¬ scratchRet m' S' q → d.get? q = d0.get? q
  mapped : ∀ q, AllocRd S R W m rest q → (d0.get? q).isSome → (d.get? q).isSome
  off : ∀ q, InWords cs q → ¬ AllocRd S R W m rest q

/-- **The contract of a function that a claim calls**, at `entry`: with `S` bytes of stack and `k` ends of segments, from each state
where `P` gives its bytes `R` and `W` and its blocks `cs`, it returns with `Q` or stops. -/
def AllocFn [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (stop : MachineState → Prop) (k : Nat) (entry : Int64)
    (P : (BitVec 64 → Prop) → (BitVec 64 → Prop) → List (BitVec 64 × Nat) → MachineData → Prop)
    (Q : MachineData → List (BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  ∀ R W cs m, P R W cs m → AllocGo rt S tb R W m (fun _ _ ↦ True) stop
    (fun cs' st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ Q m cs' st.data) k cs ⟨m, entry⟩

end

public section

theorem InWords.append {bs bs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InWords (bs ++ bs') q) :
    InWords bs q ∨ InWords bs' q := by
  obtain ⟨b, hb, h⟩ := h
  exact (List.mem_append.mp hb).imp (fun hb ↦ ⟨b, hb, h⟩) fun hb ↦ ⟨b, hb, h⟩

theorem InWords.left {bs bs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InWords bs q) : InWords (bs ++ bs') q :=
  h.imp fun _ h ↦ ⟨List.mem_append_left _ h.1, h.2⟩

theorem InWords.right {bs bs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InWords bs' q) : InWords (bs ++ bs') q :=
  h.imp fun _ h ↦ ⟨List.mem_append_right _ h.1, h.2⟩

section
variable [Kraken.Labels] {S S' : Nat} {R W R' W' : BitVec 64 → Prop} {m m' : MachineData} {rest cs cs' : List (BitVec 64 × Nat)}
  {d0 d d' : DataMem}

/-- The bytes that a claim reads with fewer blocks. -/
theorem AllocRd.right {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : AllocRd S R W m rest q) :
    AllocRd S R W m (bs ++ rest) q :=
  h.imp_right (Or.imp_right (Or.imp_right (Or.imp_right InWords.right)))

theorem AllocWr.rd {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : AllocWr S W m bs q) : AllocRd S R W m bs q :=
  .inr (h.imp_right (Or.imp_right .inr))

omit [Kraken.Labels] in
/-- What the callee writes, the caller may write. -/
theorem CallIn.wr_in (h : CallIn S R W m rest S' R' W' m') {q : BitVec 64} (hq : AllocWr S' W' m' cs q) :
    AllocWr S W m (cs ++ rest) q := by
  rcases hq with hq | hq | hq
  · exact (h.wr q hq).imp_right (Or.imp_right InWords.right)
  · exact .inr (.inl (h.stack q hq))
  · exact .inr (.inr hq.left)

/-- What the callee reads, the caller may read. -/
theorem CallIn.rd_in (h : CallIn S R W m rest S' R' W' m') {q : BitVec 64} (hq : AllocRd S' R' W' m' cs q) :
    AllocRd S R W m (cs ++ rest) q := by
  rcases hq with hq | hq | hq | hq | hq
  · exact .inl (h.rd q hq)
  · exact (h.wr_in (cs := cs) (.inl hq)).rd
  · exact (h.wr_in (cs := cs) (.inr (.inl hq))).rd
  · exact .inr (.inr (.inr (.inl hq)))
  · exact (h.wr_in (cs := cs) (.inr (.inr hq))).rd

/-- What the caller knows at a return, the callee knows. -/
theorem CallBack.callee {S₀ : Nat} {X : BitVec 64 → Prop} {st st' : MachineState} (h : CallIn S R W m rest S' R' W' m')
    (hb : CallBack S S₀ R W m (cs ++ rest) X st st') : CallBack S' S₀ R' W' m' cs X st st' :=
  ⟨hb.pc, hb.rsp, hb.regs, hb.df, fun q hq ↦ hb.mem q (h.rd_in hq), fun q hq ↦ hb.mapped q (h.rd_in hq)⟩

theorem NewBlock.callee {p : BitVec 64} {n : Nat} (h : CallIn S R W m rest S' R' W' m')
    (hb : NewBlock S R W m (cs ++ rest) d p n) : NewBlock S' R' W' m' cs d p n :=
  ⟨hb.ne, hb.pos, hb.mapped, hb.noWrap, hb.top, fun q hq hr ↦ hb.off q hq (h.rd_in hr), hb.size, hb.hole, hb.got⟩

theorem Framed.refl (h : ∀ q, InWords cs q → ¬ AllocRd S R W m rest q) : Framed S R W m rest S' W' m' d0 cs d0 :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ h ↦ h, h⟩

/-- A segment of the callee. -/
theorem Framed.ran (h : Framed S R W m rest S' W' m' d0 cs d) (hr : Ran S' W' m' cs d d') : Framed S R W m rest S' W' m' d0 cs d' :=
  ⟨fun q hq h1 h2 ↦ (hr.1 q fun hw ↦ hw.elim h1 fun hw ↦ hw.elim h2 fun hw ↦ h.off q hw hq).trans (h.same q hq h1 h2),
    fun q hq hm ↦ hr.2 q (h.mapped q hq hm), h.off⟩

/-- Steps of other claims. -/
theorem Framed.others (h : Framed S R W m rest S' W' m' d0 cs d)
    (hd : ∀ q, AllocRd S R W m (cs ++ rest) q → d'.get? q = d.get? q) : Framed S R W m rest S' W' m' d0 cs d' :=
  ⟨fun q hq h1 h2 ↦ (hd q hq.right).trans (h.same q hq h1 h2), fun q hq hm ↦ by rw [hd q hq.right]; exact h.mapped q hq hm, h.off⟩

/-- A call of the allocator that the callee makes, which leaves it the blocks `cs'`. -/
theorem Framed.back {S₀ : Nat} {X : BitVec 64 → Prop} {st st' : MachineState} {cs₀ : List (BitVec 64 × Nat)}
    (h : Framed S R W m rest S' W' m' d0 cs st.data.dmem) (hc : ∀ q, scratchRet st.data S₀ q → scratchRet m' S' q)
    (hX : ∀ q, X q → AllocWr S' W' m' cs q) (hb : CallBack S S₀ R W m (cs₀ ++ rest) X st st')
    (hoff : ∀ q, InWords cs' q → ¬ AllocRd S R W m rest q) : Framed S R W m rest S' W' m' d0 cs' st'.data.dmem := by
  refine ⟨fun q hq h1 h2 ↦ ?_, fun q hq hm ↦ hb.mapped q (AllocRd.right (bs := cs₀) hq) (h.mapped q hq hm), hoff⟩
  refine (hb.mem q (AllocRd.right (bs := cs₀) hq) (fun hs ↦ h2 (hc q (BarFix.toRet hs))) fun hx ↦ ?_).trans (h.same q hq h1 h2)
  rcases hX q hx with hw | hw | hw
  · exact h1 hw
  · exact h2 hw
  · exact h.off q hw hq

theorem Framed.off_cons {p : BitVec 64} {n : Nat} (h : ∀ q, InWords cs q → ¬ AllocRd S R W m rest q)
    (hb : NewBlock S R W m (cs' ++ rest) d p n) : ∀ q, InWords ((p, n) :: cs) q → ¬ AllocRd S R W m rest q := by
  rintro q ⟨b, hb', hq⟩ hr
  rcases List.mem_cons.mp hb' with rfl | hb'
  · exact hb.off q hq hr.right
  · exact h q ⟨b, hb', hq⟩ hr

theorem Framed.off_erase {b : BitVec 64 × Nat} (h : ∀ q, InWords cs q → ¬ AllocRd S R W m rest q) :
    ∀ q, InWords (cs.erase b) q → ¬ AllocRd S R W m rest q :=
  fun q ⟨b', hb', hq⟩ ↦ h q ⟨b', List.mem_of_mem_erase hb', hq⟩

end

section
variable [Host] {rt : Runtime} {S S' : Nat} {tb : BitVec 64} {R W R' W' : BitVec 64 → Prop} {m m' : MachineData}
  {rest : List (BitVec 64 × Nat)} {d0 : DataMem} {Mid Mid' : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop}
  {End End' : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **A walk, then the rest of the walk** from each state in which it ends. -/
theorem AllocGo.bind {k₂ : Nat} (hE : ∀ bs st, End' bs st → AllocGo rt S tb R W m Mid stop End k₂ bs st) :
    ∀ (k₁ : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState), AllocGo rt S tb R W m Mid stop End' k₁ bs st →
      AllocGo rt S tb R W m Mid stop End (k₂ + k₁) bs st
  | 0, bs, st, h => by
    rw [AllocGo] at h
    exact .run (Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right (hE bs st1)))
  | k₁ + 1, bs, st, h => by
    rw [AllocGo] at h
    rw [show k₂ + (k₁ + 1) = (k₂ + k₁) + 1 from rfl, AllocGo]
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦
      ⟨h3.1, AllocGo.bind hE k₁ bs' st' h3.2⟩)

/-- **A callee's walk is a walk of its caller's**, which holds the blocks `rest` besides the callee's. At the end the caller's own bytes
and those of `rest` are as at the call, but for what the callee may write (`Framed`). -/
theorem AllocGo.callee (hS : CallIn S R W m rest S' R' W' m')
    (hM : ∀ cs d, Framed S R W m rest S' W' m' d0 cs d → Mid' cs d → Mid (cs ++ rest) d) :
    ∀ (k : Nat) (cs : List (BitVec 64 × Nat)) (st : MachineState), Framed S R W m rest S' W' m' d0 cs st.data.dmem →
      AllocGo rt S' tb R' W' m' Mid' stop End' k cs st →
      AllocGo rt S tb R W m Mid stop (fun bs st ↦ ∃ cs, bs = cs ++ rest ∧ End' cs st ∧
        Framed S R W m rest S' W' m' d0 cs st.data.dmem) k (cs ++ rest) st
  | 0, cs, st, hf, h => by
    rw [AllocGo] at *
    refine Eventually.monoR (Eventually.of_imp (fun _ _ h ↦ runStepIn_mono (fun _ ↦ hS.rd_in) (fun _ ↦ hS.wr_in) h) h)
      fun st1 h1 ↦ h1.imp_right fun ⟨hr, he⟩ ↦ ?_
    exact ⟨⟨hr.1.mono fun _ ↦ hS.wr_in, hr.2⟩, cs, rfl, he, hf.ran hr⟩
  | k + 1, cs, st, hf, h => by
    rw [AllocGo] at *
    refine Eventually.monoR (Eventually.of_imp (fun _ _ h ↦ runStepIn_mono (fun _ ↦ hS.rd_in) (fun _ ↦ hS.wr_in) h) h)
      fun st1 h1 ↦ h1.imp_right fun ⟨hr, he⟩ ↦ ⟨⟨hr.1.mono fun _ ↦ hS.wr_in, hr.2⟩, ?_⟩
    have hf1 := hf.ran hr
    -- the rest of the walk, from a state that the callee's walk goes on from
    have go : ∀ cs' st', Framed S R W m rest S' W' m' d0 cs' st'.data.dmem →
        Mid' cs' st'.data.dmem ∧ AllocGo rt S' tb R' W' m' Mid' stop End' k cs' st' →
        Mid (cs' ++ rest) st'.data.dmem ∧ AllocGo rt S tb R W m Mid stop (fun bs st ↦ ∃ cs, bs = cs ++ rest ∧ End' cs st ∧
          Framed S R W m rest S' W' m' d0 cs st.data.dmem) k (cs' ++ rest) st' := fun cs' st' h1 h2 ↦
      ⟨hM cs' _ h1 h2.1, AllocGo.callee hS hM k cs' st' h1 h2.2⟩
    have hcall : ∀ {S₀ : Nat}, HeapCall rt S' S₀ m' st1 → HeapCall rt S S₀ m st1 := fun h ↦
      ⟨h.budget, h.stack, fun q hq ↦ hS.stack q (h.sub q hq), h.df⟩
    have none : ∀ q, (fun _ : BitVec 64 ↦ False) q → AllocWr S' W' m' cs q := fun _ h ↦ h.elim
    cases he with
    | pause h => exact .pause fun d' hd ↦ go cs _ (hf1.others hd) (h d' fun q hq ↦ hd q (hS.rd_in hq))
    | tls h pc idx nw k =>
      exact .tls (hcall h) pc (fun q hq ↦ hS.rd q (idx q hq)) nw fun st' h1 h2 ↦
        go cs st' (hf1.back h.sub none h1 hf1.off) (k st' (h1.callee hS) h2)
    | cxa h pc dso k => exact .cxa (hcall h) pc dso fun st' h1 ↦ go cs st' (hf1.back h.sub none h1 hf1.off) (k st' (h1.callee hS))
    | malloc h pc pos k =>
      refine .malloc (hcall h) pc pos fun st' bs' h1 h2 ↦ ?_
      rcases h2 with ⟨h2, rfl⟩ | ⟨h2, h3, rfl⟩
      · exact go cs st' (hf1.back h.sub none h1 hf1.off) (k st' cs (h1.callee hS) (.inl ⟨h2, rfl⟩))
      · exact go (_ :: cs) st' (hf1.back h.sub none h1 (Framed.off_cons hf1.off h2))
          (k st' _ (h1.callee hS) (.inr ⟨h2.callee hS, h3, rfl⟩))
    | calloc h pc pos k =>
      refine .calloc (hcall h) pc pos fun st' bs' ⟨h1, h2⟩ ↦ ?_
      rcases h2 with ⟨h2, rfl⟩ | ⟨h2, h3, h4, rfl⟩
      · exact go cs st' (hf1.back h.sub none h1 hf1.off) (k st' cs ⟨h1.callee hS, .inl ⟨h2, rfl⟩⟩)
      · exact go (_ :: cs) st' (hf1.back h.sub none h1 (Framed.off_cons hf1.off h2))
          (k st' _ ⟨h1.callee hS, .inr ⟨h2.callee hS, h3, h4, rfl⟩⟩)
    | memalign h pc al pos nw out k =>
      refine .memalign (hcall h) pc al pos nw (fun q hq ↦ ⟨hS.wr_in (out q hq).1, (out q hq).2⟩) fun st' bs' h1 h2 ↦ ?_
      rcases h2 with ⟨h2, rfl⟩ | ⟨h2, p, h3, h4, h5, rfl⟩
      · exact go cs st' (hf1.back h.sub (fun q hq ↦ (out q hq).1) h1 hf1.off) (k st' cs (h1.callee hS) (.inl ⟨h2, rfl⟩))
      · exact go (_ :: cs) st' (hf1.back h.sub (fun q hq ↦ (out q hq).1) h1 (Framed.off_cons hf1.off h4))
          (k st' _ (h1.callee hS) (.inr ⟨h2, p, h3, h4.callee hS, h5, rfl⟩))
    | @free S₀ h pc b mem arg k =>
      refine .free (hcall h) pc (List.mem_append_left _ mem) arg fun st' h1 ↦ ?_
      rw [List.erase_append_left _ mem] at h1 ⊢
      exact go _ st' (hf1.back h.sub none h1 (Framed.off_erase hf1.off)) (k st' (h1.callee hS))
    | @realloc S₀ h pc b mem arg pos k =>
      refine .realloc (hcall h) pc (List.mem_append_left _ mem) arg pos fun st' bs' h1 ↦ ?_
      rcases h1 with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, h4, rfl⟩
      · exact go cs st' (hf1.back h.sub none h2 hf1.off) (k st' cs (.inl ⟨h1, h2.callee hS, rfl⟩))
      · rw [List.erase_append_left _ mem] at h1 h2 ⊢
        exact go (_ :: _) st' (hf1.back h.sub none h1 (Framed.off_cons (Framed.off_erase hf1.off) h2))
          (k st' _ (.inr ⟨h1.callee hS, h2.callee hS, h3, h4, rfl⟩))

/-- **A call of a function that allocates**, in the walk of a claim: the claim is at the function's entry with the blocks `cs` for it and
`rest`, and goes on from each return that the function's contract allows. -/
theorem AllocFn.call {k k₂ : Nat} {entry : Int64} {P : (BitVec 64 → Prop) → (BitVec 64 → Prop) → List (BitVec 64 × Nat) → MachineData → Prop}
    {Q : MachineData → List (BitVec 64 × Nat) → MachineData → Prop} (hfn : AllocFn rt S' tb stop k entry P Q)
    {cs : List (BitVec 64 × Nat)} {st : MachineState} (hpc : st.pc = entry) (hP : P R' W' cs st.data)
    (hS : CallIn S R W m rest S' R' W' st.data) (hoff : ∀ q, InWords cs q → ¬ AllocRd S R W m rest q)
    (cont : ∀ cs' st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ g, calleeSaved g = true → st'.data.regs.get64 g = st.data.regs.get64 g) → Q st.data cs' st'.data →
      Framed S R W m rest S' W' st.data st.data.dmem cs' st'.data.dmem →
      AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k₂ (cs' ++ rest) st') :
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End (k₂ + k) (cs ++ rest) st := by
  obtain ⟨d, pc⟩ := st
  subst hpc
  refine AllocGo.bind (End' := _) ?_ k _ _ (AllocGo.callee hS (fun _ _ _ _ ↦ trivial) k cs ⟨d, pc⟩ (.refl hoff) (hfn R' W' cs d hP))
  rintro bs st' ⟨cs', rfl, ⟨h1, h2, h3, h4⟩, h5⟩
  exact cont cs' st' h1 h2 h3 h4 h5

end

end

#guard_axioms AllocGo.bind
#guard_axioms AllocGo.callee
#guard_axioms AllocFn.call

end ProverAsm.Runtime
