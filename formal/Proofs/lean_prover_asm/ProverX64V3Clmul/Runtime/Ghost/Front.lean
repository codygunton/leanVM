module

public import ProverX64V3Clmul.Runtime.Ghost.Lift
import ProverAsm.Heavy

/-!
# A claim that writes its worker's slot in its last segment only

A claim that fills its worker's slot calls the allocator first, and stores the blocks' addresses when it has them all. Up to there its walk is that of a claim that reads the
slot and writes nothing but its stack and its blocks.

- `AllocGo.front`: such a walk, with the last segment's end going on in the claim's own bytes, is a walk of the claim. Between its segments the slot is as at its entry (`Mid`).
- `AllocGo.moreMid`: `AllocGo.more` with a fact `Mid` between the segments.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

section
variable [Kraken.Labels] {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData}

/-- What the claim writes it also reads, so it reads the same bytes if it may write none of them. -/
theorem allocRd_front (hWR : ∀ q, W q → R q) (bs : List (BitVec 64 × Nat)) : AllocRd S R (fun _ ↦ False) m bs = AllocRd S R W m bs :=
  funext fun q ↦ propext ⟨fun h ↦ h.imp_right fun h ↦ h.elim False.elim .inr, fun h ↦ h.elim .inl fun h ↦ h.elim (fun h ↦ .inl (hWR q h)) fun h ↦ .inr (.inr h)⟩

omit [Kraken.Labels] in
theorem allocWr_front {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : AllocWr S (fun _ ↦ False) m bs q) : AllocWr S W m bs q := h.elim False.elim .inr

theorem CallBack.front (hWR : ∀ q, W q → R q) {bs : List (BitVec 64 × Nat)} {X : BitVec 64 → Prop} {st st' : MachineState} (h : CallBack S S' R W m bs X st st') :
    CallBack S S' R (fun _ ↦ False) m bs X st st' :=
  ⟨h.pc, h.rsp, h.regs, h.df, by rw [allocRd_front hWR]; exact h.mem, by rw [allocRd_front hWR]; exact h.mapped⟩

theorem NewBlock.front (hWR : ∀ q, W q → R q) {bs : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {n : Nat} (h : NewBlock S R W m bs d p n) :
    NewBlock S R (fun _ ↦ False) m bs d p n :=
  ⟨h.ne, h.pos, h.mapped, h.noWrap, h.top, by rw [allocRd_front hWR]; exact h.off, h.size, h.hole, h.got⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData} {stop : MachineState → Prop}
  {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {End End' : List (BitVec 64 × Nat) → MachineState → Prop}

/-- The bytes that the claim may write are as at its entry, and in none of its blocks. -/
@[expose] def Untouched (W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∀ q, W q → d.get? q = m.dmem.get? q ∧ ¬ InWords bs q

omit [Host] in
theorem Untouched.ran [Kraken.Labels] (hW : ∀ q, W q → ¬ scratchRet m S q) {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : Untouched W m bs d)
    (hr : Ran S (fun _ ↦ False) m bs d d') : Untouched W m bs d' := fun q hq ↦
  ⟨(hr.1 q fun h' ↦ h'.elim id fun h' ↦ h'.elim (hW q hq) (h q hq).2).trans (h q hq).1, (h q hq).2⟩

theorem Untouched.back (hWR : ∀ q, W q → R q) (hW : ∀ q, W q → ¬ scratchRet m S q) {S' : Nat} {bs bs₀ bs' : List (BitVec 64 × Nat)} {X : BitVec 64 → Prop}
    {st st' : MachineState} {d : DataMem} (h : Untouched W m bs st.data.dmem) (hh : HeapCall rt S S' m st) (hc : CallBack S S' R W m bs₀ X st st') (hX : ∀ q, W q → ¬ X q)
    (hb : ∀ b ∈ bs', b ∈ bs ∨ NewBlock S R W m bs₀ d b.1 b.2) : Untouched W m bs' st'.data.dmem := fun q hq ↦
  ⟨(hc.mem q (.inl (hWR q hq)) (fun h' ↦ hW q hq (hh.sub q (ret_of_scratch h'))) (hX q hq)).trans (h q hq).1, fun ⟨b, hm, hq'⟩ ↦
    (hb b hm).elim (fun hm ↦ (h q hq).2 ⟨b, hm, hq'⟩) fun hn ↦ hn.off q hq' (.inl (hWR q hq))⟩

/-- **A walk that writes none of `W` is the front of one that writes `W` after its last call.** -/
theorem AllocGo.front (hWR : ∀ q, W q → R q) (hW : ∀ q, W q → ¬ scratchRet m S q) (hMid : ∀ bs d, Untouched W m bs d → Mid bs d)
    (hE : ∀ bs st, End bs st → Untouched W m bs st.data.dmem → Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs)) (fun st1 ↦ stop st1 ∨
      Ran S W m bs st.data.dmem st1.data.dmem ∧ End' bs st1) st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState), Untouched W m bs st.data.dmem →
    AllocGo rt S tb R (fun _ ↦ False) m (fun _ _ ↦ True) stop End k bs st → AllocGo rt S tb R W m Mid stop End' k bs st := by
  have up : ∀ {bs : List (BitVec 64 × Nat)} {P : MachineState → Prop} {st : MachineState},
      Eventually (RunStepIn Host.exe rt.loose (AllocRd S R (fun _ ↦ False) m bs) (AllocWr S (fun _ ↦ False) m bs)) P st →
      Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs)) P st := fun h ↦
    h.of_imp fun _ _ ↦ runStepIn_mono (fun q hq ↦ by rwa [allocRd_front hWR] at hq) fun _ ↦ allocWr_front
  have rn : ∀ {bs : List (BitVec 64 × Nat)} {d d' : DataMem}, Ran S (fun _ ↦ False) m bs d d' → Ran S W m bs d d' := fun h ↦
    ⟨fun q hq ↦ h.1 q fun h' ↦ hq (allocWr_front h'), h.2⟩
  intro k
  induction k with
  | zero =>
    intro bs st hu h
    rw [AllocGo] at h ⊢
    refine (up h).bindR fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hr, h1⟩
    · exact .done _ (.inl h1)
    · exact (hE bs st1 h1 (hu.ran hW hr)).monoR fun _ h2 ↦ h2.imp_right fun h2 ↦ ⟨(rn hr).trans h2.1, h2.2⟩
  | succ k ih =>
    intro bs st hu h
    rw [AllocGo] at h ⊢
    refine (up h).monoR fun st1 h1 ↦ h1.imp_right fun ⟨hr, h2⟩ ↦ ⟨rn hr, ?_⟩
    have hu1 := hu.ran hW hr
    have go : ∀ {bs' st'}, Untouched W m bs' st'.data.dmem → True ∧ AllocGo rt S tb R (fun _ ↦ False) m (fun _ _ ↦ True) stop End k bs' st' →
        Mid bs' st'.data.dmem ∧ AllocGo rt S tb R W m Mid stop End' k bs' st' := fun h1 h2 ↦ ⟨hMid _ _ h1, ih _ _ h1 h2.2⟩
    cases h2 with
    | pause h2 =>
      refine .pause fun d' hd ↦ go (fun q hq ↦ ⟨(hd q (.inl (hWR q hq))).trans (hu1 q hq).1, (hu1 q hq).2⟩) (h2 d' ?_)
      rw [allocRd_front hWR]
      exact hd
    | tls hh pc idx nw back =>
      exact .tls hh pc idx nw fun st' h1 h2 ↦ go (hu1.back (d := st'.data.dmem) hWR hW hh h1 (fun _ _ h ↦ h) fun _ h ↦ .inl h) (back st' (h1.front hWR) h2)
    | malloc hh pc pos back =>
      refine .malloc hh pc pos fun st' bs' h1 h2 ↦ go (hu1.back (d := st'.data.dmem) hWR hW hh h1 (fun _ _ h ↦ h) ?_) (back st' bs' (h1.front hWR)
        (h2.imp_right fun ⟨a, b, c⟩ ↦ ⟨a.front hWR, b, c⟩))
      rcases h2 with ⟨-, rfl⟩ | ⟨hn, -, rfl⟩
      · exact fun _ h ↦ .inl h
      · exact fun b hb ↦ by
          rcases List.mem_cons.1 hb with rfl | h
          exacts [.inr hn, .inl h]
    | calloc hh pc pos back =>
      refine .calloc hh pc pos fun st' bs' ⟨h1, h2⟩ ↦ go (hu1.back (d := st'.data.dmem) hWR hW hh h1 (fun _ _ h ↦ h) ?_) (back st' bs' ⟨h1.front hWR,
        h2.imp_right fun ⟨a, b, c⟩ ↦ ⟨a.front hWR, b, c⟩⟩)
      rcases h2 with ⟨-, rfl⟩ | ⟨hn, -, -, rfl⟩
      · exact fun _ h ↦ .inl h
      · exact fun b hb ↦ by
          rcases List.mem_cons.1 hb with rfl | h
          exacts [.inr hn, .inl h]
    | memalign hh pc al pos nw out back =>
      refine .memalign hh pc al pos nw (fun q hq ↦ ⟨allocWr_front (out q hq).1, (out q hq).2⟩) fun st' bs' h1 h2 ↦ go (hu1.back (d := st'.data.dmem) hWR hW hh h1
        (fun q hq h ↦ (out q h).1.elim id fun h ↦ h.elim (hW q hq) (hu1 q hq).2) ?_) (back st' bs' (h1.front hWR)
        (h2.imp_right fun ⟨a, p, b, c, d, e⟩ ↦ ⟨a, p, b, c.front hWR, d, e⟩))
      rcases h2 with ⟨-, rfl⟩ | ⟨-, p, -, hn, -, rfl⟩
      · exact fun _ h ↦ .inl h
      · exact fun b hb ↦ by
          rcases List.mem_cons.1 hb with rfl | h
          exacts [.inr hn, .inl h]
    | free hh pc mem arg back =>
      exact .free hh pc mem arg fun st' h1 ↦ go (hu1.back (d := st'.data.dmem) hWR hW hh h1 (fun _ _ h ↦ h) fun _ h ↦ .inl (List.mem_of_mem_erase h)) (back st' (h1.front hWR))
    | realloc hh pc mem arg pos back =>
      refine .realloc hh pc mem arg pos fun st' bs' h1 ↦ go ?_ (back st' bs' (h1.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b.front hWR, c⟩) fun ⟨a, b, c⟩ ↦ ⟨a.front hWR, b.front hWR, c⟩))
      rcases h1 with ⟨-, h1, rfl⟩ | ⟨h1, hn, -, -, rfl⟩
      · exact hu1.back (d := st'.data.dmem) hWR hW hh h1 (fun _ _ h ↦ h) fun _ h ↦ .inl h
      · exact hu1.back (d := st'.data.dmem) hWR hW hh h1 (fun _ _ h ↦ h) fun b hb ↦ by
          rcases List.mem_cons.1 hb with rfl | h
          exacts [.inr hn, .inl (List.mem_of_mem_erase h)]

/-- **More segment ends than the walk has calls**: the claim pauses at its end, where `Mid` holds. -/
theorem AllocGo.moreMid (hE : ∀ bs st d', End bs st → (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) →
      Mid bs d' ∧ End bs ⟨{ st.data with dmem := d' }, st.pc⟩) (j : Nat) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState),
    AllocGo rt S tb R W m Mid stop End k bs st → AllocGo rt S tb R W m Mid stop End (k + j) bs st
  | 0, bs, st, h => by
    have wait : ∀ (j : Nat) (st : MachineState), End bs st → AllocGo rt S tb R W m Mid stop End j bs st := by
      intro j
      induction j with
      | zero => intro st h; rw [AllocGo]; exact .done _ (.inr ⟨.refl _, h⟩)
      | succ j ih =>
        intro st h
        rw [AllocGo]
        exact .done _ (.inr ⟨.refl _, .pause fun d' hd ↦ ⟨(hE bs st d' h hd).1, ih _ (hE bs st d' h hd).2⟩⟩)
    rw [AllocGo] at h
    rw [Nat.zero_add]
    exact .run (Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right (wait j st1)))
  | k + 1, bs, st, h => by
    rw [AllocGo] at h
    rw [show k + 1 + j = (k + j) + 1 by omega, AllocGo]
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦
      ⟨h3.1, AllocGo.moreMid hE j k bs' st' h3.2⟩)

/-- **A claim's segment writes only what it may** (`Ran`). -/
theorem ran_of {Rd : BitVec 64 → Prop} {bs : List (BitVec 64 × Nat)} {P : MachineState → Prop} {st : MachineState}
    (h : Eventually (RunStepIn Host.exe rt.loose Rd (AllocWr S W m bs)) P st) :
    Eventually (RunStepIn Host.exe rt.loose Rd (AllocWr S W m bs)) (fun st' ↦ P st' ∧ Ran S W m bs st.data.dmem st'.data.dmem) st :=
  (eventually_pair h st.data.dmem (.init (fun _ h _ ↦ h) (fun _ h _ ↦ h) (fun _ _ ↦ rfl) fun _ _ h ↦ h)).monoR fun st' ⟨d, hf, hp⟩ ↦ by
    have e : d = st'.data.dmem := by
      refine Std.ExtHashMap.ext_getElem? fun q ↦ ?_
      rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
      exact (hf.eff q).elim Eq.symm fun h ↦ h.1.trans h.2.symm
    subst e
    exact ⟨hp, fun q hq ↦ (hf.out q hq).2, hf.kept⟩

end

end

end ProverAsm.Runtime
