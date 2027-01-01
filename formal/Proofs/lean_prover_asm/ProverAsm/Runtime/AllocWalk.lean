module

public import ProverAsm.Runtime.AllocCallee
public import ProverAsm.Runtime.RunKept
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The walk of a claim that allocates: three rules

- `AllocGo.runs`: a run inside a segment, then the rest of the walk. That the run changed only what the claim may write needs no
  proof of the caller: each step says it (`run_kept`).
- `AllocGo.wait`: a walk with more segment ends, whose end holds in every state that the claim's own bytes do not tell apart.
- `AllocGo.perm`: the order of the blocks in the claim's hands does not matter.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem InWords.perm {bs bs' : List (BitVec 64 × Nat)} (h : bs.Perm bs') {q : BitVec 64} (hq : InWords bs q) : InWords bs' q :=
  hq.imp fun _ hb ↦ ⟨h.mem_iff.mp hb.1, hb.2⟩

theorem AllocRd.perm [Kraken.Labels] {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs bs' : List (BitVec 64 × Nat)}
    (h : bs.Perm bs') {q : BitVec 64} (hq : AllocRd S R W m bs q) : AllocRd S R W m bs' q :=
  hq.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (InWords.perm h))))

theorem AllocWr.perm {S : Nat} {W : BitVec 64 → Prop} {m : MachineData} {bs bs' : List (BitVec 64 × Nat)} (h : bs.Perm bs')
    {q : BitVec 64} (hq : AllocWr S W m bs q) : AllocWr S W m bs' q :=
  hq.imp_right (Or.imp_right (InWords.perm h))

theorem CallBack.perm [Kraken.Labels] {S S₀ : Nat} {R W X : BitVec 64 → Prop} {m : MachineData} {bs bs' : List (BitVec 64 × Nat)}
    {st st' : MachineState} (h : bs'.Perm bs) (hb : CallBack S S₀ R W m bs X st st') : CallBack S S₀ R W m bs' X st st' :=
  ⟨hb.pc, hb.rsp, hb.regs, hb.df, fun q hq ↦ hb.mem q (hq.perm h), fun q hq ↦ hb.mapped q (hq.perm h)⟩

theorem NewBlock.perm [Kraken.Labels] {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs bs' : List (BitVec 64 × Nat)}
    {d : DataMem} {p : BitVec 64} {n : Nat} (h : bs'.Perm bs) (hb : NewBlock S R W m bs d p n) : NewBlock S R W m bs' d p n :=
  { hb with off := fun q hq hr ↦ hb.off q hq (hr.perm h) }

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
  {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **A run inside a segment, then the rest of the walk.** -/
theorem AllocGo.runs {k : Nat} {bs : List (BitVec 64 × Nat)} {st : MachineState}
    (h : Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs))
      (fun st1 ↦ stop st1 ∨ AllocGo rt S tb R W m Mid stop End k bs st1) st) :
    AllocGo rt S tb R W m Mid stop End k bs st :=
  .run ((run_kept h).monoR fun _ ⟨h1, h2, h3⟩ ↦ h1.imp_right fun h1 ↦ ⟨⟨h2, h3⟩, h1⟩)

/-- **The end of a walk, `k` segment ends early**: it holds in every state that agrees on the claim's own bytes. -/
theorem AllocGo.wait {bs : List (BitVec 64 × Nat)}
    (hE : ∀ st d', End bs st → (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) →
      End bs ⟨{ st.data with dmem := d' }, st.pc⟩) : ∀ (k : Nat) (st : MachineState), End bs st →
      AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k bs st
  | 0, st, h => by
    rw [AllocGo]
    exact .done _ (.inr ⟨.refl _, h⟩)
  | k + 1, st, h => by
    rw [AllocGo]
    exact .done _ (.inr ⟨.refl _, .pause fun d' hd ↦ ⟨trivial, AllocGo.wait hE k _ (hE st d' h hd)⟩⟩)

/-- **The order of the blocks does not matter.** -/
theorem AllocGo.perm : ∀ (k : Nat) (bs bs' : List (BitVec 64 × Nat)) (st : MachineState), bs.Perm bs' →
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k bs st →
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop (fun bs' st ↦ ∃ bs, bs.Perm bs' ∧ End bs st) k bs' st
  | 0, bs, bs', st, hp, h => by
    rw [AllocGo] at *
    refine Eventually.monoR (Eventually.of_imp (fun _ _ h ↦ runStepIn_mono (fun _ ↦ AllocRd.perm hp) (fun _ ↦ AllocWr.perm hp) h) h)
      fun st1 h1 ↦ h1.imp_right fun ⟨hr, he⟩ ↦ ⟨⟨hr.1.mono fun _ ↦ AllocWr.perm hp, hr.2⟩, bs, hp, he⟩
  | k + 1, bs, bs', st, hp, h => by
    rw [AllocGo] at *
    refine Eventually.monoR (Eventually.of_imp (fun _ _ h ↦ runStepIn_mono (fun _ ↦ AllocRd.perm hp) (fun _ ↦ AllocWr.perm hp) h) h)
      fun st1 h1 ↦ h1.imp_right fun ⟨hr, he⟩ ↦ ⟨⟨hr.1.mono fun _ ↦ AllocWr.perm hp, hr.2⟩, ?_⟩
    have go : ∀ {cs cs' st'}, cs.Perm cs' → True ∧ AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k cs st' →
        True ∧ AllocGo rt S tb R W m (fun _ _ ↦ True) stop (fun bs' st ↦ ∃ bs, bs.Perm bs' ∧ End bs st) k cs' st' :=
      fun h1 h2 ↦ ⟨trivial, AllocGo.perm k _ _ _ h1 h2.2⟩
    cases he with
    | pause h => exact .pause fun d' hd ↦ go hp (h d' fun q hq ↦ hd q (hq.perm hp))
    | tls h pc idx nw k =>
      exact .tls h pc idx nw fun st' h1 h2 ↦ go hp (k st' (h1.perm hp) h2)
    | cxa h pc dso k => exact .cxa h pc dso fun st' h1 ↦ go hp (k st' (h1.perm hp))
    | malloc h pc pos k =>
      refine .malloc h pc pos fun st' cs h1 h2 ↦ ?_
      rcases h2 with ⟨h2, rfl⟩ | ⟨h2, h3, rfl⟩
      · exact go hp (k st' bs (h1.perm hp) (.inl ⟨h2, rfl⟩))
      · exact go (hp.cons _) (k st' _ (h1.perm hp) (.inr ⟨h2.perm hp, h3, rfl⟩))
    | calloc h pc pos k =>
      refine .calloc h pc pos fun st' cs ⟨h1, h2⟩ ↦ ?_
      rcases h2 with ⟨h2, rfl⟩ | ⟨h2, h3, h4, rfl⟩
      · exact go hp (k st' bs ⟨h1.perm hp, .inl ⟨h2, rfl⟩⟩)
      · exact go (hp.cons _) (k st' _ ⟨h1.perm hp, .inr ⟨h2.perm hp, h3, h4, rfl⟩⟩)
    | memalign h pc al pos nw out k =>
      refine .memalign h pc al pos nw (fun q hq ↦ ⟨(out q hq).1.perm hp, (out q hq).2⟩) fun st' cs h1 h2 ↦ ?_
      rcases h2 with ⟨h2, rfl⟩ | ⟨h2, p, h3, h4, h5, rfl⟩
      · exact go hp (k st' bs (h1.perm hp) (.inl ⟨h2, rfl⟩))
      · exact go (hp.cons _) (k st' _ (h1.perm hp) (.inr ⟨h2, p, h3, h4.perm hp, h5, rfl⟩))
    | @free S₀ h pc b mem arg k =>
      exact .free h pc (hp.mem_iff.mp mem) arg fun st' h1 ↦ go (hp.erase b) (k st' (h1.perm (hp.erase b)))
    | @realloc S₀ h pc b mem arg pos k =>
      refine .realloc h pc (hp.mem_iff.mp mem) arg pos fun st' cs h1 ↦ ?_
      rcases h1 with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, h4, rfl⟩
      · exact go hp (k st' bs (.inl ⟨h1, h2.perm hp, rfl⟩))
      · exact go ((hp.erase b).cons _) (k st' _ (.inr ⟨h1.perm (hp.erase b), h2.perm (hp.erase b), h3, h4, rfl⟩))

end

end

#guard_axioms AllocGo.runs
#guard_axioms AllocGo.wait
#guard_axioms AllocGo.perm

end ProverAsm.Runtime
