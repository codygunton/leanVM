module

public import ProverAsm.Contract.Commit.SinkPlace
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Runtime.BarFix
import ProverAsm.Heavy

/-!
# Where the sink's bytes are at a dispatch of `transform`

`JobEntry` (`SinkPlace.lean`) asks where the sink's bytes are in the memory of the call of `drain`. `transform`'s
precondition says it of the memory of its own entry. `CallSince` relates the two memories.

- `SinkStart`: what `TransformPreOnce` says of the sink's bytes (`SinkStart.of_pre`).
- `entryOk_of_pre`: the pool's bytes there (`EntryOk`), for each vtable of `transform`.
- `SinkStart.jobEntry`: `JobEntry` at a dispatch, from the entry (`SinkStart`, `EntryOk`), the way to the dispatch
  (`CallSince`) and the site's place on the call's stack (`SiteOn`). The call has not changed the job's bytes before the
  dispatch. The blocks `rs` that it may give back are in `Fresh`.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **What the entry `m` of a function that dispatches says of the sink's bytes**, `S` its bytes of stack:

- `stk`: the stack is off `Fresh` and off the job's bytes;
- `job`: a byte of the job is none of the runtime's, and off what the pool's code uses;
- `ro`, `fresh`: the job's heap and `Fresh` are off the read-only bytes of a dispatch, and `Fresh` is off what the
  pool's code uses;
- `live`: the job's heap is live; `src`: what the runtime can hand out is in `Fresh`;
- `trans`, `agree`: the job's `Same` composes, and it relates memories that are the same off the job's bytes, `Fresh`
  and the scratches' cells. -/
structure SinkStart [Kraken.Labels] {Loc : Type} (P : SinkParts Loc) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (m : MachineData) : Prop where
  inv : P.j.Inv m.dmem
  reads : HeapReads P.J P.H
  stk : ∀ q, scratchRet m S q → ¬ P.j.Fresh q ∧ ¬ JobByte P.J P.H m.dmem q
  job : ∀ q, JobByte P.J P.H m.dmem q → OffRt σ T sc.tbs sc.off sc.lines q ∧
    ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)
  ro : ∀ q, HeapAt P.H m.dmem q → ¬ dispatchRo T q
  fresh : ∀ q, P.j.Fresh q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ dispatchRo T q ∧
    ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)
  live : ∀ b ∈ P.H m.dmem, b ∈ σ.live
  src : ∀ q, RtMem σ T sc.lines m.dmem q → P.j.Fresh q
  trans : ∀ d d' d'', P.j.Same d d' → P.j.Same d' d'' → P.j.Same d d''
  agree : ∀ d d', P.j.Same d d' → ∀ q, ¬ P.J q → ¬ P.j.Fresh q →
    ¬ (∃ w < T, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q) → d.get? q = d'.get? q

end

public section

section
variable [Kraken.Labels] {Loc : Type} {P : SinkParts Loc} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {m : MachineData}

/-- **`transform`'s precondition says it.** -/
theorem SinkStart.of_pre {Bad : BitVec 64 → Prop} {exe : Executable} {Ss : Nat} {a : TransformArgs}
    (h : TransformPreOnce Bad exe rt S Ss σ0 T pool wp cell sc a P.j P.J P.H m) :
    SinkStart P S σ0 T pool wp cell sc m := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, ⟨_, -, -, -, -, hR, hsJ, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdJ, hA, hr, hH, -, hf⟩, -⟩ := h
  obtain ⟨_, _, _, _, hU, -, -, -, -, -, -, hJ, -⟩ := hA
  refine ⟨hR.1, hr, fun q hq ↦ ⟨(h1 q hq).2, ?_⟩, fun q hq ↦ ?_, fun q hq ↦ (h3 q hq).2, h4, fun b hb ↦ (hH.1 b hb).1,
    hf, hU.trans, h5⟩
  · rintro (hj | ⟨b, hb, hin⟩)
    · exact hsJ q hq hj
    · exact hH.2 b hb q hin hq
  · refine ⟨?_, ?_, h2 q hq⟩
    · rcases hq with hj | ⟨b, hb, hin⟩
      · exact hJ q hj
      · exact (hH.1 b hb).2 q hin
    · rcases hq with hj | hh
      · exact fun hd ↦ hdJ q hd hj
      · exact (h3 q hh).1

/-- **`transform`'s precondition says of the pool's bytes** what the pool's contract asks of a function that dispatches,
for each vtable of `transform`. -/
theorem entryOk_of_pre {Bad : BitVec 64 → Prop} {exe : Executable} {Ss : Nat} {a : TransformArgs} {j : SinkJob}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (h : TransformPreOnce Bad exe rt S Ss σ0 T pool wp cell sc a j J H m) (hT : 2 ≤ T) {v : Label × Label}
    (hv : v ∈ transformVtables) :
    ProverAsm.Runtime.EntryOk rt S σ0 T pool wp cell sc [] (addrOf v.1) m := by
  obtain ⟨-, -, -, -, -, hO, -, -, ⟨Ss', hpre⟩, -⟩ := h
  have hV : VtablesAt m.dmem transformVtables := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hV, -⟩ := id hpre
    exact hV
  obtain ⟨rs, hSA⟩ : ∃ rs, SharedApart σ0 S pool wp T cell sc rs m := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, hSA, -⟩ := id hpre
    exact ⟨_, hSA⟩
  refine ⟨hpre.2.2.1, hpre.2.2.2.1, SharedApart.of_sub hSA (fun _ hr ↦ absurd hr List.not_mem_nil)
    fun _ hr ↦ absurd hr List.not_mem_nil, hO.scr, fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil,
    fun _ _ _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, fun q hq ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hO.vt hT v hv q hq
  exact ⟨BarFix.mapped (hV v hv).1.1 hq, h1, h2, by rwa [List.append_nil]⟩

/-- **The pool's bytes and its threads'** are those that a dispatch reads and those that a worker's start writes: a
worker that has started has the record that the runtime's state names. -/
theorem poolBytes_late {d : DataMem} {q : BitVec 64} (hT : 2 ≤ T) (h : PoolReady σ0 T pool wp cell sc d)
    (hq : PoolBytes σ0 T pool wp cell sc.tbs d q) : DispatchReads pool wp T cell d q ∨ LateMem σ0 T sc.tbs q := by
  obtain ⟨-, -, -, -, hcell, -, hlv, -, -⟩ := h.1
  rcases hq with h | ⟨i, hi, ⟨-, h0, hs, h⟩ | h⟩ | ⟨-, h⟩
  · exact .inl h
  · rw [((hlv hT).2.2.2 i h0 hi).2.2 hs] at h
    exact .inr (.inl (.inl ⟨i, h0, hi, .inl h⟩))
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact .inl (.inr (.inr (.inr (.inl (by rw [hcell]; exact h)))))
    · exact .inr (.inr ⟨i, h0, hi, h⟩)
  · exact .inr (.inl h)

/-- **Where the sink's bytes are at a dispatch**, from the entry of the call that dispatches. -/
theorem SinkStart.jobEntry (h : SinkStart P S σ0 T pool wp cell sc m) (hC : P.j.Composes P.J P.H)
    (hRo : P.Ro = dispatchRo T) {S' : Nat} {σ : RtState} {rs : List (BitVec 64 × Nat)} {md : MachineData} {job : Job}
    {lines : Nat → BitVec 64 × Nat} {c0 : Nat} {stk : Nat → BitVec 64} {mem : DataMem} {slot priv : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hT : 2 ≤ T)
    (E : ProverAsm.Runtime.EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (A : SiteOn m md S S' pool slot priv)
    (hv : ∃ v ∈ transformVtables, job.vtable = addrOf v.1) (hrt : RtAt rt σ md.dmem)
    (hlive : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live)
    (hsame : ∀ q, JobByte P.J P.H m.dmem q → md.dmem.get? q = m.dmem.get? q)
    (hgive : ∀ q, InRegions rs q → P.j.Fresh q ∧ ¬ JobByte P.J P.H m.dmem q) :
    JobEntry (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) P := by
  obtain ⟨eH, hiff⟩ := jobByte_same h.reads hsame
  have hla := E.rt.2.2.1
  have hm : ∀ q, JobByte P.J P.H m.dmem q → (m.dmem.get? q).isSome := by
    rintro q (hj | ⟨b, hb, hin⟩)
    · exact hC.mapped _ _ h.inv hj
    · exact BarFix.mapped (hla.2.2 b (h.live b hb)).1 hin
  have hl : ∀ q, JobByte P.J P.H m.dmem q → ¬ Loose σ0 T sc.lines rs m.dmem q := by
    rintro q hq ((h1 | h1 | ⟨w, hw, h1⟩) | h1)
    · exact (h.job q hq).1.1 h1
    · rw [← Option.not_isSome, hm q hq] at h1
      cases h1
    · exact (h.job q hq).1.2.2 w hw (.inr h1)
    · exact (hgive q h1).2 hq
  have off : ∀ {q}, ¬ DispatchReads pool wp T cell m.dmem q → ¬ (2 ≤ T ∧ LateMem σ0 T sc.tbs q) →
      ¬ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q := fun h1 h2 hq ↦
    (poolBytes_late hT E.ready hq).elim h1 fun h ↦ h2 ⟨hT, h⟩
  have stack : ∀ q, scratch md (S' + drainFrame) q → scratchRet m S q := fun q hq ↦ A.sub q (BarFix.toRet hq)
  have bar := fun q ↦ free_byte (q := q) (S' := S') (c0 := c0) (stk := stk) (mem := mem) (slot := slot) (priv := priv)
    (stop := stop) hT E L A.rdi
  have fix : ∀ q, ¬ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q → GotApart q 1 → ¬ scratchRet m S q →
      ¬ dispatchRo T q →
      ¬ Disp.Fixed (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q := by
    obtain ⟨v, hv, ev⟩ := hv
    intro q h1 h2 h3 h4
    exact free_write h1 h2 (fun h ↦ h4 (.inr ⟨v, hv, by rw [← ev]; exact h⟩))
      (fun h ↦ h3 (A.sub q (BarFix.ret A.stack h).1)) (fun h ↦ h3 (A.slot q (.inl h)).1) fun h ↦ h4 (.inl ⟨hT, h⟩)
  refine ⟨h.reads, fun q hq ↦ ?_, fun q hq hro ↦ ?_, fun b hb ↦ ?_, fun b hb q hin hf ↦ ?_, fun q hq ↦ ?_⟩
  · have hq : JobByte P.J P.H m.dmem q := (hiff q).1 hq
    obtain ⟨h1, h2, h3⟩ := h.job q hq
    have hs : ¬ scratchRet m S q := fun hs ↦ (h.stk q hs).2 hq
    obtain ⟨h4, h5⟩ := bar q (off h2 h3) h1.2.1 fun hp ↦ hs (A.slot q (.inr hp)).1
    exact ⟨fun h ↦ hs (stack q h), h5, h4, L.kept q (hl q hq) (hm q hq), fun h ↦ hl q hq (L.loose (.inl h)),
      fun w hw h ↦ h1.2.2 w hw (.inl h)⟩
  · have hq : JobByte P.J P.H m.dmem q := (hiff q).1 hq
    obtain ⟨h1, h2, h3⟩ := h.job q hq
    refine fix q (off h2 h3) h1.2.1 (fun hs ↦ (h.stk q hs).2 hq) ?_
    rcases hq with hj | hh
    · rw [← hRo]
      exact hro hj
    · exact h.ro q hh
  · have hb : b ∈ P.H m.dmem := by rw [← eH]; exact hb
    have h0 := h.live b hb
    have first : InRange b.1 b.2 b.1 := by simpa [InRange] using (hla.2.2 b h0).2.2.2.2.1
    have hj : JobByte P.J P.H m.dmem b.1 := .inr ⟨b, hb, first⟩
    exact hlive b h0 (fun i hi e ↦ (h.job _ hj).1.2.2 i hi (.inr (by rw [← e]; exact first)))
      fun hr ↦ (hgive _ ⟨b, hr, first⟩).2 hj
  · obtain ⟨h1, h2, h3⟩ := h.fresh q hf
    have hs : ¬ scratchRet m S q := fun hs ↦ (h.stk q hs).1 hf
    have hg : GotApart q 1 := fun l hl i hi h ↦ hrt.2.2.2.1 b hb l hl i hi (by rw [BarFix.one h]; exact hin)
    obtain ⟨h4, h5⟩ := bar q (off h1 h3) hg fun hp ↦ hs (A.slot q (.inr hp)).1
    exact ⟨fun h ↦ hs (stack q h), h5, h4, fix q (off h1 h3) hg hs h2⟩
  · exact (L.loose (.inl hq)).elim (h.src q) fun h ↦ (hgive q h).1

end

end

#guard_axioms SinkStart.of_pre
#guard_axioms entryOk_of_pre
#guard_axioms poolBytes_late
#guard_axioms SinkStart.jobEntry

end ProverAsm.Contract.Commit
