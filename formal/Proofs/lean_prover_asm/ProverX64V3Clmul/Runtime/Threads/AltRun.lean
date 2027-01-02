import ProverX64V3Clmul.Runtime.Threads.AltBridge
import ProverX64V3Clmul.Runtime.Threads.BetweenRun

/-!
# The replay of thread 0's run at the other library (BETWEEN-ALTLIB, items 2 and 3)

The small memory follows thread 0's real view (`Track`): the same registers, off the fake bytes `F` the real memory
less the stripped bytes `X`, and the real memory maps no fake byte. Then:

- `track_step`: an instruction that succeeds from both keeps `Track` (`step1_merge`), accessing only bytes both map;
- `RealCall`, `replayA`, `replayHost`: the other library answers a call as the real call it follows, stripped
  (`stripOf`), with the fake bytes after it as the replay chooses (the counter moved, or not); `track_ans`: the
  answer follows the real end;
- the run's facts that the bridges of `AltBridge` take, from `Track` and the thread model: `Track.strip` (the strip
  at the contracts' `O`), `Track.agree` (the footprint of a call: the same bytes where both map them), `stk_of_rtPre`
  (the call's stack none of the library's), `hno_of_own` (`Between.own`), `onew_of` (a fake byte mapped after a call),
  `hblk_of` (the old block's size, `AllocCalls`).
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 NativeRustc ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

variable {X X' F O : BitVec 64 → Prop}

/-! ## The stripped memory as a function -/

theorem get?_empty {q : BitVec 64} : (∅ : DataMem).get? q = none := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

/-- **The stripped memory of `d`**: no byte of `X`, the bytes of `F` as `f` has them, the others as `d`. -/
noncomputable def stripOf (X F : BitVec 64 → Prop) (d f : DataMem) : DataMem :=
  Site.mergeIf (Site.mergeIf d ∅ X) f F

theorem stripOf_F {d f : DataMem} {q : BitVec 64} (h : F q) : (stripOf X F d f).get? q = f.get? q :=
  Site.mergeIf_in h

theorem stripOf_strip (d f : DataMem) : Strip (fun _ ↦ False) X F d (stripOf X F d f) := fun q hF ↦ by
  unfold stripOf
  rw [Site.mergeIf_out hF]
  refine ⟨fun h ↦ ?_, fun h ↦ Site.mergeIf_out fun hx ↦ h (.inr hx)⟩
  rw [Site.mergeIf_in (h.elim False.elim id), get?_empty]

/-- A strip with more of the other library's bytes, and the same stripped bytes off them. -/
theorem Strip.mono {own W own' W' : BitVec 64 → Prop} {d a : DataMem} (hs : Strip own W F d a)
    (hFO : ∀ q, F q → O q) (hX : ∀ q, ¬ O q → (own' q ∨ W' q ↔ own q ∨ W q)) : Strip own' W' O d a :=
  fun q hO ↦ by
    have h := hs q fun hF ↦ hO (hFO q hF)
    rw [hX q hO]
    exact h

/-! ## The small memory follows the real one -/

/-- **The small state `small` follows the real state `real`**: the same registers and flags; off the fake bytes `F`, no
byte of `X` and every other byte as the real memory has it; the real memory maps no fake byte. -/
structure Track (X F : BitVec 64 → Prop) (real small : MachineData) : Prop where
  regs : small = { real with dmem := small.dmem }
  strip : Strip (fun _ ↦ False) X F real.dmem small.dmem
  low : ∀ q, F q → real.dmem.get? q = none

/-- Where both map a byte, they agree. -/
theorem Track.agree {real small : MachineData} (ht : Track X F real small) {q : BitVec 64}
    (hr : (real.dmem.get? q).isSome) (hm : (small.dmem.get? q).isSome) : small.dmem.get? q = real.dmem.get? q := by
  have hF : ¬ F q := fun hF ↦ by rw [ht.low q hF] at hr; cases hr
  exact (ht.strip.real hF hm).2

theorem Track.over {real small : MachineData} (ht : Track X F real small) : Over small.dmem real.dmem :=
  fun q b hb hr ↦ by rw [← ht.agree hr (by rw [hb]; rfl), hb]

/-- **The strip at the contracts' bytes**: the runtime's own bytes `O` holding the fake ones, the library's and the
others' bytes off `O` the stripped ones. -/
theorem Track.strip_at {real small : MachineData} {own W : BitVec 64 → Prop} (ht : Track X F real small)
    (hFO : ∀ q, F q → O q) (hX : ∀ q, ¬ O q → (own q ∨ W q ↔ X q)) : Strip own W O real.dmem small.dmem :=
  ht.strip.mono hFO fun q hO ↦ by rw [hX q hO]; exact ⟨.inr, fun h ↦ h.elim False.elim id⟩

section Step
variable [Host]

/-- **An instruction keeps `Track`**: a step that succeeds from the small state and from the real one, the small one
following the real one, accesses only bytes both map, and each real end has a small end, of the small step, that
follows it. -/
theorem track_step {real small : MachineData} {pc : Int64} {P P' : MachineState → Prop}
    (ht : Track X F real small) (h0 : _root_.step1 Host.exe ⟨small, pc⟩ P) (h : _root_.step1 Host.exe ⟨real, pc⟩ P') :
    Sym.step1Acc (Both small.dmem real.dmem) (Both small.dmem real.dmem) Host.exe ⟨real, pc⟩ fun st ↦ P' st ∧
      ∃ m₁, P ⟨m₁, st.pc⟩ ∧ Track X F st.data m₁ := by
  have h0' : _root_.step1 Host.exe ⟨{ real with dmem := small.dmem }, pc⟩ P := by rw [← ht.regs]; exact h0
  refine Kraken.Effects.AllAcc.post ?_ (step1_merge ht.over h0' h)
  rintro st ⟨hP', m₁, hP, heq, hover, hdom₁, hdom⟩
  refine ⟨hP', m₁, hP, ⟨by rw [heq], fun q hF ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun q hF ↦ (hdom q).2 (ht.low q hF)⟩⟩
  · exact (hdom₁ q).2 ((ht.strip q hF).1 hx)
  · have hsr := (ht.strip q hF).2 hx
    cases e : m₁.dmem.get? q with
    | none =>
      have h1 : small.dmem.get? q = none := (hdom₁ q).1 e
      rw [(hdom q).2 (by rw [← hsr]; exact h1)]
    | some b =>
      have h1 : (small.dmem.get? q).isSome := by
        cases e' : small.dmem.get? q with
        | none => rw [(hdom₁ q).2 e'] at e; cases e
        | some _ => rfl
      have h2 : (st.data.dmem.get? q).isSome := by
        cases e' : st.data.dmem.get? q with
        | none => rw [hsr, (hdom q).1 e'] at h1; cases h1
        | some _ => rfl
      exact (hover q b e h2).symm

omit [Host] in
/-- **Two small states with disjoint fake bytes agree wherever both map a byte**: off both fake sets each is the real
memory, and a fake byte of one is unmapped in the other, as the real memory maps no fake byte. -/
theorem Track.over₂ {F₁ F₂ : BitVec 64 → Prop} {real s₁ s₂ : MachineData} (h₁ : Track X F₁ real s₁)
    (h₂ : Track X F₂ real s₂) (hF : ∀ q, F₁ q → ¬ F₂ q) : Over s₁.dmem s₂.dmem := fun q b hb hm₂ ↦ by
  have hm₁ : (s₁.dmem.get? q).isSome := by rw [hb]; rfl
  have hF₁ : ¬ F₁ q := fun hF₁ ↦ by
    have hr := h₁.low q hF₁
    by_cases hx : X q
    · rw [(h₂.strip q (hF q hF₁)).1 (.inr hx)] at hm₂; cases hm₂
    · rw [(h₂.strip q (hF q hF₁)).2 (fun h ↦ h.elim False.elim hx), hr] at hm₂; cases hm₂
  obtain ⟨-, he₁⟩ := h₁.strip.real hF₁ hm₁
  have hr : (real.dmem.get? q).isSome := by rw [← he₁]; exact hm₁
  rw [h₂.agree hr hm₂, ← he₁, hb]

omit [Host] in
/-- A byte both small states map is the real one in the second. -/
theorem Track.both₂ {F₁ F₂ : BitVec 64 → Prop} {real s₁ s₂ : MachineData} (h₁ : Track X F₁ real s₁)
    (h₂ : Track X F₂ real s₂) (hF : ∀ q, F₁ q → ¬ F₂ q) {q : BitVec 64} (hb : Both s₁.dmem s₂.dmem q) :
    s₂.dmem.get? q = real.dmem.get? q := by
  obtain ⟨hm₁, hm₂⟩ := hb
  have hm₁' : (s₁.dmem.get? q).isSome := hm₁
  have hm₂' : (s₂.dmem.get? q).isSome := hm₂
  have hF₂ : ¬ F₂ q := fun hF₂ ↦ by
    have hr := h₂.low q hF₂
    by_cases hF₁ : F₁ q
    · exact hF q hF₁ hF₂
    · obtain ⟨-, he⟩ := h₁.strip.real hF₁ hm₁'
      rw [he, hr] at hm₁'; cases hm₁'
  exact (h₂.strip.real hF₂ hm₂').2

/-- **The real step succeeds where two placements' small steps do** (the meet): two small states following the real
one with disjoint fake bytes, each with a step that succeeds, make the real step succeed, each real end followed by an
end of each small step. A small step that touched a fake byte would fail in the other placement, where the byte is
unmapped; so the two steps touch only bytes both map, which the real memory maps with the same values
(`step1_merge`, then `step1Acc_agree`). No value in the registers names a fake byte: they are the real ones (`regs`). -/
theorem meet_real {F₁ F₂ : BitVec 64 → Prop} {real s₁ s₂ : MachineData} {pc : Int64} {P₁ P₂ : MachineState → Prop}
    (h₁ : Track X F₁ real s₁) (h₂ : Track X F₂ real s₂) (hF : ∀ q, F₁ q → ¬ F₂ q)
    (hs₁ : _root_.step1 Host.exe ⟨s₁, pc⟩ P₁) (hs₂ : _root_.step1 Host.exe ⟨s₂, pc⟩ P₂) :
    _root_.step1 Host.exe ⟨real, pc⟩ fun st ↦ (∃ m₁, P₁ ⟨m₁, st.pc⟩ ∧ Track X F₁ st.data m₁) ∧
      ∃ m₂, P₂ ⟨m₂, st.pc⟩ ∧ Track X F₂ st.data m₂ := by
  have e₁ : ({ s₂ with dmem := s₁.dmem } : MachineData) = s₁ := by rw [h₂.regs, h₁.regs]
  have e₂ : ({ s₂ with dmem := real.dmem } : MachineData) = real := by rw [h₂.regs]
  -- The two small steps meet on the bytes both map; there the second small memory is the real one.
  have hA := step1_merge (h₁.over₂ h₂ hF) (by rw [e₁]; exact hs₁) hs₂
  have hR := step1Acc_agree (d₂ := real.dmem) (fun q hq ↦ hq.elim (h₁.both₂ h₂ hF) (h₁.both₂ h₂ hF)) hA
  rw [e₂] at hR
  have hreal : _root_.step1 Host.exe ⟨real, pc⟩ fun _ ↦ True :=
    Kraken.Effects.AllAcc.all (Kraken.Effects.AllAcc.post (fun _ _ ↦ trivial) hR)
  exact Kraken.Effects.AllAcc.all (Kraken.Effects.AllAcc.post (fun _ h ↦ ⟨h.1.2, h.2.2⟩)
    (Kraken.Effects.AllAcc.meet (track_step h₁ hs₁ hreal) (track_step h₂ hs₂ hreal)))

end Step

/-! ## The replay's answers -/

/-- **One real call of thread 0**, as the replay answers it: the real state at the entry `m` (at `pc`), its real end
`st`, the stripped bytes before and after it (`X`, `X'`), and the fake bytes after it as a function of the small
memory before it (`fk`: the same, or the counter moved). `fs`: the real call keeps the FS base (true of the library,
`HostLib.fs` of the real host; the thread model's contracts do not say it). `low'`: the real memory maps no fake byte
after the call (`NoNonCanonical` in `MapsKept`, the draft `LOW-MAPPED.diff`). -/
structure RealCall (F : BitVec 64 → Prop) where
  m : MachineData
  pc : Int64
  st : MachineState
  X : BitVec 64 → Prop
  X' : BitVec 64 → Prop
  fk : DataMem → DataMem
  fs : st.data.fsBase = m.fsBase
  low' : ∀ q, F q → st.data.dmem.get? q = none

/-- The replay's answer to the call `c` entered at the small state `s`: the real end, stripped. -/
noncomputable def RealCall.ans (c : RealCall F) (s : MachineData) : MachineState :=
  ⟨{ c.st.data with dmem := stripOf c.X' F c.st.data.dmem (c.fk s.dmem) }, c.st.pc⟩

/-- **The replay's answers**: a call entered at the small state `s` answers as a real call `c` of `cs` that `s` follows,
at its place. A state that follows no real call has no answer: the runs stop there. -/
def replayA (cs : RealCall F → Prop) (s t : MachineState) : Prop :=
  ∃ c, cs c ∧ s.pc = c.pc ∧ Track c.X F c.m s.data ∧ t = c.ans s.data

theorem replayA_fs {cs : RealCall F → Prop} : ∀ s t, replayA cs s t → t.data.fsBase = s.data.fsBase := by
  rintro s t ⟨c, -, -, ht, rfl⟩
  show c.st.data.fsBase = s.data.fsBase
  rw [c.fs, ht.regs]

/-- **The replay host**: the program of `K` beside the library that answers as the real calls `cs`. -/
@[reducible] noncomputable def replayHost (K : Host) (cs : RealCall F → Prop) : Host :=
  altHost K (replayA cs) replayA_fs

/-- **The answer follows the real end.** -/
theorem track_ans (c : RealCall F) (s : MachineData) : Track c.X' F c.st.data (c.ans s).data :=
  ⟨rfl, stripOf_strip _ _, c.low'⟩

/-- **The real call's answer is an answer of the replay** at a small state that follows the real one at its place. -/
theorem replayA_of {cs : RealCall F → Prop} {c : RealCall F} (hc : cs c) {s : MachineState} (hpc : s.pc = c.pc)
    (ht : Track c.X F c.m s.data) : replayA cs s (c.ans s.data) :=
  ⟨c, hc, hpc, ht, rfl⟩

/-! ## The run's facts the bridges take -/

/-- **The call's stack is none of the library's**, from the counter runtime's precondition at the stripped memory:
the stack is mapped there and none of the runtime's (`RtPre`), so it is none of the stripped bytes. -/
theorem stk_of_rtPre [Kraken.Labels] {B L : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M S i : Nat} {hτ}
    {own W : BitVec 64 → Prop} {m : MachineData} {a : DataMem}
    (hpre : RtPre (rtC B L cur τ gs M hτ) S (gs i) { m with dmem := a }) (hs : Strip own W O m.dmem a)
    (hown : (gs i).own = O) : ∀ q, scratchRet m S q → ¬ own q := fun q hq ho ↦ by
  obtain ⟨hst, -, -, hno, -⟩ := hpre
  have hO : ¬ O q := fun h ↦ hno q hq (by rw [hown]; exact h)
  obtain ⟨j, hj, rfl⟩ : ∃ j < S + 8, q = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 j :=
    ⟨(q - (rspOf m - BitVec.ofNat 64 S)).toNat, hq, by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  exact (hs.real hO (hst.2.2 j hj)).1 (.inl ho)

/-- **The library gains none of the stripped bytes** (`hno` of the bridges), from `Between.own` after the call
(`hown`: the library's state owns no byte of `M'`, thread 0's bytes after the call), the bytes kept off the stripped
ones being thread 0's before the call (`hX`), and thread 0's still after it but for the call's bytes `G` (`hM`, the
held blocks after `heldStep`). -/
theorem hno_of_own {own W own' M M' G : BitVec 64 → Prop} {d a : DataMem} (hs : Strip own W O d a)
    (hX : ∀ q, ¬ (own q ∨ W q) → M q) (hM : ∀ q, M q → ¬ G q → M' q) (hown : ∀ q, M' q → ¬ own' q) :
    ∀ q, ¬ O q → (a.get? q).isSome → ¬ G q → ¬ own' q :=
  fun q hO hm hG ↦ hown q (hM q (hX q (hs.real hO hm).1) hG)

/-- Thread 0's bytes with more held blocks: a byte of a block of `H` is in one of `H'`. -/
theorem mineE_held [Host] {L : PoolLayout} {E : BitVec 64 → Prop} {H H' : List (BitVec 64 × Nat)} {q : BitVec 64}
    (h : MineE L E H q) (hb : ∀ b ∈ H, InRange b.1 b.2 q → ∃ b' ∈ H', InRange b'.1 b'.2 q) : MineE L E H' q := by
  rcases h with ⟨hin, hr, hi, hs⟩ | hE
  · refine .inl ⟨?_, hr, hi, hs⟩
    rcases hin with h | h | h | h | ⟨b, hbH, hq⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (hb b hbH hq))))
  · exact .inr hE

/-- **A fake byte mapped after a call was mapped before it and is not the library's** (`hOnew` of the bridges): the
other library's bytes are the fake ones `F`, which the real memory never maps (`hlow'`), and the caller's `errno` word
`E`, mapped before the call and none of the library's (`hE`: `OwnApart` of the threads' own bytes). -/
theorem onew_of {E own : BitVec 64 → Prop} {d d' : DataMem} (hO : ∀ q, O q → F q ∨ E q)
    (hlow' : ∀ q, F q → d'.get? q = none) (hE : ∀ q, E q → (d.get? q).isSome ∧ ¬ own q) :
    ∀ q, O q → (d'.get? q).isSome → (d.get? q).isSome ∧ ¬ own q := fun q hq hm ↦
  (hO q hq).elim (fun hF ↦ by rw [hlow' q hF] at hm; cases hm) (hE q)

/-- **Thread 0's held blocks are live in the library's state `g`, with their sizes** (`B`, `AllocCalls`' live-block
map). A premise of the stretch at each of thread 0's allocator calls, `HeldLive B (r.s k).lib (Held r H₀ n (k - n))`: no
clause of the thread model keeps another thread from freeing a block thread 0 holds; the pool invariant's per-thread
held-block ghost is to give it. With it, `hblk_of`'s `hB` is `HeldLive.blk`. -/
def HeldLive {G : Type} (B : G → BitVec 64 → Nat → Prop) (g : G) (H : List (BitVec 64 × Nat)) : Prop :=
  ∀ b ∈ H, B g b.1 b.2

theorem HeldLive.blk {G : Type} {B : G → BitVec 64 → Nat → Prop} {g : G} {H : List (BitVec 64 × Nat)}
    (h : HeldLive B g H) {p : BitVec 64} {n : Nat} (hb : (p, n) ∈ H) : B g p n :=
  h _ hb

/-- **The old block is the one the state names** (`hblk` of the bridges): a block's size is told by its address
(`AllocCalls`' first clause, `hu`), the library names the block `(p, n)` at a nonzero RDI (`hB`: the call's own
precondition, `AllocCallIn`), and none at RDI `0` (`hB0`). -/
theorem hblk_of {G : Type} {B : G → BitVec 64 → Nat → Prop} {g : G} {m : MachineData} {n : Nat}
    (hu : ∀ g p n n', B g p n → B g p n' → n = n') (hB : reg m .rdi ≠ 0 → B g (reg m .rdi) n)
    (hB0 : reg m .rdi = 0 → ∀ n', ¬ B g (reg m .rdi) n') :
    ∀ q, oldBlk B g m q ↔ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) := fun q ↦ by
  constructor
  · rintro ⟨n', hb, hin⟩
    by_cases h0 : reg m .rdi = 0
    · exact absurd hb (hB0 h0 n')
    · exact ⟨h0, hu g _ n' n hb (hB h0) ▸ hin⟩
  · rintro ⟨h0, hin⟩
    exact ⟨n, hB h0, hin⟩

end ProverAsm.Threads.AltLib
