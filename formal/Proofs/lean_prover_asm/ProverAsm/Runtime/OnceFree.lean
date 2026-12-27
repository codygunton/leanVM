module

public import ProverAsm.Runtime.OnceOwner
public import ProverAsm.Runtime.Placed
import ProverAsm.Heavy

/-!
# The runtime does not take a job's bytes while claims run

`Safe.onceOwn` asks that the runtime owns no byte of an open call's word. This module proves it from the entry.

- `GhostStep.free`: a segment of a worker leaves a byte mapped, off the runtime and in no worker's block, if it was so
  before.
- `RtOff D Z C`: at `C` each byte of `Z` is so, and each claim sees it as in the shared memory. `Safe.rtOff`: the states
  of a safe job have it, for each set `Z` of shared bytes that are not in `RtMem` at the entry.
- `Safe.onceOwn_of_entry`: so `Safe.onceOwn` holds for a job whose open calls are on words in `Z`. That premise is about
  the job: `SegEnd` lets a claim begin a call on a word in one of its own blocks, and `free` can then give the word to
  the runtime.
- `Placed.shared_entry`: how a byte gets into `Z`, from facts of the site's memory.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A segment of worker `w` leaves a byte free** (mapped, not the runtime's, in no worker's block) if it was free, and
if the blocks that `w` holds after it are live. -/
theorem GhostStep.free {T w : Nat} {γ γ' : Ghost} {d d' : DataMem} (hs : GhostStep w γ γ' d d') (hw : w < T)
    (hl : ∀ b ∈ γ'.tok w, b ∈ γ'.rt.live) {q : BitVec 64}
    (h : (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ ∀ v < T, ¬ InWords (γ.tok v) q) :
    (d'.get? q).isSome ∧ ¬ γ'.rt.own q ∧ ∀ v < T, ¬ InWords (γ'.tok v) q := by
  obtain ⟨s1, s2, -, s4, s5, s6, -, -⟩ := hs
  obtain ⟨h1, h2, h3⟩ := h
  have src : ¬ (γ.rt.own q ∨ (d.get? q).isNone ∨ InWords (γ.tok w) q) := by
    rintro (a | a | a)
    · exact h2 a
    · exact not_isSome a h1
    · exact h3 w hw a
  refine ⟨s1 q (fun a ↦ src (a.imp id .inr)) h1, fun a ↦ src (s4 q a), ?_⟩
  rintro v hv ⟨b, hb, hq⟩
  by_cases e : v = w
  · subst e
    rcases s6 b hb with a | a
    · exact h3 v hv ⟨b, a, hq⟩
    · exact src (s5 b (hl b hb) a q hq)
  · rw [s2 v e] at hb
    exact h3 v hv ⟨b, hb, hq⟩

/-- **The bytes of `Z` are off the runtime at `C`**: each running claim is of one of the `D.T` workers and sees these
bytes as in the shared memory; they are mapped, not the runtime's, and in no worker's block. -/
structure RtOff (D : Disp) (Z : BitVec 64 → Prop) (C : Conf) : Prop where
  worker : ∀ w r, C.thr w = some r → w < D.T
  view : ∀ w r, C.thr w = some r → ∀ q, Z q → r.st.data.dmem.get? q = C.mem.get? q
  free : ∀ q, Z q → (C.mem.get? q).isSome ∧ ¬ C.gh.rt.own q ∧ ∀ w < D.T, ¬ InWords (C.gh.tok w) q

/-- The entry has `RtOff`, for shared bytes that are not in the memory from which blocks can come. -/
theorem RtOff.entry {D : Disp} {Z : BitVec 64 → Prop} {C : Conf}
    (hZ : ∀ q, Z q → ¬ D.Local q ∧ ¬ RtMem D.σ D.T D.lines D.mem q) (h1 : C.mem = D.mem)
    (h2 : C.gh = ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩) (h3 : ∀ w, C.thr w = none) : RtOff D Z C := by
  have no : ∀ w r, C.thr w ≠ some r := fun w r hr ↦ by
    rw [h3 w] at hr
    cases hr
  refine ⟨fun w r hr ↦ absurd hr (no w r), fun w r hr ↦ absurd hr (no w r), fun q hq ↦ ?_⟩
  have hn : ¬ Src D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem q := fun a ↦ (hZ q hq).2 (src_iff.1 a)
  rw [h1, h2]
  exact ⟨Option.isSome_iff_ne_none.mpr fun e ↦ hn (.inr (.inl (by rw [e]; rfl))), fun a ↦ hn (.inl a),
    fun w hw a ↦ hn (.inr (.inr ⟨w, hw, a⟩))⟩

/-- **A move keeps `RtOff`** if the bytes are free in the mover's memory and ghost state. -/
theorem RtOff.moved {D : Disp} {Z : BitVec 64 → Prop} {C C' : Conf} (h : RtOff D Z C) (hZ : ∀ q, Z q → ¬ D.Local q)
    {w n : Nat} {x : Option Running} {d : DataMem} {γ : Ghost} (hC : C.Moved D w x d γ n C')
    (hx : ∀ r, x = some r → w < D.T ∧ ∀ q, Z q → r.st.data.dmem.get? q = d.get? q)
    (hd : ∀ q, Z q → (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ ∀ v < D.T, ¬ InWords (γ.tok v) q) : RtOff D Z C' := by
  obtain ⟨hg, -, hv, hw, ho⟩ := hC
  have back : ∀ v r, v ≠ w → C'.thr v = some r → ∃ r₀, C.thr v = some r₀ ∧
      ∀ q, Z q → r.st.data.dmem.get? q = C'.mem.get? q := by
    intro v r hne hr
    cases e : C.thr v with
    | none =>
      rw [(ho v hne).1 e] at hr
      cases hr
    | some r₀ =>
      obtain ⟨M, hM, hq⟩ := (ho v hne).2 r₀ e
      obtain rfl := Option.some.inj (hM.symm.trans hr)
      exact ⟨r₀, rfl, fun q hz ↦ (hq q).1 (hZ q hz)⟩
  refine ⟨fun v r hr ↦ ?_, fun v r hr q hq ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases e : v = w
    · rw [e] at hr ⊢
      exact (hx r (hw.symm.trans hr)).1
    · obtain ⟨r₀, h₀, -⟩ := back v r e hr
      exact h.worker v r₀ h₀
  · by_cases e : v = w
    · rw [e] at hr
      exact ((hx r (hw.symm.trans hr)).2 q hq).trans ((hv q).1 (hZ q hq)).symm
    · obtain ⟨r₀, -, h₀⟩ := back v r e hr
      exact h₀ q hq
  · rw [hg, (hv q).1 (hZ q hq)]
    exact hd q hq

section
variable [Host] {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
  {fp : X → Conf → Nat → Foot}

/-- **Along a safe job, the runtime takes no byte of `Z`**, and no worker's block has one, if at the entry the bytes of
`Z` are shared and not in the memory from which blocks can come (`RtMem`). -/
theorem Safe.rtOff (h : Safe D Post Inv fp) {Z : BitVec 64 → Prop}
    (hZ : ∀ q, Z q → ¬ D.Local q ∧ ¬ RtMem D.σ D.T D.lines D.mem q) :
    Safe D Post (fun x C ↦ Inv x C ∧ RtOff D Z C) fp where
  init C h1 h2 h3 h4 := by
    obtain ⟨x, hx⟩ := h.init C h1 h2 h3 h4
    exact ⟨x, hx, .entry hZ h1 h2 h4⟩
  good x C hx := h.good x C hx.1
  start x C c m0 hx hi hc hn hp hs hid hv := by
    obtain ⟨n, hn'⟩ := h.start x C c m0 hx.1 hi hc hn hp hs hid hv
    refine ⟨n, fun C' hC ↦ ?_⟩
    obtain ⟨x', hi', hf⟩ := hn' C' hC
    refine ⟨x', ⟨hi', hx.2.moved (fun q hq ↦ (hZ q hq).1) hC (fun r hr ↦ ?_) hx.2.free⟩, hf⟩
    obtain rfl := Option.some.inj hr
    exact ⟨hc.2.2, fun q hq ↦ (hv q).1 (hZ q hq).1⟩
  move x C w r k hx hr hl := by
    have hw := hx.2.worker w r hr
    refine (h.move x C w r k hx.1 hr hl).monoR fun st hst ↦ hst.imp id
      (SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) ?_)
    rintro fr on st' ⟨γ, h1, h2, h3⟩
    refine ⟨γ, h1, h2, fun C' hC ↦ ?_⟩
    obtain ⟨x', hi', hf⟩ := h3 C' hC
    refine ⟨x', ⟨hi', hx.2.moved (fun q hq ↦ (hZ q hq).1) hC (fun r₁ hr₁ ↦ ?_) fun q hq ↦ ?_⟩, hf⟩
    · obtain rfl := Option.some.inj hr₁
      exact ⟨hw, fun _ _ ↦ rfl⟩
    · have hg := (h.good x' C' hi').1.2.1 w hw
      rw [hC.1] at hg
      refine h1.free hw hg ?_
      rw [hx.2.view w r hr q hq]
      exact hx.2.free q hq
  ret x C w r hx hr hl := by
    obtain ⟨h1, h2⟩ := h.ret x C w r hx.1 hr hl
    refine ⟨h1, fun C' hC ↦ ?_⟩
    obtain ⟨x', hi', hf⟩ := h2 C' hC
    exact ⟨x', ⟨hi', hx.2.moved (fun q hq ↦ (hZ q hq).1) hC (fun _ h ↦ by cases h) hx.2.free⟩, hf⟩
  fin x C hx := h.fin x C hx.1

/-- **At most one claim has a call of `Once::call` open on a word, and the word is then RUNNING**, from facts of the
entry: `Z` is as in `Safe.rtOff`, and the job opens calls only on words in `Z` (`hw`). -/
theorem Safe.onceOwn_of_entry (h : Safe D Post Inv fp) {Z : BitVec 64 → Prop}
    (hZ : ∀ q, Z q → ¬ D.Local q ∧ ¬ RtMem D.σ D.T D.lines D.mem q)
    (hw : ∀ x C w r o, Inv x C → C.thr w = some r → r.once = some o → ∀ q, InRange (reg o.m .rdi) 4 q → Z q) :
    Safe D Post (fun x C ↦ (Inv x C ∧ RtOff D Z C) ∧ OnceOwn D C) fp :=
  (h.rtOff hZ).onceOwn fun x C w r o hx hr ho q hq ↦ (hx.2.free q (hw x C w r o hx.1 hr ho q hq)).2.1

end

/-- **A byte of the site's memory that `Safe.rtOff` can take**: it is mapped at `drain`'s entry, off `drain`'s scratch
stack, no worker's number, none of the pool's moving words, and not in the memory from which blocks can come. -/
theorem Placed.shared_entry {D : Disp} (P : Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64}
    (hm : (D.m.dmem.get? q).isSome) (hs : ¬ scratch D.m (D.S + drainFrame) q) (hi : ¬ D.Id q) (hc : ¬ D.Ctr q)
    (hr : ¬ RtMem D.σ D.T D.lines D.m.dmem q) : ¬ D.Local q ∧ ¬ RtMem D.σ D.T D.lines D.mem q := by
  refine ⟨?_, fun a ↦ hr (P.rtMem a)⟩
  rintro ((a | a) | a | a)
  · exact P.off hm hs a
  · exact hs a
  · exact hi a
  · exact hc a

end

#guard_axioms GhostStep.free
#guard_axioms RtOff.entry
#guard_axioms RtOff.moved
#guard_axioms Safe.rtOff
#guard_axioms Safe.onceOwn_of_entry
#guard_axioms Placed.shared_entry

end ProverAsm.Runtime
