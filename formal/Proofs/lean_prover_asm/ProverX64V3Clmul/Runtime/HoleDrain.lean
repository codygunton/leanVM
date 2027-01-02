module

public import ProverX64V3Clmul.Runtime.HoleCalls
public import ProverAsm.Runtime.BarFix
import ProverAsm.Runtime.X64.DrainFirst
import ProverAsm.Runtime.Realize
import ProverAsm.Runtime.RunKept
import ProverAsm.Runtime.Placed
import ProverAsm.Heavy

/-!
# `drain`'s contract with the hole owned

`HoleCalls` gives the runtime's other contracts at `holeRt rt d0`. This module gives `drain`'s, `drainSpec_hole`, and so all of them, `contracts_holeRt`.

A job that is safe on the machine at `holeRt rt d0` is safe at `rt` (`safe_unhole`). The machine at `rt` runs beside the one with the hole owned: the same
state, but for the ghost state's runtime, which owns the hole's bytes too (`upConf`). A claim's library call starts from the machine's own ghost state. The
runtime's invariant holds of exactly this state (`HoleInv.rtInv`), at the machine's memory and in each claim's view: the runtime owns none of the bytes that
the workers have for themselves (`HoleInv.loc`), and no segment writes a byte that the runtime owns. The state that a call returns comes back without the
hole by `rtAt_hole`, at a state that the machine can be in (`moved_to`).
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

set_option Elab.async false

/-! ## A segment's end -/

section
variable [Host] {rt : Runtime} {σ : RtState} {d0 : DataMem} {S : Nat} {m : MachineData}

/-- **The runtime's precondition at `rt`**, for the very state that the one with the hole owned was stated for. -/
theorem rtPre_unhole (hi : rt.Inv σ m.dmem) (h : RtPre (holeRt rt d0) S (withHole σ d0) m) :
    RtPre rt S σ m ∧ ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone := by
  obtain ⟨_, _, -, hn⟩ := rtPre_hole h
  obtain ⟨hs, -, hl, ho, hg, hgo⟩ := h
  have hlg := live_got_unhole hl hg
  exact ⟨⟨hs, hi, hlg.1, fun q hq h ↦ ho q hq (.inl h), hlg.2, hgo⟩, hn⟩

end

section
variable [Host] {rt : Runtime} {σ : RtState} {d0 : DataMem} {tb : BitVec 64} {on : Option OnceRun} {Rd Wr oR oW held Sh Sh' : BitVec 64 → Prop} {st : MachineState}
  {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}

theorem rtCallIn_unhole {stop : MachineState → Prop} {P : MachineState → Prop} (hi : rt.Inv σ st.data.dmem) (h : RtCallIn ((holeRt rt d0).at (withHole σ d0)) tb Rd Wr stop st P) :
    RtCallIn (rt.at σ) tb Rd Wr stop st P := by
  rcases h with ⟨S, σ1, ⟨hb, h1⟩, h2, h3, h4, h5, h6, h7, h8, h⟩ | ⟨S, σ1, ⟨hb, h1⟩, h2, h3, h4, hd, h5, h⟩ | ⟨S, σ1, ⟨hb, h1⟩, h2, h3, h4, h5, h6, h⟩ |
    ⟨S, σ1, ⟨hb, h1⟩, h2, h3, h4, h5, h6, h⟩ | ⟨S, σ1, ⟨hb, h1⟩, h2, h3, h4, h5, h6, h⟩
  · obtain rfl : σ1 = withHole σ d0 := h1
    obtain ⟨hp, hn⟩ := rtPre_unhole hi h3
    refine .inl ⟨S, σ, ⟨hb, rfl⟩, h2, hp, h4, h5, h6, h7, h8, fun st' ⟨a, b, ⟨σ2, c, e, f, g⟩, i⟩ ↦
      h st' ⟨a, b, ⟨withHole σ2 d0, rtPost_hole (rt := rt) c hn g, e, f, g⟩, i⟩⟩
  · obtain rfl : σ1 = withHole σ d0 := h1
    obtain ⟨hp, hn⟩ := rtPre_unhole hi h3
    exact .inr (.inl ⟨S, σ, ⟨hb, rfl⟩, h2, hp, h4, hd, h5, fun st' ⟨a, b, ⟨σ2, c, e, g⟩, i⟩ ↦
      h.1 st' ⟨a, b, ⟨withHole σ2 d0, rtPost_hole (rt := rt) c hn g, e, g⟩, i⟩, h.2⟩)
  · obtain rfl : σ1 = withHole σ d0 := h1
    obtain ⟨h3, k1, k2, k3, k4, k5⟩ := h3
    obtain ⟨hp, hn⟩ := rtPre_unhole hi h3
    refine .inr (.inr (.inl ⟨S, σ, ⟨hb, rfl⟩, h2, ⟨hp, k1, k2, k3, fun i hi ↦ ⟨not_own_of_withHole (k4 i hi).1, (k4 i hi).2⟩, k5⟩, h4, h5, h6,
      fun st' ⟨a, b, ⟨σ2, c, g⟩, i⟩ ↦ h st' ⟨a, b, ⟨withHole σ2 d0, ?_, g⟩, i⟩⟩))
    rcases c with ⟨c0, q, c1, c2, c3, c4, c5, c6⟩ | ⟨c0, c1, c2⟩
    · exact .inl ⟨c0, q, rtPost_hole (rt := rt) c1 hn g, noGift_hole c2, c3, handed_hole c4 fun q hq ↦ g q hq.1 (hn q hq), c5, c6⟩
    · exact .inr ⟨c0, rtPost_hole (rt := rt) c1 hn g, c2⟩
  · obtain rfl : σ1 = withHole σ d0 := h1
    obtain ⟨hp, hn⟩ := rtPre_unhole hi h3
    exact .inr (.inr (.inr (.inl ⟨S, σ, ⟨hb, rfl⟩, h2, hp, h4, h5, h6, fun st' ⟨a, b, ⟨σ2, c⟩, i⟩ ↦
      h st' ⟨a, b, ⟨withHole σ2 d0, allocated_hole (rt := rt) c hn⟩, i⟩⟩)))
  · obtain rfl : σ1 = withHole σ d0 := h1
    obtain ⟨hp, hn⟩ := rtPre_unhole hi h3
    exact .inr (.inr (.inr (.inr ⟨S, σ, ⟨hb, rfl⟩, h2, hp, h4, h5, h6, fun st' ⟨a, b, ⟨σ2, c, z⟩, i⟩ ↦
      h st' ⟨a, b, ⟨withHole σ2 d0, allocated_hole (rt := rt) c hn, z⟩, i⟩⟩)))

/-- `Once::call`'s precondition at `rt`. -/
theorem oncePre_unhole {S : Nat} {f : Int64} {m : MachineData} (hi : rt.Inv σ m.dmem) (h : OncePre (holeRt rt d0) S (withHole σ d0) f m) :
    OncePre rt S σ f m ∧ ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨hp, hn⟩ := rtPre_unhole hi h1
  exact ⟨⟨hp, h2, h3, h4, h5, fun p hp ↦ ⟨not_own_of_withHole (h6 p hp).1, (h6 p hp).2⟩, h7⟩, hn⟩

/-- **A segment's end at `rt`**, from the one with the hole owned, where the runtime's invariant holds of the ghost state. -/
theorem segEnd_unhole {stop : MachineState → Prop} (hi : rt.Inv σ st.data.dmem) (hS : ∀ q, Sh q → Sh' q)
    (h : SegEnd Host.exe ((holeRt rt d0).at (withHole σ d0)) tb on Rd Wr oR oW held Sh stop st G) :
    SegEnd Host.exe (rt.at σ) tb on Rd Wr oR oW held Sh' stop st G := by
  have word : ∀ {a : BitVec 64}, (∀ q, InRange a 4 q → Sh q ∧ ¬ oW q) → ∀ q, InRange a 4 q → Sh' q ∧ ¬ oW q :=
    fun h q hq ↦ ⟨hS q (h q hq).1, (h q hq).2⟩
  rcases h with h | ⟨a, ha, hq, h⟩ | ⟨S, σ1, n, ⟨hb, h1⟩, h2, ⟨h3, h4⟩, h5, h6, h⟩ |
    ⟨S, σ1, n, ⟨hb, h0⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ | h | ⟨h1, h2, h3, S, σ1, f, h4, ⟨h0, h5⟩, h6, h7, h8, h⟩ |
    ⟨o, h1, h2, h3, h⟩ | ⟨h2, S, σ1, f, h4, ⟨h0, h5⟩, h6, h7, h8, h⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr (.inl ⟨a, ha, word' hS hq, h⟩)
  · obtain rfl : σ1 = withHole σ d0 := h1
    obtain ⟨hp, hn⟩ := rtPre_unhole hi h3
    refine .inr (.inr (.inl ⟨S, σ, n, ⟨hb, rfl⟩, h2, ⟨hp, h4⟩, h5, h6, fun st' ⟨a, b, ⟨σ2, c, g⟩, i⟩ ↦ h st' ⟨a, b, ⟨withHole σ2 d0, ?_, g⟩, i⟩⟩))
    exact c.imp (fun ⟨c0, c1, c2⟩ ↦ ⟨c0, rtPost_hole (rt := rt) c1 hn g, c2⟩) fun ⟨c0, c1, c2⟩ ↦ ⟨c0, rtPost_hole (rt := rt) c1 hn g, c2⟩
  · obtain rfl : σ1 = withHole σ d0 := h0
    obtain ⟨hp, hn⟩ := rtPre_unhole hi h2
    refine .inr (.inr (.inr (.inl ⟨S, σ, n, ⟨hb, rfl⟩, h1, hp, h3, h4, h5, h6, h7, h8, h9, fun st' ⟨a, b, ⟨σ2, c, g⟩, i⟩ ↦
      h st' ⟨a, b, ⟨withHole σ2 d0, ?_, g⟩, i⟩⟩)))
    exact c.imp (fun ⟨c0, c1, c2⟩ ↦ ⟨c0, rtPost_hole (rt := rt) c1 hn g, c2⟩) fun ⟨c0, c1, c2, c3⟩ ↦
      ⟨c0, rtPost_hole (rt := rt) c1 hn g, handed_hole c2 fun q hq ↦ g q hq.1 (hn q hq), c3⟩
  · exact .inr (.inr (.inr (.inr (.inl (rtCallIn_unhole hi h)))))
  · obtain rfl : σ1 = withHole σ d0 := h0
    obtain ⟨hp, hn⟩ := oncePre_unhole hi h5
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, word h2, h3, S, σ, f, h4, ⟨rfl, hp⟩, h6, h7, h8, fun m1 a b ↦
      h m1 (onceCallback_hole (rt := rt) hp.1.1 h6.1 hn a).1 b⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨o, h1, word h2, h3, h⟩))))))
  · obtain rfl : σ1 = withHole σ d0 := h0
    obtain ⟨hp, hn⟩ := oncePre_unhole hi h5
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨word h2, S, σ, f, h4, ⟨rfl, hp⟩, h6, h7, h8, h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, word h3, h4⟩)))))))
where
  word' {Sh Sh' oW : BitVec 64 → Prop} {a : BitVec 64 × Nat} (hS : ∀ q, Sh q → Sh' q) (h : ∀ q, InRange a.1 a.2 q → Sh q ∧ ¬ oW q) :
      ∀ q, InRange a.1 a.2 q → Sh' q ∧ ¬ oW q := fun q hq ↦ ⟨hS q (h q hq).1, (h q hq).2⟩

end

/-! ## The machine's states -/

/-- The ghost state with the hole owned. -/
def upGhost (d0 : DataMem) (γ : Ghost) : Ghost := { γ with rt := withHole γ.rt d0 }

/-- The machine's state with the hole owned. -/
def upConf (d0 : DataMem) (C : Conf) : Conf := { C with gh := upGhost d0 C.gh }

/-- The dispatch with the hole owned. -/
def upDisp (d0 : DataMem) (D : Disp) : Disp := { D with rt := holeRt D.rt d0, σ := withHole D.σ d0 }

section
open Classical in
/-- The memory `d`, with `e`'s bytes at `P`. -/
noncomputable def patch (P : BitVec 64 → Prop) (e d : DataMem) : DataMem := d.filter (fun q _ ↦ !decide (P q)) ∪ e.filter (fun q _ ↦ decide (P q))

theorem patch_in {P : BitVec 64 → Prop} {e d : DataMem} {q : BitVec 64} (h : P q) : (patch P e d).get? q = e.get? q := by
  unfold patch
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h, decide_true, Bool.not_true]
  cases e[q]? <;> cases d[q]? <;> rfl

theorem patch_out {P : BitVec 64 → Prop} {e d : DataMem} {q : BitVec 64} (h : ¬ P q) : (patch P e d).get? q = d.get? q := by
  unfold patch
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h, decide_false, Bool.not_false]
  cases e[q]? <;> cases d[q]? <;> rfl

/-- **Each move can happen**: the machine has a next state, whose shared memory is `d`. -/
theorem moved_to (D : Disp) (C : Conf) (w : Nat) (x : Option Running) (d : DataMem) (γ : Ghost) (n : Nat) (hl : ∀ q, D.Local q → (d.get? q).isSome) :
    ∃ C' : Conf, C.Moved D w x d γ n C' ∧ C'.mem = d :=
  ⟨⟨d, γ, n, fun v ↦ if v = w then x else (C.thr v).map fun r ↦ { r with st := ⟨{ r.st.data with dmem := patch D.Local r.st.data.dmem d }, r.st.pc⟩ }⟩,
    ⟨rfl, rfl, fun q ↦ ⟨fun _ ↦ rfl, hl q⟩, by simp, fun v hv ↦ ⟨fun h ↦ by simp [hv, h], fun r h ↦
      ⟨patch D.Local r.st.data.dmem d, by simp [hv, h], fun q ↦ ⟨fun hq ↦ patch_out hq, fun hq ↦ patch_in hq⟩⟩⟩⟩, rfl⟩

variable {D : Disp} {d0 : DataMem}

/-- A move with the hole owned. -/
theorem moved_up {C C' : Conf} {w : Nat} {x : Option Running} {d : DataMem} {γ : Ghost} {n : Nat} (h : C.Moved D w x d γ n C') :
    (upConf d0 C).Moved (upDisp d0 D) w x d (upGhost d0 γ) n (upConf d0 C') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨congrArg (upGhost d0) h1, h2, h3, h4, h5⟩

/-- **What the machine at `rt` keeps** beside the invariant of the one with the hole owned. -/
structure HoleInv (D : Disp) (d0 : DataMem) {X : Type} (Inv : X → Conf → Prop) (x : X) (C : Conf) : Prop where
  inv : Inv x (upConf d0 C)
  rtInv : D.rt.Inv C.gh.rt C.mem
  loc : ∀ q, D.Local q → (C.mem.get? q).isSome ∧ ¬ C.gh.rt.own q ∧ ∀ w < D.T, ¬ InWords (C.gh.tok w) q
  run : ∀ w r, C.thr w = some r → w < D.T ∧ ∀ q, (¬ D.Local q → r.st.data.dmem.get? q = C.mem.get? q) ∧ (D.Local q → (r.st.data.dmem.get? q).isSome)

/-- The running claims after a move of worker `w`. -/
theorem run_moved {C C' : Conf} {w : Nat} {x : Option Running} {d : DataMem} {γ : Ghost} {n : Nat} (h : C.Moved D w x d γ n C')
    (hr : ∀ w r, C.thr w = some r → w < D.T ∧ ∀ q, (¬ D.Local q → r.st.data.dmem.get? q = C.mem.get? q) ∧ (D.Local q → (r.st.data.dmem.get? q).isSome))
    (hx : ∀ r, x = some r → w < D.T ∧ ∀ q, (¬ D.Local q → r.st.data.dmem.get? q = d.get? q) ∧ (D.Local q → (r.st.data.dmem.get? q).isSome)) :
    ∀ w r, C'.thr w = some r → w < D.T ∧ ∀ q, (¬ D.Local q → r.st.data.dmem.get? q = C'.mem.get? q) ∧ (D.Local q → (r.st.data.dmem.get? q).isSome) := by
  obtain ⟨-, -, hv, h1, h2⟩ := h
  intro v r e
  by_cases hvw : v = w
  · subst hvw
    obtain ⟨a, b⟩ := hx r (h1.symm.trans e)
    exact ⟨a, fun q ↦ ⟨fun hq ↦ ((b q).1 hq).trans ((hv q).1 hq).symm, (b q).2⟩⟩
  · cases e0 : C.thr v with
    | none => rw [(h2 v hvw).1 e0] at e; cases e
    | some r0 =>
      obtain ⟨M, hM, hq⟩ := (h2 v hvw).2 r0 e0
      obtain rfl := Option.some.inj (hM.symm.trans e)
      obtain ⟨a, b⟩ := hr v r0 e0
      exact ⟨a, fun q ↦ ⟨(hq q).1, fun hl ↦ by show (M.get? q).isSome; rw [(hq q).2 hl]; exact (b q).2 hl⟩⟩

end

/-! ## The job's safety -/

section
variable [Host] {D : Disp} {d0 : DataMem} {X : Type} {Inv : X → Conf → Prop} {fp : X → Conf → Nat → Foot} {P Q : Ghost → DataMem → Prop}

/-- **A job that is safe with the hole owned is safe.** -/
theorem safe_unhole (hi : D.rt.Inv D.σ D.mem) (hl : ∀ q, D.Local q → (D.mem.get? q).isSome ∧ ¬ D.σ.own q ∧ ∀ w < D.T, ¬ InWords (lineTok (D.lines w)) q)
    (hQ : ∀ γ M, (∀ q, HoleFree d0 q → (M.get? q).isNone) → P (upGhost d0 γ) M → Q γ M) (S : Safe (upDisp d0 D) P Inv fp) :
    Safe D Q (HoleInv D d0 Inv) fun x C ↦ fp x (upConf d0 C) := by
  -- the hole at a state
  have hole : ∀ {x C}, HoleInv D d0 Inv x C → ∀ q, HoleFree d0 q → (C.mem.get? q).isNone := fun h ↦
    (rtAt_hole (S.good _ _ h.inv).1.1).choose_spec.2.2
  have free : ∀ {x C}, HoleInv D d0 Inv x C → ∀ q, D.Local q → ¬ HoleFree d0 q := fun h q hq hf ↦ not_isSome (hole h q hf) (h.loc q hq).1
  -- the runtime's memory in a view
  have view : ∀ {d d' : DataMem} {σ : RtState}, D.rt.Inv σ d → D.View d d' → (∀ q, D.Local q → ¬ σ.own q) → D.rt.Inv σ d' :=
    fun h hv ho ↦ D.rt.inv_frame _ _ _ h fun q hq ↦ (hv q).1 fun hq' ↦ ho q hq' hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the entry
    intro C hm hg hn ht
    obtain ⟨x, hx⟩ := S.init (upConf d0 C) hm (congrArg (upGhost d0) hg) hn ht
    refine ⟨x, hx, by rw [hg, hm]; exact hi, fun q hq ↦ by rw [hg, hm]; exact hl q hq, fun w r h ↦ ?_⟩
    rw [ht w] at h
    cases h
  · -- no conflict
    intro x C h
    have g := S.good x _ h.inv
    have hr := rtAt_hole g.1.1
    obtain ⟨σ', e, hr, -⟩ := hr
    have hlg : LiveApart C.gh.rt C.mem ∧ GotSlots C.gh.rt C.mem := live_got_unhole (d0 := d0) g.1.1.2.1 g.1.1.2.2
    refine ⟨⟨⟨h.rtInv, hlg.1, hlg.2⟩, g.1.2⟩, fun w r hw ↦ ?_⟩
    obtain ⟨g1, g2⟩ := g.2 w r hw
    exact ⟨fun q hq ↦ let ⟨a, b, c⟩ := g1 q hq; ⟨a, not_own_of_withHole b, c⟩, g2⟩
  · -- a claim starts
    intro x C c m0 h ht hc hst hp hrsp hid hv
    obtain ⟨n, hn⟩ := S.start x _ c m0 h.inv ht hc hst hp hrsp hid hv
    refine ⟨n, fun C' hC ↦ ?_⟩
    obtain ⟨x', hx', hf⟩ := hn _ (moved_up hC)
    refine ⟨x', ⟨hx', ?_, fun q hq ↦ ?_, run_moved hC h.run fun r e ↦ ?_⟩, hf⟩
    · rw [hC.1]
      exact view h.rtInv hC.2.2.1 fun q hq ↦ (h.loc q hq).2.1
    · rw [hC.1]
      exact ⟨(hC.2.2.1 q).2 hq, (h.loc q hq).2⟩
    · obtain rfl := Option.some.inj e
      exact ⟨hc.2.2, hv⟩
  · -- a segment
    intro x C w r k h hr hk
    obtain ⟨hw, hrv⟩ := h.run w r hr
    have g := (S.good x _ h.inv).2 w r hr
    refine (run_kept (rt := D.rt) (run_data (run_loose (S.move x _ w r k h.inv hr hk) (Nat.le_refl _))
      (.of_inv (D.rt.inv_frame _ _ _ h.rtInv fun q ho ↦ (hrv q).1 fun hq ↦ (h.loc q hq).2.1 ho) fun q hq ho ↦ (g.1 q hq).2.1 (.inl ho)))).monoR fun st ⟨hs, hso, hkp⟩ ↦ hs.imp_right fun hs ↦ ?_
    have hI : D.rt.Inv C.gh.rt st.data.dmem := D.rt.inv_frame _ _ _ h.rtInv fun q ho ↦
      (hso q fun hq ↦ (g.1 q (.inr hq)).2.1 (.inl ho)).trans ((hrv q).1 fun hq ↦ (h.loc q hq).2.1 ho)
    refine SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) ?_
      (segEnd_unhole (rt := D.rt) (Sh' := C.Shared D) hI (fun q ⟨a, b, c, e⟩ ↦ ⟨a, b, not_own_of_withHole c, e⟩) hs)
    rintro fr on st' ⟨⟨σ', tok', gone'⟩, hg, hfr, hC⟩
    have rn : ∀ q, D.Local q → (r.st.data.dmem.get? q).isSome := fun q hq ↦ (hrv q).2 hq
    -- the hole in the claim's view
    have hrn : ∀ q, HoleFree d0 q → (r.st.data.dmem.get? q).isNone := fun q hq ↦ by
      rw [(hrv q).1 fun hl ↦ free h q hl hq]
      exact hole h q hq
    have hl' : ∀ q, D.Local q → (st'.data.dmem.get? q).isSome := fun q hq ↦
      hg.1 q (fun hx ↦ hx.elim (fun hx ↦ hx.elim (h.loc q hq).2.1 (free h q hq)) ((h.loc q hq).2.2 w hw)) (rn q hq)
    obtain ⟨C1, hC1, hm1⟩ := moved_to (upDisp d0 D) (upConf d0 C) w (some { r with left := k, st := st', once := on }) st'.data.dmem ⟨σ', tok', gone'⟩ C.next hl'
    obtain ⟨x1, hx1, -⟩ := hC C1 hC1
    have g1 := (S.good x1 C1 hx1).1
    rw [hC1.1, hm1] at g1
    obtain ⟨σ1, rfl, hrt, -⟩ := rtAt_hole g1.1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hg
    have src : ∀ q, (withHole C.gh.rt d0).own q ∨ (r.st.data.dmem.get? q).isNone ∨ InWords (C.gh.tok w) q →
        C.gh.rt.own q ∨ (r.st.data.dmem.get? q).isNone ∨ InWords (C.gh.tok w) q := fun q hq ↦
      hq.elim (fun hq ↦ hq.elim .inl fun hq ↦ .inr (.inl (hrn q hq))) .inr
    have nsrc : ∀ q, D.Local q → ¬ (C.gh.rt.own q ∨ (r.st.data.dmem.get? q).isNone ∨ InWords (C.gh.tok w) q) := fun q hq hx ↦
      hx.elim (h.loc q hq).2.1 fun hx ↦ hx.elim (fun hx ↦ not_isSome hx (rn q hq)) ((h.loc q hq).2.2 w hw)
    have hown : ∀ q, D.Local q → ¬ σ1.own q := fun q hq ho ↦ nsrc q hq (src q (b4 q (.inl ho)))
    refine ⟨⟨σ1, tok', gone'⟩, ⟨fun q hq hm ↦ b1 q (fun hx ↦ hq (hx.imp_left fun hx ↦ hx.elim id fun hx ↦ absurd hm (not_isSome (hrn q hx)))) hm, b2, b3,
      fun q hq ↦ src q (b4 q (.inl hq)), fun b hb hn q hq ↦ src q (b5 b hb hn q hq), b6, b7, b8⟩, hfr, fun C' hC' ↦ ?_⟩
    obtain ⟨x', hx', hf⟩ := hC _ (moved_up hC')
    refine ⟨x', ⟨hx', ?_, fun q hq ↦ ?_, run_moved hC' h.run fun r' e ↦ ?_⟩, hf⟩
    · rw [hC'.1]
      exact view hrt.1 hC'.2.2.1 hown
    · rw [hC'.1]
      refine ⟨(hC'.2.2.1 q).2 hq, hown q hq, fun v hv ⟨b, hb, hin⟩ ↦ ?_⟩
      by_cases hvw : v = w
      · subst hvw
        rcases b6 b hb with hb' | hb'
        · exact (h.loc q hq).2.2 v hv ⟨b, hb', hin⟩
        · exact nsrc q hq (src q (b5 b (g1.2.1 v hv b hb) hb' q hin))
      · have e : tok' v = C.gh.tok v := b2 v hvw
        exact (h.loc q hq).2.2 v hv ⟨b, e ▸ hb, hin⟩
    · obtain rfl := Option.some.inj e
      exact ⟨hw, fun q ↦ ⟨fun _ ↦ rfl, hl' q⟩⟩
  · -- a claim has returned
    intro x C w r h hr hk
    obtain ⟨a, b⟩ := S.ret x _ w r h.inv hr hk
    refine ⟨a, fun C' hC ↦ ?_⟩
    obtain ⟨x', hx', hf⟩ := b _ (moved_up hC)
    refine ⟨x', ⟨hx', ?_, fun q hq ↦ ?_, run_moved hC h.run fun r e ↦ nomatch e⟩, hf⟩
    · rw [hC.1]
      exact view h.rtInv hC.2.2.1 fun q hq ↦ (h.loc q hq).2.1
    · rw [hC.1]
      exact ⟨(hC.2.2.1 q).2 hq, (h.loc q hq).2⟩
  · -- the end
    intro x C h ht hn M hv hid
    refine hQ _ _ (fun q hq ↦ ?_) (S.fin x _ h.inv ht hn M hv hid)
    rw [(hv q).1 fun hl ↦ free h q hl hq]
    exact hole h q hq

end

/-! ## The contract -/

section
variable [Host] {rt : Runtime} {d0 : DataMem} {S T off : Nat} {tbs : Nat → BitVec 64} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {job : Job} {m : MachineData}

/-- `WorkerIdsOk` says the same of the runtime with the hole owned. -/
theorem workerIdsOk_hole (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    WorkerIdsOk S T tbs off cell (withHole σ d0) lines m = WorkerIdsOk S T tbs off cell σ lines m :=
  propext ⟨fun h w hw q hq ↦ let ⟨a, b⟩ := h w hw q hq; ⟨offRt_unhole a, b⟩, fun h w hw q hq ↦ let ⟨a, b⟩ := h w hw q hq; ⟨offRt_hole hn b.1 a, b⟩⟩

theorem poolThere_unhole (h : PoolThere S T tbs off cell (withHole σ d0) lines job wp m) : PoolThere S T tbs off cell σ lines job wp m where
  two := h.two
  align := h.align
  array := h.array
  live := h.live
  start := h.start
  made := h.made
  ids w hw q hq := let ⟨a, b⟩ := h.ids w hw q hq; ⟨offRt_unhole a, b⟩
  vals := h.vals
  far q hq := let ⟨a, b⟩ := h.far q hq; ⟨offRt_unhole a, b⟩
  apart := h.apart
  late := h.late
  ro := h.ro
  vtable q hq := let ⟨a, b⟩ := h.vtable q hq; ⟨not_own_of_withHole a, b⟩

/-- **The bytes that the workers have for themselves**, at the machine's start: data memory, none of the runtime's or a line's. -/
theorem local_start {D : Disp} (hP : Placed D.S D.T D.stk D.σ D.m D.mem) (hr : RtAt D.rt D.σ D.m.dmem) (htl : TlsScratch D.σ D.T D.tbs D.off D.lines D.m.dmem)
    (hpre : StackOk D.m (D.S + drainFrame)) (hctr : Mapped D.m.dmem (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8)
    (hoff : ∀ p, scratchRet D.m (D.S + drainFrame) p → OffRt D.σ D.T D.tbs D.off D.lines p)
    (hth : PoolThere D.S D.T D.tbs D.off D.cell D.σ D.lines D.job D.wp D.m) (hcell : D.cell = D.tbs 0 + addrOf workerIdDtpoffLabel)
    (hid : D.idAt = fun w ↦ D.tbs w + addrOf workerIdDtpoffLabel) {q : BitVec 64} (hq : D.Local q) :
    (D.mem.get? q).isSome ∧ ¬ D.σ.own q ∧ ∀ w < D.T, ¬ InWords (lineTok (D.lines w)) q := by
  have line : ∀ {w}, InWords (lineTok (D.lines w)) q → InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 q := fun ⟨b, hb, hin⟩ ↦ by
    unfold lineTok at hb
    split at hb
    · rw [List.mem_singleton] at hb
      exact hb ▸ hin
    · cases hb
  have ok : (D.m.dmem.get? q).isSome → OffRt D.σ D.T D.tbs D.off D.lines q →
      (D.mem.get? q).isSome ∧ ¬ D.σ.own q ∧ ∀ w < D.T, ¬ InWords (lineTok (D.lines w)) q := fun h1 h2 ↦
    ⟨hP.mapped h1, h2.1, fun w hw hx ↦ h2.2.2 w hw (.inr (line hx))⟩
  have hT := hth.two
  have scr : scratch D.m (D.S + drainFrame) q → _ := fun h ↦ ok (mapped_of_scratchRet hpre (BarFix.toRet h)) (hoff q (BarFix.toRet h))
  have pool : PoolMem (reg D.m .rdi) D.wp D.T D.m.dmem q → (D.m.dmem.get? q).isSome → _ := fun h h' ↦ ok h' (hth.far q (.inl h)).1
  rcases hq with (h | h) | (h | ⟨-, w, hw, h⟩) | (h | ⟨i, h0, hi, h1, h⟩)
  · obtain ⟨h1, h2 | ⟨h2, h3, -⟩⟩ := hP.stk h
    · exact scr h2
    · refine ⟨h1, h3, fun w hw hx ↦ not_isSome h2 ?_⟩
      exact mapped_byte (htl w hw).1.2.2.2.2.2.2.2.1 (line hx)
  · exact scr h
  · rw [hcell] at h
    obtain ⟨a, b, -⟩ := hth.ids 0 (by omega) q h
    exact ok b a
  · rw [hid] at h
    obtain ⟨a, b, -⟩ := hth.ids w hw q h
    exact ok b a
  · exact pool ⟨hT, .inl (ctr_pool h)⟩ (mapped_byte hctr h)
  · exact pool ⟨hT, .inr (.inr ⟨i, hi, h1, h⟩)⟩ (mapped_byte (hr.2.1.2.2 _ (hth.live.2.2.1 i hi h1).1).1 (BarFix.sub h (show threadParker + 4 ≤ threadBytes by decide)
      (show threadBytes ≤ 2 ^ 32 by decide)))

end

public section

/-- **`drain`'s contract with the hole owned**, from the one at `rt`. -/
theorem drainSpec_hole [Host] {rt : Runtime} {d0 : DataMem} {S : Nat} {cell : BitVec 64} {off : Nat} (h : DrainSpecMachine rt S cell off) :
    DrainSpecMachine (holeRt rt d0) S cell off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hpre hcell hrt htl hgot hoff hth hroom hent hex hqo hqw hst hjob
  obtain ⟨σ, rfl, hrt, hn⟩ := rtAt_hole hrt
  have htl := tlsScratch_unhole htl
  have hoff : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p := fun p hp ↦ offRt_unhole (hoff p hp)
  have hth := poolThere_unhole hth
  refine (fun H ↦ ⟨H.1.mono fun st hs ↦ hs.imp_right fun ⟨a, b, c, γ, e⟩ ↦ ⟨a, b, c, _, e⟩, fun hA hE ↦ drain_post (fun _ ⟨γ, e⟩ ↦ ⟨_, e⟩) (H.2 hA hE)⟩) (h T job c σ tbs lines (fun γ d ↦ Post (upGhost d0 γ) d) slot out priv J I stop μ wp o m hpre hcell hrt htl hgot hoff hth hroom hent hex
    ⟨hqo.shut, hqo.opens, hqo.same, hqo.mapped, hqo.woken, hqo.others, hqo.quiet, hqo.last⟩ hqw hst fun short stk mem hP ↦ ?_)
  have hP' : Placed S T stk (withHole σ d0) m mem := ⟨hP.room, fun w hw q hq ↦ let ⟨a, b⟩ := hP.new w hw q hq
    ⟨a, b.imp_right fun ⟨x, y, z⟩ ↦ ⟨x, fun ho ↦ ho.elim y fun ho ↦ z ho.1, z⟩⟩, hP.same⟩
  have hj := hjob short stk mem hP'
  rw [workerIdsOk_hole hn] at hj
  let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel, WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop short⟩
  obtain ⟨hslot, X, Inv, fp, hs⟩ : (upDisp d0 D).SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), @Safe (Host.because short) (upDisp d0 D) _ X Inv fp := hj
  have hwp : D.wp = wp := by
    show BitVec.ofNat 64 (wordOf m.dmem _ 8) = wp
    rw [hth.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl : ∀ q, D.Local q → _ := fun q hq ↦ local_start (D := D) hP hrt htl hpre.1 hpre.2.2.2.2.1.1 hoff (hwp ▸ hth) hcell rfl hq
  have hP : Placed D.S D.T D.stk D.σ D.m D.mem := hP
  letI : Host := Host.because short
  refine ⟨fun q hq ↦ let ⟨a, b, c, e, f, g⟩ := hslot q hq; ⟨a, b, c, e, offRt_unhole f, g⟩, X, HoleInv D d0 Inv, fun x C ↦ fp x (upConf d0 C),
    safe_unhole (rt.inv_frame _ _ _ hrt.1 fun q ho ↦ ?_) hl (fun γ M hM hp j hj d hd σ' d' hlate ↦ ?_) hs⟩
  · refine hP.eq fun hx ↦ (hl q (.inl (.inl hx))).2.1 ho
  · -- the end's memory leaves the hole alone
    have hdn : ∀ q, HoleFree d0 q → (d.get? q).isNone := fun q hq ↦ by
      have hm := hn q hq
      by_cases h1 : ∃ w < T, InRange (stk w - BitVec.ofNat 64 S) (S + 8) q
      · rw [← Option.not_isSome, hd.1 q h1, Option.not_isSome]
        exact hm
      · by_cases h2 : Counts (reg m .rdi) q
        · refine absurd ?_ (not_isSome hm)
          exact h2.elim (fun h ↦ mapped_byte hent.1 h) fun h ↦ mapped_byte hex.1 h
        · rw [hd.2.2 q h1 h2]
          exact hM q hq
    exact hp j hj d hd (withHole σ' d0) d' ⟨rtAt_withHole hlate.rt fun q hq ↦ hlate.hole q hq.1 (hdn q hq), hlate.live, hlate.threads,
      fun q hq ↦ hq.elim (fun hq ↦ (hlate.own q hq).imp_left .inl) fun hq ↦ .inl (.inr hq), fun q hq hm ↦ hlate.kept q (fun hx ↦ hq (.inl hx)) hm,
      fun q hq ↦ hlate.same q fun hx ↦ hq (hx.imp_right fun hx ↦ hx.imp_left .inl), hlate.hole, hlate.woken, hlate.ids⟩

/-- **All the runtime's contracts with the hole owned**, from the ones at `rt`. -/
theorem contracts_holeRt [Host] {rt : Runtime} {d0 : DataMem} {S : Nat} {tb cell : BitVec 64} {off : Nat} (h : Contracts rt S tb cell off) :
    Contracts (holeRt rt d0) S tb cell off :=
  contracts_hole h (drainSpec_hole h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

end

#guard_axioms drainSpec_hole
#guard_axioms contracts_holeRt

end ProverX64V3Clmul.Runtime
