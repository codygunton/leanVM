module

public import ProverX64V3Clmul.Execute.ExecOnce.CommitReadyOn
import ProverAsm.Heavy

/-!
# The steps of a call of Prove end at 2658 (x86-64)

`HeadsOnOf` names the steps of a run that has no stop on a list `L` of states, and `L` may go on after the last of them. **`steps_cut`**: the steps are on the part `E` of `L` that ends with the state `f` at 2658, and on each list that has `E`. So the list may be cut at `f`.
For one execution it gives a place: the execution is at `f`, and its states up to there have all steps (`CallBuilt` in `EachCall.lean`).

`Cut L D P G`: `P` holds of each list with `E`, where `E` is a part of `L`, has the states `D`, and ends with `f`; `G E f` is said of both.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassStep WalksOn OverOn LaunchOn)
open scoped List

@[expose] public section

/-- **A part `E` of `L` that has `D` and ends with a state `f` is enough for `P`**, and `G` holds of it. -/
def Cut (L D : List MachineState) (P : List MachineState → Prop) (G : List MachineState → MachineState → Prop) : Prop :=
  ∃ E f, D <+ E ∧ E <+ L ∧ (∃ A, E = A ++ [f]) ∧ G E f ∧ ∀ L', E <+ L' → P L'

end

public section

section
variable {L D D' : List MachineState} {P P' : List MachineState → Prop} {G : List MachineState → MachineState → Prop}

theorem Cut.step (h : Cut L D' P G) (hD : D <+ D') (hp : ∀ L', D' <+ L' → P L' → P' L') : Cut L D P' G := by
  obtain ⟨E, f, h1, h2, h3, h4, h5⟩ := h
  exact ⟨E, f, hD.trans h1, h2, h3, h4, fun L' hL ↦ hp L' (h1.trans hL) (h5 L' hL)⟩

private theorem one {A : List MachineState} {q : MachineState} : A <+ A ++ [q] := List.sublist_append_left _ _

/-- The fills. -/
theorem fillsTo_cut {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} {End : List MachineState → List MachineState → Prop} : ∀ {n t : Nat} {C : List MachineState}, FillsTo L Call Done (fun _ ↦ False) (End L) n t C →
    (∀ C', C <+ C' → End L C' → Cut L C' (End · C') G) → Cut L C (fun L' ↦ FillsTo L' Call Done (fun _ ↦ False) (End L') n t C) G
  | 0, _, _, h, hE => hE _ (.refl _) h
  | _ + 1, _, _, ⟨_, _, h⟩, hE => by
    obtain ⟨h1, r, -, h⟩ := h.resolve_left id
    obtain ⟨h2, h⟩ := h.resolve_left id
    exact (fillsTo_cut h fun C' h ↦ hE C' ((one.trans one).trans h)).step (one.trans one) fun L' hL h ↦ ⟨_, one.trans hL, .inr ⟨h1, r, hL, .inr ⟨h2, h⟩⟩⟩

variable [Host] {off : Nat} {End : List MachineState → List MachineState → Prop} {Rec : List MachineState → SegRun.Top.Ctx → WalkState GPow → List MachineState → Prop} {c : SegRun.Top.Ctx} {s : WalkState GPow} {q : MachineState}

private theorem over_cut (h : OverOn (fun _ ↦ False) (End L) (Rec L) c s D q) (hE : ∀ D', D <+ D' → End L D' → Cut L D' (End · D') G)
    (hR : ∀ c w D', D <+ D' → Rec L c w D' → Cut L D' (Rec · c w D') G) : Cut L (D ++ [q]) (fun L' ↦ OverOn (fun _ ↦ False) (End L') (Rec L') c s D q) G := by
  rcases h with h | ⟨h1, h2, h⟩ | ⟨y, w, h1, h2, h3, h⟩
  · exact h.elim
  · exact (hE _ one h).step (.refl _) fun _ _ h ↦ .inr (.inl ⟨h1, h2, h⟩)
  · exact (hR _ _ _ one h).step (.refl _) fun _ _ h ↦ .inr (.inr ⟨y, w, h1, h2, h3, h⟩)

private theorem launch_cut (h : LaunchOn namedLeg (fun _ ↦ False) off (End L) L (Rec L) c s D q) (hE : ∀ D', D <+ D' → End L D' → Cut L D' (End · D') G)
    (hR : ∀ c w D', D <+ D' → Rec L c w D' → Cut L D' (Rec · c w D') G) : Cut L (D ++ [q]) (fun L' ↦ LaunchOn namedLeg (fun _ ↦ False) off (End L') L' (Rec L') c s D q) G := by
  obtain ⟨t, yp, p, n, h1, j, -, h⟩ := h
  obtain ⟨c', h2, h3, f, -, h⟩ := h.resolve_left id
  rcases h.resolve_left id with ⟨h4, h5, h6, h⟩ | ⟨h4, z, -, h⟩
  · exact (hE _ (one.trans (one.trans one)) h).step (one.trans one) fun _ hL h ↦ ⟨t, yp, p, n, h1, j, one.trans hL, .inr ⟨c', h2, h3, f, hL, .inr (.inl ⟨h4, h5, h6, h⟩)⟩⟩
  · obtain ⟨w, h5, h6, h7, h⟩ := h.resolve_left id
    exact (hR _ _ _ (one.trans (one.trans (one.trans one))) h).step (one.trans (one.trans one)) fun _ hL h ↦
      ⟨t, yp, p, n, h1, j, (one.trans one).trans hL, .inr ⟨c', h2, h3, f, one.trans hL, .inr (.inr ⟨h4, z, hL, .inr ⟨w, h5, h6, h7, h⟩⟩)⟩⟩

private theorem walks_cut {Over Fin : List MachineState → List MachineState → MachineState → Prop} {pc mk r k : Nat} (h : WalksOn (namedLeg L (fun _ ↦ False)) c pc mk (Over L) (Fin L) r k s D)
    (hO : ∀ D' q, D <+ D' → Over L D' q → Cut L (D' ++ [q]) (Over · D' q) G) (hF : ∀ D' q, D <+ D' → Fin L D' q → Cut L (D' ++ [q]) (Fin · D' q) G) :
    Cut L D (fun L' ↦ WalksOn (namedLeg L' (fun _ ↦ False)) c pc mk (Over L') (Fin L') r k s D) G := by
  induction r generalizing k s D with
  | zero =>
    obtain ⟨q, -, h | h⟩ := h
    · exact (hO D q (.refl _) h).step one fun _ hL h ↦ ⟨q, hL, .inl h⟩
    · exact (hF D q (.refl _) h).step one fun _ hL h ↦ ⟨q, hL, .inr h⟩
  | succ r ih =>
    obtain ⟨q, -, h | ⟨x', h1, h2, h⟩⟩ := h
    · exact (hO D q (.refl _) h).step one fun _ hL h ↦ ⟨q, hL, .inl h⟩
    · exact (ih h (fun D' q hD ↦ hO D' q (one.trans hD)) fun D' q hD ↦ hF D' q (one.trans hD)).step one fun _ hL h ↦ ⟨q, hL, .inr ⟨x', h1, h2, h⟩⟩

/-- The passes. -/
theorem passesOn_cut : ∀ {k : Nat} {c : SegRun.Top.Ctx} {s : WalkState GPow} {D : List MachineState}, PassesOn namedLeg true (fun _ ↦ False) off (End L) L k c s D →
    (∀ D', D <+ D' → End L D' → Cut L D' (End · D') G) → Cut L D (fun L' ↦ PassesOn namedLeg true (fun _ ↦ False) off (End L') L' k c s D) G
  | 0, _, _, _, h, _ => h.elim
  | k + 1, c, s, D, h, hE => by
    obtain ⟨v, -, h1, q, -, h⟩ := h
    have hR : ∀ {A : List MachineState}, D <+ A → ∀ c w D', A <+ D' → PassesOn namedLeg true (fun _ ↦ False) off (End L) L k c w D' → Cut L D' (fun L' ↦ PassesOn namedLeg true (fun _ ↦ False) off (End L') L' k c w D') G :=
      fun hA c w D' hD h ↦ passesOn_cut h fun D2 h2 ↦ hE D2 ((hA.trans hD).trans h2)
    rcases h with h | ⟨y, mk, h2, h3, h4, h⟩
    · exact (over_cut (Rec := fun L' ↦ PassesOn namedLeg true (fun _ ↦ False) off (End L') L' k) h (fun D' hD ↦ hE D' (one.trans hD)) (hR one)).step (one.trans one) fun _ hL h ↦ ⟨v, one.trans hL, h1, q, hL, .inl h⟩
    · exact (walks_cut (Over := fun L' ↦ OverOn (fun _ ↦ False) (End L') (PassesOn namedLeg true (fun _ ↦ False) off (End L') L' k) c s)
        (Fin := fun L' ↦ LaunchOn namedLeg (fun _ ↦ False) off (End L') L' (PassesOn namedLeg true (fun _ ↦ False) off (End L') L' k) c s) h
        (fun D' q hD h ↦ over_cut (Rec := fun L' ↦ PassesOn namedLeg true (fun _ ↦ False) off (End L') L' k) h (fun D2 h2 ↦ hE D2 (((one.trans one).trans hD).trans h2)) (hR ((one.trans one).trans hD)))
        fun D' q hD h ↦ launch_cut (Rec := fun L' ↦ PassesOn namedLeg true (fun _ ↦ False) off (End L') L' k) h (fun D2 h2 ↦ hE D2 (((one.trans one).trans hD).trans h2)) (hR ((one.trans one).trans hD))).step (one.trans one)
          fun _ hL h ↦ ⟨v, one.trans hL, h1, q, hL, .inr ⟨y, mk, h2, h3, h4, h⟩⟩

end

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {H : BitVec 64 → Prop} {tb : BitVec 64} {off cd S k ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}
  {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {D D0 L : List MachineState} {Ep : MachineState → Prop}

/-- More states. -/
theorem CommitReadyOn.grow [CallShape] {L' : List MachineState} {f : MachineState} (h : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f) (hL : L <+ L') : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L' f := by
  obtain ⟨P, C, mx, σ1, M, hold, a, m1, w, e, hp, h⟩ := h
  exact ⟨P, C, mx, σ1, M, hold, a, m1, w, e, hp.trans hL, h⟩

/-- **From `prove_execution`'s entry**: the steps end at `f`, and `CommitReadyOn` holds there. -/
theorem EntryWhole.cut [CallShape] (h : EntryWhole Ep False H Block PagesOf b tb off cd Hm x Rp program y es bl0 σ0 m0 L D) (hD : D0 <+ D) (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hser : SerialRun x program m1 y es) :
    Cut L D (fun L' ↦ EntryWhole Ep False H Block PagesOf b tb off cd Hm x Rp program y es bl0 σ0 m0 L' D) (CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D0) := by
  obtain ⟨⟨mx, _⟩, -, rfl, C, P, hP, hC, e1, σ1, ebl, kbl, T, pool, wp, sc, h⟩ := h
  rcases h with ⟨_, -, h | ⟨-, _, -, h⟩⟩ | ⟨d, m2, σ, M, a, -, h69, hE, w, j, -, h1, h2, h3, h4, h⟩
  · exact h.1.elim
  · exact h.1.elim
  -- the end, after the fills
  have hend : ∀ C', D ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨d, Host.addrOf (cd + 69)⟩] ++ [⟨m2, Host.addrOf (cd + 118)⟩] ++ [w] ++ [j] <+ C' → EndWhole b H (execStack b + 8) cd σ M tb off x (reg mx .r8) (bl0 ++ gPowBlocks m2.dmem) a m2 w L C' →
      Cut L C' (EndWhole b H (execStack b + 8) cd σ M tb off x (reg mx .r8) (bl0 ++ gPowBlocks m2.dmem) a m2 w · C') (CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D0) := by
    rintro C' hC' ⟨e, f, hf, h5, h6, h7, h8, h9⟩
    refine ⟨C' ++ [e] ++ [f], f, one.trans one, hf, ⟨_, rfl⟩, ⟨P, C, mx, σ, M, _, a, m2, w, e, ?_, hser.pages_cases hv made hP.1 hP.2, hC, e1, hE, h1, h2, h5, h6, h9⟩, fun L' hL ↦ ⟨e, f, hL, h5, h6, h7, h8, h9⟩⟩
    refine ((List.Sublist.trans ?_ hC').append_right _).append_right _
    exact ((((hD.append_right _).trans one).append_right _).append_right _).trans one
  rcases h with h | ⟨u, n, u1, u2, h⟩
  · exact (fillsTo_cut (End := EndWhole b H (execStack b + 8) cd σ M tb off x (reg mx .r8) (bl0 ++ gPowBlocks m2.dmem) a m2 w) h hend).step (one.trans (one.trans (one.trans (one.trans one)))) fun L' hL h ↦ ⟨_, (one.trans (one.trans (one.trans one))).trans hL, rfl, C, P, hP, hC, e1, σ1, ebl, kbl, T, pool, wp, sc,
      .inr ⟨d, m2, σ, M, a, (one.trans one).trans hL, h69, hE, w, j, hL, h1, h2, h3, h4, .inl h⟩⟩
  · exact (fillsTo_cut (End := EndWhole b H (execStack b + 8) cd σ M tb off x (reg mx .r8) (bl0 ++ gPowBlocks m2.dmem) a m2 w) h hend).step (one.trans (one.trans (one.trans (one.trans one)))) fun L' hL h ↦ ⟨_, (one.trans (one.trans (one.trans one))).trans hL, rfl, C, P, hP, hC, e1, σ1, ebl, kbl, T, pool, wp, sc,
      .inr ⟨d, m2, σ, M, a, (one.trans one).trans hL, h69, hE, w, j, hL, h1, h2, h3, h4, .inr ⟨u, n, u1, u2, h⟩⟩⟩

/-- **From the first call of `execute_once`.** -/
theorem ReturnedWhole.cut [CallShape] (h : ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) (hD : D0 <+ D) (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hser : SerialRun x program m1 y es) :
    Cut L D (fun L' ↦ ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L' D) (CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D0) := by
  obtain ⟨r, -, h1, h2, h3, ⟨h4, h⟩ | ⟨h4, m2, σ1, H1, w, e, r2, -, a1, a2, a3, a4, a5, a6, a7, a8, h⟩⟩ := h
  · exact (h.cut (hD.trans one) hv made hser).step one fun _ hL h ↦ ⟨r, hL, h1, h2, h3, .inl ⟨h4, h⟩⟩
  · exact (h.cut (hD.trans (one.trans (one.trans (one.trans (one.trans one))))) hv made hser).step (one.trans (one.trans (one.trans (one.trans one)))) fun _ hL h ↦
      ⟨r, (one.trans (one.trans (one.trans one))).trans hL, h1, h2, h3, .inr ⟨h4, m2, σ1, H1, w, e, r2, hL, a1, a2, a3, a4, a5, a6, a7, a8, h⟩⟩

/-- **All steps from `segments::run`'s call on**: they end at a state `f`, and hold on each list that has the part up to `f`. -/
theorem steps_cut [CallShape] {c : SegRun.Top.Ctx} (steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c D)
    (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) :
    Cut L D (fun L' ↦ HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L') L' c D)
      (CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D) := by
  obtain ⟨h, -, h1, n, h2⟩ := steps
  exact (passesOn_cut (End := ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m) h2 fun _ hD h ↦ h.cut (one.trans hD) hv made hser).step one fun _ hL h2 ↦ ⟨h, hL, h1, n, h2⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.EntryWhole.cut
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.steps_cut
