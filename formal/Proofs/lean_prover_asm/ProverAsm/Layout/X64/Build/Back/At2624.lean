module

public import ProverAsm.Layout.X64.Build.Back.EndRun

/-!
# The build at 2624, before the execution's move (x86-64)

At 2624 the `Witness` is complete at `1824(%rsp)`, and the steps' buffer, the windows' and `g_powers`' are back. The
execution's
296 bytes are still the caller's, and its pages, their `Vec`'s buffer and the unconstrained reads' buffer are still
live. From
there the code copies the 296 bytes to `480(%rsp)` and gives these blocks back.

- `At2624`: these facts, relative to the build's start.
- `at_2624`: they hold at the cut of the walk.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

public section

variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {cd : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The state at 2624**, from the build's start `m0`. `Q`: the committed stack's length and buffer. -/
@[expose] def At2624 (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (m0 m : MachineData) : Prop :=
  rspOf m = rspOf m0 ∧ m.df = false ∧ frameWord m 192 = (proveBuildLoc.exec m0).toNat ∧
    -- the execution's 296 bytes are not moved yet
    (∀ i < 296, m.dmem.get? (proveBuildLoc.exec m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (proveBuildLoc.exec m0 + BitVec.ofNat 64 i)) ∧
    StackWords Q m ∧
    -- the runtime, and what is back of the caller's blocks (`fr`)
    ∃ fr l σ, (fr ++ remL a).Perm a.taken ∧ RtPre rt S σ m ∧
      PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ m ∧
      -- the blocks still to give back: live, no worker's line, their bytes as at the start
      ∀ b ∈ remL a, b ∈ σ.live ∧ (∀ i < T, b ≠ lineBlock (l i)) ∧
        ∀ q, InRange b.1 b.2 q → m.dmem.get? q = m0.dmem.get? q

/-- A word of the frame at 2624. -/
theorem word_2624 {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT cd m0 c2624 P g st) {o : Nat} {v : Sym}
    (ho : 8 ≤ o)
    (hw : (⟨0, o, 8, v⟩ : Write) ∈ c2624.words) : frameWord st.data (o - 8) = (v.eval
        (c2624.envAt cd g st.data)).toNat := by
  have := D1.word_at hA hw (ProverAsm.Commit.X64.Keep.base0 hA rfl st.data) rfl
  rw [Fragment.fragBase_add m0 ho] at this
  unfold frameWord
  rw [D2.rsp_cut hA rfl (by decide +kernel)]
  exact this.2

/-- **The cut's facts are `At2624`.** -/
theorem at_2624 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ []) g st) :
    At2624 Q rt S σ0 T pool wp cell tb sc a m0 st.data := by
  have hrsp : rspOf st.data = rspOf m0 := D2.rsp_cut hA rfl (by decide +kernel)
  obtain ⟨fr, l, σ, hp, HE⟩ := id hA.p
  obtain ⟨f1, f2, -⟩ := rem_facts h hp
  have hQ := HE.sbuf
  subst hQ
  have he : frameWord st.data 192 = (proveBuildLoc.exec m0).toNat := by
    rw [word_2624 hA (o := 200) (v := .ptr 1 0) (by decide) (by decide +kernel)]
    exact congrArg _ ((BitVec.add_zero _).trans HE.base.2.1)
  refine ⟨hrsp, HE.base.1, he, fun i hi ↦ exec_same h hS8 f1 HE.past hi,
    ⟨word_2624 hA (o := 1832) (v := .var 94) (by decide) (by decide +kernel),
      word_2624 hA (o := 1840) (v := .var 95) (by decide) (by decide +kernel),
      word_2624 hA (o := 1848) (v := .var 94) (by decide) (by decide +kernel),
      word_2624 hA (o := 1856) (v := .lit 36) (by decide) (by decide +kernel),
      word_2624 hA (o := 1880) (v := .lit 27) (by decide) (by decide +kernel)⟩,
    fr, l, σ, hp, ?_, HE.past, fun b hb ↦ ?_⟩
  · have hst := h.rtPre.1
    have on : ∀ {q}, scratchRet st.data S q → scratchRet m0 S q := fun hq ↦
        by unfold scratchRet at hq ⊢; rwa [hrsp] at hq
    have firm : ∀ {q}, scratchRet st.data S q → ¬ LooseF σ0 T sc fr m0 q := fun hq hx ↦
      (stack_firm h (on hq)).2 (loose_mono HE.past.sub hx)
    exact ⟨stackOk_of (by rw [hrsp]; exact hst.1) (by rw [hrsp]; exact hst.2.1) fun q hq ↦ HE.past.kept q (firm hq)
        (stack_firm h (on hq)).1, HE.past.rt.1.1, HE.past.rt.1.2.1, fun q hq ho ↦ firm hq (HE.past.own q ho),
            HE.past.rt.1.2.2,
      fun x hx i hi hq ↦ h.rtPre.2.2.2.2.2 x hx i hi (on hq)⟩
  · obtain ⟨g1, g2⟩ := f2 _ hb
    obtain ⟨r1, r2⟩ := rem_live h hp HE.past hb
    exact ⟨r1, r2, fun q hq ↦ arg_same h hS8 HE.past (List.mem_append_left _ (List.mem_append_right _ g1)) hq
      (BarFix.mapped (h.rtPre.2.2.1.2.2 _ (taken_live h g1)).1 hq) (g2 _ hq)
      (S3.taken_byte h hS8 ⟨_, g1, hq⟩).2.2.2.1⟩

end

#guard_axioms at_2624

end ProverAsm.Layout.X64.Build.Back
