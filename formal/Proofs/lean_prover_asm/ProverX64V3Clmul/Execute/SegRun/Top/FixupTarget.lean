import ProverX64V3Clmul.Pool.FinishCall.FirstPass
import ProverX64V3Clmul.Pool.FinishCall.AfterPasses
import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
import ProverX64V3Clmul.Execute.SegRun.Top.FixApart
import ProverAsm.Heavy

/-!
# C6.03: the memory fixups of `finish`

`FinishMemoryFixup`: the first pass of `segments::finish`, inlined in `segments::run` from directive 3625 to 3847. `fixups_at_frame`: the two premises on the
counts hold where `finish_frame` ends.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Execute ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.FinishCall (FinG)

/-- C6.03 (`segments.rs::finish`, first pass). Exact scoped body:
`ProverX64V3Clmul.Pool.FinishCall.FinG.first_pass` (`FirstPass.lean`). `FixPre`
names the real row-field addresses and cell deltas, not a map from cells to unique rows.
The dispatcher contract is needed on pooled paths; `PassEnd` includes `FixOut` and
keeps bytes outside the named writes, including untouched fields of aliasing rows.
The counts of one part are apart, as each row's field is listed once: a count that is listed twice gets both deltas.
The only other end is a failed allocation (`AllocAbort`). -/
def FinishMemoryFixup [Host] (F : FinG) (rt : Runtime) (k kt : Nat)
    (sb : BitVec 64 → Prop) (st : MachineState) : Prop :=
  Placed SegmentsRun.code k → Placed ExecuteRunClosure02.code kt →
  ClaimDrains rt F.Sd F.cell F.off →
  208 ≤ F.Sd → rt.budget ≤ F.Sd → F.FinPre rt → F.FixPre sb →
  st.pc = Host.addrOf (k + 3625) → reg st.data .rsp = F.R → st.data.df = false → st.data.dmem = F.d →
  (∀ i < F.L, (F.fx i).Pairwise fun f g ↦ Apart f.1 4 g.1 4) →
  (∀ i < F.L, ∀ f ∈ F.fx i, wordOf F.d f.1 4 + f.2 < 2 ^ 32) →
  Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨
    (out.pc = Host.addrOf (k + 3847) ∧ F.PassEnd rt out.data ∧
      ∀ i < F.L, ∀ f ∈ F.fx i, WordAt out.data.dmem f.1 4 (wordOf F.d f.1 4 + f.2))) st

section
variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {m : MachineData}

omit [Kraken.Labels] in
/-- Words that are apart, each below the last address, share no byte. -/
theorem words_disjoint {a b : BitVec 64} (h : Apart a 4 b 4) (ha : ∀ p, InRange a 4 p → p.toNat + 1 < 2 ^ 64)
    (hb : ∀ p, InRange b 4 p → p.toNat + 1 < 2 ^ 64) : ∀ p, InRange a 4 p → ¬ InRange b 4 p := fun p h1 h2 ↦ by
  have nw : ∀ {c : BitVec 64}, (∀ p, InRange c 4 p → p.toNat + 1 < 2 ^ 64) → c.toNat + 4 ≤ 2 ^ 64 := fun {c} hc ↦ by
    by_contra hn
    have := hc (BitVec.ofNat 64 (2 ^ 64 - 1)) (by unfold InRange; bv_omega)
    revert this
    decide
  have e1 := (inRange_iff (nw ha)).1 h1
  have e2 := (inRange_iff (nw hb)).1 h2
  unfold Apart at h
  omega

/-- **Each count at the pass's end**: the old one and its delta, where the part's counts are apart and do not wrap around. -/
theorem fix_word (hx : F.FixPre sb) (h : F.PassEnd rt m) {i : Nat} (hi : i < F.L) (ha : (F.fx i).Pairwise fun f g ↦ Apart f.1 4 g.1 4)
    {f : BitVec 64 × Nat} (hf : f ∈ F.fx i) (hlt : wordOf F.d f.1 4 + f.2 < 2 ^ 32) : WordAt m.dmem f.1 4 (wordOf F.d f.1 4 + f.2) := by
  obtain ⟨-, -, σ1, l1, hF, -⟩ := h
  have low : ∀ g ∈ F.fx i, ∀ p, InRange g.1 4 p → p.toNat + 1 < 2 ^ 64 := fun g hg p hp ↦ hx.low p (.inr ⟨i, hi, g, hg, hp⟩)
  have still : ∀ j < 4, F.Still (f.1 + BitVec.ofNat 64 j) := fun j hj ↦ hx.still _ (.inr ⟨i, hi, f, hf, inRange_ofLt hj⟩)
  have hw := WalkMem.rmws_word (ha.imp_of_mem fun {a b} h1 h2 hab ↦ words_disjoint hab (low a h1) (low b h2)) hf
    (d := F.d) ⟨fun j hj ↦ (still j hj).m, rfl⟩
  rw [Nat.mod_eq_of_lt hlt] at hw
  exact hw.of_agree fun j hj ↦ (hF.bytes _ (hF.not_fixG (still j hj)).1).1 i hi ⟨f, hf, inRange_ofLt hj⟩

end

theorem FinishMemoryFixup_holds [Host] (F : FinG) (rt : Runtime) (k kt : Nat) (sb : BitVec 64 → Prop) (st : MachineState) :
    FinishMemoryFixup F rt k kt sb st := fun hp hpT hd h208 hb hF hx hpc hr hdf hm ha hlt ↦
  (FinG.first_pass (Stp := AllocAbort) hp hpT hd h208 hb hF hx hpc hr hdf hm).mono fun _ h ↦ h.imp_right fun ⟨h1, h2⟩ ↦
    ⟨h1, h2, fun i hi f hf ↦ fix_word hx h2 hi (ha i hi) hf (hlt i hi f hf)⟩

/-- **The two premises on the counts hold at `finish`'s start** (`AtFin`, where `finish_frame` ends), for the values `F` of its memory: each part's counts are apart, and no
count with its delta reaches `2 ^ 32`. -/
theorem fixups_at_frame [Host] {c : SegRun.Top.Ctx} {s t yp : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {p : ProverAsm.Model.Segments.Prediction ProverAsm.Model.Segments.Arg} {n : Nat} {es : List ProverAsm.Model.Trace.Emit}
    {bl own : List ProverAsm.Statement.TranscriptTier.Region} {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {st : MachineState}
    (h : SegRun.Top.AtFin c s t yp p n es bl own σ tb st) {P : SegRun.Top.PoolPlace} {l : Nat → BitVec 64 × Nat}
    {obl : Nat → List ProverAsm.Statement.TranscriptTier.Region} {fx : Nat → List (BitVec 64 × Nat)} {z : SegRun.Top.StackParts} {sb : BitVec 64 → Prop}
    (hF : (SegRun.Top.finG c P σ l st.data.dmem obl fx z).FinPre c.rt) (hx : (SegRun.Top.finG c P σ l st.data.dmem obl fx z).FixPre sb) :
    let F := SegRun.Top.finG c P σ l st.data.dmem obl fx z
    (∀ i < F.L, (F.fx i).Pairwise fun f g ↦ Apart f.1 4 g.1 4) ∧ ∀ i < F.L, ∀ f ∈ F.fx i, wordOf F.d f.1 4 + f.2 < 2 ^ 32 :=
  have H := h.fix_apart rfl rfl hF.stack hx
  ⟨fun i hi ↦ (H i hi).1, fun i hi ↦ (H i hi).2⟩

#guard_axioms FinishMemoryFixup_holds
#guard_axioms fixups_at_frame

end Deployment.C6.Target
