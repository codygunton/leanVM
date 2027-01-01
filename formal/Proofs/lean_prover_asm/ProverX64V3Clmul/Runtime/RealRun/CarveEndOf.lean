module

public import ProverX64V3Clmul.Runtime.RealRun.CarveEnd
public import ProverX64V3Clmul.Runtime.RealRun.BuildPreOf
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaimOf
public import ProverAsm.Layout.X64.Build.S2BPlace
public import ProverAsm.Layout.X64.Build.PoolStart
import ProverAsm.Heavy

/-!
# The checks at 1038 give `XEnd`

- `newBlocks_of`: `newBlocksB` gives `Blks`. `winsAt_of`: `winsAtB` gives `WinsAt`.
- **`xEnd_of`**: `endParts` gives `XEnd` for `Stop.σP` at the two stops and the ghosts `endGhost`.
- `rtAt_end`, `lanesHeld_of`, `rowsSize_of`, `keccakWindow_of`: the other premises of C9.01, for the arguments of `buildPre_of`.

This module is not in the program `realrun`: its imports are proofs.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Model.Layout (LayoutRs)
open ProverAsm.Model.Witness.Columns (Win carve placedOrder)
open LeanVM.Protocol.Verifier (opKeccak)

public section

section
variable [Kraken.Labels] {R : Rec} {s0 s : Stop}

/-- A byte of a region that was the runtime's or no data memory, off the live blocks and the threads' variables. -/
theorem freshByte_of {b : BitVec 64 × Nat} {q : BitVec 64} (hf : fits s0.dataRegions = true) (h1 : runtimeOrFreshB R s0 b = true)
    (h2 : regionsApartB [b] (s0.liveBV.getD [] ++ s0.tlsRanges) = true) (hq : InRange b.1 b.2 q) : (s0.σP R).own q ∨ (s0.data.dmem.get? q).isNone := by
  by_cases hm : (s0.data.dmem.get? q).isSome
  · have h := regionsApart_of h2 q ⟨_, List.mem_singleton_self _, hq⟩
    rw [inRegions_append, not_or] at h
    exact .inl ⟨⟨runtime_of hf h1 hq hm, h.1⟩, h.2⟩
  · exact .inr (by rw [← Option.not_isSome, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hm)

omit [Kraken.Labels] in
theorem blockApart_of {x y : BitVec 64 × Nat} (h : regionsApartB [x] [y] = true) : BlockApart x y := fun q h1 h2 ↦
  regionsApart_of h q ⟨_, List.mem_singleton_self _, h1⟩ ⟨_, List.mem_singleton_self _, h2⟩

theorem newBlocks_of {gb : BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} (h : newBlocksB R s0 s gb bs = true) :
    Blks (s0.σP R) s0.data gb bs (s.σP R) s.data := by
  simp only [newBlocksB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hf, h⟩, hp⟩ := h
  refine ⟨fun b hb h0 ↦ ?_, hp.imp blockApart_of⟩
  have h := h b hb
  rw [Bool.or_eq_true, beq_iff_eq] at h
  have h := h.resolve_left (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨⟨h1, fun hn ↦ ?_, mappedAt_of h3, noWrap_of h4, fun i hi ↦ freshByte_of hf h5 h6 (inRange_off hi)⟩, h0⟩, blockApart_of h7, fun h9 ↦ h8.resolve_left (by omega)⟩
  exact Bool.false_ne_true (h2.symm.trans (List.contains_iff_mem.mpr hn))

omit [Kraken.Labels] in
theorem winsAt_of {wa q : BitVec 64} {wins : Array Win} (h : winsAtB s wa q wins = true) : WinsAt s.data.dmem wa (baQ q) wins := by
  simp only [winsAtB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun c hc ↦ ?_⟩
  have h := h.2 c (h.1 ▸ hc)
  rw [show wins.getD c Win.empty = wins[c] by simp [hc]] at h
  refine ⟨usizeAt_of h.1, fun hn ↦ ?_⟩
  have h := h.2
  rw [Bool.or_eq_true, beq_iff_eq] at h
  have h := usizeAt_of (h.resolve_left hn)
  have e : (baQ q).at wins[c].buf = match wins[c].buf with | .stack => q | _ => 0 := by cases wins[c].buf <;> rfl
  rw [e]
  exact h

/-- **The parts give `XEnd`**, for any arguments with the layout `L`. -/
theorem xEnd_of {L : LayoutRs} {a : BuildArgs} (ha : a.layout = L) (h : (endParts R s0 s L).all (·.2 ()) = true) :
    XEnd (s0.σP R) s0.data a (endGhost s) (s.σP R) s.data := by
  subst ha
  simp only [endParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩, h10, h11, h12⟩ := h
  have hb : Blks (s0.σP R) s0.data (gbOf (endGhost s)) (LU a (endGhost s) 27 ++ [(endGhost s 173, 3360)]) (s.σP R) s.data := newBlocks_of h10
  refine ⟨⟨⟨⟨h1, h2, h3⟩, fun h0 ↦ h4.resolve_left (fun hn ↦ hn h0)⟩, ⟨h5, h6, h7, h8, h9⟩, hb.sub (List.sublist_append_left _ _)⟩, rfl, hb, h11, ?_⟩
  split at h12
  · cases h12
  · rename_i wins placed hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h12
    exact ⟨wins, placed, hc, h12.1.1, h12.1.2, winsAt_of h12.2⟩

/-- `RtAt`, from `RtPre`'s check with any stack. -/
theorem rtAt_end {S : Nat} {rt : Runtime} (h : rtPreB R s S = true) (hinv : rt.Inv (s.σP R) s.data.dmem) : RtAt rt (s.σP R) s.data.dmem :=
  have h := rtPreP_of h hinv
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩

end

/-- The arguments of `buildPre_of`. -/
theorem lanesHeld_of {s : Stop} {L : LayoutRs} {I : BitVec 64 → Prop} (h : decide (vecPtr s (s.reg .rbx) ≠ 0) = true) : (buildArgsOf s L I).LanesHeld := by
  show vecPtr s (s.reg .rbx) ≠ 0
  exact of_decide_eq_true h

theorem rowsSize_of {s : Stop} {L : LayoutRs} {I : BitVec 64 → Prop} (h : decide (usizeOf s (off (s.reg .rbx) 16) = usizeOf s (off (off s.execPtr 56) 184)) = true) :
    (buildArgsOf s L I).blocks.size = (buildArgsOf s L I).trace.keccak.size := by
  have h := of_decide_eq_true h
  simp only [buildArgsOf, blocksOf, traceOf, rowsOf, Array.size_ofFn, off_off]
  simpa only [off_off] using h

theorem keccakWindow_of {L : LayoutRs} {n : Nat} (h : keccakWindowB L n = true) :
    ∃ p, L.placements.getD LeanVM.Protocol.Verifier.qkeccak none = some p ∧ p.variableCount = (ProverAsm.Model.Orch.shape n).nLog + 6 := by
  unfold keccakWindowB at h
  cases hp : L.placements.getD LeanVM.Protocol.Verifier.qkeccak none with
  | none => rw [hp] at h; cases h
  | some p => rw [hp] at h; exact ⟨p, rfl, of_decide_eq_true h⟩

end

#guard_axioms xEnd_of
#guard_axioms rtAt_end
#guard_axioms lanesHeld_of
#guard_axioms rowsSize_of
#guard_axioms keccakWindow_of

end ProverX64V3Clmul.Runtime.RealRun
