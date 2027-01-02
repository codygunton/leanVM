module

public import ProverAsm.Whir.Open.Calls.DispChunks
public import ProverX64V3Clmul.Whir.BasisTerms.Contract
public import ProverAsm.Contract.Whir.RecEntry
public import ProverAsm.Model.RingSwitch.EqSplit
import ProverX64V3Clmul.Whir.BasisTerms.Run
import ProverX64V3Clmul.Whir.BasisTerms.Lift
import ProverAsm.Model.Whir.StackOpen.Weight
import ProverAsm.Model.Whir.StackOpen.Build
import ProverAsm.Heavy

/-!
# `Terms::lift`'s job without the GOT slot of `memset` in its data (x86-64)

`basisQ`: `basisTermsJob` without that slot, which the dispatch gives to each claim by itself. `basisQ_run`: its contract. `basisQ_ok`. `lift_shape2`: the sizes of its data, from the opening's basis (`RecShape`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.BasisTerms
open ProverAsm.Contract.Whir (RecArgs RecShape)
open ProverAsm.Model.RingSwitch (splitNLo)
open ProverAsm.Whir.Open (GotRun run_wider)

@[expose] public section

/-- **The words that the closure reads**, but the slot. -/
def objsQ (A : BasisTermsAt) (D : Dat) : List (BitVec 64 × List Nat) :=
  [(A.cl, [A.u.toNat]), (A.u, [A.tp.toNat, A.gsv.toNat, A.npp.toNat, A.rv.toNat, A.blp.toNat]), (A.tp + BitVec.ofNat 64 56, [A.pp.toNat, D.tabs.length]),
    (A.gsv + BitVec.ofNat 64 8, [A.gb.toNat, D.gs.length]), (A.npp, [D.tabs.length]), (A.rv + BitVec.ofNat 64 8, [A.rb.toNat, D.rings.length]), (A.blp, [1024])] ++
  (List.range D.tabs.length).map (fun i ↦ (A.pp + BitVec.ofNat 64 (120 * i + 56), [(A.tb i).toNat, 128])) ++
  (List.range D.rings.length).flatMap fun i ↦ ringObjs A (D.rings.getD i default) i

/-- **The job**, its buffer off the slot of `memset`. -/
def basisQ [Kraken.Labels] (A : BasisTermsAt) (D : Dat) (nB : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := 1024
  n := 1024 * nB
  Rd p := (∃ o ∈ objsQ A D, InRange o.1 (8 * o.2.length) p) ∨ ∃ b ∈ blks A D, InRange b.1 b.2.length p
  Src d := (∀ o ∈ objsQ A D, NoWrap o.1 (8 * o.2.length) ∧ ∀ i < o.2.length, WordAt d (o.1 + BitVec.ofNat 64 (8 * i)) 8 (o.2.getD i 0)) ∧
    (∀ b ∈ blks A D, NoWrap b.1 b.2.length ∧ BytesAt d b.1 b.2) ∧ (addrOf ".LCPI668_0").toNat % 32 = 0 ∧ (∀ i < D.tabs.length, (A.tb i).toNat % 32 = 0) ∧ Shape D nB ∧
    ∀ q, InRange A.base (24 * (1024 * nB)) q → ¬ InRange (gotAddr "memset") 8 q
  new _ j i := (D.elemAt j).toBytes.getD i 0

end

public section

theorem objs_split [Kraken.Labels] {A : BasisTermsAt} {D : Dat} {o : BitVec 64 × List Nat} (h : o ∈ objs A D) : o ∈ objsQ A D ∨ o = (gotAddr "memset", [(Kraken.label! "memset").toBitVec.toNat]) := by
  unfold objs at h
  unfold objsQ
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with (h | h) | h
  · rcases h with h | h | h | h | h | h | h | h
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr (.inl h))))
    · exact .inl (.inl (.inl (.inr (.inr (.inl h)))))
    · exact .inl (.inl (.inl (.inr (.inr (.inr (.inl h))))))
    · exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
    · exact .inr h
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)

theorem basisQ_ok [Kraken.Labels] (A : BasisTermsAt) (D : Dat) (nB : Nat) : (basisQ A D nB).Ok where
  size := show 0 < 24 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun o ho ↦ ⟨(h1 o ho).1, fun i hi ↦ ?_⟩, fun b hb ↦ ⟨(h2 b hb).1, ?_⟩, h3⟩
    · exact word_agree (fun p hp ↦ hr p (.inl ⟨o, ho, hp⟩)) (h1 o ho).1 _ (by omega) ((h1 o ho).2 i hi)
    · have hN := (h2 b hb).1
      refine fun i hi ↦ ?_
      unfold NoWrap at hN
      rw [hr _ (.inr ⟨b, hb, by rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact hi⟩)]
      exact (h2 b hb).2 i hi

theorem basisQ_reads [Kraken.Labels] {A : BasisTermsAt} {D : Dat} {nB : Nat} {q : BitVec 64} (h : (basisTermsJob A D nB).Reads q) : (basisQ A D nB).Reads q ∨ InRange (gotAddr "memset") 8 q := by
  rcases h with h | ⟨o, ho, h⟩ | h
  · exact .inl (.inl h)
  · rcases objs_split ho with ho | rfl
    · exact .inl (.inr (.inl ⟨o, ho, h⟩))
    · exact .inr h
  · exact .inl (.inr (.inr h))

/-- **The contract**, by `basisTermsRun`. -/
theorem basisQ_run [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Whir.BasisTermsClosure02.code k) {rt : Runtime} {S T : Nat} {vt cell : BitVec 64} {A : BasisTermsAt} {D : Dat} {nB : Nat}
    {Stp : MachineState → Prop} (hS : frame + rt.budget ≤ S) : GotRun (basisQ A D nB) rt S T vt cell (Kraken.label! basisTermsLabel) Stp := by
  intro c hc m ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ hg
  obtain ⟨g1, g2⟩ := hg.1 "memset" (by simp [runtimeSyms])
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := p8.src
  have got : ∀ {q}, InRange (gotAddr "memset") 8 q → CallGot q := fun h ↦ ⟨"memset", by simp, h⟩
  have hi : (basisTermsJob A D nB).ChunkInv m.dmem :=
    ⟨p8.data, p8.cl, p8.view, p8.base, p8.widthAt, p8.len, p8.width, p8.noWrap, p8.mapped, p8.fits, fun p ho hr ↦ (basisQ_reads hr).elim (p8.apart p ho) (s6 p ho),
      ⟨fun o ho ↦ by
        rcases objs_split ho with ho | rfl
        · exact s1 o ho
        · refine ⟨g2, fun i hi ↦ ?_⟩
          have hi : i < 1 := hi
          obtain rfl : i = 0 := by omega
          show WordAt m.dmem (gotAddr "memset" + 0#64) 8 _
          rw [BitVec.add_zero]
          exact g1, s2, s3, s4, s5⟩⟩
  refine run_wider (fun q hq ↦ ?_) (basisTermsRun k hp rt S T vt cell A D nB Stp hS c hc m ⟨p1, p2, p3, p4, p5, fun p hs hb ↦ ?_, p7, hi, p9, p10⟩ hg)
  · exact hq.imp_left fun h ↦ (basisQ_reads h).imp_right got
  · refine hb.elim (fun h ↦ (basisQ_reads h).elim (fun h ↦ p6 p hs (.inl h)) fun h ↦ ?_) fun h ↦ p6 p hs (.inr h)
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
    exact hg.2 _ hs "memset" (by simp [runtimeSyms]) i hi (by unfold InRange; simp)

/-! ## The sizes -/

open ProverAsm.Model.Whir.StackOpen in
/-- **The rings of the opening's basis.** -/
theorem initialBasis_rings (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim) (lambdas : List E) (offset : Nat) (weights : List RingWeight) (hlv : laneVars ≤ logN) (hlam : lambdas.length = claims.length) :
    (initialBasis stack logN laneVars claims lambdas offset weights).terms.rings =
      (List.range weights.length).map fun i ↦ ringOf logN laneVars (min laneVars lowVarsMax) claims.length offset (weights.getD i default) i := by
  simp only [initialBasis]
  have hlow : min laneVars lowVarsMax ≤ laneVars := Nat.min_le_left _ _
  have hC := claimsLoop logN laneVars (min laneVars lowVarsMax) (List.zip claims lambdas) hlow hlv
  have hflen : (List.zip claims lambdas).length = claims.length := by simp [hlam]
  rw [hflen] at hC
  exact (ringsLoop logN laneVars (min laneVars lowVarsMax) claims.length offset _ weights hlow hlv hC.lanes_size).rings_eq

/-- **The sizes of the job's data**, for a row `y` with an element for each term. -/
theorem lift_shape2 {a : RecArgs} (h : RecShape a) {y : Array E} (hy : y.size = a.B.terms.nTerms) (h10 : 10 ≤ a.μ - 6) : Shape (datOf a.B.terms y splitNLo) a.B.terms.nBlocks := by
  obtain ⟨ht, layout, point, rest, ⟨lambdas, weights, hB, hlam, hw, hwp⟩, hp, hal⟩ := h
  have hlam' : lambdas.length = (rest.map (ProverAsm.Model.Whir.StackOpen.toPoint a.μ)).length := by rw [hlam, List.length_map]
  obtain ⟨s1, s2, -⟩ := ProverAsm.Model.Whir.StackOpen.initialBasis_shape a.stack.toArray a.μ (a.μ - 6) (rest.map (ProverAsm.Model.Whir.StackOpen.toPoint a.μ)) lambdas (ProverAsm.Model.Whir.StackOpen.ringOffset a.μ layout) weights (Nat.sub_le _ _) hlam'
  have s4 := initialBasis_rings a.stack.toArray a.μ (a.μ - 6) (rest.map (ProverAsm.Model.Whir.StackOpen.toPoint a.μ)) lambdas (ProverAsm.Model.Whir.StackOpen.ringOffset a.μ layout) weights (Nat.sub_le _ _) hlam'
  rw [← hB] at s1 s2 s4
  obtain ⟨r, hr, -⟩ := ht.ring
  have hl : weights.length = 1 := by
    have := congrArg List.length s4
    rw [hr, List.length_map, List.length_range] at this
    exact this.symm
  have hm : min (a.μ - 6) ProverAsm.Model.Whir.StackOpen.lowVarsMax = a.B.terms.lowVars := by rw [ht.low]; exact Nat.min_eq_right h10
  rw [hm, ← s1] at s4
  refine datOf_shape ht.low (by rw [s1]; exact h10) (fun p hp ↦ (ht.pat p hp).1) s4 (fun w hw ↦ by rw [hwp w hw]; exact hp) (fun w hw ↦ by rw [hwp w hw]; exact hal) (by rw [hy, s2]) (by rw [hl]; decide)

#guard_axioms basisQ_ok
#guard_axioms basisQ_run
#guard_axioms lift_shape2

end

end ProverAsm.Whir.Rec.Zero
