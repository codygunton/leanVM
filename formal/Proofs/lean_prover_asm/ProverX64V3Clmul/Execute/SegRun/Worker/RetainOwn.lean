module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainKit

/-!
# The segment worker (x86-64): the `retain` loops' exit

`rt_own`: a loop leaf after the last full bucket (`bucketA`, `mirA`, `bucketB`, `mirB`) calls
`Prediction::own`: `own_call` with the own cells after every full bucket (`F1_eq`) and the table
after every full bucket (`retainTo_full`), to `postOwn` (node 25, a later phase) or a stop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdrAt Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen)
open ProverX64V3Clmul.Execute.SegRun

public section

/-! ## The call leaves' writes (`ok_ownLeaves`) -/

theorem wr_bAS0 : writesWithin wBucketA.S0 lim0 = true := by
  have h := ok_ownLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1

theorem wr_mAS0 : writesWithin wMirA.S0 (lim0 ++ [(16, 0, 1)]) = true := by
  have h := ok_ownLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.2

theorem wr_bBS0 : writesWithin wBucketB.S0 lim0 = true := by
  have h := ok_ownLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem wr_mBS0 : writesWithin wMirB.S0 (lim0 ++ [(16, 0, 1)]) = true := by
  have h := ok_ownLeaves.1; simp only [Bool.and_eq_true] at h; exact h.2

theorem mem_mAS0 : wMirA.S0.mem.filter (·.r == 16) = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] := ok_ownLeaves.2.1

theorem mem_mBS0 : wMirB.S0.mem.filter (·.r == 16) = [⟨16, 0, 1, .un .trunc .W8 (.var 92)⟩] := ok_ownLeaves.2.2

variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **The loops' exit**: a leaf of a loop cut `A` (node `j`, `11 ≤ j ≤ 24`) at `Prediction::own`'s
call, every full bucket of `t0` visited: after the leaf (`st1`) the segment's facts with the own
cells `F1`, the table's body `retainTo t0 (all)` with its own control bytes; the call's ghosts
`gr`, `it` its `growth_left` and `items`. Then the return, a stop, or `postOwn` with a lower
measure. -/
theorem rt_own (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hS : ownFrame ≤ c.S)
    (hown : OwnE (A := ProverAsm.Model.Segments.Arg) ρ c.rt (c.S - ownFrame)) {A : Cut2}
    {j : Nat} (hj : 11 ≤ j ∧ j ≤ 24) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st)
    (hrs : A.rs.take 16 = entryRs ++ envRs ++ [(32, 24)]) (hlab : A.labels = gotLs)
    (hdir : A.dirty = lim0) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segmentsNtB2_10Prediction3own" 285))
    (hok : callEdge A postOwn S [] ownRes ownLim = true) {gr it : Sym}
    (hσ : σCall postOwn S [] ownRes = σOwn gr it) (hargs : ownArgs S = true)
    {cc : Nat} {cb sb : List Region} {t0 : RawTable Nat Cell}
    (hseg : InSeg c g cc (sb ++ cb) (c.F1 cc t0) st1.data) (hpg : PredG c g) (hsp : SpillG c g)
    (hcurs : Curs c g cc cb st1.data.dmem) (hs : SeedsG g t0 sb)
    (hrep : t0.Rep foldHash (c.args0 cc)) {cf : Nat → UInt8}
    (hbody : BodyAt st1.data.dmem (g 61) (retainTo t0 t0.fullList.length) cf)
    (hcf : ∀ i < ctrlLen t0.mask, cf i = (retainTo t0 t0.fullList.length).ctrl i)
    (hgr : gr.eval (A.envAt k g st.data) =
      BitVec.ofNat 64 (retainTo t0 t0.fullList.length).growth)
    (hit : it.eval (A.envAt k g st.data) =
      BitVec.ofNat 64 (retainTo t0 t0.fullList.length).items)
    (hpages : VecHdrAt st.data.dmem c.E.pv c.hp c.n)
    (hwin : ∀ r b n, 16 ≤ r → (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∃ q ∈ sb ++ cb, ∀ i < n, InRange q.1 q.2 (b + BitVec.ofNat 64 i))
    (hwinL : ∀ a, InLim (A.envAt k g st.data) (limOf A) a →
      InLim (A.envAt k g st.data) lim0 a ∨ c.fr.Heapish a) :
    Eventually ρ.tr (fun st' ↦ Q ρ c st' ∨ ∃ j' g',
      At2 k c.m0 frameSize c.Out (heap c j') (node j') (fact c j') g' st' ∧
        μ c j' g' st'.data < μ c j g st.data) st1 := by
  obtain ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩ := hseg
  rw [F1_eq he hrep] at hmid
  have hmv : (retainTo t0 t0.fullList.length).mask = t0.mask :=
    (retainTo_rep hrep t0.fullList.length).2.2.2
  rw [retainTo_full] at hbody hcf hgr hit hmv
  have hbody' : BodyAt st1.data.dmem (g 61) (t0.retain keepSeed) (t0.retain keepSeed).ctrl :=
    hbody.congr fun i hi ↦ hcf i (hmv ▸ hi)
  refine (own_call he hρ hS hown hA hrs hlab hdir hm hpc hok hσ hargs hlo hhi hg hdf hmid hpg hsp
    hcurs hs hrep hbody' hgr hit hpages hwin hwinL).monoR fun st2 h ↦ ?_
  rcases h with ⟨g', hB, h26⟩ | h
  · refine .inr ⟨25, g', hB, μ_lt (by omega) (by simp only [finIdx]; omega) (by decide) (by decide) ?_ h26⟩
    have h25 : phOf 25 = ph 25 := by simp [phOf]
    have hjph : phOf j = ph 11 ∨ phOf j = ph 19 := by
      unfold phOf
      split
      · exact .inl rfl
      · split
        · exact .inr rfl
        · omega
    rcases hjph with h | h <;> rw [h, h25] <;>
      exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  · exact .inl (.inr h)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
