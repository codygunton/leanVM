module

public import ProverAsm.Heavy
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.ClaimIn

/-!
# A chunked word fill's dispatch on the machine

`wordsEff_site`: a dispatch of a job whose claims have the effect `wordsEff`, from its opening to the end of the site's wait under
the pool's one contract, writes the columns' words (`WordsPost`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime
open Classical

public section

/-- The words that the claims of a tiling leave. -/
theorem wordsPost_of_end [Kraken.Labels] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {Free : BitVec 64 → Prop}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {w n : Nat} {cols : List (BitVec 64)}
    {val : Nat → Nat → BitVec 64} (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (h : DrainEnd S T job 0 (wordsEff cols w n val) Free rt σ tbs off lines m m' σ' lines') :
    WordsPost cols w n job.tasks val S Free σ T lines m m' := by
  obtain ⟨cs, ht, hso⟩ := h.run
  -- Outside `drain`'s frame, memory is the tasks `[0, N)` in order.
  have hrun : ∀ p, ¬ DrainFrame S σ T lines m p → ¬ Free p → m'.dmem.get? p =
      ((List.range' 0 job.tasks).foldl (fun d t ↦ wordsTask cols w n val t d) m.dmem).get? p := fun p hp hf ↦ by
    rw [hso p fun h ↦ h.elim (fun h ↦ hp (.inl h)) fun h ↦ h.elim (fun h ↦ hp (.inr (.inl h))) fun h ↦
      h.elim hf fun h ↦ hp (.inr (.inr h.1)), wordsEff, ht.runClaims_loop, Nat.sub_zero]
  refine ⟨fun k hk j hj hf ↦ ?_, fun p hp hpf hnc ↦ ?_, h.saved, h.df⟩
  · have ha := hnw _ (getD_mem hk)
    unfold NoWrap at ha
    have hjn := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
    refine wordAt_of_digits (BitVec.isLt (val k j)) fun i hi ↦ ?_
    have haddr : cols.getD k 0 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i =
        cols.getD k 0 + BitVec.ofNat 64 (8 * j + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hoff : colOff cols k (cols.getD k 0 + BitVec.ofNat 64 (8 * j + i)) = 8 * j + i := by
      unfold colOff
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [haddr, hrun _ (hf i hi).1 (hf i hi).2, get?_wordsLoop_of hnw hap 0 job.tasks m.dmem
      ⟨hk, by rw [hoff]; omega, by rw [hoff, Nat.zero_add]; omega⟩, wordsByte, hoff,
      show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]
    rfl
  · rw [hrun p hp hpf, get?_wordsLoop_not hnw 0 job.tasks m.dmem fun k hk ↦ hnc ⟨_, getD_mem hk.1, ?_⟩]
    have := hk.2.2
    rw [Nat.zero_add] at this
    exact this

/-- **A chunked word fill's dispatch**: under the pool's contract, what the site shows of its call (`DispatchAt`, its opening and its
wait included) and the claims' confined walk with the effect `wordsEff cols w n val` (`ClaimRunIn`), the machine goes from the
opening `o` of the dispatch to a stop, or to the end `out` of the site's wait, where memory is as `DrainEnd` says and the columns hold their
words (`WordsPost`). The columns, `n` words each, `w` a chunk, do not wrap around, are pairwise apart and hold no byte of
`WORKER_ID` (at `cell`) and none of the bytes `R` that every claim reads. -/
theorem wordsEff_site [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {w n : Nat} {cols : List (BitVec 64)} (val : Nat → Nat → BitVec 64)
    (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (hcell : ∀ c ∈ cols, ∀ i < 8, ¬ InRange c (8 * n) (cell + BitVec.ofNat 64 i))
    {R : BitVec 64 → Prop} (hcellR : ∀ i < 8, ¬ R (cell + BitVec.ofNat 64 i))
    (hR : ∀ c ∈ cols, ∀ p, InRange c (8 * n) p → ¬ R p)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hrun : ClaimRunIn rt S T job cell Inv J (wordsEff cols w n val) (wordsW cols w n) (fun _ ↦ R) stop)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J (fun _ ↦ R) (wordsW cols w n))
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R q ∨ wordsW cols w n c q → d.get? q = m.dmem.get? q) →
      (∀ q, J q → (d.get? q).isSome) → Inv d) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 (wordsEff cols w n val) (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧
      WordsPost cols w n job.tasks val S (LateFree σ wp T tbs) σ T lines m { m with dmem := st.data.dmem } ∧
      Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have h0 := words_confined (w := w) (val := val) hnw hap hcell
  refine (hrun.dispatch hd hA
    ⟨h0.1, fun c d d' hdd ↦ h0.2.1 c d d' fun p hp ↦ hdd p (hp.imp_left False.elim),
      fun c i hi ↦ ⟨(h0.2.2 c i hi).1, hcellR i hi⟩⟩
    (fun c c' _ _ hra q hw ↦ ⟨fun hw' ↦ ?_, fun hr ↦ ?_⟩) hJ hInv).mono
    fun st h ↦ h.imp_right fun ⟨h1, h2, h3, ⟨σ', lines', h4⟩, h5⟩ ↦
      ⟨h1, h2, h3, ⟨σ', lines', h4⟩, wordsPost_of_end hnw hap h4, h5⟩
  · exact words_raceFree (w := w) hnw hap ⟨c.start, c.stop, 0⟩ ⟨c'.start, c'.stop, 1⟩ ⟨Nat.zero_ne_one, hra⟩ q hw (.inr hw')
  · obtain ⟨k, hk⟩ := hw
    exact hR _ (getD_mem hk.1) q (hk.inRange (Nat.min_le_right _ _)) hr

end

#guard_axioms wordsEff_site

end ProverAsm.Contract.Layout
