module

public import ProverAsm.Heavy
public import ProverAsm.Layout.Jobs.WordsEff

/-!
# A chunked word fill's dispatch on the machine

`wordsEff_site`: the pool's `drain`, entered with a job whose trampoline has the effect `wordsEff`, writes the
columns' words (`WordsPost`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime
open Classical

public section

/-- **A chunked word fill's dispatch**: under the pool's contract for race-free jobs and the trampoline's contract
with the effect `wordsEff cols w n val` (for every readiness, as the jobs' `JobSpec`s state it), `drain`, entered with
the job published, the counter at `0`, the invariant `Inv` (which survives any change to the columns' bytes that keeps
mapped memory mapped), the runtime's state and the workers' scratches in place, the job's bytes and its stack off them
(`OffRt`), and its stack apart from the job's bytes `J`, writes the columns' words (`WordsPost`). The columns, `n`
words each, `w` a chunk, do not wrap around, are pairwise apart and hold no byte of `WORKER_ID` (at `cell`). -/
theorem wordsEff_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {T w0 w n : Nat} {cols : List (BitVec 64)}
    (val : Nat → Nat → BitVec 64) {job : Job}
    (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (hcell : ∀ c ∈ cols, ∀ i < 8, ¬ InRange c (8 * n) (cell + BitVec.ofNat 64 i))
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : ∀ d d', Inv d → Kept d d' → SameOutside d d' (InColumns cols n) → Inv d')
    (hjob : JobSpec rt S T tbs off job cell Inv J (fun _ _ ↦ True) (wordsEff cols w n val) Eq (fun _ ↦ []))
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T job cell 0 w0 m ∧ Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (WordsPost cols w n job.tasks val S σ T lines) := by
  have hcf := words_confined (w := w) (val := val) hnw hap hcell
  have he := commute_of_raceFree hcf (words_raceFree (w := w) hnw hap)
  have hinvW : InvFrame Inv (wordsW cols w n) := fun d d' h hk hs ↦
    hinv d d' h hk fun p hp ↦ hs p fun ⟨_, k, hkc⟩ ↦ hp ⟨_, getD_mem hkc.1, hkc.inRange (Nat.min_le_right _ _)⟩
  intro m hP
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ (fun _ ↦ True) (upToBlocks_eq _) (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl) hcf hinvW
    (readyFrame_true _) (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _) (words_raceFree hnw hap)
    (fun _ h ↦ h.elim) he.upTo hcg m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
      hP.2.2.2.2.2, fun _ _ ↦ trivial⟩).mono ?_
  refine fun st hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
  -- Outside `drain`'s frame, memory is the tasks `[0, N)` in order.
  have hrun : ∀ p, ¬ DrainFrame S σ T lines m p → st.data.dmem.get? p =
      ((List.range' 0 job.tasks).foldl (fun d t ↦ wordsTask cols w n val t d) m.dmem).get? p := fun p hp ↦ by
    rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), wordsEff, ht.runClaims_loop, Nat.sub_zero]
  refine ⟨fun k hk j hj hf ↦ ?_, fun p hp hnc ↦ ?_, hsv⟩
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
    rw [haddr, hrun _ (hf i hi), get?_wordsLoop_of hnw hap 0 job.tasks m.dmem
      ⟨hk, by rw [hoff]; omega, by rw [hoff, Nat.zero_add]; omega⟩, wordsByte, hoff,
      show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]
    rfl
  · rw [hrun p hp, get?_wordsLoop_not hnw 0 job.tasks m.dmem fun k hk ↦ hnc ⟨_, getD_mem hk.1, ?_⟩]
    have := hk.2.2
    rw [Nat.zero_add] at this
    exact this

end

#guard_axioms wordsEff_site

end ProverAsm.Contract.Layout
