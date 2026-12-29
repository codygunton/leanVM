module

public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# A chunked word fill's dispatch from the pool's one contract

`wordsEff cols w n val` (`Contract.Layout.BuildCallees`) is the effect of the build fragment's pad tail, memory image
and bytecode counters jobs: task `t` writes, in each column `c`, the words `val c j` of its chunk
`[chunkLo w t, chunkHi w n t)`, little-endian at `cols[c] + 8j`.

- `words_dispatch`: under `DrainSpecMachine`, for a job whose claims are confined walks (`ClaimRunIn`) with this effect,
  the footprint `wordsW` (the claim's chunks of the columns) and the reads `R`, off the columns: the machine goes from
  the opening of the dispatch to the end of the site's wait, where memory is as `DrainEnd` says;
- `words_end`: from `DrainEnd`, the columns' first `min (N·w) n` words are `val c j` and every other byte is as it was,
  but for the bytes that `drain` leaves unstated (`WordsHole`). -/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime
open Classical

@[expose] public section

variable {cols : List (BitVec 64)} {w n : Nat} {val : Nat → Nat → BitVec 64}

/-! ## Footprints -/

/-- A claim's chunks are in the columns. -/
theorem wordsW_col {c : Claim} {p : BitVec 64} (h : wordsW cols w n c p) : InColumns cols n p :=
  let ⟨_, hk⟩ := h
  ⟨_, getD_mem hk.1, hk.inRange (Nat.min_le_right _ _)⟩

/-- **Claims on ranges apart write no common byte**: their chunks are disjoint. -/
theorem words_apart (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)) {c c' : Claim}
    (hc : RangesApart c c') {p : BitVec 64} (hw : wordsW cols w n c p) : ¬ wordsW cols w n c' p := by
  rintro ⟨k', hk'⟩
  obtain ⟨k, hk⟩ := hw
  obtain rfl := col_unique hnw hap hk.1 hk'.1
    (Nat.lt_of_lt_of_le hk.2.2 (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _)))
    (Nat.lt_of_lt_of_le hk'.2.2 (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _)))
  obtain ⟨-, h1, h2⟩ := hk
  obtain ⟨-, h1', h2'⟩ := hk'
  rcases hc with h | h
  · have := Nat.mul_le_mul_right w h
    omega
  · have := Nat.mul_le_mul_right w h
    omega

/-- **Claims on ranges apart commute.** -/
theorem words_commute (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)) :
    Commute (wordsEff cols w n val) := by
  intro c c' hc d
  refine commute_of_footprints (wordsEff cols w n val) (wordsW cols w n) (fun _ _ ↦ False)
    (fun c d p hp ↦ get?_wordsEff_not hnw c d fun k hk ↦ hp ⟨k, hk⟩) (fun c d d' _ p ⟨k, hk⟩ ↦ ?_)
    (fun p h h' ↦ words_apart hnw hap hc.2 h (h'.resolve_left id))
    (fun p h h' ↦ words_apart hnw hap hc.2.symm h (h'.resolve_left id)) d
  rw [get?_wordsEff_of hnw hap c d hk, get?_wordsEff_of hnw hap c d' hk]

/-! ## Memories that agree on what the claims read -/

section
variable {reads : List (BitVec 64 × Nat)} {d d' : DataMem} (hnr : ∀ r ∈ reads, NoWrap r.1 r.2)
  (hag : ∀ q, ProverAsm.Statement.Commit.X64.InRegions reads q → d'.get? q = d.get? q) {a : BitVec 64} {N : Nat}
      (ha : (a, N) ∈ reads)
include hnr hag ha

theorem reads_bytes {o L : Nat} (hL : o + L ≤ N) : ∀ i < L,
    d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        fun i hi ↦ by
  have := hnr _ ha
  unfold NoWrap at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hag _ ⟨_, ha, inRange_ofNat (by omega) (by omega)⟩

theorem reads_word {o L v : Nat} (hL : o + L ≤ N) (h : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 o) L v) :
    ProverAsm.Runtime.WordAt d' (a + BitVec.ofNat 64 o) L v := h.of_agree (reads_bytes hnr hag ha hL)

theorem reads_word0 {L v : Nat} (hL : L ≤ N) (h : ProverAsm.Runtime.WordAt d a L v) : ProverAsm.Runtime.WordAt d' a L
    v := by
  have := reads_word hnr hag ha (o := 0) (L := L) (v := v) (by omega) (by rwa [BitVec.add_zero])
  rwa [BitVec.add_zero] at this

theorem reads_usize {o v : Nat} (hL : o + 8 ≤ N) (h : ProverAsm.Statement.Commit.UsizeAt d
    (ProverAsm.Statement.Commit.off a o) v) :
    ProverAsm.Statement.Commit.UsizeAt d' (ProverAsm.Statement.Commit.off a o) v := ProverAsm.Bus.X64.UsizeAt.of_eq h
        (reads_bytes hnr hag ha hL)

theorem reads_usize0 {v : Nat} (hL : 8 ≤ N) (h : ProverAsm.Statement.Commit.UsizeAt d a v) :
    ProverAsm.Statement.Commit.UsizeAt d' a v := by
  have := reads_usize hnr hag ha (o := 0) (v := v) (by omega) (by rwa [ProverAsm.Statement.Commit.off, BitVec.add_zero])
  rwa [ProverAsm.Statement.Commit.off, BitVec.add_zero] at this

end

/-! ## The dispatch -/

/-- **The job's bytes at the call of `drain`, for a chunked fill**: `J` (the columns and what the claims read) mapped,
off `drain`'s stack, the workers' numbers, the pool's bytes and the runtime's state; the columns off what the pool's
code reads. -/
theorem words_jobOk [Kraken.Labels] {D : Disp} {J R : BitVec 64 → Prop} (hm : ∀ q, J q → (D.m.dmem.get? q).isSome)
    (ho : ∀ q, J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q)
    (hf : ∀ q, InColumns cols n q → ¬ D.Fixed q) (hcJ : ∀ q, InColumns cols n q → J q) (hR : ∀ q, R q → J q ∨ CallGot q)
    :
    JobOk D J (fun _ ↦ R) (wordsW cols w n) :=
  ⟨hm, ho, fun _ q _ hq ↦ hR q hq, fun _ q _ hq ↦ ⟨hcJ q (wordsW_col hq), hf q (wordsW_col hq)⟩⟩

/-- **A chunked fill's dispatch from the pool's one contract**, from the opening of the dispatch to the end of the
site's wait: a claim stops, or the site is at `out`, the wait over, and memory is as `DrainEnd` says. The claims are
confined walks that read `R`: bytes of the job off the columns, or the GOT slot of a function of the C library. -/
theorem words_dispatch [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) {job : Job} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState}
    {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J R : BitVec 64 → Prop}
    (hrun : ClaimRunIn rt S T job cell Inv J (wordsEff cols w n val) (wordsW cols w n) (fun _ ↦ R) stop)
    (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (hcJ : ∀ q, InColumns cols n q → J q) (hR : ∀ q, R q → J q ∧ ¬ InColumns cols n q ∨ CallGot q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J (fun _ ↦ R)
    (wordsW cols w n))
    (hInv : ∀ d, (∀ q, R q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 (wordsEff cols w n val) (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hJ0 := (hJ (fun _ ↦ 0) m.dmem).off
  have hin : ∀ i < 8, InRange cell 8 (cell + BitVec.ofNat 64 i) := fun i hi ↦ inRange_ofNat hi (by decide)
  have hcellJ : ∀ i < 8, ¬ J (cell + BitVec.ofNat 64 i) := fun i hi h ↦ (hJ0 _ h).2.1 (.inl (hin i hi))
  have hcellG : ∀ i < 8, ¬ CallGot (cell + BitVec.ofNat 64 i) := fun i hi h ↦
    h.not_apart (hA.there.far _ (.inr (.inl (.inr (.inr (hin i hi)))))).1.2.1
  have hcR : ∀ q, InColumns cols n q → ¬ R q := fun q hc h ↦ (hR q h).elim (fun h ↦ h.2 hc) fun h ↦
    h.not_apart (hJ0 q (hcJ q hc)).2.2.2.2.1
  refine hrun.dispatch hd hA
    ⟨fun c d p hp ↦ get?_wordsEff_not hnw c d fun k hk ↦ hp ⟨k, hk⟩, fun c d d' _ p ⟨k, hk⟩ ↦ ?_,
      fun c i hi ↦ ⟨fun h ↦ hcellJ i hi (hcJ _ (wordsW_col h)), fun h ↦ (hR _ h).elim (fun h ↦ hcellJ i hi h.1)
          (hcellG i hi)⟩⟩
    (fun c c' _ _ hra q hw ↦ ⟨words_apart hnw hap hra hw, hcR q (wordsW_col hw)⟩) hJ
    fun c d _ hag hm ↦ hInv d (fun q hq ↦ hag q (.inl hq)) hm
  rw [get?_wordsEff_of hnw hap c d hk, get?_wordsEff_of hnw hap c d' hk]

/-! ## The end -/

/-- **The bytes that a dispatch leaves unstated**: `drain`'s stack, the pool's counts, `Free` and the runtime's
memory.
-/
def WordsHole [Kraken.Labels] (S T : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (Free : BitVec 64 → Prop)
    (m : MachineData)
    (q : BitVec 64) : Prop :=
  scratch m (S + drainFrame) q ∨ (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) ∨
      Free q ∨
    RtMem σ T lines m.dmem q

/-- **Memory after a chunked fill's dispatch** of `N` tasks, off `Hole`: word `j < min (N·w) n` of each column `c` is
`val c j`, and every other byte is as at `drain`'s call. -/
structure WordsEnd (cols : List (BitVec 64)) (w n N : Nat) (val : Nat → Nat → BitVec 64) (Hole : BitVec 64 → Prop)
    (d d' : DataMem) :
    Prop where
  word : ∀ c < cols.length, ∀ j < min (N * w) n, (∀ i < 8, ¬ Hole (cols.getD c 0 + BitVec.ofNat 64 (8 * j + i))) →
    ProverAsm.Runtime.WordAt d' (cols.getD c 0 + BitVec.ofNat 64 (8 * j)) 8 (val c j).toNat
  same : ∀ p, ¬ Hole p → ¬ InColumns cols (min (N * w) n) p → d'.get? p = d.get? p

/-- **Memory after the dispatch**, from what `words_dispatch` leaves. -/
theorem words_end [Kraken.Labels] {rt : Runtime} {S T off : Nat} {job : Job} {Free : BitVec 64 → Prop} {σ σ' : RtState}
    {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hnw : ∀ c ∈ cols, NoWrap c (8 * n))
    (hap : (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (h : DrainEnd S T job 0 (wordsEff cols w n val) Free rt σ tbs off lines m m' σ' lines') :
    WordsEnd cols w n job.tasks val (WordsHole S T σ lines Free m) m.dmem m'.dmem := by
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, -⟩ := (h.post (Keep := True)).inOrder (upToBlocks_eq _) (words_commute hnw hap).upTo
  have hrun : ∀ p, ¬ WordsHole S T σ lines Free m p → m'.dmem.get? p =
      ((List.range' 0 job.tasks).foldl (fun d t ↦ wordsTask cols w n val t d) m.dmem).get? p := fun p hp ↦ by
    rw [hso p hp, wordsEff, ht.runClaims_loop, Nat.sub_zero]
  refine ⟨fun k hk j hj hf ↦ ?_, fun p hp hnc ↦ ?_⟩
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

/-- `min (⌈n / w⌉ · w) n` is `n`. -/
theorem min_tasks_mul {n w : Nat} (hw : 0 < w) : min ((n + w - 1) / w * w) n = n := by
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw
  rw [Nat.mul_comm] at h1
  omega

#guard_axioms words_dispatch
#guard_axioms words_end

end

end ProverAsm.Contract.Layout
