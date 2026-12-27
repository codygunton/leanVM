module

public import ProverAsm.Commit.X64.Keep.PubStable
import ProverAsm.Heavy

/-!
# A claimed block, seen from the state before its claim

After its claim's `xchg` a sink call goes on from facts about the memory before it: its block's flag is clear, and the
nodes and the counters are as there. Other claims write memory while the call waits. So the facts are stated of the
memory now with the block's flag set back to clear (`clearFlag`). In the model that is the state in which the claim has
not taken its step.

- `clearFlag`, `clearFlag_undo`: clearing the flag gives back the memory before the `xchg`.
- `clearFlag_same`: the site's renaming keeps two memories related when each has the flag cleared.
- `claim_ready`, `claim_eq`: with the flags allocated, the claim's step of a block at its first step sets the flag and
  takes the task, and changes nothing more.
- `cstep_setFlag`, `claim_comm`: another claim's step of another block commutes with it, on any such state.
- `claim_other`, `claim_others`: so a state after the claim's step and then another claim's step is a state after the
  other's step and then the claim's.
- `samePRep_unswap`: memory that represents the state after the claim's step represents, with the flag cleared, the
  state before it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- Memories that read the same are one memory. -/
theorem dmem_ext {d d' : DataMem} (h : ∀ q, d.get? q = d'.get? q) : d = d' := by
  apply Std.ExtHashMap.ext_getElem?
  intro q
  simp only [← Std.ExtHashMap.get?_eq_getElem?]
  exact h q

/-- Flag `t` cleared: the claim's `xchg` undone. -/
def clearFlag (p : BitVec 64) (d : DataMem) (t : Nat) : DataMem :=
  writeBytes d (flagsPtr p d + BitVec.ofNat 64 t) (fun _ ↦ 0) 1

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {first0 wt : Nat}
  {M d d' : DataMem} {s : DataMem × (Claim → MLoc)} {t : Nat}

/-! ## One flag's byte -/

theorem clearFlag_get (d : DataMem) (t : Nat) (q : BitVec 64) :
    (clearFlag p d t).get? q =
      if (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1 then some 0 else d.get? q := by
  unfold clearFlag
  rw [get?_writeBytes _ _ _ _ 1 (by decide)]

/-- Clearing the flag changes its byte alone. -/
theorem clearFlag_out (d : DataMem) (t : Nat) :
    SameOutside d (clearFlag p d t) (InRange (flagsPtr p d + BitVec.ofNat 64 t) 1) := fun q hq ↦ by
  rw [clearFlag_get]; exact ite_eq_right hq

/-- Setting the flag changes its byte alone. -/
theorem setFlag_out (d : DataMem) (t : Nat) :
    SameOutside d (setFlag p d t) (InRange (flagsPtr p d + BitVec.ofNat 64 t) 1) := fun q hq ↦ by
  rw [setFlag_get]; exact ite_eq_right hq

/-- A change of a flag's byte leaves the header. -/
theorem flag_hdr (hL : Layout p base uptr N cut Arena Free) (ha : Arena (flagsPtr p d + BitVec.ofNat 64 t))
    (hs : SameOutside d d' (InRange (flagsPtr p d + BitVec.ofNat 64 t) 1)) :
    ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
  fun i hi ↦ hs _ fun hr ↦ (hL.hdr i hi).2.1 (by rw [eq_of_sub_lt_one hr]; exact ha)

/-- So the `Once` word, the flags' pointer and their count are the same. -/
theorem flag_words (hL : Layout p base uptr N cut Arena Free) (ha : Arena (flagsPtr p d + BitVec.ofNat 64 t))
    (hs : SameOutside d d' (InRange (flagsPtr p d + BitVec.ofNat 64 t) 1)) :
    (OnceDone p d' ↔ OnceDone p d) ∧ flagsPtr p d' = flagsPtr p d ∧ flagsLen p d' = flagsLen p d := by
  have hh := flag_hdr hL ha hs
  refine ⟨?_, ?_, hdr_word hh (by decide)⟩
  · unfold OnceDone; rw [hdr_word hh (by decide)]
  · unfold flagsPtr; rw [hdr_word hh (by decide)]

/-- And so is the job's heap. -/
theorem merkleHeap_flag (hL : Layout p base uptr N cut Arena Free) (ha : Arena (flagsPtr p d + BitVec.ofNat 64 t))
    (hs : SameOutside d d' (InRange (flagsPtr p d + BitVec.ofNat 64 t) 1)) : merkleHeap p d' = merkleHeap p d :=
  merkleHeap_hdr d d' fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hq
    exact flag_hdr hL ha hs i hi

/-- **Clearing the flag undoes a change of its byte**, if the flag was clear before. -/
theorem clearFlag_undo (hL : Layout p base uptr N cut Arena Free) (ha : Arena (flagsPtr p d + BitVec.ofNat 64 t))
    (hs : SameOutside d d' (InRange (flagsPtr p d + BitVec.ofNat 64 t) 1))
    (h0 : d.get? (flagsPtr p d + BitVec.ofNat 64 t) = some 0) : clearFlag p d' t = d := by
  refine dmem_ext fun q ↦ ?_
  rw [clearFlag_get, (flag_words hL ha hs).2.1]
  by_cases hq : (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1
  · rw [ite_eq_left hq, eq_of_sub_lt_one hq]; exact h0.symm
  · rw [ite_eq_right hq]; exact hs q hq

/-- **Clearing the flag respects the renaming**, the flags `G0` bytes of `Arena` in both memories. -/
theorem clearFlag_same (hL : Layout p base uptr N cut Arena Free) (h : MerkleSame p Arena Free d d')
    (ho : OnceDone p d) (hg : FlagsIn p Arena d ∧ flagsLen p d = cx.G0) (ht : t < cx.G0) :
    MerkleSame p Arena Free (clearFlag p d t) (clearFlag p d' t) := by
  have hg' : FlagsIn p Arena d' ∧ flagsLen p d' = cx.G0 :=
    ⟨(h.flagsIn ho).mp hg.1, by rw [← h.len_eq]; exact hg.2⟩
  have ha : Arena (flagsPtr p d + BitVec.ofNat 64 t) := hg.1.2 t (by rw [hg.2]; exact ht)
  have ha' : Arena (flagsPtr p d' + BitVec.ofNat 64 t) := hg'.1.2 t (by rw [hg'.2]; exact ht)
  have hh := flag_hdr hL ha (clearFlag_out d t)
  have hh' := flag_hdr hL ha' (clearFlag_out d' t)
  obtain ⟨-, p1, l1, i1, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  obtain ⟨-, p1', -, i1', -⟩ := hdr_words (cx := cx) (Arena := Arena) hh'
  have hG := G0_le cx
  refine ⟨fun q h1 h2 h3 ↦ ?_, fun i hi hp ↦ by rw [hh i hi, hh' i hi]; exact h.header i hi hp,
    fun i hi ↦ by rw [hh _ (by unfold mbFlagsPtr mbBytes; omega), hh' _ (by unfold mbFlagsPtr mbBytes; omega)]
                  exact h.ptrMapped i hi, fun _ i hi ↦ ?_, fun _ ↦ by rw [i1, i1']; exact h.flagsIn ho⟩
  · have hne : ∀ e : DataMem, Arena (flagsPtr p e + BitVec.ofNat 64 t) →
        ¬ (q - (flagsPtr p e + BitVec.ofNat 64 t)).toNat < 1 := fun e he h' ↦ h1 (by rw [eq_of_sub_lt_one h']; exact he)
    rw [clearFlag_get, clearFlag_get, ite_eq_right (hne d ha), ite_eq_right (hne d' ha')]
    exact h.outside q h1 h2 h3
  · rw [l1, hg.2] at hi
    rw [p1, p1', clearFlag_get, clearFlag_get]
    by_cases e : i = t
    · subst e; simp
    · have hne := fun (e' : DataMem) (h' : (flagsPtr p e' + BitVec.ofNat 64 i -
          (flagsPtr p e' + BitVec.ofNat 64 t)).toNat < 1) ↦
        e ((off_off_sub (flagsPtr p e') (g := i) (t := t) (by omega) (by omega)).mp h')
      rw [ite_eq_right (hne d), ite_eq_right (hne d')]
      exact h.flags ho i (by rw [hg.2]; exact hi)

/-! ## The claim's step -/

/-- **A block at its first step, the flags allocated**: it is one of the tree's, the flags are `G0` bytes of `Arena`, no
claim holds it, its flag is clear, and no claim skips it. -/
theorem claim_ready (hL : Layout p base uptr N cut Arena Free) {d0 : DataMem} {f0 : Nat} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free f0 s x) (ho : OnceDone p s.1) (hst : AtStart (x.2 t)) (c : Claim) :
    t < cx.G0 ∧ (FlagsIn p Arena s.1 ∧ flagsLen p s.1 = cx.G0) ∧ s.2 c t = none ∧
      s.1.get? (flagsPtr p s.1 + BitVec.ofNat 64 t) = some 0 ∧ ¬ Skip cx p Arena s.1 t := by
  have hG : t < cx.G0 := lt_of_atStartP hR hst
  have hg := len_of_onceP hL hR ho
  have hflag : s.1.get? (flagsPtr p s.1 + BitVec.ofNat 64 t) = some 0 :=
    (flag_of_onceP hL hR ho hG).trans (by simp [OutFlags, hst])
  refine ⟨hG, hg, ?_, hflag, ?_⟩
  · cases hcv : s.2 c t with
    | none => rfl
    | some pc =>
      obtain ⟨-, hx, hn⟩ := (repP_run hR).1.1 c t pc hcv
      exact absurd (hx ▸ hst) hn
  · rintro (h | ⟨-, h | h⟩)
    · omega
    · refine h ?_
      unfold flagByte
      rw [hflag]; rfl
    · exact h hg

/-- **The claim's step sets the flag and takes the task.** -/
theorem claim_eq (hL : Layout p base uptr N cut Arena Free) {d0 : DataMem} {f0 : Nat} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free f0 s x) (ho : OnceDone p s.1) (hst : AtStart (x.2 t)) (c : Claim)
    (fa : DataMem → BitVec 64) :
    liftStep c (cstep cx p base uptr N cut Arena fa c t) s = (setFlag p s.1 t, fun c' ↦
      if c' = c then setAt (s.2 c) t (some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) else s.2 c') := by
  obtain ⟨-, -, hn, -, hsk⟩ := claim_ready hL hR ho hst c
  have e := cstep_claim (base := base) (uptr := uptr) (N := N) (cut := cut) (fa := fa) (c := c)
    (s := (s.1, s.2 c)) hn hsk
  refine Prod.ext ((congrArg Prod.fst e).trans ?_) (funext fun c' ↦ ?_)
  · show claimMem cx p fa s.1 t = setFlag p s.1 t
    unfold claimMem
    rw [ite_eq_left ho]
  · show (if c' = c then (cstep cx p base uptr N cut Arena fa c t (s.1, s.2 c)).2 else s.2 c') = _
    rw [e]

/-- With the flags allocated, the allocation alone changes nothing. -/
theorem pstep_once {l : MLoc} (ho : OnceDone p d) (fa : DataMem → BitVec 64) (t : Nat) :
    pstep cx p Arena fa t (d, l) = (d, l) := by
  unfold pstep preClaim
  dsimp only
  rw [ite_eq_left ho, ite_self]

/-- Two flags are set in any order. -/
theorem setFlag_comm (hL : Layout p base uptr N cut Arena Free) (hg : FlagsIn p Arena d ∧ flagsLen p d = cx.G0)
    (ht : t < cx.G0) {t' : Nat} (ht' : t' < cx.G0) :
    setFlag p (setFlag p d t) t' = setFlag p (setFlag p d t') t := by
  have h1 := (flag_words hL (hg.1.2 t (by rw [hg.2]; exact ht)) (setFlag_out d t)).2.1
  have h2 := (flag_words hL (hg.1.2 t' (by rw [hg.2]; exact ht')) (setFlag_out d t')).2.1
  refine dmem_ext fun q ↦ ?_
  rw [setFlag_get (setFlag p d t), setFlag_get (setFlag p d t'), h1, h2, setFlag_get, setFlag_get]
  generalize (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat = a
  generalize (q - (flagsPtr p d + BitVec.ofNat 64 t')).toNat = b
  by_cases e1 : a < 1
  · by_cases e2 : b < 1
    · rw [ite_eq_left e1, ite_eq_left e2, ite_eq_left e1]
    · rw [ite_eq_left e1, ite_eq_right e2, ite_eq_left e1]
  · by_cases e2 : b < 1
    · rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right e1]
    · rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e1]

/-- **A step of another task commutes with setting flag `t`**: it neither reads nor writes that flag, and it writes
neither the `Once` word nor the flags' pointer and count. -/
theorem cstep_setFlag (hL : Layout p base uptr N cut Arena Free) (ho : OnceDone p d)
    (hg : FlagsIn p Arena d ∧ flagsLen p d = cx.G0) (ht : t < cx.G0) {t' : Nat} (htt : t' ≠ t)
    (fa : DataMem → BitVec 64) (c : Claim) (l : MLoc) :
    cstep cx p base uptr N cut Arena fa c t' (setFlag p d t, l) =
      (setFlag p (cstep cx p base uptr N cut Arena fa c t' (d, l)).1 t,
        (cstep cx p base uptr N cut Arena fa c t' (d, l)).2) := by
  have ha : Arena (flagsPtr p d + BitVec.ofNat 64 t) := hg.1.2 t (by rw [hg.2]; exact ht)
  have hs := setFlag_out (p := p) d t
  obtain ⟨o, hp, hl⟩ := flag_words hL ha hs
  cases hv : l t' with
  | some pc =>
    have e1 := cstep_held (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut) (Arena := Arena)
      (fa := fa) (c := c) (s := (setFlag p d t, l)) hv
    have e2 := cstep_held (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut) (Arena := Arena)
      (fa := fa) (c := c) (s := (d, l)) hv
    -- the flag is none of the nodes and the counters
    have hX : ∀ q, InBuilder base uptr N cut q → ¬ (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1 :=
      fun q hq h ↦ hL.arena _ ha (by rw [← eq_of_sub_lt_one h]; exact hq)
    obtain ⟨h1, h2⟩ := memStep_agree (cx := cx) (X := fun q ↦ ¬ (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1)
      hX pc (d := setFlag p d t) (d' := d) fun q hq ↦ hs q hq
    have hpm : flagsPtr p (memStep cx base uptr N cut pc d).1 = flagsPtr p d := by
      unfold flagsPtr; rw [hdr_word (memStep_hdr hL pc d) (by decide)]
    have hm : (memStep cx base uptr N cut pc (setFlag p d t)).1 =
        setFlag p (memStep cx base uptr N cut pc d).1 t := by
      refine dmem_ext fun q ↦ ?_
      rw [setFlag_get, hpm]
      by_cases hq : (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1
      · rw [ite_eq_left hq, memStep_get pc _ fun hb ↦ hX q hb hq, setFlag_get, ite_eq_left hq]
      · rw [ite_eq_right hq]; exact h2 q hq
    rw [e1, e2]
    exact Prod.ext hm (congrArg (fun v ↦ setAt l t' (some v)) h1)
  | none =>
    -- the claim of `t'` skips in both memories or in neither
    have hsi : Skip cx p Arena (setFlag p d t) t' ↔ Skip cx p Arena d t' := by
      by_cases hG : cx.G0 ≤ t'
      · exact iff_of_true (.inl hG) (.inl hG)
      have h62 := G0_le cx
      have hb : flagByte p (setFlag p d t) t' = flagByte p d t' := by
        unfold flagByte
        rw [hp, hs _ fun h ↦ htt ((off_off_sub (flagsPtr p d) (g := t') (t := t) (by omega) (by omega)).mp h)]
      have hi : FlagsIn p Arena (setFlag p d t) ↔ FlagsIn p Arena d := by unfold FlagsIn; rw [hp, hl]
      unfold Skip
      rw [o, hb, hi, hl]
    by_cases hsk : Skip cx p Arena d t'
    · have e1 := cstep_skip (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut) (Arena := Arena)
        (fa := fa) (c := c) (s := (setFlag p d t, l)) hv (hsi.mpr hsk)
      have e2 := cstep_skip (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut) (Arena := Arena)
        (fa := fa) (c := c) (s := (d, l)) hv hsk
      exact e1.trans (congrArg (fun r : DataMem × MLoc ↦ (setFlag p r.1 t, r.2)) e2.symm)
    · have ht' : t' < cx.G0 := Nat.lt_of_not_le fun h ↦ hsk (.inl h)
      have hm : claimMem cx p fa (setFlag p d t) t' = setFlag p (claimMem cx p fa d t') t := by
        unfold claimMem
        rw [ite_eq_left ho, ite_eq_left (o.mpr ho)]
        exact setFlag_comm hL hg ht ht'
      have e1 := cstep_claim (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut) (Arena := Arena)
        (fa := fa) (c := c) (s := (setFlag p d t, l)) hv fun h ↦ hsk (hsi.mp h)
      have e2 := cstep_claim (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut) (Arena := Arena)
        (fa := fa) (c := c) (s := (d, l)) hv hsk
      rw [e1, e2]
      exact Prod.ext hm rfl

/-- **The claim's step commutes with another claim's step of another task** (`f`), if the task is at its first step
before and after `f`. -/
theorem claim_comm (hL : Layout p base uptr N cut Arena Free) {d0 : DataMem} {f0 : Nat} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free f0 s x) (ho : OnceDone p s.1) (hst : AtStart (x.2 t))
    {c c' : Claim} (hc : c ≠ c') {fa : DataMem → BitVec 64} {f : DataMem × MLoc → DataMem × MLoc} {t' : Nat}
    (htt : t' ≠ t) (hf : f = pstep cx p Arena fa t' ∨ f = cstep cx p base uptr N cut Arena fa c' t') {d1 : DataMem}
    {f1 : Nat} {x' : MerkleConf} (hR' : RepP cx p base uptr N cut d1 Arena Free f1 (liftStep c' f s) x')
    (ho' : OnceDone p (liftStep c' f s).1) (hst' : AtStart (x'.2 t)) :
    liftStep c' f (liftStep c (cstep cx p base uptr N cut Arena fa c t) s) =
      liftStep c (cstep cx p base uptr N cut Arena fa c t) (liftStep c' f s) := by
  obtain ⟨hG, hg, -⟩ := claim_ready hL hR ho hst c
  have key : f (setFlag p s.1 t, s.2 c') = (setFlag p (f (s.1, s.2 c')).1 t, (f (s.1, s.2 c')).2) := by
    rcases hf with rfl | rfl
    · have hos : OnceDone p (setFlag p s.1 t) :=
        (flag_words hL (hg.1.2 t (by rw [hg.2]; exact hG)) (setFlag_out s.1 t)).1.mpr ho
      exact (pstep_once hos fa t').trans
        (congrArg (fun r : DataMem × MLoc ↦ (setFlag p r.1 t, r.2)) (pstep_once ho fa t').symm)
    · exact cstep_setFlag hL ho hg hG htt fa c' (s.2 c')
  rw [claim_eq hL hR ho hst c fa, claim_eq hL hR' ho' hst' c fa]
  have hc1 : ¬ c' = c := fun e ↦ hc e.symm
  have hc2 : ¬ c = c' := hc
  simp only [liftStep, hc1, hc2, ↓reduceIte, key]
  refine Prod.ext rfl (funext fun c2 ↦ ?_)
  by_cases e1 : c2 = c'
  · simp [e1, hc1]
  · by_cases e2 : c2 = c
    · simp [e2, hc2]
    · simp [e1, e2]

/-! ## The run invariant -/

/-- **Another claim's step from the state before the claim's.** The claim `c` has block `i` of the window, at its first
step in `s`, and `c'` has other blocks. After `c'`'s step the run invariant holds, the flags are allocated, the block is
still at its first step, and `c`'s step then gives the state that the two steps give in the other order. -/
theorem claim_other (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c c' : Claim} {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c') (hcw : c'.stop ≤ wt)
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) (ho : OnceDone p s.1) (hc : c ≠ c')
    {i : Nat} (hti : t = first0 + i) (hd : i < c'.start ∨ c'.stop ≤ i) {d1 : DataMem} {f1 : Nat} {y : MerkleConf}
    (hRy : RepP cx p base uptr N cut d1 Arena Free f1 s y) (hy : AtStart (y.2 t)) :
    MQP cx p base units uptr N cut lh tabs Arena Free first0 wt (liftStep c' f s) ∧
      OnceDone p (liftStep c' f s).1 ∧
      (∃ d2 x, RepP cx p base uptr N cut d2 Arena Free first0 (liftStep c' f s) x ∧ AtStart (x.2 t)) ∧
      liftStep c' f (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) =
        liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (liftStep c' f s) := by
  have ho' := pSteps_once hL hf ho
  obtain ⟨-, d0, x, hRx, -⟩ := id hQ
  -- the step's task is another one
  have hmem : ∃ t' ≠ t, f = pstep cx p Arena (fun _ ↦ a) t' ∨
      f = cstep cx p base uptr N cut Arena (fun _ ↦ a) c' t' := by
    obtain ⟨t', ht', h⟩ := mem_pSteps hf
    obtain ⟨j, hj1, hj2, rfl⟩ := mem_claimBlocks ht'
    exact ⟨_, by omega, h⟩
  obtain ⟨-, t1, ht1, d2, x1, x', hR1, -, hR', -, hx⟩ := mqP_next hL hF hfa hf hQ
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_claimBlocks ht1
  have hne : t ≠ first0 + j := by omega
  have hst' : AtStart (x'.2 t) := by
    rw [hx _ hne]
    exact (atStart_detP (d := s.1) (ls := s.2) (ls' := s.2) hL hRy hR1 (lt_of_atStartP hRy hy)).mp hy
  obtain ⟨t', htt, hft⟩ := hmem
  exact ⟨mqP_step hL hF hfa hw0 hw hf hcw hQ, ho', ⟨d2, x', hR', hst'⟩,
    claim_comm hL hRy ho hy hc htt hft hR' ho' hst'⟩

/-- **The claim's step commutes with each list of the other claim's steps** (`claim_other`). -/
theorem claim_others (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c c' : Claim} (hcw : c'.stop ≤ wt) (hc : c ≠ c') {i : Nat} (hti : t = first0 + i)
    (hd : i < c'.start ∨ c'.stop ≤ i) :
    ∀ (l : List (DataMem × MLoc → DataMem × MLoc)) (s : DataMem × (Claim → MLoc)),
      (∀ f ∈ l, f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c') →
      MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s → OnceDone p s.1 →
      (∃ d2 x, RepP cx p base uptr N cut d2 Arena Free first0 s x ∧ AtStart (x.2 t)) →
      MQP cx p base units uptr N cut lh tabs Arena Free first0 wt (runSteps (l.map (liftStep c')) s) ∧
        OnceDone p (runSteps (l.map (liftStep c')) s).1 ∧
        (∃ d2 x, RepP cx p base uptr N cut d2 Arena Free first0 (runSteps (l.map (liftStep c')) s) x ∧
          AtStart (x.2 t)) ∧
        runSteps (l.map (liftStep c')) (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) =
          liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (runSteps (l.map (liftStep c')) s)
  | [], _, _, hQ, ho, hR => ⟨hQ, ho, hR, rfl⟩
  | f :: l, s, hl, hQ, ho, ⟨_, _, hRy, hy⟩ => by
    obtain ⟨e1, e2, e3, e4⟩ := claim_other hL hF hfa hw0 hw (hl f List.mem_cons_self) hcw hQ ho hc hti hd hRy hy
    obtain ⟨g1, g2, g3, g4⟩ := claim_others hL hF hfa hw0 hw hcw hc hti hd l (liftStep c' f s)
      (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) e1 e2 e3
    refine ⟨g1, g2, g3, ?_⟩
    simp only [List.map_cons, runSteps]
    rw [e4]
    exact g4

/-! ## The machine's memory -/

/-- **The flags in the machine's memory** are `G0` bytes of `Arena`. -/
theorem samePRep_flags (hL : Layout p base uptr N cut Arena Free)
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) (ho : OnceDone p M) : FlagsIn p Arena M ∧ flagsLen p M = cx.G0 := by
  obtain ⟨⟨-, d0, x, hR, -⟩, d, hd, -, ha⟩ := h
  obtain ⟨oM, -, lM, iM, -⟩ := hdr_words (cx := cx) (p := p) (Arena := Arena) (d := d) (d' := M) fun i hi ↦
    ha _ (.inl (merkleJ_hdr ⟨i, hi, rfl⟩))
  have hod : OnceDone p d := oM.mp ho
  have hg := len_of_onceP hL hR (hd.once_iff.mp hod)
  exact ⟨iM.mpr ((hd.flagsIn hod).mpr hg.1), lM.trans (hd.len_eq.trans hg.2)⟩

/-- Each flag in the machine's memory is data memory. -/
theorem samePRep_mapped (hL : Layout p base uptr N cut Arena Free)
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) (ho : OnceDone p M) (ht : t < cx.G0) :
    (M.get? (flagsPtr p M + BitVec.ofNat 64 t)).isSome := by
  obtain ⟨⟨-, d0, x, hR, -⟩, -⟩ := id h
  have hl : t < flagsLen p M := by rw [(samePRep_flags hL h ho).2]; exact ht
  rw [samePRep_flag (J := merkleJ p base units uptr N cut tabs) hL (fun i hi ↦ merkleJ_hdr ⟨i, hi, rfl⟩) h ho hl hR]
  simp [OutFlags]

/-- **Memory that represents the state after the claim's step represents, with the flag cleared, the state before it.**
The run invariant holds of the state before (`hQ`), the flags are allocated and the block is at its first step there. -/
theorem samePRep_unswap (hL : Layout p base uptr N cut Arena Free)
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) (ho : OnceDone p s.1) {d1 : DataMem}
    {f1 : Nat} {y : MerkleConf} (hRy : RepP cx p base uptr N cut d1 Arena Free f1 s y) (hy : AtStart (y.2 t))
    {c : Claim} {fa : DataMem → BitVec 64}
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M (liftStep c (cstep cx p base uptr N cut Arena fa c t) s)) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) (clearFlag p M t) s := by
  rw [claim_eq hL hRy ho hy c fa] at h
  obtain ⟨-, d, hd, hO, ha⟩ := h
  have hd : MerkleSame p Arena Free d (setFlag p s.1 t) := hd
  obtain ⟨hG, hg, -, h0, -⟩ := claim_ready hL hRy ho hy c
  have hA : Arena (flagsPtr p s.1 + BitVec.ofNat 64 t) := hg.1.2 t (by rw [hg.2]; exact hG)
  have hs1 := setFlag_out (p := p) s.1 t
  obtain ⟨o1, p1, l1⟩ := flag_words hL hA hs1
  have hge : FlagsIn p Arena (setFlag p s.1 t) ∧ flagsLen p (setFlag p s.1 t) = cx.G0 :=
    ⟨by unfold FlagsIn; rw [p1, l1]; exact hg.1, l1.trans hg.2⟩
  have hod : OnceDone p d := hd.once_iff.mpr (o1.mpr ho)
  have hgd : FlagsIn p Arena d ∧ flagsLen p d = cx.G0 := ⟨(hd.flagsIn hod).mpr hge.1, hd.len_eq.trans hge.2⟩
  have hsame := clearFlag_same hL hd hod hgd hG
  rw [clearFlag_undo hL hA hs1 h0] at hsame
  -- the machine's memory has the header of `d`
  obtain ⟨-, pM, -⟩ := hdr_words (cx := cx) (p := p) (Arena := Arena) (d := d) (d' := M) fun i hi ↦
    ha _ (.inl (merkleJ_hdr ⟨i, hi, rfl⟩))
  have hAM : Arena (flagsPtr p M + BitVec.ofNat 64 t) := by
    rw [pM]; exact hgd.1.2 t (by rw [hgd.2]; exact hG)
  have hH : merkleHeap p (clearFlag p M t) = merkleHeap p M := merkleHeap_flag hL hAM (clearFlag_out M t)
  refine ⟨hQ, clearFlag p d t, hsame, hO, fun q hb ↦ ?_⟩
  rw [clearFlag_get, clearFlag_get, pM]
  by_cases hq : (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1
  · rw [ite_eq_left hq, ite_eq_left hq]
  · rw [ite_eq_right hq, ite_eq_right hq]
    refine ha q ?_
    unfold JobByte at hb ⊢
    rwa [← hH]

end

end

#guard_axioms clearFlag_undo
#guard_axioms clearFlag_same
#guard_axioms claim_eq
#guard_axioms cstep_setFlag
#guard_axioms claim_comm
#guard_axioms claim_other
#guard_axioms samePRep_flags
#guard_axioms samePRep_mapped
#guard_axioms samePRep_unswap

end ProverAsm.Commit.X64.Keep
