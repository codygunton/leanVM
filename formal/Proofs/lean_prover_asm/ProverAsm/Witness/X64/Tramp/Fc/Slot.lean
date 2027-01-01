module

public import ProverAsm.Witness.X64.Tramp.Fc.Kit
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Witness.X64.Tramp.Fc.Gather
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: the gather

`c52_step`: from the gather's start (`c52`), `gather_spec` reaches the gather's end (`c120`) with
the inputs' block holding the task's inputs, block `t` of the committed column at the entry
(`InpOk`, `inputs_of_cells`), or a stop entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne knownWord wordAt_known)
open ProverAsm.Model.KeccakGkr.Witness (committedInputs)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- Task `t`'s inputs, as the model has them: block `t` of the committed column at the entry. -/
def inputsOf (x : Ctx) (t : Nat) :=
  committedInputs x.n t (decodeCommitted x.cm (25 * x.n) x.m0.dmem)

/-- The inputs' block (ghost `32`) holds the task's inputs. -/
def InpOk (x : Ctx) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  decodeInputs (g 32) 512 d = inputsOf x (g 25).toNat

/-- At the gather's end (`c120`): the gather's start's facts, the inputs gathered. -/
def P120 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P52 x g d ∧ InpOk x g d.dmem

/-- Two words whose bytes agree are equal. -/
theorem wordOf_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a' + BitVec.ofNat 64 i)) :
    wordOf d a n = wordOf d' a' n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

/-- A pointer's value depends only on its region's base. -/
theorem ptr_eval [Kraken.Labels] {E E' : Env} {r : Nat} {o : Int} (h : E.base r = E'.base r) :
    (Sym.ptr r o).eval E = (Sym.ptr r o).eval E' := by
  show E.base r + _ = E'.base r + _
  rw [h]

/-- **The gathered cells are the task's inputs**: the column as at the entry, block `t` inside a
slot. -/
theorem inputs_of_cells {d d0 d1 : DataMem} {inp cm : BitVec 64} {n t : Nat}
    (hc : GCellsFrom d d0 inp cm n t 0) (ht : 512 * (t + 1) ≤ n)
    (hcol : ∀ j < 200 * n, d0.get? (cm + BitVec.ofNat 64 j) = d1.get? (cm + BitVec.ofNat 64 j)) :
    decodeInputs inp 512 d = committedInputs n t (decodeCommitted cm (25 * n) d1) := by
  unfold decodeInputs committedInputs
  refine congrArg Array.ofFn (funext fun i ↦ congrArg Vector.ofFn (funext fun l ↦ ?_))
  have hl : l.val * n ≤ 24 * n := Nat.mul_le_mul_right n (by omega)
  have hi := i.isLt
  have hlt : l.val * n + t * 512 + i.val < 25 * n := by omega
  simp only [decodeCommitted, hlt, ↓reduceIte]
  congr 1
  apply wordOf_shift
  intro b hb
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hc l.val (Nat.zero_le _) l.isLt i.val hi b hb,
    hcol _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm t 512]

/-- The gather's start with the slots' array known (`c52` reshaped). -/
def c52s : Cut2 := { c52 with words := c52.words ++ slotWords }

theorem c120_words_sub : ∀ w ∈ c120.words, w ∈ c52s.words := by decide
theorem c120_words_pure : ∀ w ∈ c120.words, symAvoids [] w.v = true := by decide
theorem c120_words_fit : ∀ w ∈ c120.words, w.r < 9 ∧ w.off + w.n ≤ sizeAt c52s.toCut w.r := by
  decide

section
variable [Host] {k : Nat} {x : Ctx}

/-- The task's slot as an alias: the slots' array plus `16·t`, the base of region `9`. -/
theorem slotAlias {c : Cut2} (hrs : c.rs = rs10) {g : Nat → BitVec 64} (h30 : g 30 = x.arr)
    (h39 : g 39 = x.arr + BitVec.ofNat 64 (16 * (g 25).toNat)) {d : MachineData} :
    slotAddr.eval (c.envAt k g d) = (c.envAt k g d).base 9 + BitVec.ofInt 64 0 := by
  have hb : (c.envAt k g d).regions[9]? = some (g 39, 16) := by
    show (c.regions g)[9]? = _
    rw [Cut.regions_get, hrs]; rfl
  rw [Env.base_eq hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h39]
  simp only [slotAddr, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [← shl4, ← h30]
  rfl

/-- **The gather**: from `c52`, `gather_spec` reaches `c120` with the task's inputs gathered. -/
theorem c52_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c52 (P52 x) g st (rtRel x.Oth)) :
    Eventually (x.tr [(g 32, 102400)])
      (fun st' ↦ At2 k x.m0 48 x.Out (Hh x) c120 (P120 x) g st' (rtRel x.Oth)) st := by
  obtain ⟨hb, ht, hext, hdf, h30, h32, hmap, hnw, hrt, h39⟩ := hA.p
  have f20 := hb.1.1
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  have hH : ∀ a, Hh x g a → InRange x.ext (extBytes x) a := fun a h ↦ hx.exts_in h
  have hws := hx.wordsAt hA rfl rfl f20 hH
  have hrsp : rspOf st.data = x.fr := rspAt hA rfl rfl f20
  have blk : ∀ p, InRange (g 32) 102400 p → x.Oth p := fun p hp ↦
    hrt.block (List.mem_singleton_self _) hp
  have hfr := hx.fr_toNat
  have hn : 512 * ((g 25).toNat + 1) ≤ x.n := Nat.le_trans (Nat.mul_le_mul_left 512 htw) hx.blocks
  have hcol := hx.colNoWrap
  have hrlt := x.rsp0.isLt
  have frM : ∀ i < 1416, (st.data.dmem.get? (x.fr - 8#64 + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ (hx.stackAt hA (hx.frameByte hi).2.1)
  have w26 : WordAt st.data.dmem (x.fr + BitVec.ofNat 64 72) 8 (g 26).toNat :=
    frameWordAt hA rfl f20 (o := 72) (v := .var 26) (by simp [c52, base, loopWords])
  have w29 : WordAt st.data.dmem (x.fr + BitVec.ofNat 64 64) 8 (g 29).toNat :=
    frameWordAt hA rfl f20 (o := 64) (v := .var 29) (by simp [c52, base, loopWords])
  have w32 : WordAt st.data.dmem (x.fr + BitVec.ofNat 64 32) 8 (g 32).toNat :=
    frameWordAt hA rfl f20 (o := 32) (v := .var 32) (by simp [c52, base])
  rw [hb.2.1] at w26
  rw [ht.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at w29
  have hg0 : G0Ok st.data x.c x.np (g 32) x.cm x.n x.len (g 25).toNat :=
    { frame := by
        rw [hrsp]; intro i hi; rw [← fr_add x i]; exact frM _ (by omega)
      frameNoWrap := by rw [hrsp]; unfold NoWrap; simp only [Ctx.rsp0] at *; omega
      below := by rw [hrsp]; intro i hi; exact frM _ (by omega)
      belowNoWrap := by
        rw [hrsp]; have := hx.frameNoWrap; unfold NoWrap at this ⊢; omega
      w72 := by rw [hrsp]; exact w26
      w64 := by rw [hrsp]; exact w29
      w32 := by rw [hrsp]; exact w32
      cMap := fun j hj ↦ by
        obtain ⟨q, hq, i, hi, e⟩ := closureByte (x := x) (j := j) (by omega)
        rw [e]; exact hA.kept.off _ (hx.wordByte hq hi).2.2.1 (hx.wordByte hq hi).1
      cNoWrap := by have := hx.closure; unfold NoWrap at this ⊢; omega
      wc0 := hws (x.c, x.cm.toNat) (by simp [Ctx.ws, fromCommittedWords])
      wc8 := hws (x.c + 8#64, x.len) (by simp [Ctx.ws, fromCommittedWords])
      wc16 := hws _ cnp_mem
      npNoWrap := hx.noWrap _ np_mem
      wn := hws _ np_mem
      rbx := (hA.m.regs .rbx (.var 25) rfl).trans (by
        show g 25 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      t := hn
      lenLe := hx.lenLe
      lenLt := LibcWitness.WordAt.lt64 (hws (x.c + 8#64, x.len) (by simp [Ctx.ws, fromCommittedWords]))
      inpMap := hmap
      inpNoWrap := hnw
      colMap := fun j hj ↦ hA.kept.off _ (fun h ↦ h (.inl (hx.colOff _ (Run.inRange_add hj)).2)) (hx.colMapped j hj)
      colNoWrap := hcol
      apart := apart_of_ne (by decide) (by omega) fun i hi j hj e ↦
        (hx.blockOff (blk _ (Run.inRange_add hi))).2.1 (by rw [e]; exact Run.inRange_add hj) }
  have hin : GatherIn (AllocRd x.S x.R x.W x.m0 [(g 32, 102400)]) (AllocWr x.S x.W x.m0 [(g 32, 102400)]) st.data x.c x.np (g 32) x.cm x.n :=
    { frame := fun i hi ↦ by rw [hrsp]; exact (ownStk (hx.frS (by omega))).1
      below := hx.belowIn8 hrsp _
      closure := fun i hi ↦ by
        obtain ⟨q, hq, j, hj, e⟩ := closureByte (x := x) (j := i) (by omega)
        rw [e]; exact .inl (hx.wordsR q hq j hj).1
      nw := fun i hi ↦ .inl (hx.wordsR _ np_mem i hi).1
      inputs := fun i hi ↦ ownBlk (List.mem_singleton_self (g 32, 102400)) (Run.inRange_add hi)
      col := fun i hi ↦ .inl (hx.colOff _ (Run.inRange_add hi)).2 }
  -- the cut with the slots' array known
  have hA' : At2 k x.m0 48 x.Out (Hh x) c52s (P52 x) g st (rtRel x.Oth) := by
    refine hA.reshape (fun w hw i hi ↦ ?_) (fun q hq ↦ ?_) hA.p
    · rcases List.mem_append.mp hw with hw | hw
      · exact hA.m.known w hw i hi
      · simp only [slotWords, List.mem_singleton] at hw
        subst hw
        have h : WordAt st.data.dmem (x.sl + 8#64) 8 x.arr.toNat :=
          hws (x.sl + 8#64, x.arr.toNat) (by simp [Ctx.ws, fromCommittedWords, slotsWords])
        rw [← hb.2.2.2.2.1, ← h30] at h
        exact wordAt_known h i hi
    · exact (base_aliases_bounds (k := k) (d := st.data) (B := c52) hx (by rfl) rfl rfl hb
        fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact slotAlias rfl h30 h39).1 q hq
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc hrsp
  subst hpc
  refine (toRun (gather_spec hp hg0 hin)).monoR fun st' ⟨hpc', hcells, hsame, hregs, hkept, hdf'⟩ ↦ ?_
  · refine (hA'.ofPiece (B := c120) hpc' rfl rfl rfl (fun _ h ↦ h) (fun _ h ↦ h) hkept hsame
      (fun a h ↦ .inr (.inr (.inl (.inr (blk a h)))))
      (fun p hp ↦ ?_) (fun w hw ↦ ⟨c120_words_sub w hw, eval_avoids (env := c120.envAt k g st'.data) (env' := c52s.envAt k g d)
        (fun _ _ ↦ rfl) _
        (c120_words_pure w hw),
        fun i hi hin ↦ ?_⟩) (by decide)
      (base_aliases_bounds (k := k) (d := st'.data) (B := c120) hx (by rfl) rfl rfl hb
        fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact slotAlias rfl h30 h39).1
      (base_aliases_bounds (k := k) (d := st'.data) (B := c120) hx (by rfl) rfl rfl hb
        fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact slotAlias rfl h30 h39).2 rfl ⟨⟨hb, ht, ?_, hdf'.trans hdf, h30, h32,
        fun j hj ↦ hkept _ (hmap j hj), hnw, ?_, h39⟩, ?_⟩)
    · simp only [c120, base, swapRegs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hregs .rsp (by simp)).trans (hA.m.regs .rsp _ rfl)
      · exact (hregs .rbp (by simp)).trans (hA.m.regs .rbp _ rfl)
      · exact (hregs .rbx (by simp)).trans (hA.m.regs .rbx _ rfl)
      · exact (hregs .r15 (by simp)).trans ((hA.m.regs .r15 (.ptr 4 1000) rfl).trans (ptr_eval rfl))
      · exact (hregs .r12 (by simp)).trans ((hA.m.regs .r12 (.ptr 4 936) rfl).trans (ptr_eval rfl))
      · exact (hregs .r13 (by simp)).trans ((hA.m.regs .r13 (.ptr 4 904) rfl).trans (ptr_eval rfl))
    · obtain ⟨hr9, hfit⟩ := c120_words_fit w hw
      exact (hx.blockOff (blk _ hin)).1 (wordFixed hx hA' (by rfl) rfl hb hr9 hfit i hi)
    · exact hext.frame hx (Nat.le_of_lt ht.2.1) hsame fun a h hin ↦ (hx.blockOff (blk a h)).2.2.1 hin
    · exact hrt
    · exact inputs_of_cells hcells hn fun j hj ↦ hx.colSame hA rfl rfl f20 hH hj

end

end

end ProverAsm.Witness.X64.Tramp.Fc
