module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.MaxRun
public import ProverX64V3Clmul.Execute.CapFn.Values
public import ProverX64V3Clmul.Execute.ExecOnce.Steps4
public import ProverX64V3Clmul.Execute.ExecOnce.Call1229
public import ProverAsm.Commit.X64.Keep.PlanArith
public import ProverX64V3Clmul.Execute.WalkMem.RunJoin
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the result written (2854 to 2916)

The code writes the 296 bytes of `Some(Execution)`: the `Mem`'s and the `Run`'s words of the run's end, the memory's length
(`used.next_power_of_two()`) and one past the largest count.

- `HasW`: a word in memory; `resW`: the result's words and the ghosts that hold them;
- `RunWds`: the `Run`'s and the `Mem`'s words after the run, in the frame and in the ghosts 180 to 232;
- `ok_write`: from 2854 to 2916, `run.prof` `None`;
- `ok_moved`: the result's bytes against the `Mem` and the `Run` (`WalkMem.OkMoved`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (cmp_eq_nat)
open ProverX64V3Clmul.Execute.CapFn (ones_clz)
open ProverX64V3Clmul.Execute.WalkMem (OkMoved usize_of_word)
open ProverAsm.Contract.Prove (Moved)

@[expose] public section

/-- The word at `a` is `v`. -/
def HasW (d : DataMem) (a v : BitVec 64) : Prop := ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i)

/-- **The result's words**: each one's offset and the ghost that holds it. -/
def resW : List (Nat × Nat) :=
  [(0, 212), (8, 213), (16, 214), (24, 277), (32, 215), (40, 216), (48, 217)] ++
    (List.range 24).map (fun j ↦ (56 + 8 * j, 188 + j)) ++
    [(248, 182), (256, 183), (264, 184), (272, 276), (280, 187), (288, 231)]

/-- 2916 with the result's words. -/
def c2916R : Cut2 := { c2916 with words := wS2 ++ resW.map fun q ↦ ⟨1, q.1, 8, .var q.2⟩ }

/-- `Mem`'s highest access count, the low 4 bytes of its word. -/
def memCnt : Sym := .un (.bytes 0 4) .W64 (.var 232)

/-- One past the larger of the two counts. -/
def cntMaxS : Sym :=
  .ite (.and (.not (.cmp .ult .W32 memCnt (.var 275))) (.not (.cmp .eq .W32 memCnt (.var 275))))
    (.bin .add .W64 memCnt (.lit 1)) (.bin .add .W64 (.un .trunc .W32 (.var 275)) (.lit 1))

/-- `used.next_power_of_two()`. -/
def npoUS : Sym :=
  .ite (.not (.cmp .ult .W64 (.var 231) (.lit 2)))
    (.bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615)
      (.un .clz .W64 (.bin .add .W64 (.var 231) (.lit 18446744073709551615)))) (.lit 1)) (.lit 1)

def σRes : List (Nat × Sym) := [(276, cntMaxS), (277, npoUS)]

/-- What 2854's leaf writes: the trace's staging and the result. -/
def limOk : List (Nat × Nat × Nat) := [(0, 2648, 2840), (1, 0, 296)]

/-- **The `Run`'s and the `Mem`'s words after the run**, in the ghosts. -/
def RunWds (c : Call) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ q ∈ runRes ++ memRes, HasW d (c.fr.base + BitVec.ofNat 64 q.1) (g q.2)

end

public section

theorem ok_edge :
    edgeOk2 σRes c2854 c2916R 12 wv2854.S0 limE = true ∧ writesWithin wv2854.S0 limOk = true ∧
      c2916.words.all (fun w ↦ c2916R.words.contains w) = true ∧
      wv2854.S0.mem.all (fun _ ↦ true) = true := by
  decide +kernel

/-! ## Words -/

section
variable {d d1 : DataMem} {a b v w : BitVec 64}

theorem HasW.word (h : HasW d a v) : WordAt d a 8 v.toNat := wordAt_bytes v.isLt h

/-- A word has one value. -/
theorem HasW.eq (h : HasW d a v) {n : Nat} (hw : WordAt d a 8 n) : v = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h1 := h.word.2.symm.trans hw.2
  rw [BitVec.toNat_ofNat, ← h1, Nat.mod_eq_of_lt v.isLt]

theorem HasW.eqv (h : HasW d a v) (hw : WordAt d a 8 w.toNat) : v = w :=
  BitVec.eq_of_toNat_eq (h.word.2.symm.trans hw.2)

/-- **Words that two places share are bytes moved.** -/
theorem moved_words {m : Nat} {G : Nat → BitVec 64} (h1 : ∀ j < m, HasW d1 (a + BitVec.ofNat 64 (8 * j)) (G j))
    (h2 : ∀ j < m, HasW d (b + BitVec.ofNat 64 (8 * j)) (G j)) : Moved d1 d a b (8 * m) := fun i hi ↦ by
  have q1 := h1 (i / 8) (by omega) (i % 8) (Nat.mod_lt _ (by decide))
  have q2 := h2 (i / 8) (by omega) (i % 8) (Nat.mod_lt _ (by decide))
  rw [addr_add, Nat.div_add_mod] at q1 q2
  rw [q1, q2]

end

/-! ## The values -/

section
variable [Kraken.Labels] {E : Env}

/-- **One past the larger count.** -/
theorem cntMax_eval {a b : Nat} (ha : (E.vars 232).toNat % 2 ^ 32 = a) (hb : (E.vars 275).toNat = b) (hb32 : b < 2 ^ 32) :
    cntMaxS.eval E = BitVec.ofNat 64 (max a b + 1) := by
  have ha32 : a < 2 ^ 32 := ha ▸ Nat.mod_lt _ (by decide)
  have v1 : memCnt.eval E = BitVec.ofNat 64 a := by
    show BitVec.ofNat 64 ((E.vars 232).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 4)) = _
    rw [show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one, show 8 * 4 = 32 from rfl, ha]
  have v2 : E.vars 275 = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have v3 : (Sym.un .trunc .W32 (.var 275)).eval E = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    show (ext .W32 (low .W32 (E.vars 275))).toNat = _
    rw [toNat_ext, toNat_low, hb, show Width.W32.bits = 32 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt (by omega)]
  have h1 : CmpOp.apply .ult .W32 (memCnt.eval E) (E.vars 275) = decide (a < b) := by
    show (low .W32 _).ult (low .W32 _) = _
    unfold BitVec.ult
    rw [v1, v2, toNat_low, toNat_low, show Width.W32.bits = 32 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt ha32,
      Nat.mod_eq_of_lt hb32]
  have h2 : CmpOp.apply .eq .W32 (memCnt.eval E) (E.vars 275) = decide (a = b) := by
    show (low .W32 _ == low .W32 _) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, v1, v2, toNat_low, toNat_low,
      show Width.W32.bits = 32 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt ha32,
      Nat.mod_eq_of_lt hb32]
  show (if (!CmpOp.apply .ult .W32 (memCnt.eval E) (E.vars 275) && !CmpOp.apply .eq .W32 (memCnt.eval E) (E.vars 275)) = true
    then BinOp.apply .add .W64 (memCnt.eval E) (BitVec.ofNat 64 1)
    else BinOp.apply .add .W64 ((Sym.un .trunc .W32 (.var 275)).eval E) (BitVec.ofNat 64 1)) = _
  rw [h1, h2, idx_add v1 rfl, idx_add v3 rfl]
  by_cases h : a ≤ b
  · rw [ite_eq_right, Nat.max_eq_right h]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Decidable.not_not]
    omega
  · rw [ite_eq_left, Nat.max_eq_left (by omega)]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- **`next_power_of_two`** as the code computes it. -/
theorem npoU_eval {u : Nat} (hu : E.vars 231 = BitVec.ofNat 64 u) (h63 : u ≤ 2 ^ 63) :
    npoUS.eval E = BitVec.ofNat 64 u.nextPowerOfTwo := by
  have hc : CmpOp.apply .ult .W64 (E.vars 231) (BitVec.ofNat 64 2) = decide (u < 2) := by
    rw [ult64, hu, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (if (!CmpOp.apply .ult .W64 (E.vars 231) (BitVec.ofNat 64 2)) = true then
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615)
      (UnOp.apply .clz .W64 (BinOp.apply .add .W64 (E.vars 231) (BitVec.ofNat 64 18446744073709551615)))) (BitVec.ofNat 64 1)
    else BitVec.ofNat 64 1) = _
  rw [hc]
  by_cases h2 : u < 2
  · rw [decide_eq_true h2, ite_eq_right (by decide)]
    refine congrArg (BitVec.ofNat 64) (Eq.symm (Nat.nextPowerOfTwo_eq_iff.mpr ⟨by omega, Nat.isPowerOfTwo_one, fun k _ hk ↦ Nat.pos_of_isPowerOfTwo hk⟩))
  · have e1 : BinOp.apply .add .W64 (E.vars 231) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (u - 1) := by
      rw [idx_add hu rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hn : (BitVec.ofNat 64 (u - 1)).toNat = u - 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hne : BitVec.ofNat 64 (u - 1) ≠ 0#64 := fun h ↦ by
      have := congrArg BitVec.toNat h
      rw [hn] at this
      simp at this
      omega
    have hl : Nat.log2 (u - 1) < 63 := (Nat.log2_lt (by omega)).mpr (by omega)
    have hp : 1 ≤ 2 ^ (Nat.log2 (u - 1) + 1) := Nat.one_le_two_pow
    rw [decide_eq_false h2, ite_eq_left (show (!false) = true from rfl), e1, ProverAsm.Commit.X64.Keep.npo_log (by omega)]
    have e2 : BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (UnOp.apply .clz .W64 (BitVec.ofNat 64 (u - 1))) =
        BitVec.ofNat 64 (2 ^ (Nat.log2 (u - 1) + 1) - 1) := by
      have h := ones_clz hne
      rw [hn] at h
      rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [idx_add e2 rfl, Nat.sub_add_cancel hp]

end

/-! ## The step -/

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {bl : List Region} {g0 g : Nat → BitVec 64}
  {d1 : MachineData} {st : MachineState}

omit [Host] in
theorem cutX_ok : CutX c2854 [] ∧ CutX c2916R [] ∧ DropA c2916 :=
  ⟨⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩, ⟨rfl, rfl, by decide, rfl, fun _ hq ↦ hq⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The `Run`'s and the `Mem`'s words**, as 1230 states them. -/
theorem runWds_1230 {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtX k c X c1230 P g st) :
    RunWds c g st.data.dmem := fun q hq i hi ↦ by
  have hw : (⟨0, q.1, 8, .var q.2⟩ : Write) ∈ c1230.words :=
    List.mem_append_left _ (List.mem_map_of_mem (f := fun q : Nat × Nat ↦ (⟨0, q.1, 8, .var q.2⟩ : Write)) hq)
  have h1 := hA.m.known _ hw i hi
  rw [show (c1230.envAt k g st.data).base 0 = c.fr.base from
    (Env.base_eq (show (c1230.envAt k g st.data).regions[0]? = some (g 17, frameSize + 8) from rfl)).trans
      (hA.fixed.base_eq.trans rfl)] at h1
  rw [addr_add]
  exact h1

/-- **A cut with fewer words.** -/
theorem AtX.words {B : Cut2} {W : List Write} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtX k c X { B with words := W } P g st) (hw : ∀ w ∈ B.words, w ∈ W) : AtX k c X B P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with known := fun w h i hi ↦ hA.m.known w (hw w h) i hi }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **The memory of the drops is that at the cut.** -/
theorem AtX.anchor {B : Cut2} {K K' : BitVec 64 → Prop} (hA : AtX k c X B (PG c X Lr K g0 d1 bl) g st) :
    AtX k c X B (PG c X Lr K' g0 st.data bl) g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, ⟨hA.p.df, hA.p.rt, hA.p.ghosts, fun _ _ ↦ rfl⟩⟩

/-- **The result written** (2854 to 2916). `run.prof` is `None` (ghost 185), so its `free` is dead. -/
theorem ok_write (hp : Placed code k) (he : Entry c) (hX : XOff c X R)
    (h185 : g0 185 = BitVec.ofNat 64 18446744073709551615)
    (hA : AtX k c X c2854 (PG c X Lr (KRun c R) g0 d1 bl) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtX k c X c2916 (PX c X R Lr g0 st'.data bl) g' st' ∧
      (∀ q ∈ resW, HasW st'.data.dmem (c.res + BitVec.ofNat 64 q.1) (g' q.2)) ∧ (∀ j < 233, g' j = g0 j) ∧
      g' 276 = cntMaxS.eval (c2854.envAt k g st.data) ∧ g' 277 = npoUS.eval (c2854.envAt k g st.data) ∧
      ∀ a, KRun c R a ∨ InRegions bl a → st'.data.dmem.get? a = d1.dmem.get? a) st := by
  have hP := hA.p
  obtain ⟨o1, w1, ho, -⟩ := ok_edge
  have h85 : (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 185) (.lit 1)) (.lit 18446744073709551613)))
      (.not (.cmp .eq .W64 (.bin .sub .W64 (.var 185) (.lit 1)) (.lit 18446744073709551613)))).eval
        (c2854.envAt k g st.data) = true := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 185) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 18446744073709551613) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 185) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 18446744073709551613)) = true
    rw [hP.ghosts 185 (by decide), h185]
    decide
  refine At2.walk hp hA wv2854 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm', _, hpc⟩ ↦ .done _ ?_,
    fun st' ⟨_, hc', _⟩ ↦ absurd (h85.symm.trans hc'.1) (by decide), trivial⟩
  have hB := flat_edge he hX cutX_ok.1 cutX_ok.2.1 rfl rfl (σ := σRes) (by decide) hA hm' hpc o1 w1
    (krun_lim he hX cutX_ok.1 hA (L := limOk) (by decide))
  generalize hg' : gOf σRes (c2854.envAt k g st.data) = g' at hB
  have hB : AtX k c X c2916R (PG c X Lr (KRun c R) g0 d1 bl) g' st' := hB
  have hP' : PG c X Lr (KRun c R) g0 d1 bl g' st'.data := hB.p
  have hkn : ∀ w ∈ c2916.words, w ∈ c2916R.words := fun w hw ↦ List.contains_iff_mem.mp (List.all_eq_true.mp ho w hw)
  refine ⟨g', (AtX.words hB hkn).anchor, fun q hq i hi ↦ ?_, hP'.ghosts, ?_, ?_, hP'.same⟩
  · have hw : (⟨1, q.1, 8, .var q.2⟩ : Write) ∈ c2916R.words :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun q : Nat × Nat ↦ (⟨1, q.1, 8, .var q.2⟩ : Write)) hq)
    have h1 := hB.m.known _ hw i hi
    rw [show (c2916R.envAt k g' st'.data).base 1 = c.res from
      (Env.base_eq (show (c2916R.envAt k g' st'.data).regions[1]? = some (g' Reg64.rdi.idx, 296) from rfl)).trans
        (hB.fixed.regs .rdi)] at h1
    rw [addr_add]
    exact h1
  · rw [← hg']; rfl
  · rw [← hg']; rfl

omit [Host] in
/-- **The result's bytes against the `Mem` and the `Run`.** -/
theorem ok_moved {d0 d : DataMem} {g' : Nat → BitVec 64} (hW : RunWds c g0 d0)
    (hR : ∀ q ∈ resW, HasW d (c.res + BitVec.ofNat 64 q.1) (g' q.2)) (hg : ∀ j < 233, g' j = g0 j) {len n steps used : Nat}
    (h276 : g' 276 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (h277 : g' 277 = BitVec.ofNat 64 len) (hlen : len < 2 ^ 64)
    (hs : WordAt d0 (runA c + 264#64) 8 steps) (hu : WordAt d0 (memA c + 736#64) 8 used) :
    OkMoved d0 d c.res (memA c) (runA c) len n steps used := by
  have hm : ∀ {o j : Nat}, (o, j) ∈ runRes ++ memRes → HasW d0 (c.fr.base + BitVec.ofNat 64 o) (g0 j) := fun h ↦ hW _ h
  have hr : ∀ {o j : Nat}, (o, j) ∈ resW → j < 233 → HasW d (c.res + BitVec.ofNat 64 o) (g0 j) := fun h hj ↦ by
    have := hR _ h
    rwa [hg _ hj] at this
  have uw : ∀ {o j v : Nat}, (o, j) ∈ resW → g' j = BitVec.ofNat 64 v → v < 2 ^ 64 → UsizeAt d (off c.res o) v :=
    fun h he hv ↦ by
      have := (hR _ h).word
      rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
      exact usize_of_word this
  have ea : ∀ (x y : Nat), c.fr.base + BitVec.ofNat 64 x + BitVec.ofNat 64 y = c.fr.base + BitVec.ofNat 64 (x + y) :=
    fun x y ↦ addr_add _ _ _
  have hs' := (hm (o := 1072) (j := 187) (by decide)).eq (by
    rw [show c.fr.base + BitVec.ofNat 64 1072 = runA c + 264#64 from (addr_add _ 808 264).symm]; exact hs)
  have hu' := (hm (o := 2232) (j := 231) (by decide)).eq (by
    rw [show c.fr.base + BitVec.ofNat 64 2232 = memA c + 736#64 from (addr_add _ 1496 736).symm]; exact hu)
  have lt8 : ∀ {a : BitVec 64} {v : Nat}, WordAt d0 a 8 v → v < 2 ^ 64 := fun h ↦ h.2 ▸ ProverAsm.Runtime.wordOf_lt_pow _ _ 8
  refine ⟨?_, uw (by decide) h277 hlen, ?_, ?_, ?_, uw (by decide) h276 hn,
    uw (o := 280) (j := 187) (by decide) ((hg _ (by decide)).trans hs') (lt8 hs),
    uw (o := 288) (j := 231) (by decide) ((hg _ (by decide)).trans hu') (lt8 hu)⟩
  · refine moved_words (m := 3) (G := fun j ↦ g0 (212 + j)) (fun j hj ↦ ?_) fun j hj ↦ ?_
    · rw [show memA c = c.fr.base + BitVec.ofNat 64 1496 from rfl, ea]
      exact hm (by interval_cases j <;> decide)
    · exact hr (o := 8 * j) (by interval_cases j <;> decide) (by omega)
  · refine moved_words (m := 3) (G := fun j ↦ g0 (215 + j)) (fun j hj ↦ ?_) fun j hj ↦ ?_
    · rw [show off (memA c) 24 = c.fr.base + BitVec.ofNat 64 1520 from ea _ _, ea]
      exact hm (by interval_cases j <;> decide)
    · rw [show off c.res 32 + BitVec.ofNat 64 (8 * j) = c.res + BitVec.ofNat 64 (32 + 8 * j) from addr_add _ _ _]
      exact hr (by interval_cases j <;> decide) (by omega)
  · refine moved_words (m := 24) (G := fun j ↦ g0 (188 + j)) (fun j hj ↦ ?_) fun j hj ↦ ?_
    · rw [show off (runA c) 48 = c.fr.base + BitVec.ofNat 64 856 from ea _ _, ea]
      exact hm (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
    · rw [show off c.res 56 + BitVec.ofNat 64 (8 * j) = c.res + BitVec.ofNat 64 (56 + 8 * j) from addr_add _ _ _]
      exact hr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
        (by omega)
  · refine moved_words (m := 3) (G := fun j ↦ g0 (182 + j)) (fun j hj ↦ ?_) fun j hj ↦ ?_
    · rw [show off (runA c) 24 = c.fr.base + BitVec.ofNat 64 832 from ea _ _, ea]
      exact hm (by interval_cases j <;> decide)
    · rw [show off c.res 248 + BitVec.ofNat 64 (8 * j) = c.res + BitVec.ofNat 64 (248 + 8 * j) from addr_add _ _ _]
      exact hr (by interval_cases j <;> decide) (by omega)

#guard_axioms ok_write
#guard_axioms ok_moved

end

end ProverX64V3Clmul.Execute.ExecOnce
