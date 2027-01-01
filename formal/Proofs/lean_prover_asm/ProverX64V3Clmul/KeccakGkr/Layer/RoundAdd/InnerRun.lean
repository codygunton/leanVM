module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Inner
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Trace.Common
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import ProverX64V3Clmul.Pool.Basic

/-!
# An iteration of `quad_sums` on the machine (x86-64)

`inner_step`: from `.LRoundAdd_33` (directive 289) in a state whose regions are `innerEnv` (the
frame from RSP, the twelve row regions at `rb`), the machine reaches directive 289 or 653 (as R11
reaches `1`), with RAX four on, R11 one less, the other registers but RDX, R13, R14 kept, the
frame changed only in `innerScratch`, every other byte kept, and each accumulator word the
old one plus its slot of the pairs' products (`accW_after`), the pairs `quadTerms`' (`termS`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift walk_dfR)
open ProverAsm.Model.KeccakGkr.Clmul (lo hi)

@[expose] public section

/-- The iteration's regions: the frame from RSP, the twelve row regions at `rb`. -/
def innerRegions (d : MachineData) (rb : ℕ → BitVec 64) : List (BitVec 64 × Nat) :=
  (reg d .rsp, frameLocals) :: (List.range 12).map fun i ↦ (rb i, rowBytes)

/-- The iteration's environment, the row regions read-only. -/
def innerEnv [Kraken.Labels] (d : MachineData) (rb : ℕ → BitVec 64) : Env :=
  { Env.ofMachine d (innerRegions d rb) with roRegions := List.range' 1 12 }

/-- **What the iteration needs**: RSP 32-aligned; the regions mapped, not wrapping, the frame apart
from the rows; the row regions where `rowBases` (plus RAX's words) put them. -/
structure InnerOk [Kraken.Labels] (d : MachineData) (rb : ℕ → BitVec 64) : Prop where
  rsp : (reg d .rsp).toNat % 32 = 0
  fMap : Mapped d.dmem (reg d .rsp) frameLocals
  fNw : NoWrap (reg d .rsp) frameLocals
  rMap : ∀ i < 12, Mapped d.dmem (rb i) rowBytes
  rNw : ∀ i < 12, NoWrap (rb i) rowBytes
  apart : ∀ i < 12, Apart (reg d .rsp) frameLocals (rb i) rowBytes
  base : ∀ i < 12, (ixS (rowBases.getD i (.lit 0))).eval (innerEnv d rb) = rb i

/-- The pairs' words, by the iteration's terms: left (`s = 0`) or right side of pair `m`, entry
`e`, word `a`. -/
def pairV [Kraken.Labels] (env : Env) (m s : Nat) (e a : Nat) : BitVec 64 :=
  if s = 0 then (termS m a e).1.eval env else (termS m a e).2.eval env

/-- **Accumulator `m`'s word `w` of slot `t` after the iteration.** -/
def accAfter [Kraken.Labels] (env : Env) (m t w : Nat) : BitVec 64 :=
  env.load 0 (accOff m t w) 8 ^^^ (if w % 2 = 0 then lo else hi)
    (slot (pairV env m 0 (2 * (w / 2))) (pairV env m 1 (2 * (w / 2))) t ^^^
      slot (pairV env m 0 (2 * (w / 2) + 1)) (pairV env m 1 (2 * (w / 2) + 1)) t)


/-- The frame bytes the iteration may write: from `160`, below the sources (`656`) or from `1056`,
below the broadcast constants (`4192`) or from `4320`. -/
def innerScratch (sp a : BitVec 64) : Prop :=
  ∃ o, 160 ≤ o ∧ o < frameLocals ∧ (o < 656 ∨ 1056 ≤ o) ∧ (o < 4192 ∨ 4320 ≤ o) ∧
    a = sp + BitVec.ofNat 64 o

/-- **After an iteration**, from `d` with the row regions at `rb`. -/
structure InnerPost [Host] (k : Nat) (d : MachineData) (rb : ℕ → BitVec 64) (st : MachineState) :
    Prop where
  pc : (st.pc = Host.addrOf (k + 289) ∧ reg d .r11 - 1#64 ≠ 0#64) ∨
    (st.pc = Host.addrOf (k + 653) ∧ reg d .r11 - 1#64 = 0#64)
  df : st.data.df = d.df
  rax : reg st.data .rax = 4#64 + reg d .rax
  r11 : reg st.data .r11 = reg d .r11 - 1#64
  regs : ∀ r, r ≠ .rax → r ≠ .r11 → r ≠ .rdx → r ≠ .r13 → r ≠ .r14 → reg st.data r = reg d r
  kept : Kept d.dmem st.data.dmem
  same : SameOutside d.dmem st.data.dmem (innerScratch (reg d .rsp))
  acc : ∀ m < 8, ∀ t < 5, ∀ w < 4, BytesAt st.data.dmem (reg d .rsp + BitVec.ofNat 64 (accOff m t w))
    ((List.range 8).map (byteOf (accAfter (innerEnv d rb) m t w)))

end

public section

variable [Host] {k : Nat}

omit [Host] in
theorem innerEnv_regions [Kraken.Labels] {d : MachineData} {rb : ℕ → BitVec 64} {r : Nat} :
    (innerEnv d rb).regions[r]? =
      if r = 0 then some (reg d .rsp, frameLocals)
      else if r < 13 then some (rb (r - 1), rowBytes) else none := by
  simp only [innerEnv, Env.ofMachine, innerRegions]
  rcases r with _ | r
  · simp
  · simp only [List.getElem?_cons_succ, List.getElem?_map]
    by_cases h : r < 12
    · simp [h, show r + 1 < 13 by omega]
    · simp [h, show ¬ r + 1 < 13 by omega]

omit [Host] in
theorem innerEnv_wf [Kraken.Labels] {d : MachineData} {rb : ℕ → BitVec 64} (h : InnerOk d rb) :
    (innerEnv d rb).WFRo where
  noWrap r b n hb := by
    rw [innerEnv_regions] at hb
    split_ifs at hb with h0 h1
    · cases hb; exact h.fNw
    · cases hb; exact h.rNw _ (by omega)
  mapped r b n hb := by
    rw [innerEnv_regions] at hb
    split_ifs at hb with h0 h1
    · cases hb; exact h.fMap
    · cases hb; exact h.rMap _ (by omega)
  disjointOf r r' b b' n n' hro hne hb hb' := by
    have hr0 : r = 0 := by
      by_contra hr
      rw [innerEnv_regions] at hb
      split_ifs at hb with h0
      exact hro (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    subst hr0
    rw [innerEnv_regions] at hb hb'
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    split_ifs at hb' with h0 h1
    · exact absurd h0.symm hne
    · cases hb'; exact h.apart _ (by omega)

omit [Host] in
theorem innerEnv_base [Kraken.Labels] {d : MachineData} {rb : ℕ → BitVec 64} {i : Nat}
    (hi : i < 12) : (innerEnv d rb).base (i + 1) = rb i := by
  simp [Env.base, innerEnv_regions, show i + 1 < 13 by omega]

omit [Host] in
theorem innerEnv_base0 [Kraken.Labels] {d : MachineData} {rb : ℕ → BitVec 64} :
    (innerEnv d rb).base 0 = reg d .rsp := by
  simp [Env.base, innerEnv_regions]

omit [Host] in
theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a (List.mem_cons_self ..), allOf_of_forall fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

omit [Host] in
theorem allOf_map_range {α : Type} {P : α → Prop} {f : ℕ → α} {n : ℕ}
    (h : ∀ i < n, P (f i)) : AllOf P ((List.range n).map f) :=
  allOf_of_forall fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i (List.mem_range.mp hi)

omit [Host] in
theorem match_inner [Kraken.Labels] {d : MachineData} {rb : ℕ → BitVec 64} (h : InnerOk d rb) :
    Match (innerEnv d rb) innerS d := by
  have hal : ∀ n ∈ [32, 16], ((alignFact 0 n).1.eval (innerEnv d rb)).toNat < (alignFact 0 n).2 := by
    intro n hn
    have h32 := h.rsp
    simp only [alignFact, Sym.eval, BinOp.apply, innerEnv_base0]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and,
        BitVec.toNat_add, BitVec.toNat_ofInt]
      norm_num
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and,
        BitVec.toNat_add, BitVec.toNat_ofInt]
      norm_num
      rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  refine match_ofMachine_ro (sregions := frameLocals :: List.replicate 12 rowBytes)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial trivial
    ⟨hal 32 (by simp), hal 16 (by simp), trivial⟩ ?_
  refine ⟨?_, ?_⟩
  · show reg d .rsp = (innerEnv d rb).base 0 + BitVec.ofInt 64 0
    rw [innerEnv_base0]; simp
  · rw [show rowBases.zipIdx.map (fun (b, i) ↦ (ixS b, i + 1, (0 : Int))) =
        (List.range 12).map fun i ↦ (ixS (rowBases.getD i (.lit 0)), i + 1, (0 : Int)) from rfl]
    refine allOf_map_range fun i hi ↦ ?_
    change _ = (innerEnv d rb).base _ + _
    rw [innerEnv_base hi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h.base i hi


omit [Host] in
theorem pairW_eval [Kraken.Labels] {env : Env} {m s a e : Nat} (hm : m < 8) (hs : s < 2) (ha : a < 3)
    (he : e < 4) : (pairW m s a e).eval env = pairV env m s e a := by
  have h := pair_sym m hm a ha e he
  unfold pairV
  split_ifs with h0
  · subst h0; exact XorForm.eval_eq_of_check env h.1
  · obtain rfl : s = 1 := by omega
    exact XorForm.eval_eq_of_check env h.2

omit [Host] in
/-- An accumulator's word at the end, from the frame at `594` (`env'`): the pairs' words `pairV` there, the accumulators as they were. -/
theorem memW_acc [Kraken.Labels] {env env' : Env} {m t w : Nat} (hm : m < 8) (ht : t < 5) (hw : w < 4)
    (hp : ∀ s < 2, ∀ a < 3, ∀ e < 4, env'.load 0 (pairOff m s a e) 8 = pairV env m s e a)
    (ha : env'.load 0 (accOff m t w) 8 = env.load 0 (accOff m t w) 8) :
    (memW wAcc.S0 (accOff m t w)).eval env' = accAfter env m t w := by
  rw [XorForm.eval_eq_of_check env' (acc_sym m hm t ht w hw), accAfter, ← ha]
  exact eval_accOut ht (fun e he a ha ↦ hp 0 (by decide) a ha e he) (fun e he b hb ↦ hp 1 (by decide) b hb e he) hw

omit [Host] in
/-- The writes of a walk in the frame are `innerScratch`'s bytes. -/
theorem scratch_of_writes [Kraken.Labels] {env : Env} (hwf : env.WFRo) {S : SState} {m : MachineData} (hm : Match env S m) {sp : BitVec 64}
    (hb : env.regions[0]? = some (sp, frameLocals)) (hN : NoWrap sp frameLocals) (hw : ∀ w ∈ S.mem, wrFr w = true) :
    SameOutside env.mem0 m.dmem (innerScratch sp) := fun a ha ↦ by
  refine hm.sameOutside_ro hwf a fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ ha ?_
  obtain ⟨hr, hlo, hhi, hsrc, hbc⟩ := wrFr_iff (hw w hw')
  rw [hr, hb] at hb'
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb' |> Prod.mk.inj
  unfold NoWrap at hN
  refine ⟨a.toNat - sp.toNat, by omega, by omega, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- The start of `wAcc` describes the machine at `594`. -/
theorem match_acc [Kraken.Labels] {d : MachineData} (hal : (reg d .rsp).toNat % 32 = 0) (hdx : reg d .rdx = reg d .rsp + BitVec.ofInt 64 2784)
    (h13 : reg d .r13 = reg d .rsp + BitVec.ofInt 64 1376) (h14 : reg d .r14 = 1280#64) :
    Match (Env.ofMachine d [(reg d .rsp, frameLocals)]) accS d := by
  have hb : (Env.ofMachine d [(reg d .rsp, frameLocals)]).base 0 = reg d .rsp := Env.base_eq (n := frameLocals) rfl
  refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, ?_, ?_, h14, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial
  · show reg d .rsp = Env.base _ 0 + BitVec.ofInt 64 0
    rw [hb]; simp
  · show reg d .rdx = Env.base _ 0 + _
    rw [hb]; exact hdx
  · show reg d .r13 = Env.base _ 0 + _
    rw [hb]; exact h13
  · simp only [alignFact, Sym.eval, BinOp.apply, hb]
    simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and,
      BitVec.toNat_add, BitVec.toNat_ofInt]
    norm_num
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [alignFact, Sym.eval, BinOp.apply, hb]
    simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and,
      BitVec.toNat_add, BitVec.toNat_ofInt]
    norm_num
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- **An iteration of `quad_sums`**: from directive 289, `InnerPost`. -/
theorem inner_step (hp : Placed code k) {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlt : Lift tr Rd Wr) {rb : ℕ → BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 289))
    (h : InnerOk st.data rb) (hin : EnvIn Rd Wr (innerEnv st.data rb)) {R : MachineState → Prop}
    (cont : ∀ st', InnerPost k st.data rb st' → Eventually tr R st') : Eventually tr R st := by
  have hwf := innerEnv_wf h
  -- the pairs
  refine (walk_dfR hp hlt pairs_leaves hwf hin (fun lf hlf ↦ by
    obtain rfl := List.mem_singleton.mp hlf; trivial) hpc (match_inner h)).bindR fun st1 ⟨lf, hlf, ⟨hm1, _, hpc1⟩, hdf1⟩ ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hb0 : (innerEnv st.data rb).regions[0]? = some (reg st.data .rsp, frameLocals) := by simp [innerEnv_regions]
  have hbase := innerEnv_base0 (d := st.data) (rb := rb)
  obtain ⟨hdx, h13, h14, hrg⟩ := pairs_regs
  have r1 : ∀ r, r ≠ .rdx → r ≠ .r13 → r ≠ .r14 → reg st1.data r = reg st.data r := fun r h1 h2 h3 ↦ by
    exact hm1.regs r _ (hrg r (mem_allRegs r) h1 h2 h3)
  have hsp1 := r1 .rsp (by decide) (by decide) (by decide)
  have k1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have s1 : SameOutside st.data.dmem st1.data.dmem (innerScratch (reg st.data .rsp)) :=
    scratch_of_writes hwf hm1 hb0 h.fNw fun w hw ↦ (pairs_writes w hw).1
  have hN := h.fNw
  unfold NoWrap at hN
  -- the accumulators
  have m2 := match_acc (d := st1.data) (by rw [hsp1]; exact h.rsp)
    ((frPtr_eval hm1 hdx).trans (by rw [hsp1]; rfl))
    ((frPtr_eval hm1 h13).trans (by rw [hsp1]; rfl)) (hm1.regs .r14 _ h14)
  have hb2 : (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]).regions[0]? = some (reg st.data .rsp, frameLocals) := by
    rw [hsp1]; rfl
  have hbase2 : (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]).base 0 = reg st.data .rsp := Env.base_eq hb2
  have hg2 : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]).regions[r]? = some (b, n) →
      r = 0 ∧ b = reg st.data .rsp ∧ n = frameLocals := fun {r b n} hb ↦ by
    cases r with
    | zero => rw [hb2] at hb; cases hb; exact ⟨rfl, rfl, rfl⟩
    | succ r => cases hb
  have hwf2 : (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]).WFRo :=
    ⟨fun r b n hb ↦ by obtain ⟨-, rfl, rfl⟩ := hg2 hb; exact h.fNw,
      fun r b n hb ↦ by obtain ⟨-, rfl, rfl⟩ := hg2 hb; exact fun i hi ↦ k1 _ (h.fMap i hi),
      fun r r' b b' n n' _ hne hb hb' ↦ absurd ((hg2 hb).1.trans (hg2 hb').1.symm) hne⟩
  have hin2 : EnvIn Rd Wr (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]) := fun r b n hb i hi ↦ by
    obtain ⟨-, rfl, rfl⟩ := hg2 hb
    exact ⟨(hin 0 _ _ hb0 i hi).1, fun _ ↦ (hin 0 _ _ hb0 i hi).2 (by simp [innerEnv])⟩
  refine (walk_dfR hp hlt acc_leaves hwf2 hin2 (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc1 m2).bindR fun st' ⟨lf, hlf, hh, hdf2⟩ ↦ ?_
  -- the frame's words at `594`
  have hpairs : ∀ m < 8, ∀ s < 2, ∀ a < 3, ∀ e < 4,
      (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]).load 0 (pairOff m s a e) 8 = pairV (innerEnv st.data rb) m s e a :=
    fun m hm s hs a ha e he ↦ by
      have hoff : pairOff m s a e = 2624 + 8 * (24 * m + 12 * s + 4 * a + e) := by unfold pairOff; omega
      have := hm1.bytesAt_write hb0 (o := pairOff m s a e) (n := 8) (v := pairW m s a e)
        (by unfold pairOff frameLocals; omega) (fun i hi ↦ by
          show _ = some (memW wPairs.S0 _, i)
          rw [hoff]; exact pairs_whole _ (by omega) i hi)
      rw [pairW_eval hm hs ha he] at this
      rw [ProverX64V3Clmul.Trace.eval_load (by rw [hbase2]; exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt this), ProverX64V3Clmul.Trace.ofNat_toNat']
  have haccs : ∀ m < 8, ∀ t < 5, ∀ w < 4, (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]).load 0 (accOff m t w) 8 =
      (innerEnv st.data rb).load 0 (accOff m t w) 8 := fun m hm t ht w hw ↦ by
    unfold Env.load
    rw [hbase2, hbase]
    congr 2
    refine List.map_congr_left fun i hi ↦ ?_
    have hi := List.mem_range.mp hi
    suffices key : st1.data.dmem.get? (reg st.data .rsp + BitVec.ofNat 64 (accOff m t w + i)) = st.data.dmem.get? (reg st.data .rsp + BitVec.ofNat 64 (accOff m t w + i)) from
      congrArg (·.getD 0) key
    refine hm1.sameOutside_ro hwf _ fun ⟨w', hw', b, sz, hb', h1, h2⟩ ↦ ?_
    obtain ⟨hf, ho⟩ := pairs_writes w' hw'
    obtain ⟨hr, -, hhi, -, -⟩ := wrFr_iff hf
    rw [hr, hb0] at hb'
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb' |> Prod.mk.inj
    have ha : accOff m t w + i < 2496 ∧ 1216 ≤ accOff m t w := by unfold accOff; omega
    unfold frameLocals at hN
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  -- Every leaf has `wAcc.S0`; what differs is the condition and the stop.
  obtain ⟨hrax, hr11, hregs⟩ := acc_regs
  have e11 := r1 .r11 (by decide) (by decide) (by decide)
  have hc : innerCond.eval (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]) = !(reg st.data .r11 - 1#64 == 0#64) := by
    rw [← e11]
    simp only [innerCond, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq]
    rfl
  have post : Match (Env.ofMachine st1.data [(reg st1.data .rsp, frameLocals)]) wAcc.S0 st'.data →
      ((st'.pc = Host.addrOf (k + 289) ∧ reg st.data .r11 - 1#64 ≠ 0#64) ∨
        (st'.pc = Host.addrOf (k + 653) ∧ reg st.data .r11 - 1#64 = 0#64)) →
      InnerPost k st.data rb st' := by
    intro hm hpc'
    refine ⟨hpc', hdf2.trans hdf1, ?_, ?_, fun r h1 h2 h3 h4 h5 ↦ ?_, fun q hq ↦ hm.kept_ro hwf2 q (k1 q hq), fun q hq ↦ ?_, ?_⟩
    · rw [NativeRustcX64.reg, hm.regs .rax _ hrax, ← r1 .rax (by decide) (by decide) (by decide)]
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rfl
    · rw [NativeRustcX64.reg, hm.regs .r11 _ hr11, ← e11]
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rfl
    · rw [← r1 r h3 h4 h5]
      rcases hregs r (mem_allRegs r) h1 h2 h3 h4 h5 with h' | ⟨rfl, h'⟩
      · exact hm.regs r _ h'
      · refine (hm.regs .rsp _ h').trans ?_
        show Env.base _ 0 + BitVec.ofInt 64 0 = _
        rw [hbase2, hsp1]; exact BitVec.add_zero _
    · exact (scratch_of_writes hwf2 hm hb2 h.fNw acc_writes q hq).trans (s1 q hq)
    · intro m hm8 t ht w hw
      have := hm.bytesAt_write hb2 (o := accOff m t w) (n := 8) (v := memW wAcc.S0 (accOff m t w))
        (by unfold accOff frameLocals; omega) (fun i hi ↦ acc_whole m hm8 t ht w hw i hi)
      rwa [memW_acc hm8 ht hw (hpairs m hm8) (haccs m hm8 t ht w hw)] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · obtain ⟨hm, hcs, hpc'⟩ := hh
    have hcv : innerCond.eval _ = true := hcs.1
    rw [hc] at hcv
    exact cont st' (post hm (.inl ⟨hpc', by simpa using hcv⟩))
  · obtain ⟨hm, hcs, hpc'⟩ := hh
    have hcv : innerCond.eval _ = false := hcs.1
    rw [hc] at hcv
    exact cont st' (post hm (.inr ⟨hpc', by simpa using hcv⟩))

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
