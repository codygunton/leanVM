module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Inner
public import ProverX64V3Clmul.Runtime.StopCall
public import ProverX64V3Clmul.Pool.Basic

/-!
# An iteration of `quad_sums` on the machine (x86-64)

`inner_step`: from `.LRoundAdd_33` (directive 289) in a state whose regions are `innerEnv` (the
frame from RSP, the twelve row regions at `rb`), the machine reaches directive 289 or 653 (as R11
reaches `1`), with RAX four on, R11 one less, the other registers but RDX, R13, R14 kept, the
frame changed only where `wInner` writes, every other byte kept, and each accumulator word the
old one plus its slot of the pairs' products (`accW_after`), the pairs `quadTerms`' (`termS`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverAsm.Runtime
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
  · simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range]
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
      split_ifs at hb with h0 h1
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
  simp [Env.base, innerEnv_regions, hi, show i + 1 < 13 by omega]

omit [Host] in
theorem innerEnv_base0 [Kraken.Labels] {d : MachineData} {rb : ℕ → BitVec 64} :
    (innerEnv d rb).base 0 = reg d .rsp := by
  simp [Env.base, innerEnv_regions]

omit [Host] in
theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | a :: l, h => ⟨h a (List.mem_cons_self ..), allOf_of_forall fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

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
    · simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_setWidth, BitVec.toNat_and,
        BitVec.toNat_add, BitVec.toNat_ofInt]
      norm_num
      rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_setWidth, BitVec.toNat_and,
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


theorem pairW_eval [Kraken.Labels] {env : Env} {m s a e : Nat} (hm : m < 8) (hs : s < 2) (ha : a < 3)
    (he : e < 4) : (pairW m s a e).eval env = pairV env m s e a := by
  have h := pair_sym m hm a ha e he
  unfold pairV
  split_ifs with h0
  · subst h0; exact XorForm.eval_eq_of_check env h.1
  · obtain rfl : s = 1 := by omega
    exact XorForm.eval_eq_of_check env h.2

theorem memW_acc [Kraken.Labels] {env : Env} {m t w : Nat} (hm : m < 8) (ht : t < 5) (hw : w < 4) :
    (memW (accOff m t w)).eval env = accAfter env m t w := by
  rw [XorForm.eval_eq_of_checkA env (acc_sym m hm t ht w hw), accAfter]
  exact eval_accOut ht (fun e he a ha ↦ pairW_eval hm (by decide) ha he)
    (fun e he b hb ↦ pairW_eval hm (by decide) hb he) hw

/-- **An iteration of `quad_sums`**: from directive 289, `InnerPost`. -/
theorem inner_step (hp : Placed code k) (hdk : DfKept) {rb : ℕ → BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 289)) (h : InnerOk st.data rb) {R : MachineState → Prop}
    (cont : ∀ st', InnerPost k st.data rb st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := innerEnv_wf h
  refine (walk_df hp hdk inner_leaves hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc (match_inner h)).bind fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  set env := innerEnv st.data rb
  have hb0 : env.regions[0]? = some (reg st.data .rsp, frameLocals) := by
    simp [env, innerEnv_regions]
  -- Every leaf has `wInner.S0`; what differs is the condition and the stop.
  obtain ⟨hrax, hr11, hregs⟩ := inner_regs
  have hc : innerCond.eval env = !(reg st.data .r11 - 1#64 == 0#64) := by
    simp only [innerCond, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq]
    rfl
  have post : Match env wInner.S0 st'.data →
      ((st'.pc = Host.addrOf (k + 289) ∧ reg st.data .r11 - 1#64 ≠ 0#64) ∨
        (st'.pc = Host.addrOf (k + 653) ∧ reg st.data .r11 - 1#64 = 0#64)) →
      InnerPost k st.data rb st' := by
    intro hm hpc'
    refine ⟨hpc', hdf, ?_, ?_, fun r h1 h2 h3 h4 h5 ↦ ?_, hm.kept_ro hwf, ?_, ?_⟩
    · rw [NativeRustcX64.reg, hm.regs .rax _ hrax]
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rfl
    · rw [NativeRustcX64.reg, hm.regs .r11 _ hr11]
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rfl
    · exact hm.regs r _ (hregs r (mem_allRegs r) h1 h2 h3 h4 h5)
    · refine fun a ha ↦ hm.sameOutside_ro hwf a fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ha ?_
      obtain ⟨hr, hlo, hhi, hsrc, hbc⟩ := inner_writes w hw
      rw [hr, hb0] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      have hnw := h.fNw
      unfold NoWrap at hnw
      refine ⟨a.toNat - (reg st.data .rsp).toNat, by omega, by omega, by omega, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · intro m hm8 t ht w hw
      have := hm.bytesAt_write hb0 (o := accOff m t w) (n := 8) (v := memW (accOff m t w))
        (by unfold accOff frameLocals; omega) (fun i hi ↦ inner_accW m hm8 t ht w hw i hi)
      rwa [memW_acc hm8 ht hw] at this
  simp only [inner_leaves, Option.some.injEq, List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · obtain ⟨hm, hcs, hpc'⟩ := hh
    have hcv : innerCond.eval env = true := hcs.1
    rw [hc] at hcv
    exact cont st' (post hm (.inl ⟨hpc', by simpa using hcv⟩))
  · obtain ⟨hm, hcs, hpc'⟩ := hh
    have hcv : innerCond.eval env = false := hcs.1
    rw [hc] at hcv
    exact cont st' (post hm (.inr ⟨hpc', by simpa using hcv⟩))

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
