module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.NextMul
public import ProverX64V3Clmul.KeccakGkr.SlotFold.NextContract
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Zero
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.NextMul

/-!
# `slot_sumcheck`'s `FlatMap::next` meets its contract

`next_spec`: `NextSpec`. From the entry (`at_entry`), the walk `wEntry` (`edgeEntry`) returns
`None` once the `64 P` entries are out, else reaches the next pair (`rC`, `edgeR`) or the entry's
cut `nC` with the front's next index; from `nC` the product's qwords (`edgeN`, cut `aC`), then the
entry stored (`edgeA`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open LeanVM.Parameters
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome toNat_sub_of_le toNat_add_of_lt inRange_num)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (item pairAt FmAt NextPre NextPost NextSpec nextTable)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi get?_of_wordAt)

set_option Elab.async false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

@[expose] public section

/-- No outer memory: `next` calls nothing. -/
def NoOut : BitVec 64 → Prop := fun _ ↦ False

/-- No heap. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The bytes `next` writes: its stack below RSP, the result and the iterator. -/
abbrev Ar (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 8 p ∨ InRange (reg m0 .rdi) 32 p ∨ InRange (reg m0 .rsi) 120 p

/-- The table's pairs. -/
abbrev pairs (tab : List E) : Nat := tab.length / 128

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 8 labs

/-- `next`'s return: its postcondition at the caller's return address. -/
def Done [Kraken.Labels] (T cp : BitVec 64) (tab : List E) (c : E) (k : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NextPost T cp tab c k m0 st.data

/-- **At the next pair** (`rC`): `k` a multiple of `64` below `64 P`, `&c` and the pair in ghosts
`19` and `20`, the iterator's bytes past its front the entry's. -/
structure PR [Kraken.Labels] (T cp : BitVec 64) (tab : List E) (k : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k64 : k % 64 = 0
  lt : k < 64 * pairs tab
  g18 : g 18 = addrOf nextTable
  g19 : g 19 = cp
  g20 : g 20 = pairAt T (k / 64)
  df : d.df = m0.df
  keep : ∀ i, 8 ≤ i → i < 120 →
    d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i)
  mem : SameOutside m0.dmem d.dmem (Ar m0)

/-- Entry `k`'s two halves' indices in the table. -/
abbrev loIdx (k : Nat) : Nat := 128 * (k / 64) + k % 64
abbrev hiIdx (k : Nat) : Nat := 128 * (k / 64) + 64 + k % 64

/-- **At entry `k`** (`nC`): `lo`'s and `hi`'s addresses in ghosts `21`, `22`, the iterator after
`k + 1` entries. -/
structure PN [Kraken.Labels] (T cp : BitVec 64) (tab : List E) (c : E) (k : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  lt : k < 64 * pairs tab
  g18 : g 18 = addrOf nextTable
  g21 : g 21 = T + BitVec.ofNat 64 (24 * loIdx k)
  g22 : g 22 = T + BitVec.ofNat 64 (24 * hiIdx k)
  df : d.df = m0.df
  it : FmAt d.dmem (reg m0 .rsi) T cp (pairs tab) c (k + 1)
  mem : SameOutside m0.dmem d.dmem (Ar m0)

/-- **Before the reduction** (`aC`): `lo`'s limbs and the unreduced product's qwords. -/
structure PA [Kraken.Labels] (T cp : BitVec 64) (tab : List E) (c : E) (k : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  lt : k < 64 * pairs tab
  g18 : g 18 = addrOf nextTable
  df : d.df = m0.df
  it : FmAt d.dmem (reg m0 .rsi) T cp (pairs tab) c (k + 1)
  vals : AVals g (ProverAsm.Mle.F192.ofE (tab.getD (loIdx k) 0))
    (mulUnreduced (ProverAsm.Mle.F192.ofE c) ((ProverAsm.Mle.F192.ofE (tab.getD (loIdx k) 0)).add
      (ProverAsm.Mle.F192.ofE (tab.getD (hiIdx k) 0))))
  mem : SameOutside m0.dmem d.dmem (Ar m0)

/-- The precondition's ranges, as numbers. -/
structure Nums [Kraken.Labels] (T cp : BitVec 64) (tab : List E) (m0 : MachineData) : Prop where
  stack : 8 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64
  out : (reg m0 .rdi).toNat + 32 ≤ 2 ^ 64
  it : (reg m0 .rsi).toNat + 120 ≤ 2 ^ 64
  tw : T.toNat + 24 * tab.length ≤ 2 ^ 64
  c : cp.toNat + 24 ≤ 2 ^ 64
  tb : (addrOf nextTable).toNat + 16 ≤ 2 ^ 64
  o_i : Apart (reg m0 .rdi) 32 (reg m0 .rsi) 120
  o_s : Apart (reg m0 .rdi) 32 (rspOf m0 - 8#64) 16
  o_t : Apart (reg m0 .rdi) 32 T (24 * tab.length) ∨ tab.length = 0
  o_c : Apart (reg m0 .rdi) 32 cp 24
  o_b : Apart (reg m0 .rdi) 32 (addrOf nextTable) 16
  i_s : Apart (reg m0 .rsi) 120 (rspOf m0 - 8#64) 16
  i_t : Apart (reg m0 .rsi) 120 T (24 * tab.length) ∨ tab.length = 0
  i_c : Apart (reg m0 .rsi) 120 cp 24
  i_b : Apart (reg m0 .rsi) 120 (addrOf nextTable) 16
  s_t : Apart (rspOf m0 - 8#64) 16 T (24 * tab.length) ∨ tab.length = 0
  s_c : Apart (rspOf m0 - 8#64) 16 cp 24
  s_b : Apart (rspOf m0 - 8#64) 16 (addrOf nextTable) 16

end

public section

variable [Kraken.Labels] {T cp : BitVec 64} {tab : List E} {c : E} {k : Nat} {m0 : MachineData}

omit [Kraken.Labels] in
theorem ap {a b : BitVec 64} {n m : Nat} (h : Apart a n b m ∨ n = 0 ∨ m = 0) (hn : n ≠ 0)
    (hm : m ≠ 0) : Apart a n b m := by
  rcases h with h | h | h
  · exact h
  · exact absurd h hn
  · exact absurd h hm

omit [Kraken.Labels] in
theorem apT {a b : BitVec 64} {n m : Nat} (h : Apart a n b (24 * m) ∨ n = 0 ∨ 24 * m = 0)
    (hn : n ≠ 0) : Apart a n b (24 * m) ∨ m = 0 := by
  rcases h with h | h | h
  · exact .inl h
  · exact absurd h hn
  · exact .inr (by omega)

omit [Kraken.Labels] in
theorem apT' {a b : BitVec 64} {n m : Nat} (h : Apart b (24 * m) a n ∨ 24 * m = 0 ∨ n = 0)
    (hn : n ≠ 0) : Apart a n b (24 * m) ∨ m = 0 := by
  rcases h with h | h | h
  · unfold Apart at h ⊢; exact .inl (by omega)
  · exact .inr (by omega)
  · exact absurd h hn

theorem _root_.ProverX64V3Clmul.KeccakGkr.SlotFold.NextPre.nums (h : NextPre T cp tab c k m0) : Nums T cp tab m0 := by
  have hs := h.stack
  have ha := h.apart
  have hr := h.areas
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at ha hr
  obtain ⟨⟨hoi, hos, hot, hoc, hob⟩, ⟨his, hit, hic, hib⟩, ⟨hst, hsc, hsb⟩, ⟨-, -⟩, -⟩ := ha
  obtain ⟨⟨-, ho⟩, ⟨-, hi⟩, -, ⟨-, ht⟩, ⟨-, hc⟩, ⟨-, hb⟩⟩ := hr
  exact ⟨⟨hs.1, hs.2.1⟩, ho, hi, ht, hc, hb, ap hoi (by decide) (by decide),
    ap hos (by decide) (by decide), apT hot (by decide), ap hoc (by decide) (by decide),
    ap hob (by decide) (by decide), ap his (by decide) (by decide), apT hit (by decide),
    ap hic (by decide) (by decide), ap hib (by decide) (by decide), apT hst (by decide),
    ap hsc (by decide) (by decide), ap hsb (by decide) (by decide)⟩

end

public section

variable [Host] {T cp : BitVec 64} {tab : List E} {c : E} {k : Nat} {m0 : MachineData}

omit [Host] in
theorem and15 (v : BitVec 64) : (v &&& BitVec.ofNat 64 15).toNat = v.toNat % 16 :=
  ProverX64V3Clmul.KeccakGkr.SlotWeights.and15 v

/-- **The reduction table's alignment**, the bound of every cut. -/
theorem bounds_table (hpre : NextPre T cp tab c k m0) {B : Cut2}
    (hbd : B.bounds = [alignFact 3 16]) {l : List (Nat × Nat)} (hrs : B.rs = baseRs ++ l)
    {g : Nat → BitVec 64} (hl : g 18 = addrOf nextTable) {k' : Nat} {dd : MachineData} :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k' g dd)).toNat < q.2 := by
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  have hb3 : (B.envAt k' g dd).base 3 = addrOf nextTable := by
    have h3 : (B.toCut.regions g)[3]? = some (g 18, 16) := by
      rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs])]; rfl
    rw [← hl]
    exact Env.base_eq (env := B.envAt k' g dd) h3
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, hb3]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show (16 - 1 : Nat) = 15 from rfl,
    and15]
  have := hpre.table16
  omega

theorem g0_18 : g0 m0 18 = addrOf nextTable := by
  show entryG _ _ _ _ = _; unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_17 : g0 m0 17 = rspOf m0 - 8#64 := by
  rw [show g0 m0 17 = fixedG m0 8 17 from entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  rw [show g0 m0 r.idx = fixedG m0 8 r.idx from entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 8 r

theorem entry_regions {k' : Nat} :
    (entryC.envAt k' (g0 m0) m0).regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32),
      (reg m0 .rsi, 120), (addrOf nextTable, 16)] := by
  show (entryC.toCut.regions (g0 m0)) = _
  simp only [Cut.regions, entryC, Cut2.entry, Cut.entry, labs, List.map, List.mapIdx_cons,
    List.mapIdx_nil, List.cons_append, List.nil_append, List.map_cons]
  rw [g0_17, show (Reg64.rdi.idx) = 5 from rfl, show (Reg64.rsi.idx) = 4 from rfl,
    ← show g0 m0 Reg64.rdi.idx = _ from g0_reg .rdi, ← show g0 m0 Reg64.rsi.idx = _ from g0_reg .rsi,
    show (18 + 0 : Nat) = 18 from rfl, g0_18]
  rfl

/-- **The entry**: the caller's state at `next`'s address is at the entry cut. -/
theorem at_entry (hpre : NextPre T cp tab c k m0) {k' : Nat} :
    At2 k' m0 8 NoOut NoH entryC (fun _ _ ↦ True) (g0 m0) ⟨m0, Host.addrOf k'⟩ := by
  have hn := hpre.nums
  have hr := hpre.areas
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨⟨hom, -⟩, ⟨him, -⟩, -, -, -, ⟨hbm, -⟩⟩ := hr
  have hs := hpre.stack
  have hreg := entry_regions (k' := k') (m0 := m0)
  have hF : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := toNat_sub_of_le hn.stack.1
  refine At2.entry2b (Env.wf_of_ro ?_ fun r r' b b' n n' hro hne h h' ↦ ?_) (fun w hw i hi ↦ ?_)
    (fun _ _ _ _ _ _ h ↦ h) (bounds_table (B := entryC) (l := []) hpre rfl rfl g0_18) trivial
  · show AllOf _ (entryC.envAt k' (g0 m0) m0).regions
    rw [hreg]
    refine ⟨⟨hs.2.2, ?_⟩, ⟨hom, hn.out⟩, ⟨him, hn.it⟩, ⟨hbm, hn.tb⟩, trivial⟩
    unfold NoWrap; rw [hF]; have := hn.stack.2; omega
  · change (entryC.envAt k' (g0 m0) m0).regions[r]? = some (b, n) at h
    change (entryC.envAt k' (g0 m0) m0).regions[r']? = some (b', n') at h'
    rw [hreg] at h h'
    have hro' : r ∉ [3] := hro
    have hr : r < 3 := by
      have : r < 4 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      omega
    have hr' : r' < 4 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at h'
      cases h'
    have h1 := hn.o_i; have h2 := hn.o_s; have h3 := hn.o_b; have h4 := hn.i_s; have h5 := hn.i_b
    have h6 := hn.s_b
    unfold Apart at h1 h2 h3 h4 h5 h6 ⊢
    interval_cases r <;> interval_cases r' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h' <;>
      first | exact absurd rfl hne | omega
  · have hb2 : (entryC.envAt k' (g0 m0) m0).base 2 = reg m0 .rsi := by simp [Env.base, hreg]
    have hb3 : (entryC.envAt k' (g0 m0) m0).base 3 = addrOf nextTable := by simp [Env.base, hreg]
    simp only [tableWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only at hi
    · show m0.dmem.get? ((entryC.envAt k' (g0 m0) m0).base 3 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 gSpillLo) i)
      rw [hb3, Nat.zero_add, get?_of_wordAt hpre.table (by omega),
        ProverX64V3Clmul.KeccakGkr.SlotWeights.spillWord_eq]
      interval_cases i <;> decide
    · show m0.dmem.get? ((entryC.envAt k' (g0 m0) m0).base 3 + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 gSpillHi) i)
      rw [hb3, get?_of_wordAt hpre.table (by omega),
        ProverX64V3Clmul.KeccakGkr.SlotWeights.spillWord_eq]
      interval_cases i <;> decide
    · show m0.dmem.get? ((entryC.envAt k' (g0 m0) m0).base 2 + BitVec.ofNat 64 (48 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 0) i)
      have hb := hpre.it.back
      rw [hb2, BitVec.ofNat_add, ← BitVec.add_assoc, get?_of_wordAt hb hi]
      interval_cases i <;> decide

end

/-! ## Conditions, loads and pairs -/

public section

variable [Kraken.Labels] {T cp : BitVec 64} {tab : List E} {c : E} {k : Nat} {m0 : MachineData}

theorem ev_z {env : Env} (x : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = decide (x.eval env = 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply]
  rfl

theorem ev_eq {env : Env} (x y : Sym) :
    (SBool.cmp .eq .W64 x y).eval env = decide (x.eval env = y.eval env) := by
  simp [SBool.eval, CmpOp.apply]
  rfl

theorem ev_ult {env : Env} (x y : Sym) :
    (SBool.cmp .ult .W64 x y).eval env = decide ((x.eval env).toNat < (y.eval env).toNat) := by
  simp [SBool.eval, CmpOp.apply, BitVec.ult]

omit [Kraken.Labels] in
theorem ap_and_self (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply]

omit [Kraken.Labels] in
theorem cmp_eq (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp [CmpOp.apply]
  rfl

omit [Kraken.Labels] in
theorem cmp_ult (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

theorem pair_toNat (hpre : NextPre T cp tab c k m0) {j : Nat} (hj : j ≤ pairs tab) :
    (pairAt T j).toNat = T.toNat + 3072 * j := by
  have := hpre.tLt
  have : 128 * (tab.length / 128) ≤ tab.length := Nat.mul_div_le _ _
  unfold pairs at hj
  exact toNat_add_of_lt (by omega)

theorem pair_ne (hpre : NextPre T cp tab c k m0) {j : Nat} (hj : j ≤ pairs tab) : pairAt T j ≠ 0 :=
  fun h ↦ by
    have h1 := pair_toNat hpre hj
    rw [h] at h1
    have : 0 < T.toNat := by
      have := hpre.t0
      rcases Nat.eq_zero_or_pos T.toNat with h' | h'
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) this
      · exact h'
    simp at h1
    omega

theorem pair_inj (hpre : NextPre T cp tab c k m0) {i j : Nat} (hi : i ≤ pairs tab)
    (hj : j ≤ pairs tab) (h : pairAt T i = pairAt T j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [pair_toNat hpre hi, pair_toNat hpre hj] at this
  omega

omit [Kraken.Labels] in
theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

end

public section

variable [Host] {T cp : BitVec 64} {tab : List E} {c : E} {k : Nat} {m0 : MachineData}

theorem entry_base2 {k' : Nat} : (entryC.envAt k' (g0 m0) m0).base 2 = reg m0 .rsi := by
  simp [Env.base, entry_regions]

theorem entry_ld {k' o v : Nat} (h : WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 v) :
    (entryC.envAt k' (g0 m0) m0).load 2 o 8 = BitVec.ofNat 64 v :=
  ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by rw [entry_base2]; exact h)

/-- **The iterator's words at the entry.** -/
structure Loads (env : Env) (T cp : BitVec 64) (P k : Nat) : Prop where
  front : env.load 2 0 8 = if k = 0 then 0 else pairAt T ((k - 1) / 64)
  start : 0 < k → env.load 2 32 8 = BitVec.ofNat 64 ((k - 1) % 64 + 1)
  stop : 0 < k → env.load 2 40 8 = BitVec.ofNat 64 64
  cur : env.load 2 96 8 = pairAt T ((k + 63) / 64)
  last : env.load 2 104 8 = pairAt T P
  cref : env.load 2 112 8 = cp

theorem entry_loads (hpre : NextPre T cp tab c k m0) {k' : Nat} :
    Loads (entryC.envAt k' (g0 m0) m0) T cp (pairs tab) k := by
  have h := hpre.it
  refine ⟨?_, fun hk ↦ ?_, fun hk ↦ ?_, ?_, ?_, ?_⟩
  · rw [entry_ld (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.front)]
    split
    · rfl
    · exact ofNat_toNat _
  · rw [entry_ld (h.start hk)]
  · rw [entry_ld (h.stop hk)]
  · rw [entry_ld h.cur, ofNat_toNat]
  · rw [entry_ld h.last, ofNat_toNat]
  · rw [entry_ld h.cRef, ofNat_toNat]

/-- A cut's regions: the stack, the result, the iterator, the reduction table, then its own. -/
theorem regions_of {A : Cut2} {l : List (Nat × Nat)} (hrs : A.rs = baseRs ++ l)
    {g : Nat → BitVec 64} (h17 : g 17 = rspOf m0 - 8#64) (h5 : g 5 = reg m0 .rdi)
    (h4 : g 4 = reg m0 .rsi) (h18 : g 18 = addrOf nextTable) {env : Env}
    (he : env.regions = A.toCut.regions g) :
    env.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ l.map fun p ↦ (g p.1, p.2) := by
  rw [he]
  simp only [Cut.regions, hrs, baseRs, List.map_cons,
    List.cons_append, List.nil_append, h17, h5, h4, h18]

/-- **A walk's writes in the first three regions** are on the stack below RSP, the result or the
iterator. -/
theorem inLim_areas (hn : Nums T cp tab m0) {env : Env} {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ l)
    {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120))
    {a : BitVec 64} (h : InLim env lim a) :
    scratch m0 8 a ∨ InRange (reg m0 .rdi) 32 a ∨ InRange (reg m0 .rsi) 120 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hF : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := toNat_sub_of_le hn.stack.1
  rw [hr] at hb
  rcases hl q hq with ⟨h0, hle⟩ | ⟨h0, hle⟩ | ⟨h0, hle⟩ <;> rw [h0] at hb <;>
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · refine .inl ?_
    unfold scratch
    rw [inRange_num hF (by have := hn.stack; omega)]
    omega
  · exact .inr (.inl ((inRange_num rfl hn.out).mpr ⟨by omega, by omega⟩))
  · exact .inr (.inr ((inRange_num rfl hn.it).mpr ⟨by omega, by omega⟩))

/-- **A walk's writes keep `next`'s frame**: memory differs from the entry's only in `Ar`. -/
theorem mem_step (hn : Nums T cp tab m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {S : SState} {k' : Nat} {d : MachineData}
    (hA : At2 k' m0 8 NoOut NoH A P g st) (hm0 : SameOutside m0.dmem st.data.dmem (Ar m0))
    (hm : Match (A.envAt k' g st.data) S d) {l : List (BitVec 64 × Nat)}
    (hr : (A.envAt k' g st.data).regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32),
      (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++ l)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120)) :
    SameOutside m0.dmem d.dmem (Ar m0) := fun p hp ↦
  (hm.sameOutside_within hA.wf hw p fun h ↦ hp (inLim_areas hn hr hl h)).trans (hm0 p hp)

/-- **A `ret` leaf**: `next`'s return, its frame in the stack, the result and the iterator. -/
theorem done_exit (hpre : NextPre T cp tab c k m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {k' : Nat}
    (hA : At2 k' m0 8 NoOut NoH A P g st) (hm0 : SameOutside m0.dmem st.data.dmem (Ar m0))
    (hm : Match (A.envAt k' g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k' g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk 8 A.toCut S (.var 16) lim = true)
    {l : List (BitVec 64 × Nat)}
    (hr : (A.envAt k' g st.data).regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32),
      (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++ l)
    (hl : ∀ q ∈ A.dirty ++ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨
      (q.1 = 2 ∧ q.2.2 ≤ 120))
    (hdf : st'.data.df = m0.df)
    (hpost : if k < 64 * pairs tab then
      WordAt st'.data.dmem (reg m0 .rdi) 8 1 ∧ EAt st'.data.dmem (reg m0 .rdi + 8#64) (item tab c k) ∧
        FmAt st'.data.dmem (reg m0 .rsi) T cp (pairs tab) c (k + 1)
      else WordAt st'.data.dmem (reg m0 .rdi) 8 0) :
    Done T cp tab c k m0 st' := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hw : writesWithin S lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  exact ⟨h1, h2, h3, hdf,
    mem_step hpre.nums hA hm0 hm hr hw fun q hq ↦ hl q (List.mem_append_right _ hq), hpost⟩

theorem addr_ofNat {env : Env} (p x : Sym) {i : Nat} (hx : x.eval env = BitVec.ofNat 64 i) :
    (addrS p x).eval env = p.eval env + BitVec.ofNat 64 (24 * i) := by
  simp only [addrS, Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat]
  congr 2
  ring

omit [Host] in
theorem notIn_of_apart {x y : BitVec 64} {n m : Nat} (h : Apart x n y m) (hx : NoWrap x n)
    (hy : NoWrap y m) {i : Nat} (hi : i < m) : ¬ InRange x n (y + BitVec.ofNat 64 i) := fun h' ↦ by
  unfold NoWrap at hx hy
  unfold Apart at h
  rw [inRange_iff hx, toNat_add_of_lt (by omega)] at h'
  omega

/-- **A byte apart from the stack, the result and the iterator** is in no walk's writes there. -/
theorem not_inLim (hn : Nums T cp tab m0) {env : Env} {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ l)
    {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120))
    {a : BitVec 64} (h0 : ¬ InRange (rspOf m0 - 8#64) 16 a) (h1 : ¬ InRange (reg m0 .rdi) 32 a)
    (h2 : ¬ InRange (reg m0 .rsi) 120 a) : ¬ InLim env lim a := fun h ↦ by
  have hF : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := toNat_sub_of_le hn.stack.1
  rcases inLim_areas hn hr hl h with h | h | h
  · unfold scratch at h
    rw [inRange_num hF (by have := hn.stack; omega)] at h
    exact h0 ((inRange_num hF (by have := hn.stack; omega)).mpr ⟨by omega, by omega⟩)
  · exact h1 h
  · exact h2 h

/-- **A byte of the iterator in a walk's writes** is in one of its ranges of the iterator. -/
theorem it_inLim (hn : Nums T cp tab m0) {env : Env} {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ l)
    {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120))
    {i : Nat} (hi : i < 120) (h : InLim env lim (reg m0 .rsi + BitVec.ofNat 64 i)) :
    ∃ q ∈ lim, q.1 = 2 ∧ q.2.1 ≤ i ∧ i < q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hit : (reg m0 .rsi + BitVec.ofNat 64 i).toNat = (reg m0 .rsi).toNat + i :=
    toNat_add_of_lt (by have := hn.it; omega)
  have hF : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := toNat_sub_of_le hn.stack.1
  rw [hr] at hb
  rw [hit] at h1 h2
  have hs := hn.i_s
  have ho := hn.o_i
  unfold Apart at hs ho
  rcases hl q hq with ⟨h0, hle⟩ | ⟨h0, hle⟩ | ⟨h0, hle⟩ <;> rw [h0] at hb <;>
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · rw [hF] at h1 h2; have := hn.stack; omega
  · omega
  · exact ⟨q, hq, h0, by omega, by omega⟩

omit [Host] in
/-- The iterator where its bytes agree. -/
theorem FmAt.of_agree {d d' : DataMem} {s : BitVec 64} {P k : Nat}
    (h : FmAt d s T cp P c k)
    (hs : ∀ i < 120, d'.get? (s + BitVec.ofNat 64 i) = d.get? (s + BitVec.ofNat 64 i)) :
    FmAt d' s T cp P c k := by
  have hw : ∀ (o : Nat), o + 8 ≤ 120 → ∀ v, WordAt d (s + BitVec.ofNat 64 o) 8 v →
      WordAt d' (s + BitVec.ofNat 64 o) 8 v := fun o ho v hv ↦
    hv.of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)
  have h0 := h.front
  rw [← BitVec.add_zero s, show (0#64) = BitVec.ofNat 64 0 from rfl] at h0
  have h0' := hw 0 (by decide) _ h0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0'
  refine ⟨h0', fun hk ↦ ?_, fun hk ↦ hw 32 (by decide) _ (h.start hk),
    fun hk ↦ hw 40 (by decide) _ (h.stop hk), hw 48 (by decide) _ h.back, hw 96 (by decide) _ h.cur,
    hw 104 (by decide) _ h.last, hw 112 (by decide) _ h.cRef⟩
  exact ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree (h.cv hk) fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)

theorem gOf_low {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 18 ≤ q.1) {env : Env} {j : Nat} (hj : j < 18) :
    gOf σ env j = env.vars j :=
  ProverX64V3Clmul.Field.Powers.gOf_keep fun q hq h ↦ by have := hσ q hq; omega

theorem entry_hr {k' : Nat} : (entryC.envAt k' (g0 m0) m0).regions =
    [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++ [] := by
  rw [entry_regions]; rfl

/-- The iterator's bytes outside a walk's writes are the entry's. -/
theorem entry_keep (hpre : NextPre T cp tab c k m0) {k' : Nat} {S : SState} {d : MachineData}
    (hm : Match (entryC.envAt k' (g0 m0) m0) S d) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120))
    {i : Nat} (hi : i < 120) (hni : ∀ q ∈ lim, q.1 = 2 → i < q.2.1 ∨ q.2.2 ≤ i) :
    d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) :=
  hm.sameOutside_within (at_entry hpre (k' := k')).wf hw _ fun h ↦ by
    obtain ⟨q, hq, h2, h3, h4⟩ := it_inLim hpre.nums entry_hr hl hi h
    rcases hni q hq h2 with h | h <;> omega

/-- **To the next pair** from the entry. -/
theorem to_rC (hpre : NextPre T cp tab c k m0) {k' : Nat} {S : SState} {st' : MachineState}
    (hm : Match (entryC.envAt k' (g0 m0) m0) S st'.data) (hpc : st'.pc = Host.addrOf (k' + 27))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σR entryC rC 4 S lim = true)
    (hcov : (entryC.dirty ++ lim).all (covered σR [] entryC rC) = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 2 ∧ q.2.2 ≤ 8))
    (hk64 : k % 64 = 0) (hlt : k < 64 * pairs tab) :
    At2 k' m0 8 NoOut NoH rC (PR T cp tab k m0) (gOf σR (entryC.envAt k' (g0 m0) m0)) st' := by
  have hA := at_entry hpre (k' := k')
  have L := entry_loads hpre (k' := k')
  have hn := hpre.nums
  have hl' : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120) :=
    fun q hq ↦ (hl q hq).elim .inl fun h ↦ .inr (.inr ⟨h.1, by omega⟩)
  have hσ : ∀ q ∈ σR, 18 ≤ q.1 := by simp [σR]
  have g18 : gOf σR (entryC.envAt k' (g0 m0) m0) 18 = addrOf nextTable :=
    (ProverX64V3Clmul.Field.Powers.gOf_keep (by simp [σR])).trans (g0_18 (m0 := m0))
  have g19 : gOf σR (entryC.envAt k' (g0 m0) m0) 19 = cp := by
    rw [ProverX64V3Clmul.Field.Powers.gOf_given rfl]; exact L.cref
  have g20 : gOf σR (entryC.envAt k' (g0 m0) m0) 20 = pairAt T (k / 64) := by
    rw [ProverX64V3Clmul.Field.Powers.gOf_given rfl]
    show (entryC.envAt k' (g0 m0) m0).load 2 96 8 = _
    rw [L.cur, show (k + 63) / 64 = k / 64 by omega]
  have hr : (rC.envAt k' (gOf σR (entryC.envAt k' (g0 m0) m0)) st'.data).regions =
      [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++
        [(cp, 24)] := by
    rw [regions_of (A := rC) (l := [(19, 24)]) rfl
      (by rw [gOf_low hσ (by decide)]; exact g0_17)
      (by rw [gOf_low hσ (by decide)]; exact g0_reg .rdi)
      (by rw [gOf_low hσ (by decide)]; exact g0_reg .rsi) g18 rfl]
    simp [g19]
  have hareas := hpre.areas
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hareas
  have hbd := bounds_table (B := rC) (l := [(19, 24)]) hpre rfl rfl g18 (k' := k') (dd := st'.data)
  have hcv : ∀ a, InLim ((entryC.envAt k' (g0 m0) m0)) (entryC.dirty ++ lim) a ∨ NoH (g0 m0) a →
      InLim (rC.envAt k' (gOf σR (entryC.envAt k' (g0 m0) m0)) st'.data) rC.dirty a ∨
        NoH (gOf σR (entryC.envAt k' (g0 m0) m0)) a :=
    fun a h ↦ .inl (covered_all (fun _ _ ↦ rfl) hcov (h.elim id False.elim))
  have hdf : st'.data.df = m0.df := hm.df
  have hkeep : ∀ i, 8 ≤ i → i < 120 → st'.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) := fun i h8 hi ↦
    entry_keep hpre hm (ProverX64V3Clmul.Field.Powers.edgeOkF_writes hok) hl' hi
      fun q hq h2 ↦ .inr (by rcases hl q hq with h | h <;> omega)
  refine hA.nextF (B := rC) (σ := σR) (p := 4) (lim := lim) hm hpc hok ?_ ?_ ?_ ?_ ?_
  · intro r hr4 b n hb
    change (rC.envAt k' (gOf σR (entryC.envAt k' (g0 m0) m0)) st'.data).regions[r]? = some (b, n) at hb
    rw [hr] at hb
    have hr4' : r = 4 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
    subst hr4'
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ (hA.kept.trans (hm.kept_ro hA.wf)) _ (hareas.2.2.2.2.1.1 i hi), hn.c,
      fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ _ _ h ↦ h, fun h ↦ by simp [rC] at h⟩
    change (rC.envAt k' (gOf σR (entryC.envAt k' (g0 m0) m0)) st'.data).regions[r2]? = some (b2, n2) at hb2
    rw [hr] at hb2
    have hr2 : r2 < 4 := by
      by_contra hc
      have : r2 = 4 ∨ 4 < r2 := by omega
      rcases this with rfl | h
      · exact hne rfl
      · rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
    have h1 := hn.s_c; have h2 := hn.o_c; have h3 := hn.i_c
    unfold Apart at h1 h2 h3 ⊢
    interval_cases r2 <;>
      simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · omega
    · omega
    · omega
    · exfalso; rcases hro with h | h <;> exact h (by decide)
  · intro q hq; cases hq
  · exact hbd
  · exact hcv
  · exact ⟨hk64, hlt, g18, g19, g20, hdf, hkeep, mem_step hn hA (SameOutside.refl _ _) hm entry_hr
      (ProverX64V3Clmul.Field.Powers.edgeOkF_writes hok) hl'⟩

omit [Host] in
theorem pair_add (j i : Nat) :
    pairAt T j + BitVec.ofNat 64 (24 * i) = T + BitVec.ofNat 64 (24 * (128 * j + i)) := by
  rw [pairAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  ring

theorem word_write {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (ho : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hb ho hw)

/-- **Entry `k`'s halves**, new regions at `nC`: in the table, apart from the stack, the result and
the iterator. -/
theorem fresh_nC (hpre : NextPre T cp tab c k m0) (hlt : k < 64 * pairs tab) {k' : Nat}
    {g : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (hr : (nC.envAt k' g d).regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ [(T + BitVec.ofNat 64 (24 * loIdx k), 24),
        (T + BitVec.ofNat 64 (24 * hiIdx k), 24)]) :
    Fresh2 m0 d NoOut nC g 4 := by
  have hn := hpre.nums
  have hareas := hpre.areas
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hareas
  have hmT := hareas.2.2.2.1.1
  have hlen : 128 * pairs tab ≤ tab.length := Nat.mul_div_le _ _
  have hlo : loIdx k + 1 ≤ tab.length := by unfold loIdx; unfold pairs at hlen hlt; omega
  have hhi : hiIdx k + 1 ≤ tab.length := by unfold hiIdx; unfold pairs at hlen hlt; omega
  have htw := hn.tw
  have hT0 : NoWrap T (24 * tab.length) := by unfold NoWrap; omega
  have hsub : ∀ e, e + 1 ≤ tab.length → ∀ (r2 : BitVec 64) (n2 : Nat), NoWrap r2 n2 → 0 < n2 →
      (Apart r2 n2 T (24 * tab.length) ∨ tab.length = 0) → Apart (T + BitVec.ofNat 64 (24 * e)) 24 r2 n2 :=
    fun e he r2 n2 hw2 hn2 h ↦ by
      rcases h with h | h
      · unfold NoWrap at hw2
        unfold Apart at h ⊢
        rw [toNat_add_of_lt (by omega)]
        omega
      · omega
  have hF : (rspOf m0 - 8#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [toNat_sub_of_le hn.stack.1]; have := hn.stack; omega
  intro r hr4 b n hb
  change (nC.envAt k' g d).regions[r]? = some (b, n) at hb
  rw [hr] at hb
  have hr5 : r = 4 ∨ r = 5 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  have key : ∀ e, e + 1 ≤ tab.length → b = T + BitVec.ofNat 64 (24 * e) → n = 24 →
      (r = 4 ∨ r = 5) → Mapped d.dmem b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ r → (nC.regions g)[r2]? = some (b2, n2) → (r ∉ nC.ro ∨ r2 ∉ nC.ro) →
        Apart b n b2 n2) ∧
      (r ∉ nC.born → ∀ i < n, ¬NoOut (b + BitVec.ofNat 64 i)) ∧
      (r ∈ nC.born → ∀ i < n, NoOut (b + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
    rintro e he rfl rfl hr45
    refine ⟨fun i hi ↦ hk _ (by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hmT _ (by omega)),
      by unfold NoWrap; rw [toNat_add_of_lt (by omega)]; omega,
      fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ _ _ h ↦ h, fun h ↦ by simp [nC] at h⟩
    change (nC.envAt k' g d).regions[r2]? = some (b2, n2) at hb2
    rw [hr] at hb2
    have hr2 : r2 < 4 ∨ r2 = 4 ∨ r2 = 5 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb2
      cases hb2
    rcases hr2 with hr2 | hr2 | hr2
    · interval_cases r2 <;>
        simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
      · exact hsub e he _ _ hF (by decide) hn.s_t
      · exact hsub e he _ _ hn.out (by decide) hn.o_t
      · exact hsub e he _ _ hn.it (by decide) hn.i_t
      · exfalso; rcases hro with h | h <;> rcases hr45 with rfl | rfl <;> exact h (by decide)
    · exfalso; subst hr2; rcases hro with h | h <;> rcases hr45 with rfl | rfl <;> exact h (by decide)
    · exfalso; subst hr2; rcases hro with h | h <;> rcases hr45 with rfl | rfl <;> exact h (by decide)
  rcases hr5 with rfl | rfl <;>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact key _ hlo rfl rfl (.inl rfl)
  · exact key _ hhi rfl rfl (.inr rfl)

/-- **To entry `k`** from the entry, the front's next index. -/
theorem to_nC (hpre : NextPre T cp tab c k m0) {k' : Nat} {st' : MachineState}
    (hm : Match (entryC.envAt k' (g0 m0) m0) wEntry.S6 st'.data)
    (hpc : st'.pc = Host.addrOf (k' + 39)) (hk0 : 0 < k) (hk64 : k % 64 ≠ 0) :
    At2 k' m0 8 NoOut NoH nC (PN T cp tab c k m0) (gOf σF (entryC.envAt k' (g0 m0) m0)) st' := by
  have hA := at_entry hpre (k' := k')
  have L := entry_loads hpre (k' := k')
  have hn := hpre.nums
  have h := hpre.it
  have hle := hpre.le
  have hlt : k < 64 * pairs tab := by unfold pairs at hle ⊢; omega
  have hσ : ∀ q ∈ σF, 18 ≤ q.1 := by simp [σF]
  have hok := ok_e_n
  have hl : ∀ q ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (2, 32, 40)], (q.1 = 0 ∧ q.2.2 ≤ 8) ∨
      (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120) := by decide
  have hw := ProverX64V3Clmul.Field.Powers.edgeOkF_writes hok.1
  have keep : ∀ (o v : Nat), o + 8 ≤ 120 → (o + 8 ≤ 32 ∨ 40 ≤ o) →
      WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 v := fun o v ho ho2 hv ↦
    hv.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact entry_keep hpre hm hw hl (by omega) fun q hq h2 ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact absurd h2 (by decide)
        · simp only; omega
  have hst := L.start hk0
  have hfr : (entryC.envAt k' (g0 m0) m0).load 2 0 8 = pairAt T ((k - 1) / 64) := by
    rw [L.front, if_neg (show ¬ k = 0 by omega)]
  have hj : (k - 1) / 64 = k / 64 := by omega
  have g21 : gOf σF (entryC.envAt k' (g0 m0) m0) 21 = T + BitVec.ofNat 64 (24 * loIdx k) := by
    rw [ProverX64V3Clmul.Field.Powers.gOf_given rfl, addr_ofNat (.load 2 0 8) (.load 2 32 8) hst]
    show (entryC.envAt k' (g0 m0) m0).load 2 0 8 + _ = _
    rw [hfr, pair_add]
    congr 3
    unfold loIdx
    omega
  have g22 : gOf σF (entryC.envAt k' (g0 m0) m0) 22 = T + BitVec.ofNat 64 (24 * hiIdx k) := by
    rw [ProverX64V3Clmul.Field.Powers.gOf_given rfl,
      addr_ofNat (.load 2 0 8) (.bin .add .W64 (.load 2 32 8) (.lit 64)) (i := (k - 1) % 64 + 1 + 64) (by
        show BinOp.apply .add .W64 ((entryC.envAt k' (g0 m0) m0).load 2 32 8) _ = _
        simp only [BinOp.apply, low_W64, ext_W64, hst, Sym.eval, BitVec.ofNat_add_ofNat])]
    show (entryC.envAt k' (g0 m0) m0).load 2 0 8 + _ = _
    rw [hfr, pair_add]
    congr 3
    unfold hiIdx
    omega
  have g18 : gOf σF (entryC.envAt k' (g0 m0) m0) 18 = addrOf nextTable :=
    (ProverX64V3Clmul.Field.Powers.gOf_keep (by simp [σF])).trans (g0_18 (m0 := m0))
  have hr : (nC.envAt k' (gOf σF (entryC.envAt k' (g0 m0) m0)) st'.data).regions =
      [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++
        [(T + BitVec.ofNat 64 (24 * loIdx k), 24), (T + BitVec.ofNat 64 (24 * hiIdx k), 24)] := by
    rw [regions_of (A := nC) (l := [(21, 24), (22, 24)]) rfl
      (by rw [gOf_low hσ (by decide)]; exact g0_17)
      (by rw [gOf_low hσ (by decide)]; exact g0_reg .rdi)
      (by rw [gOf_low hσ (by decide)]; exact g0_reg .rsi) g18 rfl]
    simp [g21, g22]
  -- the iterator after `k + 1` entries
  have hb2 : (entryC.envAt k' (g0 m0) m0).regions[2]? = some (reg m0 .rsi, 120) := by
    rw [entry_regions]; rfl
  have hstart := word_write hm hb2 (o := 32) (v := .bin .add .W64 (.load 2 32 8) (.lit 1)) (by decide)
    (by rw [hok.2.2]; decide)
  have hsv : ((Sym.bin .add .W64 (.load 2 32 8) (.lit 1)).eval (entryC.envAt k' (g0 m0) m0)).toNat =
      (k + 1 - 1) % 64 + 1 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show (_ + _ : BitVec 64).toNat = _
    rw [hst, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hsv] at hstart
  have hit : FmAt st'.data.dmem (reg m0 .rsi) T cp (pairs tab) c (k + 1) := by
    have h0 := h.front
    rw [if_neg (by omega), ← BitVec.add_zero (reg m0 .rsi), show (0#64) = BitVec.ofNat 64 0 from rfl] at h0
    have h0' := keep 0 _ (by decide) (.inl (by decide)) h0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0'
    refine ⟨?_, fun _ ↦ ?_, fun _ ↦ hstart, fun _ ↦ keep 40 _ (by decide) (.inr le_rfl) (h.stop hk0),
      keep 48 _ (by decide) (.inr (by decide)) h.back, ?_, keep 104 _ (by decide) (.inr (by decide)) h.last,
      keep 112 _ (by decide) (.inr (by decide)) h.cRef⟩
    · rw [if_neg (by omega), show (k + 1 - 1) / 64 = (k - 1) / 64 by omega]; exact h0'
    · exact ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree (h.cv hk0) fun t ht ↦ by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact entry_keep hpre hm hw hl (by omega) fun q hq h2 ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact absurd h2 (by decide)
          · simp only; omega
    · rw [show (k + 1 + 63) / 64 = (k + 63) / 64 by omega]
      exact keep 96 _ (by decide) (.inr (by decide)) h.cur
  have hbd := bounds_table (B := nC) (l := [(21, 24), (22, 24)]) hpre rfl rfl g18 (k' := k')
    (dd := st'.data)
  have hcv : ∀ a, InLim ((entryC.envAt k' (g0 m0) m0)) (entryC.dirty ++ [(0, 0, 8), (2, 32, 40)]) a ∨
      NoH (g0 m0) a →
      InLim (nC.envAt k' (gOf σF (entryC.envAt k' (g0 m0) m0)) st'.data) nC.dirty a ∨
        NoH (gOf σF (entryC.envAt k' (g0 m0) m0)) a :=
    fun a h ↦ .inl (covered_all (fun _ _ ↦ rfl) hok.2.1 (h.elim id False.elim))
  have hdf : st'.data.df = m0.df := hm.df
  refine hA.nextF (B := nC) (σ := σF) (p := 4) (lim := [(0, 0, 8), (2, 32, 40)]) hm hpc hok.1
    (fresh_nC hpre hlt (hA.kept.trans (hm.kept_ro hA.wf)) hr) ?_ hbd hcv
    ⟨hlt, g18, g21, g22, hdf, hit, mem_step hn hA (SameOutside.refl _ _) hm entry_hr hw hl⟩
  intro q hq
  simp only [nC, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (addrS (.var 20) (.var 23)).eval _ = _ + _
    rw [show (nC.envAt k' (gOf σF (entryC.envAt k' (g0 m0) m0)) st'.data).base 4 =
      gOf σF (entryC.envAt k' (g0 m0) m0) 21 from by simp [Env.base, hr, g21]]
    have hv : (nC.envAt k' (gOf σF (entryC.envAt k' (g0 m0) m0)) st'.data).vars =
        gOf σF (entryC.envAt k' (g0 m0) m0) := rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      ProverX64V3Clmul.Field.Powers.gOf_given (σ := σF) (j := 21) rfl]
    simp only [addrS, Sym.eval, hv]
    rw [ProverX64V3Clmul.Field.Powers.gOf_given (σ := σF) (j := 20) rfl,
      ProverX64V3Clmul.Field.Powers.gOf_given (σ := σF) (j := 23) rfl]
    rfl
  · show (addrS (.var 20) (.var 24)).eval _ = _ + _
    rw [show (nC.envAt k' (gOf σF (entryC.envAt k' (g0 m0) m0)) st'.data).base 5 =
      gOf σF (entryC.envAt k' (g0 m0) m0) 22 from by simp [Env.base, hr, g22]]
    have hv : (nC.envAt k' (gOf σF (entryC.envAt k' (g0 m0) m0)) st'.data).vars =
        gOf σF (entryC.envAt k' (g0 m0) m0) := rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      ProverX64V3Clmul.Field.Powers.gOf_given (σ := σF) (j := 22) rfl]
    simp only [addrS, Sym.eval, hv]
    rw [ProverX64V3Clmul.Field.Powers.gOf_given (σ := σF) (j := 20) rfl,
      ProverX64V3Clmul.Field.Powers.gOf_given (σ := σF) (j := 24) rfl]
    rfl

theorem tag_zero {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hb : env.regions[1]? = some (reg m0 .rdi, 32))
    (hw : ∀ i < 8, findWrite 1 (0 + i) S.mem = some (.lit 0, i)) : WordAt d.dmem (reg m0 .rdi) 8 0 := by
  have := word_write hm hb (by decide) hw
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **From the entry**: `None` at the end, else the next pair (`rC`) or entry `k` (`nC`). -/
theorem edgeEntry (hpre : NextPre T cp tab c k m0) {k' : Nat}
    (hp : Placed KeccakGkr.Closure0Closure0Next.code k') :
    Eventually (step1 Host.exe) (fun st ↦ Done T cp tab c k m0 st ∨
      (∃ g, At2 k' m0 8 NoOut NoH rC (PR T cp tab k m0) g st) ∨
      ∃ g, At2 k' m0 8 NoOut NoH nC (PN T cp tab c k m0) g st) ⟨m0, Host.addrOf k'⟩ := by
  have hA := at_entry hpre (k' := k')
  have L := entry_loads hpre (k' := k')
  have hle := hpre.le
  have hn := hpre.nums
  have hcur0 : pairAt T ((k + 63) / 64) ≠ 0 := pair_ne hpre (by unfold pairs; omega)
  have hfront : (entryC.envAt k' (g0 m0) m0).load 2 0 8 = 0 ↔ k = 0 := by
    rw [L.front]
    split
    · exact ⟨fun _ ↦ by assumption, fun _ ↦ rfl⟩
    · rename_i h
      exact ⟨fun e ↦ absurd e (pair_ne hpre (by unfold pairs; omega)), fun e ↦ absurd e h⟩
  have hcl : (entryC.envAt k' (g0 m0) m0).load 2 96 8 = (entryC.envAt k' (g0 m0) m0).load 2 104 8 ↔
      (k + 63) / 64 = pairs tab := by
    rw [L.cur, L.last]
    exact ⟨pair_inj hpre (by unfold pairs; omega) le_rfl, fun h ↦ by rw [h]⟩
  have hst : 0 < k → ((entryC.envAt k' (g0 m0) m0).load 2 32 8).toNat = (k - 1) % 64 + 1 :=
    fun hk ↦ by rw [L.start hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp : 0 < k → ((entryC.envAt k' (g0 m0) m0).load 2 40 8).toNat = 64 :=
    fun hk ↦ by rw [L.stop hk]; rfl
  have hreg := entry_regions (k' := k') (m0 := m0)
  have hr0 : (entryC.envAt k' (g0 m0) m0).regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32),
      (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++ [] := by rw [hreg]; rfl
  have hlim : ∀ (lim : List (Nat × Nat × Nat)), (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨
      (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120)) → ∀ q ∈ entryC.dirty ++ lim,
      (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120) :=
    fun lim h q hq ↦ h q (by simpa [entryC, Cut2.entry, Cut.entry] using hq)
  have hb1 : (entryC.envAt k' (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 32) := by
    rw [entry_regions]; rfl
  refine At2.walk hp hA wEntry ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- the slice iterator's next pair is never null
    rintro st' ⟨hm, ⟨h1, -⟩, hpc⟩
    exfalso
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, decide_eq_true_eq, BitVec.ofNat_eq_ofNat, L.cur] at h1
    exact hcur0 h1
  · -- `None`: no front, no pair left
    rintro st' ⟨hm, ⟨h1, -, h3, -⟩, hpc⟩
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, cmp_ult, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.not_lt, Bool.and_eq_true, BitVec.ofNat_eq_ofNat] at h1 h3
    have hk0 := hfront.mp h3
    have hP := hcl.mp h1
    refine .done _ (.inl (done_exit hpre hA (SameOutside.refl _ _) hm hpc ok_e_ret0.1 hr0
      (hlim _ (by decide)) hm.df ?_))
    rw [if_neg (by omega)]
    exact tag_zero hm hb1 (by rw [ok_e_ret0.2]; decide)
  · -- the first pair
    rintro st' ⟨hm, ⟨h1, -, h3, -⟩, hpc⟩
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, cmp_ult, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.not_lt, Bool.and_eq_true, BitVec.ofNat_eq_ofNat] at h1 h3
    have hk0 := hfront.mp h3
    have hP : (k + 63) / 64 ≠ pairs tab := fun h ↦ h1 (hcl.mpr h)
    exact .done _ (.inr (.inl ⟨_, to_rC hpre hm hpc ok_e_r1.1 ok_e_r1.2.1 (by decide) (by omega)
      (by omega)⟩))
  · rintro st' ⟨hm, ⟨h1, -⟩, hpc⟩
    exfalso
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, decide_eq_true_eq, BitVec.ofNat_eq_ofNat, L.cur] at h1
    exact hcur0 h1
  · -- `None`: the front's range out, no pair left
    rintro st' ⟨hm, ⟨h1, -, h3, h4, -⟩, hpc⟩
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, cmp_ult, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.not_lt, Bool.and_eq_true, BitVec.ofNat_eq_ofNat] at h1 h3 h4
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ h4 (hfront.mpr h)
    rw [hst hk0, hsp hk0] at h3
    have hP := hcl.mp h1
    refine .done _ (.inl (done_exit hpre hA (SameOutside.refl _ _) hm hpc ok_e_ret2.1 hr0
      (hlim _ (by decide)) hm.df ?_))
    rw [if_neg (by omega)]
    exact tag_zero hm hb1 (by rw [ok_e_ret2.2]; decide)
  · -- the front's range out: the next pair
    rintro st' ⟨hm, ⟨h1, -, h3, h4, -⟩, hpc⟩
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, cmp_ult, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.not_lt, Bool.and_eq_true, BitVec.ofNat_eq_ofNat] at h1 h3 h4
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ h4 (hfront.mpr h)
    rw [hst hk0, hsp hk0] at h3
    have hP : (k + 63) / 64 ≠ pairs tab := fun h ↦ h1 (hcl.mpr h)
    exact .done _ (.inr (.inl ⟨_, to_rC hpre hm hpc ok_e_r3.1 ok_e_r3.2.1 (by decide) (by omega)
      (by unfold pairs at hP ⊢; omega)⟩))
  · -- an index past `127`: never
    rintro st' ⟨hm, ⟨h1, h2, h4, -⟩, hpc⟩
    exfalso
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, cmp_ult, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.not_lt, Bool.and_eq_true, BitVec.ofNat_eq_ofNat] at h1 h2 h4
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ h4 (hfront.mpr h)
    rw [hst hk0, hsp hk0] at h2
    rw [hst hk0] at h1
    have := h1.1
    simp at this
    omega
  · -- an index past `63`: never
    rintro st' ⟨hm, ⟨h1, -, h3, h4, -⟩, hpc⟩
    exfalso
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, cmp_ult, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.not_lt, Bool.and_eq_true, BitVec.ofNat_eq_ofNat] at h1 h3 h4
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ h4 (hfront.mpr h)
    rw [hst hk0, hsp hk0] at h3
    rw [hst hk0] at h1
    simp at h1
    omega
  · -- the front's next index
    rintro st' ⟨hm, ⟨h1, -, -, h4, -⟩, hpc⟩
    simp only [SBool.eval, Sym.eval, ap_and_self, cmp_eq, cmp_ult, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.not_lt, Bool.and_eq_true, BitVec.ofNat_eq_ofNat] at h1 h4
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ h4 (hfront.mpr h)
    rw [hst hk0] at h1
    simp at h1
    exact .done _ (.inr (.inr ⟨_, to_nC hpre hm hpc hk0 (by omega)⟩))

/-- An element's limbs as loads at its region's base. -/
theorem loads_of_eAt {env : Env} {r : Nat} {e : E} (h : EAt env.mem0 (env.base r) e) :
    (Sym.load r 0 8).eval env = (ProverAsm.Mle.F192.ofE e).c0 ∧
      (Sym.load r 8 8).eval env = (ProverAsm.Mle.F192.ofE e).c1 ∧
      (Sym.load r 16 8).eval env = (ProverAsm.Mle.F192.ofE e).c2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Sym.eval]
  · rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (off := 0)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.1), ofNat_toNat]
  · rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (off := 8) h.2.1, ofNat_toNat]
  · rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (off := 16) h.2.2, ofNat_toNat]

/-- A cut's fixed ghosts: the stack's base, the result, the iterator. -/
theorem fixed_regs {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {k' : Nat} (hA : At2 k' m0 8 NoOut NoH A P g st) :
    g 17 = rspOf m0 - 8#64 ∧ g 5 = reg m0 .rdi ∧ g 4 = reg m0 .rsi :=
  ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, hA.fixed.regs .rsi⟩

/-- **A table entry at a later state**: the table is apart from what the walks write. -/
theorem tab_at (hpre : NextPre T cp tab c k m0) {d : DataMem} {env : Env}
    {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ l)
    {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 8) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120))
    {g : Nat → BitVec 64}
    (hs : SameOutside m0.dmem d (fun a ↦ InLim env lim a ∨ NoH g a ∨ NoOut a ∨ Unm m0 a))
    {e : Nat} (he : e < tab.length) :
    EAt d (T + BitVec.ofNat 64 (24 * e)) (tab.getD e 0) := by
  have hn := hpre.nums
  have hareas := hpre.areas
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hareas
  have hmT := hareas.2.2.2.1.1
  have htw := hn.tw
  have hT0 : NoWrap T (24 * tab.length) := by unfold NoWrap; omega
  have hF : NoWrap (rspOf m0 - 8#64) 16 := by
    unfold NoWrap; rw [toNat_sub_of_le hn.stack.1]; have := hn.stack; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
  refine ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree (hpre.entries e he) fun t ht ↦ ?_
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hi : 24 * e + t < 24 * tab.length := by omega
  have hap : ∀ (x : BitVec 64) (n : Nat), NoWrap x n →
      (Apart x n T (24 * tab.length) ∨ tab.length = 0) →
      ¬ InRange x n (T + BitVec.ofNat 64 (24 * e + t)) := fun x n hx h ↦ by
    rcases h with h | h
    · exact notIn_of_apart h hx hT0 hi
    · omega
  refine hs _ fun h ↦ ?_
  rcases h with h | h | h | h
  · exact not_inLim hn hr hl (hap _ _ hF hn.s_t) (hap _ _ hn.out hn.o_t) (hap _ _ hn.it hn.i_t) h
  · exact h
  · exact h
  · exact not_isNone_of_isSome (hmT _ hi) h

/-- **From the next pair** to entry `k`, its first. -/
theorem edgeR (hpre : NextPre T cp tab c k m0) {k' : Nat}
    (hp : Placed KeccakGkr.Closure0Closure0Next.code k') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k' m0 8 NoOut NoH rC (PR T cp tab k m0) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, At2 k' m0 8 NoOut NoH nC (PN T cp tab c k m0) g st)
      st := by
  obtain ⟨hk64, hlt, g18, g19, g20, hdf0, hkeep0, hmem0⟩ := hA.p
  obtain ⟨h17, h5, h4⟩ := fixed_regs hA
  have hn := hpre.nums
  have h := hpre.it
  have hok := ok_r
  have hσ : ∀ q ∈ σRn, 18 ≤ q.1 := by simp [σRn]
  have hrA : (rC.envAt k' g st.data).regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32),
      (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++ [(cp, 24)] := by
    rw [regions_of (A := rC) (l := [(19, 24)]) rfl h17 h5 h4 g18 rfl]; simp [g19]
  refine At2.walk hp hA wR ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st' ⟨hm, -, hpc⟩
  let E := rC.envAt k' g st.data
  let g' := gOf σRn E
  have hv : E.vars = g := rfl
  have g'18 : g' 18 = addrOf nextTable := (ProverX64V3Clmul.Field.Powers.gOf_keep (by simp [σRn])).trans g18
  have g'20 : g' 20 = pairAt T (k / 64) := (ProverX64V3Clmul.Field.Powers.gOf_keep (by simp [σRn])).trans g20
  have hz : ((Sym.lit 0).eval E) = BitVec.ofNat 64 0 := rfl
  have h64 : ((Sym.lit 64).eval E) = BitVec.ofNat 64 64 := rfl
  have g'21 : g' 21 = T + BitVec.ofNat 64 (24 * loIdx k) := by
    show gOf σRn E 21 = _
    rw [ProverX64V3Clmul.Field.Powers.gOf_given rfl, addr_ofNat _ _ hz]
    show g 20 + _ = _
    rw [g20, pair_add]; congr 3; unfold loIdx; omega
  have g'22 : g' 22 = T + BitVec.ofNat 64 (24 * hiIdx k) := by
    show gOf σRn E 22 = _
    rw [ProverX64V3Clmul.Field.Powers.gOf_given rfl, addr_ofNat _ _ h64]
    show g 20 + _ = _
    rw [g20, pair_add]; congr 3; unfold hiIdx; omega
  have hr : (nC.envAt k' g' st'.data).regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32),
      (reg m0 .rsi, 120), (addrOf nextTable, 16)] ++
        [(T + BitVec.ofNat 64 (24 * loIdx k), 24), (T + BitVec.ofNat 64 (24 * hiIdx k), 24)] := by
    rw [regions_of (A := nC) (l := [(21, 24), (22, 24)]) rfl
      (by show gOf σRn E 17 = _; rw [gOf_low hσ (by decide)]; exact h17) (by show gOf σRn E 5 = _; rw [gOf_low hσ (by decide)]; exact h5)
      (by show gOf σRn E 4 = _; rw [gOf_low hσ (by decide)]; exact h4) g'18 rfl]
    simp [g'21, g'22]
  have hw := ProverX64V3Clmul.Field.Powers.edgeOkF_writes hok.1
  have hl : ∀ q ∈ [((2 : Nat), (0 : Nat), (48 : Nat)), (2, 96, 104)], (q.1 = 0 ∧ q.2.2 ≤ 8) ∨
      (q.1 = 1 ∧ q.2.2 ≤ 32) ∨ (q.1 = 2 ∧ q.2.2 ≤ 120) := by decide
  have hso := hm.sameOutside_within hA.wf hw
  -- the iterator's bytes the walk does not write: the rC state's, so the entry's
  have keep : ∀ (o v : Nat), 48 ≤ o → o + 8 ≤ 96 ∨ 104 ≤ o → o + 8 ≤ 120 →
      WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 h3 hv ↦
    hv.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      refine (hso _ fun hx ↦ ?_).trans (hkeep0 _ (by omega) (by omega))
      obtain ⟨q, hq, h2', h3', h4'⟩ := it_inLim hn hrA hl (by omega) hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at h3' h4' <;> omega
  have hb2 : E.regions[2]? = some (reg m0 .rsi, 120) := by rw [hrA]; rfl
  have hb4 : E.regions[4]? = some (cp, 24) := by rw [hrA]; rfl
  -- `c` in region 4, as at the entry
  have hcE : EAt E.mem0 (E.base 4) c := by
    rw [Env.base_eq hb4]
    refine ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree hpre.cAt fun t ht ↦ hA.frame _ fun h ↦ ?_
    have hareas := hpre.areas
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hareas
    have hF : NoWrap (rspOf m0 - 8#64) 16 := by
      unfold NoWrap; rw [toNat_sub_of_le hn.stack.1]; have := hn.stack; omega
    rcases h with h | h | h | h
    · exact not_inLim hn hrA (lim := rC.dirty) (by decide)
        (notIn_of_apart hn.s_c hF hn.c ht) (notIn_of_apart hn.o_c hn.out hn.c ht)
        (notIn_of_apart hn.i_c hn.it hn.c ht) h
    · exact h
    · exact h
    · exact not_isNone_of_isSome (hareas.2.2.2.2.1.1 t ht) h
  obtain ⟨lc0, lc1, lc2⟩ := loads_of_eAt hcE
  have wr : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 2 (o + i) wR.S0.mem = some (v, i)) →
      o + 8 ≤ 120 → WordAt st'.data.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
    fun o v hf ho ↦ word_write hm hb2 ho hf
  have hit : FmAt st'.data.dmem (reg m0 .rsi) T cp (pairs tab) c (k + 1) := by
    have hfront := wr 0 (.var 20) (by rw [hok.2.2]; decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hfront
    refine ⟨?_, fun _ ↦ ⟨?_, ?_, ?_⟩, fun _ ↦ ?_, fun _ ↦ wr 40 (.lit 64) (by rw [hok.2.2]; decide) (by decide),
      keep 48 0 le_rfl (.inl (by decide)) (by decide) h.back, ?_,
      keep 104 _ (by decide) (.inr le_rfl) (by decide) h.last,
      keep 112 _ (by decide) (.inr (by decide)) (by decide) h.cRef⟩
    · rw [if_neg (by omega), show (k + 1 - 1) / 64 = k / 64 by omega]
      simpa [Sym.eval, hv, g20] using hfront
    · have := wr 8 (.load 4 0 8) (by rw [hok.2.2]; decide) (by decide)
      rw [lc0] at this
      exact this
    · have := wr 16 (.load 4 8 8) (by rw [hok.2.2]; decide) (by decide)
      rw [lc1, show BitVec.ofNat 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc] at this
      exact this
    · have := wr 24 (.load 4 16 8) (by rw [hok.2.2]; decide) (by decide)
      rw [lc2, show BitVec.ofNat 64 24 = 8#64 + 16#64 from rfl, ← BitVec.add_assoc] at this
      exact this
    · have := wr 32 (.lit 1) (by rw [hok.2.2]; decide) (by decide)
      rw [show (k + 1 - 1) % 64 + 1 = 1 by omega]
      exact this
    · have := wr 96 (.bin .add .W64 (.var 20) (.lit 3072)) (by rw [hok.2.2]; decide) (by decide)
      rw [show (k + 1 + 63) / 64 = k / 64 + 1 by omega]
      have he : ((Sym.bin .add .W64 (.var 20) (.lit 3072)).eval E) = pairAt T (k / 64 + 1) := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv, g20, pairAt, BitVec.add_assoc,
          BitVec.ofNat_add_ofNat]
        congr 2
      rw [he] at this
      exact this
  have hbd := bounds_table (B := nC) (l := [(21, 24), (22, 24)]) hpre rfl rfl g'18 (k' := k')
    (dd := st'.data)
  have hcv : ∀ a, InLim E (rC.dirty ++ [(2, 0, 48), (2, 96, 104)]) a ∨ NoH g a →
      InLim (nC.envAt k' g' st'.data) nC.dirty a ∨ NoH g' a :=
    fun a h ↦ .inl (covered_all (fun _ _ ↦ rfl) hok.2.1 (h.elim id False.elim))
  have hdf : st'.data.df = m0.df := hm.df.trans hdf0
  refine .done _ ⟨g', hA.nextF (B := nC) (σ := σRn) (p := 4) (lim := [(2, 0, 48), (2, 96, 104)]) hm
    hpc hok.1 (fresh_nC hpre hlt (hA.kept.trans (hm.kept_ro hA.wf)) hr) ?_ hbd hcv
    ⟨hlt, g'18, g'21, g'22, hdf, hit, mem_step hn hA hmem0 hm hrA hw hl⟩⟩
  have hv' : (nC.envAt k' g' st'.data).vars = g' := rfl
  intro q hq
  simp only [nC, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (addrS (.var 20) (.var 23)).eval _ = _ + _
    rw [show (nC.envAt k' g' st'.data).base 4 = g' 21 from by simp [Env.base, hr, g'21],
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show _ = gOf σRn E 21
    rw [ProverX64V3Clmul.Field.Powers.gOf_given (σ := σRn) (j := 21) rfl]
    simp only [addrS, Sym.eval, hv']
    show BinOp.apply _ _ (gOf σRn E 20) (BinOp.apply _ _ (BinOp.apply _ _ (gOf σRn E 23)
      (BinOp.apply _ _ (gOf σRn E 23) _)) _) = _
    rw [ProverX64V3Clmul.Field.Powers.gOf_given (σ := σRn) (j := 23) rfl,
      ProverX64V3Clmul.Field.Powers.gOf_keep (σ := σRn) (j := 20) (by simp [σRn])]
    rfl
  · show (addrS (.var 20) (.var 24)).eval _ = _ + _
    rw [show (nC.envAt k' g' st'.data).base 5 = g' 22 from by simp [Env.base, hr, g'22],
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show _ = gOf σRn E 22
    rw [ProverX64V3Clmul.Field.Powers.gOf_given (σ := σRn) (j := 22) rfl]
    simp only [addrS, Sym.eval, hv']
    show BinOp.apply _ _ (gOf σRn E 20) (BinOp.apply _ _ (BinOp.apply _ _ (gOf σRn E 24)
      (BinOp.apply _ _ (gOf σRn E 24) _)) _) = _
    rw [ProverX64V3Clmul.Field.Powers.gOf_given (σ := σRn) (j := 24) rfl,
      ProverX64V3Clmul.Field.Powers.gOf_keep (σ := σRn) (j := 20) (by simp [σRn])]
    rfl

/-- The iterator where a walk writes only the result. -/
theorem it_keep (hn : Nums T cp tab m0) {env : Env} {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ l)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 1 ∧ q.2.2 ≤ 32) {d d' : DataMem}
    (hs : SameOutside d d' (InLim env lim)) {P kk : Nat} (h : FmAt d (reg m0 .rsi) T cp P c kk) :
    FmAt d' (reg m0 .rsi) T cp P c kk :=
  FmAt.of_agree h fun i hi ↦ hs _ fun hx ↦ by
    obtain ⟨q, hq, h2, -⟩ := it_inLim hn hr (fun q hq ↦ .inr (.inl (hl q hq))) hi hx
    have := (hl q hq).1
    omega

/-- **From entry `k`** to before the reduction: `c · (lo + hi)` unreduced. -/
theorem edgeN (hpre : NextPre T cp tab c k m0) {k' : Nat}
    (hp : Placed KeccakGkr.Closure0Closure0Next.code k') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k' m0 8 NoOut NoH nC (PN T cp tab c k m0) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, At2 k' m0 8 NoOut NoH aC (PA T cp tab c k m0) g st)
      st := by
  obtain ⟨hlt, g18, g21, g22, hdf0, hit0, hmem0⟩ := hA.p
  obtain ⟨h17, h5, h4⟩ := fixed_regs hA
  have hn := hpre.nums
  have hok := ok_n
  let E := nC.envAt k' g st.data
  have hr : E.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++
        [(T + BitVec.ofNat 64 (24 * loIdx k), 24), (T + BitVec.ofNat 64 (24 * hiIdx k), 24)] := by
    rw [regions_of (A := nC) (l := [(21, 24), (22, 24)]) rfl h17 h5 h4 g18 rfl]; simp [g21, g22]
  have hlen : 128 * pairs tab ≤ tab.length := Nat.mul_div_le _ _
  have hlo : loIdx k < tab.length := by unfold loIdx; unfold pairs at hlen hlt; omega
  have hhi : hiIdx k < tab.length := by unfold hiIdx; unfold pairs at hlen hlt; omega
  have hlE := tab_at hpre hr (lim := nC.dirty) (by decide) hA.frame hlo
  have hhE := tab_at hpre hr (lim := nC.dirty) (by decide) hA.frame hhi
  have hb2 : E.regions[2]? = some (reg m0 .rsi, 120) := by rw [hr]; rfl
  have hb4 : E.base 4 = T + BitVec.ofNat 64 (24 * loIdx k) := by simp [Env.base, hr]
  have hb5 : E.base 5 = T + BitVec.ofNat 64 (24 * hiIdx k) := by simp [Env.base, hr]
  obtain ⟨l0, l1, l2⟩ := loads_of_eAt (env := E) (r := 4) (by rw [hb4]; exact hlE)
  obtain ⟨h0, h1, h2⟩ := loads_of_eAt (env := E) (r := 5) (by rw [hb5]; exact hhE)
  have hcv := hit0.cv (by omega)
  have hb2' : E.base 2 = reg m0 .rsi := Env.base_eq hb2
  have c0 : (ld 2 8).eval E = (ProverAsm.Mle.F192.ofE c).c0 := by
    show E.load 2 8 8 = _
    rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by rw [hb2']; exact hcv.1), ofNat_toNat]
  have c1 : (ld 2 16).eval E = (ProverAsm.Mle.F192.ofE c).c1 := by
    show E.load 2 16 8 = _
    rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
      rw [hb2', show BitVec.ofNat 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc]; exact hcv.2.1),
      ofNat_toNat]
  have c2 : (ld 2 24).eval E = (ProverAsm.Mle.F192.ofE c).c2 := by
    show E.load 2 24 8 = _
    rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
      rw [hb2', show BitVec.ofNat 64 24 = 8#64 + 16#64 from rfl, ← BitVec.add_assoc]; exact hcv.2.2),
      ofNat_toNat]
  have hcV : cV E = ProverAsm.Mle.F192.ofE c := by simp only [cV, c0, c1, c2]
  have hlV : loV E = ProverAsm.Mle.F192.ofE (tab.getD (loIdx k) 0) := by simp only [loV, l0, l1, l2]
  have hhV : hiV E = ProverAsm.Mle.F192.ofE (tab.getD (hiIdx k) 0) := by simp only [hiV, h0, h1, h2]
  refine At2.walk hp hA wN ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st' ⟨hm, -, hpc⟩
  let g' := gOf σA E
  have gv : ∀ j v, σAx.lookup j = some v → gOf σA E j = v.eval E := fun j v h ↦ by
    rw [σA_eq]
    exact ProverX64V3Clmul.Field.Powers.gOf_given h
  have g'18 : g' 18 = addrOf nextTable :=
    (ProverX64V3Clmul.Field.Powers.gOf_keep (by simp [σA])).trans g18
  have hw := ProverX64V3Clmul.Field.Powers.edgeOkF_writes hok.1
  have hso := hm.sameOutside_within hA.wf hw
  have hbd := bounds_table (B := aC) (l := [(21, 24), (22, 24)]) hpre rfl rfl g'18 (k' := k')
    (dd := st'.data)
  have hcv' : ∀ a, InLim E (nC.dirty ++ [(1, 0, 8)]) a ∨ NoH g a →
      InLim (aC.envAt k' g' st'.data) aC.dirty a ∨ NoH g' a :=
    fun a h ↦ .inl (covered_all (fun _ _ ↦ rfl) hok.2.1 (h.elim id False.elim))
  refine .done _ ⟨g', hA.nextF (B := aC) (σ := σA) (p := 6) (lim := [(1, 0, 8)]) hm hpc hok.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) hbd hcv'
    ⟨hlt, g'18, hm.df.trans hdf0, it_keep hn hr (by decide) hso hit0, ?_,
      mem_step hn hA hmem0 hm hr hw (by decide)⟩⟩
  rw [← hlV, ← hhV, ← hcV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gv 25 _ rfl]; rfl
  · rw [gv 26 _ rfl]; rfl
  · rw [gv 27 _ rfl]; rfl
  · rw [gv 44 _ rfl]; exact eval_d0L_lo E
  · rw [gv 45 _ rfl]; exact eval_d1L_lo E
  · rw [gv 46 _ rfl]; exact eval_d0L_hi E
  · rw [gv 47 _ rfl]; exact eval_d1L_hi E
  · rw [gv 48 _ rfl]; exact eval_d2L_lo E
  · rw [gv 49 _ rfl]; exact eval_d2L_hi E

/-- **From before the reduction** to the return: the entry stored, `Some(item tab c k)`. -/
theorem edgeA (hpre : NextPre T cp tab c k m0) {k' : Nat}
    (hp : Placed KeccakGkr.Closure0Closure0Next.code k') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k' m0 8 NoOut NoH aC (PA T cp tab c k m0) g st) :
    Eventually (step1 Host.exe) (Done T cp tab c k m0) st := by
  obtain ⟨hlt, g18, hdf0, hit0, hvals, hmem0⟩ := hA.p
  obtain ⟨h17, h5, h4⟩ := fixed_regs hA
  have hn := hpre.nums
  let E := aC.envAt k' g st.data
  have hr : E.regions = [(rspOf m0 - 8#64, 16), (reg m0 .rdi, 32), (reg m0 .rsi, 120),
      (addrOf nextTable, 16)] ++ [(g 21, 24), (g 22, 24)] := by
    rw [regions_of (A := aC) (l := [(21, 24), (22, 24)]) rfl h17 h5 h4 g18 rfl]; rfl
  have hb1 : E.regions[1]? = some (reg m0 .rdi, 32) := by rw [hr]; rfl
  have hb1' : E.base 1 = reg m0 .rdi := Env.base_eq hb1
  -- the tag, known at the cut
  have htag : WordAt st.data.dmem (reg m0 .rdi) 8 1 := by
    have := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (d := st.data.dmem) (a := reg m0 .rdi)
      (x := BitVec.ofNat 64 1) fun i hi ↦ by
        rw [List.length_map, List.length_range] at hi
        have hk := hA.m.known ⟨1, 0, 8, .lit 1⟩ (by simp [aC, Cut2.S, init]) i hi
        rw [hb1', Nat.zero_add] at hk
        simp only [List.getElem_map, List.getElem_range]
        exact hk
    simpa using this
  refine At2.walk hp hA wA ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st' ⟨hm, -, hpc⟩
  have hok := ok_a
  have hw : writesWithin wA.S0 [(1, 8, 32)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hso := hm.sameOutside_within hA.wf hw
  have hu := stored_eq (env := E) hvals
  have hval : (⟨(cL 0).eval E, (cL 1).eval E, c2L.eval E⟩ : F192) =
      ProverAsm.Mle.F192.ofE (item tab c k) := by
    rw [hu, item, ofE_interp]; rfl
  have wr : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 1 (o + i) wA.S0.mem = some (v, i)) →
      o + 8 ≤ 32 → WordAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
    fun o v hf ho ↦ word_write hm hb1 ho hf
  refine .done _ (done_exit hpre hA hmem0 hm hpc hok hr (by decide) (hm.df.trans hdf0) ?_)
  rw [if_pos hlt]
  refine ⟨htag.of_agree fun i hi ↦ hso _ fun hx ↦ ?_, ⟨?_, ?_, ?_⟩,
    it_keep hn hr (by decide) hso hit0⟩
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hx
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hb1] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [toNat_add_of_lt (by have := hn.out; omega)] at h1
    simp only at h1
    omega
  · have := wr 8 (cL 0) (by rw [wA_store]; decide) (by decide)
    rw [show (cL 0).eval E = (ProverAsm.Mle.F192.ofE (item tab c k)).c0 from congrArg F192.c0 hval] at this
    exact this
  · have := wr 16 (cL 1) (by rw [wA_store]; decide) (by decide)
    rw [show (cL 1).eval E = (ProverAsm.Mle.F192.ofE (item tab c k)).c1 from congrArg F192.c1 hval,
      show BitVec.ofNat 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc] at this
    exact this
  · have := wr 24 c2L (by rw [wA_store]; decide) (by decide)
    rw [show c2L.eval E = (ProverAsm.Mle.F192.ofE (item tab c k)).c2 from congrArg F192.c2 hval,
      show BitVec.ofNat 64 24 = 8#64 + 16#64 from rfl, ← BitVec.add_assoc] at this
    exact this

/-- **`next` meets its contract.** -/
theorem next_spec {k' : Nat} (hp : Placed KeccakGkr.Closure0Closure0Next.code k') : NextSpec := by
  intro T cp tab c k m0 hpre
  rw [hp.label KeccakGkr.Closure0Closure0Next.entry_at,
    show KeccakGkr.Closure0Closure0Next.entryOffset = 0 from rfl, Nat.add_zero]
  have fromN : ∀ g st, At2 k' m0 8 NoOut NoH nC (PN T cp tab c k m0) g st →
      Eventually (step1 Host.exe) (Done T cp tab c k m0) st := fun _ _ h ↦
    Eventually.bind (edgeN hpre hp h) fun _ ⟨_, h⟩ ↦ edgeA hpre hp h
  refine Eventually.bind (edgeEntry hpre hp) fun _ h ↦ ?_
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact .done _ h
  · exact Eventually.bind (edgeR hpre hp h) fun _ ⟨_, h⟩ ↦ fromN _ _ h
  · exact fromN _ _ h

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Next
