module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Ret
public import ProverAsm.Bus.X64.Sort.QsU.Small.Facts
public import ProverAsm.Bus.X64.Sort.Qs.Shrink
public import ProverAsm.Bus.X64.Sort.SmallP.Lists
public import ProverAsm.Bus.X64.Sort.SmallP.Conds

/-!
# `small_sort_network`'s merge

`bidirectional_merge` of `cur`'s sorted halves `W` (in the slice) into the scratch (`spU`), in the frame's top (`F'`),
as `SmallP`'s merge over the key `id` (`SmallP.Lists`, `SmallP.Model`): after `k` steps from each end the scratch's
first and last `k` are the merge's output's (`MgSt`). The cuts' regions: the runs' fronts and backs elements of the
slice (`sl`), read only; the output's ends elements of the scratch (`sc`), born in the stack below the frame's top.

- `m653_step`: the loop's start, no step from either end;
- `mg_step`: one step from each end (`SmallP.ends_step`), then the loop again, an odd `n`'s last element (`od`), or
  for an even `n` the ends met (`SmallP.od_lists`), the panic ruled out, `memcpy` back (`cp`);
- `od_step`: the odd element, the ends met, `cp`;
- `mg_done`: from `t653` (`Qs.AtQ.shrink` to `m653`) through the loop (`Cfg.spec2`) to `cp`, the whole frame back
  (`Qs.AtQ.grow`) to `cpF`, `memcpy` (`cp_step`) and the return (`cr_step`).
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.QsU (F jt Le got_regOk got_apart_stk base_got)
open ProverAsm.Bus.X64.Sort.QsL (σOf limOf)
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR lT rT tle leB mT out front_step back_step ends_step ends_counts
  out_getD out_sorted_perm od_lists mT_length ev_mul ev_sub ev_ultN ev_ptr0 ev_eqN ev_testc ev_test1 ev_odd ww_edge z0
  al_of lT_length rT_length)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeLt4

set_option Elab.async false

@[expose] public section

/-- The slice's element `i`. -/
abbrev sl (m0 : MachineData) (i : Nat) : BitVec 64 := off (reg m0 .rdi) (8 * i)

/-- The scratch's element `j`. -/
abbrev sc (m0 : MachineData) (j : Nat) : BitVec 64 := off (spU m0) (8 * j)

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- **The merge after `k` steps from each end**: the slice `pre ++ W`, `W` `cur`'s halves sorted; the fronts at `a`
of the left half and `b` of the right, the backs at `p` and `q` (their counts left); the scratch's first `k` and its
last `k` the output's. -/
structure MgSt (d : MachineData) (σc : RtState) (pre cur W : List Nat) (k a b p q : Nat) : Prop where
  now : RtNow 8 rt S σ xs m0 σc d
  df : d.df = false
  v : ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (pre ++ W)
  perm : (pre ++ cur).Perm xs
  done : Model.Sort.Done Le pre cur
  wl : W.length = cur.length
  lp : (W.take (hl cur)).Perm (srcL cur)
  ls : (W.take (hl cur)).Pairwise fun x y => id x ≤ id y
  rp : (W.drop (hl cur)).Perm (srcR cur)
  rs : (W.drop (hl cur)).Pairwise fun x y => id x ≤ id y
  n18 : 18 ≤ cur.length
  n32 : cur.length ≤ 32
  ha : a ≤ hl cur
  hp : p ≤ hl cur
  hb : b ≤ W.length - hl cur
  hq : q ≤ W.length - hl cur
  dr : (mT id W (hl cur)).drop k = ((lT (hl cur)).drop a).merge ((rT (hl cur) W.length).drop b) (tle id W)
  tk : (mT id W (hl cur)).take (W.length - k) =
    ((lT (hl cur)).take p).merge ((rT (hl cur) W.length).take q) (tle id W)
  fr : ElemsAt UsizeAt 8 d.dmem (spU m0) ((out id W (hl cur)).take k)
  bk : ElemsAt UsizeAt 8 d.dmem (sc m0 (W.length - k)) ((out id W (hl cur)).drop (W.length - k))

/-- The loop's ghosts after `k` steps: `v` (20), `n` (21), the fronts (26, 27), the backs (28, 29; each the element
before its run's rest), the output's front and back (30, 31), `-k` (32), `-h` (33). -/
def MgG (P n h k a b p q : Nat) (g : Nat → BitVec 64) : Prop :=
  g 20 = sl m0 P ∧ g 21 = BitVec.ofNat 64 n ∧ g 26 = sl m0 (P + a) ∧ g 27 = sl m0 (P + h + b) ∧
    g 28 + BitVec.ofNat 64 8 = sl m0 (P + p) ∧ g 29 + BitVec.ofNat 64 8 = sl m0 (P + h + q) ∧ g 30 = sc m0 k ∧
    g 31 = sc m0 (n - 1 - k) ∧ g 32 = -BitVec.ofNat 64 k ∧ g 33 = -BitVec.ofNat 64 h

/-- At the merge's loop, after `k < h` steps. -/
def PMg (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre cur W k a b p q, MgSt rt S σ xs m0 d σc pre cur W k a b p q ∧ k < hl cur ∧
    MgG m0 pre.length cur.length (hl cur) k a b p q g

/-- At an odd `n`'s last element, after `h` steps: the fronts (34, 35), the backs past their rests (36, 37), the
output's front (38). -/
def POd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre cur W a b p q, MgSt rt S σ xs m0 d σc pre cur W (hl cur) a b p q ∧ cur.length % 2 = 1 ∧
    g 20 = sl m0 pre.length ∧ g 21 = BitVec.ofNat 64 cur.length ∧ g 34 = sl m0 (pre.length + a) ∧
    g 35 = sl m0 (pre.length + hl cur + b) ∧ g 36 = sl m0 (pre.length + p) ∧
    g 37 = sl m0 (pre.length + hl cur + q) ∧ g 38 = sc m0 (hl cur)

end

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_stepF (c : SBool) : (stepF c).eval E = if c.eval E then BitVec.ofNat 64 8 else 0#64 := by
  show BinOp.apply .mul .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 8) = _
  cases c.eval E <;> decide

/-- The left back's step: one element back when the right back is below it. -/
theorem ev_mvL (c : SBool) :
    (Sym.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.lit 8)).eval E =
      if c.eval E then BitVec.ofNat 64 (2 ^ 64 - 8) else 0#64 := by
  show BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 0)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 8) = _
  cases c.eval E <;> decide

/-- The right back's step: one element back unless the right back is below the left. -/
theorem ev_mvR (c : SBool) :
    (Sym.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite c (.lit 1) (.lit 0))) (.lit 8)).eval E =
      if c.eval E then 0#64 else BitVec.ofNat 64 (2 ^ 64 - 8) := by
  show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 8) = _
  cases c.eval E <;> decide

theorem ev_neg (x : Sym) : (Sym.un .neg .W64 x).eval E = -x.eval E := by
  show UnOp.apply .neg .W64 (x.eval E) = _
  simp only [UnOp.apply, low_W64, ext_W64]

/-- `-k - 1`. -/
theorem ev_dec {x : Sym} {j : Nat} (hx : x.eval E = -BitVec.ofNat 64 j) :
    (Sym.bin .sub .W64 x (.lit 1)).eval E = -BitVec.ofNat 64 (j + 1) := by
  rw [ev_sub, hx, ev_lit, BitVec.ofNat_add]
  grind

omit [Kraken.Labels] in
/-- `-a = -b` for small `a`, `b`. -/
theorem neg_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    -BitVec.ofNat 64 a = -BitVec.ofNat 64 b ↔ a = b := by
  rw [BitVec.neg_inj]
  exact ofNat_inj ha hb

omit [Kraken.Labels] in
/-- `y < x` is not `x ≤ y`. -/
theorem lt_not_le (x y : Nat) : decide (y < x) = !decide (x ≤ y) := by
  rw [← decide_not]
  exact decide_eq_decide.mpr Nat.not_le.symm

end

theorem getElem_getD {l : List Nat} {i : Nat} (h : i < l.length) : l[i] = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem tle_eq (W : List Nat) (i j : Nat) : tle id W i j = decide (W.getD i 0 ≤ W.getD j 0) := rfl

/-- The back's pick, as the code's store makes it: the right half's element unless the left half's is larger. -/
theorem pick_back (W : List Nat) (i j : Nat) :
    (if (decide (W.getD i 0 ≤ W.getD j 0) && !decide (W.getD j 0 = W.getD i 0)) = true then
      BitVec.ofNat 64 (W.getD j 0) else BitVec.ofNat 64 (W.getD i 0)) =
      BitVec.ofNat 64 (W.getD (if decide (W.getD i 0 ≤ W.getD j 0) = true then j else i) 0) := by
  by_cases h1 : W.getD i 0 ≤ W.getD j 0
  · by_cases h2 : W.getD j 0 = W.getD i 0
    · rw [decide_eq_true h1, decide_eq_true h2]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [h2]
    · simp only [decide_eq_true h1, decide_eq_false h2, Bool.not_false, Bool.and_self, ↓reduceIte]
  · simp only [decide_eq_false h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem sl_succ (m0 : MachineData) (i : Nat) : sl m0 i + BitVec.ofNat 64 8 = sl m0 (i + 1) := by
  rw [sl, sl, off, off, addr_add, show 8 * i + 8 = 8 * (i + 1) by omega]

theorem sc_succ (m0 : MachineData) (j : Nat) : BitVec.ofNat 64 8 + sc m0 j = sc m0 (j + 1) := by
  rw [BitVec.add_comm, sc, sc, off, off, addr_add, show 8 * j + 8 = 8 * (j + 1) by omega]

/-- The element before `i`, from the one past it. -/
theorem pred8 {m0 : MachineData} {x : BitVec 64} {i : Nat} (hi : 1 ≤ i) (h : x + BitVec.ofNat 64 8 = sl m0 i) :
    x = sl m0 (i - 1) := by
  have e : sl m0 i = sl m0 (i - 1) + BitVec.ofNat 64 8 := by rw [sl_succ, Nat.sub_add_cancel hi]
  rw [e] at h
  simpa using congrArg (· - BitVec.ofNat 64 8) h

/-- One element back. -/
theorem back1 {m0 : MachineData} {x : BitVec 64} {i p : Nat} (hp : 1 ≤ p) (h : x + BitVec.ofNat 64 8 = sl m0 (i + p)) :
    x + BitVec.ofNat 64 (2 ^ 64 - 8) + BitVec.ofNat 64 8 = sl m0 (i + (p - 1)) := by
  rw [pred8 (by omega) h, BitVec.add_assoc, show BitVec.ofNat 64 (2 ^ 64 - 8) + BitVec.ofNat 64 8 = 0#64 by decide,
    BitVec.add_zero, show i + p - 1 = i + (p - 1) by omega]

/-- The left back's step: one element back unless the left half's element is at most the right half's (`t`). -/
theorem backL {m0 : MachineData} {x : BitVec 64} {i p : Nat} (hp : 1 ≤ p) (h : x + BitVec.ofNat 64 8 = sl m0 (i + p))
    (t : Bool) : x + (if (!t) = true then BitVec.ofNat 64 (2 ^ 64 - 8) else 0#64) + BitVec.ofNat 64 8 =
      sl m0 (i + if t = true then p else p - 1) := by
  cases t
  · exact back1 hp h
  · simpa using h

/-- The right back's step: one element back when the left half's element is at most the right half's (`t`). -/
theorem backR {m0 : MachineData} {x : BitVec 64} {i q : Nat} (hq : 1 ≤ q) (h : x + BitVec.ofNat 64 8 = sl m0 (i + q))
    (t : Bool) : x + (if (!t) = true then 0#64 else BitVec.ofNat 64 (2 ^ 64 - 8)) + BitVec.ofNat 64 8 =
      sl m0 (i + if t = true then q - 1 else q) := by
  cases t
  · simpa using h
  · exact back1 hq h

/-- The left front's step: one element on when it is taken (`t`). -/
theorem frontL (m0 : MachineData) (i a : Nat) (t : Bool) :
    sl m0 (i + a) + (if t = true then BitVec.ofNat 64 8 else 0#64) = sl m0 (i + if t = true then a + 1 else a) := by
  cases t
  · simp
  · simpa [Nat.add_assoc] using sl_succ m0 (i + a)

/-- The right front's step: one element on unless the left one is taken (`t`). -/
theorem frontR (m0 : MachineData) (i b : Nat) (t : Bool) :
    sl m0 (i + b) + (if (!t) = true then BitVec.ofNat 64 8 else 0#64) = sl m0 (i + if t = true then b else b + 1) := by
  cases t
  · simpa [Nat.add_assoc] using sl_succ m0 (i + b)
  · simp

/-- The output's back, as the loop's store forms it: `rsp + 8 n + 64` plus `8 (-j)`. -/
theorem ev_back [Kraken.Labels] {E : Env} {m0 : MachineData} (h0 : E.regions[0]? = some
    (rspOf m0 - BitVec.ofNat 64 48, 56))
    {t21 t32 : Sym} {n j : Nat} (h21 : t21.eval E = BitVec.ofNat 64 n) (h32 : t32.eval E = -BitVec.ofNat 64 j)
    (hj : j < n) :
    (Sym.bin .add .W64 (.bin .add .W64 (.lit 64) (.bin .add .W64 (.ptr 0 (-328)) (.bin .mul .W64 t21 (.lit 8))))
      (.bin .mul .W64 t32 (.lit 8))).eval E = sc m0 (n - 1 - j) := by
  rw [ev_add, ev_add, ev_lit, ev_add, ev_ptr0 h0, ev_mul, ev_mul, h21, h32, ev_lit, sc, off, spU]
  have e : BitVec.ofNat 64 (8 * (n - 1 - j)) + BitVec.ofNat 64 j * BitVec.ofNat 64 8 + BitVec.ofNat 64 8 =
      BitVec.ofNat 64 n * BitVec.ofNat 64 8 := by
    rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1
    omega
  grind

/-! ## Addresses -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

omit [Host] in
theorem fs_le (hS : F ≤ S) : F' ≤ S := by
  have : F = 384 := rfl
  simp only [F']
  omega

/-- **The addresses as numbers**: the stack, the slice off it. -/
theorem nums (hpre : QsU.Pre rt S L σ xs m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ (reg m0 .rdi).toNat + 8 * xs.length < 2 ^ 64 ∧
      ((reg m0 .rdi).toNat + 8 * xs.length ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat) := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hend := slice_end hpre.1.1
  have hoff := (slice_facts hpre.1.1).1
  unfold OffStack NoWrap Apart at hoff
  rw [rsp_sub hS0] at hoff
  exact ⟨hS0, hS1, hend, by omega⟩

theorem sl_toNat (hpre : QsU.Pre rt S L σ xs m0) {i : Nat} (hi : i ≤ xs.length) :
    (sl m0 i).toNat = (reg m0 .rdi).toNat + 8 * i :=
  toNat_add_ofNat _ _ (by have := slice_end hpre.1.1; omega)

theorem sc_toNat (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {j : Nat} (hj : j ≤ 32) :
    (sc m0 j).toNat = (rspOf m0).toNat - 304 + 8 * j := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF : F = 384 := rfl
  have hsp : (spU m0).toNat = (rspOf m0).toNat - 304 := rsp_sub (by omega)
  rw [sc, off, toNat_add_ofNat _ _ (by rw [hsp]; omega), hsp]

/-- The scratch's elements are apart. -/
theorem sc_inj (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {i j : Nat} (hi : i ≤ 32) (hj : j ≤ 32)
    (h : sc m0 i = sc m0 j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [sc_toNat hpre hS hi, sc_toNat hpre hS hj] at this
  omega

omit [Host] in
theorem sl_in {i : Nat} (hi : i < xs.length) : InSl 8 xs m0 (sl m0 i) 8 := ⟨8 * i, by omega, rfl⟩

theorem sc_stk (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {j : Nat} (hj : j < 32) : InStk F' S m0 (sc m0 j) 8 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF : F = 384 := rfl
  refine ⟨S - 304 + 8 * j, by simp only [F']; omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [sc_toNat hpre hS (by omega), toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit [Host] in
/-- `cur`'s element `i`, in the slice after `pre`. -/
theorem curAt {d : DataMem} {pre W : List Nat} (hv : ElemsAt UsizeAt 8 d (reg m0 .rdi) (pre ++ W)) {i : Nat}
    (hi : i < W.length) : UsizeAt d (sl m0 (pre.length + i)) (W.getD i 0) := by
  have := (ElemsAt.append.mp hv).2 i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  show UsizeAt d (reg m0 .rdi + BitVec.ofNat 64 (8 * (pre.length + i))) _
  rw [Nat.mul_add, ← addr_add]
  exact this

omit [Host] in
/-- One element. -/
theorem elems_one {d : DataMem} {a : BitVec 64} {x : Nat} (h : UsizeAt d a x) : ElemsAt UsizeAt 8 d a [x] :=
  fun j hj => by
    obtain rfl : j = 0 := by simp at hj; omega
    simpa [off] using h

omit [Host] in
/-- A word a leaf stored at byte `0` of region `r`: its value's. -/
theorem stored [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r : Nat} {b : BitVec 64}
    (hr : E.regions[r]? = some (b, 8)) {v : Sym} (hf : stW Sy r v = true) {x : Nat} (hx : v.eval E = BitVec.ofNat 64 x)
    (hx64 : x < 2 ^ 64) : UsizeAt d.dmem b x := by
  have := usize_write hm.mem hr (o := 0) (by decide) (stW_spec hf)
  rwa [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

omit [Host] in
/-- A word through a region at an element. -/
theorem ld [Kraken.Labels] {E : Env} {r : Nat} {b : BitVec 64} {n x : Nat} (hb : E.regions[r]? = some (b, n))
    (h : UsizeAt E.mem0 b x) : E.load r 0 8 = BitVec.ofNat 64 x :=
  Coarsen.load_usize hb (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h)

omit [Host] in
/-- A byte none of `lim`'s ranges covers. -/
theorem not_inLim [Kraken.Labels] {E : Env} {lim : List (Nat × Nat × Nat)} {a : BitVec 64}
    (h : ∀ q ∈ lim, ∀ b n, E.regions[q.1]? = some (b, n) → a.toNat < b.toNat + q.2.1 ∨ b.toNat + q.2.2 ≤ a.toNat) :
    ¬InLim E lim a := fun ⟨q, hq, b, n, hb, h1, h2⟩ => by rcases h q hq b n hb with h | h <;> omega

end

/-! ## The cuts' regions -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- A region past the frame's top but the scratch's: the GOT slot, not born; an element of the slice, born and read
only. -/
def Other (B : Cut2) (xs : List Nat) (m0 : MachineData) (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  (b = gotAddr "memcpy" ∧ n = 8 ∧ r = 1 ∧ 1 ∉ B.born) ∨ (∃ i < xs.length, b = sl m0 i ∧ n = 8 ∧ r ∈ B.born ∧ r ∈ B.ro)

/-- A region past the frame's top: `Other`, or the scratch's element `ix r`, born. -/
def Kind (B : Cut2) (xs : List Nat) (m0 : MachineData) (ix : Nat → Option Nat) (r : Nat) (b : BitVec 64) (n : Nat) :
    Prop :=
  (ix r = none ∧ Other B xs m0 r b n) ∨ ∃ j, ix r = some j ∧ j < 32 ∧ b = sc m0 j ∧ n = 8 ∧ r ∈ B.born

theorem Kind.regOk (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {B : Cut2} {ix : Nat → Option Nat} {r : Nat}
    {b : BitVec 64} {n : Nat} (h : Kind B xs m0 ix r b n) : RegOkS 8 F' S σ xs m0 B r b n := by
  rcases h with ⟨-, ⟨rfl, rfl, rfl, h1⟩ | ⟨i, hi, rfl, rfl, hb, -⟩⟩ | ⟨j, -, hj, rfl, rfl, hb⟩
  · exact (got_regOk hpre (B := B) h1).s
  · exact (regOk_of_sl hpre (sl_in hi) (by decide) hb).s
  · exact regOk_of_stk hpre (sc_stk hpre hS hj) (by decide) hb

/-- The scratch's element `j` and another region: apart. -/
theorem Kind.apart (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {B : Cut2} {ix : Nat → Option Nat} {r : Nat}
    {b : BitVec 64} {n j : Nat} (hj : j < 32) (h : Kind B xs m0 ix r b n) (hne : ix r ≠ some j) :
    Apart (sc m0 j) 8 b n ∧ Apart b n (sc m0 j) 8 := by
  rcases h with ⟨-, ⟨rfl, rfl, -, -⟩ | ⟨i, hi, rfl, rfl, -, -⟩⟩ | ⟨i, hix, hi, rfl, rfl, -⟩
  · have := got_apart_stk hpre (by decide) (sc_stk hpre hS hj)
    exact ⟨Or.symm this, this⟩
  · have := InSl.apart_stk hpre (sl_in hi) (sc_stk hpre hS hj)
    exact ⟨this.2, this.1⟩
  · have hij : i ≠ j := fun h => hne (by rw [hix, h])
    have t1 := sc_toNat hpre hS (j := i) (by omega)
    have t2 := sc_toNat hpre hS (j := j) (by omega)
    unfold Apart
    rw [t1, t2]
    omega

/-- **A cut of the frame's top's regions**: each a `Kind`, those not read only the scratch's, distinct elements of
it; so `RegOkS`, and apart unless both are read only. -/
theorem kinds_ok (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    (ix : Nat → Option Nat) (hk : ∀ r, 1 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → Kind B xs m0 ix r b n)
    (hro : ∀ r, r ∉ B.ro → ix r = none → ∀ b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) → False)
    (hinj : ∀ r r2 j, r ≠ r2 → ix r = some j → ix r2 = some j → False) :
    (∀ r, 1 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → RegOkS 8 F' S σ xs m0 B r b n) ∧
    (∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) := by
  refine ⟨fun r hr b n hb => (hk r hr b n hb).regOk hpre hS, fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro' => ?_⟩
  -- a region not read only: the scratch's
  have hsc : ∀ {r b n}, 1 ≤ r → (B.regions g')[r]? = some (b, n) → r ∉ B.ro →
      ∃ j, ix r = some j ∧ j < 32 ∧ b = sc m0 j ∧ n = 8 := fun {r b n} hr hb h => by
    rcases hk r hr b n hb with ⟨h0, -⟩ | ⟨j, h1, h2, h3, h4, -⟩
    · exact (hro r h h0 b n hr hb).elim
    · exact ⟨j, h1, h2, h3, h4⟩
  rcases hro' with h | h
  · obtain ⟨j, hix, hj, rfl, rfl⟩ := hsc hr hb h
    exact (Kind.apart hpre hS hj (hk r2 hr2 b2 n2 hb2) fun h2 => hinj r r2 j hne hix h2).1
  · obtain ⟨j, hix, hj, rfl, rfl⟩ := hsc hr2 hb2 h
    exact (Kind.apart hpre hS hj (hk r hr b n hb) fun h2 => hinj r2 r j (Ne.symm hne) hix h2).2

end

/-- Two of the scratch's elements, regions 6 and 7. -/
theorem ix2_inj {x y : Nat} (hxy : x ≠ y) : ∀ r r2 j, r ≠ r2 →
    (if r = 6 then some x else if r = 7 then some y else none) = some j →
    (if r2 = 6 then some x else if r2 = 7 then some y else none) = some j → False := by
  intro r r2 j hne h1 h2
  split_ifs at h1 h2 <;> simp_all

/-- One of the scratch's elements, region 4. -/
theorem ix1_inj {x : Nat} : ∀ r r2 j, r ≠ r2 → (if r = 4 then some x else none) = some j →
    (if r2 = 4 then some x else none) = some j → False := by
  intro r r2 j hne h1 h2
  split_ifs at h1 h2
  simp_all

/-! ## Into the loop and its end -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState}

/-- **A leaf into the loop**: its ghosts the loop's after `k` steps. -/
theorem into_mg (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F' + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F'))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σOf mg Sy) A mg 2 Sy (limOf A) = true) (hlim : LimOkS 8 F' S xs m0 A g (limOf A))
    (h17 : gOf (σOf mg Sy) (A.envAt k g st.data) 17 = g 17) (h18 : gOf (σOf mg Sy) (A.envAt k g st.data) 18 = g 18)
    (e18 : g 18 = gotAddr "memcpy") {σc : RtState} {pre cur W : List Nat} {kk a b p q : Nat}
    (hP : MgSt rt S σ xs m0 st'.data σc pre cur W kk a b p q) (hkh : kk < hl cur) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (ha1 : a < hl cur) (hb1 : hl cur + b < cur.length)
    (hG : MgG m0 pre.length cur.length (hl cur) kk a b p q (gOf (σOf mg Sy) (A.envAt k g st.data))) :
    AtQ 8 F' k S σ xs m0 mg (PMg rt S σ xs m0) (gOf (σOf mg Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf mg Sy) (A.envAt k g st.data) with hg'
  have hG' := hG
  obtain ⟨g20, g21, g26, g27, g28, g29, g30, g31, g32, g33⟩ := hG'
  have hpl : pre.length + cur.length = xs.length := by simpa using hP.perm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have n32 := hP.n32
  have hWl := hP.wl
  have hpb := hP.hp
  have hqb := hP.hq
  rw [hWl] at hqb
  have p28 := pred8 (by omega) g28
  have p29 := pred8 (by omega) g29
  have hreg : mg.regions g' = [(g' 17, 56), (g' 18, 8), (g' 26, 8), (g' 27, 8), (g' 28, 8), (g' 29, 8), (g' 30, 8),
      (g' 31, 8)] := rfl
  let ix : Nat → Option Nat := fun r => if r = 6 then some kk else if r = 7 then some (cur.length - 1 - kk) else none
  have hk : ∀ r, 1 ≤ r → ∀ b n, (mg.regions g')[r]? = some (b, n) → Kind mg xs m0 ix r b n := by
    intro r hr b n hb
    rw [hreg] at hb
    match r, hb with
    | 1, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inl ⟨by rw [h18, e18], rfl, rfl, by decide⟩⟩
    | 2, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inr ⟨_, by omega, g26, rfl, by decide, by decide⟩⟩
    | 3, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inr ⟨_, by omega, g27, rfl, by decide, by decide⟩⟩
    | 4, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inr ⟨_, by omega, p28, rfl, by decide, by decide⟩⟩
    | 5, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inr ⟨_, by omega, p29, rfl, by decide, by decide⟩⟩
    | 6, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr ⟨kk, rfl, by omega, g30, rfl, by decide⟩
    | 7, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr ⟨_, rfl, by omega, g31, rfl, by decide⟩
    | r + 8, hb => simp at hb
  have hro : ∀ r, r ∉ mg.ro → ix r = none → ∀ b n, 1 ≤ r → (mg.regions g')[r]? = some (b, n) → False := by
    intro r hr h0 b n h1 hb
    rw [hreg] at hb
    match r, hb with
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact hr (by decide)
    | 6, _ | 7, _ => simp [ix] at h0
    | r + 8, hb => simp at hb
  have hinj : ∀ r r2 j, r ≠ r2 → ix r = some j → ix r2 = some j → False :=
    ix2_inj (by omega)
  obtain ⟨hreg', hap⟩ := kinds_ok hpre hS ix hk hro hinj
  refine to_cutS hpre (fs_le hS) hA hA0 hAd hm hpc hok hlim rfl rfl h17 hreg' hap ?_
    (fun q hq => by cases hq) ⟨σc, pre, cur, W, kk, a, b, p, q, hP, hkh, hG⟩
  -- the aliases: the fronts and backs at their ghosts, the output's back as the store forms it
  intro q hq
  set E' := mg.envAt k g' st'.data
  have r0 : E'.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    show (mg.regions g')[0]? = _
    rw [hreg, h17, base_fr hA]
    rfl
  have hb : ∀ r j, (mg.rs[r]?).map Prod.fst = some j → E'.base r = g' j := fun r j h => by
    cases hr : mg.rs[r]? with
    | none => rw [hr] at h; cases h
    | some pr =>
      rw [hr, Option.map_some, Option.some.injEq] at h
      exact Env.base_eq (b := g' j) (n := pr.2) (by
        show (mg.regions g')[r]? = _
        rw [Cut.regions_get, hr, ← h]
        rfl)
  simp only [mg, tcut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [z0]
  · exact (hb 2 26 rfl).symm
  · exact (hb 3 27 rfl).symm
  · exact (hb 4 28 rfl).symm
  · exact (hb 5 29 rfl).symm
  · exact (hb 6 30 rfl).symm
  · rw [hb 7 31 rfl, g31]
    exact ev_back r0 (t21 := .var 21) (t32 := .var 32) g21 g32 (by omega)

/-- **A leaf into the merge's end** for an odd `n`: its ghosts `POd`'s. -/
theorem into_od (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F' + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F'))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + od.i))
    (hok : edgeOk2 (σOf od Sy) A od 2 Sy (limOf A) = true) (hlim : LimOkS 8 F' S xs m0 A g (limOf A))
    (h17 : gOf (σOf od Sy) (A.envAt k g st.data) 17 = g 17) (h18 : gOf (σOf od Sy) (A.envAt k g st.data) 18 = g 18)
    (e18 : g 18 = gotAddr "memcpy") {σc : RtState} {pre cur W : List Nat} {a b p q : Nat}
    (hP : MgSt rt S σ xs m0 st'.data σc pre cur W (hl cur) a b p q) (hodd : cur.length % 2 = 1)
    (ha1 : a ≤ hl cur) (hb1 : hl cur + b < cur.length)
    (hG : let g' := gOf (σOf od Sy) (A.envAt k g st.data)
      g' 20 = sl m0 pre.length ∧ g' 21 = BitVec.ofNat 64 cur.length ∧ g' 34 = sl m0 (pre.length + a) ∧
      g' 35 = sl m0 (pre.length + hl cur + b) ∧ g' 36 = sl m0 (pre.length + p) ∧
      g' 37 = sl m0 (pre.length + hl cur + q) ∧ g' 38 = sc m0 (hl cur)) :
    AtQ 8 F' k S σ xs m0 od (POd rt S σ xs m0) (gOf (σOf od Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf od Sy) (A.envAt k g st.data) with hg'
  have hG' := hG
  obtain ⟨g20, g21, g34, g35, g36, g37, g38⟩ := hG'
  have hpl : pre.length + cur.length = xs.length := by simpa using hP.perm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have n32 := hP.n32
  have hreg : od.regions g' = [(g' 17, 56), (g' 18, 8), (g' 34, 8), (g' 35, 8), (g' 38, 8)] := rfl
  let ix : Nat → Option Nat := fun r => if r = 4 then some (hl cur) else none
  have hk : ∀ r, 1 ≤ r → ∀ b n, (od.regions g')[r]? = some (b, n) → Kind od xs m0 ix r b n := by
    intro r hr b n hb
    rw [hreg] at hb
    match r, hb with
    | 1, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inl ⟨by rw [h18, e18], rfl, rfl, by decide⟩⟩
    | 2, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inr ⟨_, by omega, g34, rfl, by decide, by decide⟩⟩
    | 3, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inr ⟨_, by omega, g35, rfl, by decide, by decide⟩⟩
    | 4, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr ⟨_, rfl, by omega, g38, rfl, by decide⟩
    | r + 5, hb => simp at hb
  have hro : ∀ r, r ∉ od.ro → ix r = none → ∀ b n, 1 ≤ r → (od.regions g')[r]? = some (b, n) → False := by
    intro r hr h0 b n h1 hb
    rw [hreg] at hb
    match r, hb with
    | 1, _ | 2, _ | 3, _ => exact hr (by decide)
    | 4, _ => simp [ix] at h0
    | r + 5, hb => simp at hb
  have hinj : ∀ r r2 j, r ≠ r2 → ix r = some j → ix r2 = some j → False := ix1_inj
  obtain ⟨hreg', hap⟩ := kinds_ok hpre hS ix hk hro hinj
  exact to_cutS hpre (fs_le hS) hA hA0 hAd hm hpc hok hlim rfl rfl h17 hreg' hap
    (al_of (by decide) _ _) (fun q hq => by cases hq) ⟨σc, pre, cur, W, a, b, p, q, hP, hodd, hG⟩

/-- **A leaf into `memcpy`'s call**: the scratch the output. -/
theorem into_cp (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F' + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F'))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + cp.i))
    (hok : edgeOk2 (σOf cp Sy) A cp 2 Sy (limOf A) = true) (hlim : LimOkS 8 F' S xs m0 A g (limOf A))
    (h17 : gOf (σOf cp Sy) (A.envAt k g st.data) 17 = g 17) (h18 : gOf (σOf cp Sy) (A.envAt k g st.data) 18 = g 18)
    (e18 : g 18 = gotAddr "memcpy") (hP : PCp rt S σ xs m0 (gOf (σOf cp Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 8 F' k S σ xs m0 cp (PCp rt S σ xs m0) (gOf (σOf cp Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf cp Sy) (A.envAt k g st.data) with hg'
  have hreg : cp.regions g' = [(g' 17, 56), (g' 18, 8)] := rfl
  have hk : ∀ r, 1 ≤ r → ∀ b n, (cp.regions g')[r]? = some (b, n) → Kind cp xs m0 (fun _ => none) r b n := by
    intro r hr b n hb
    rw [hreg] at hb
    match r, hb with
    | 1, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨rfl, .inl ⟨by rw [h18, e18], rfl, rfl, by decide⟩⟩
    | r + 2, hb => simp at hb
  have hro : ∀ r, r ∉ cp.ro → (none : Option Nat) = none → ∀ b n, 1 ≤ r → (cp.regions g')[r]? = some (b, n) →
      False := by
    intro r hr _ b n h1 hb
    rw [hreg] at hb
    match r, hb with
    | 1, _ => exact hr (by decide)
    | r + 2, hb => simp at hb
  obtain ⟨hreg', hap⟩ := kinds_ok hpre hS (fun _ => none) hk hro fun _ _ _ _ h => by cases h
  exact to_cutS hpre (fs_le hS) hA hA0 hAd hm hpc hok hlim rfl rfl h17 hreg' hap
    (fun q hq => by cases hq) (fun q hq => by cases hq) hP

end

/-! ## The loop as a table -/

/-- The loop and its end. -/
def mgNode : Nat → Cut2
  | 0 => mg
  | _ => od

def mgFact [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PMg rt S σ xs m0
  | _ => POd rt S σ xs m0

/-- The steps left, `(-k) - (-h)`, then the end. -/
def mgμ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => (g 32 - g 33).toNat + 1
  | _, _, _ => 0

/-- Where a step from the loop's cut `j` goes: `memcpy`'s call, or a cut of smaller measure. -/
def MgNext [Host] (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (j : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : MachineState → Prop := fun st' =>
  (∃ g', AtQ 8 F' k S σ xs m0 cp (PCp rt S σ xs m0) g' st') ∨
    ∃ j' g', AtQ 8 F' k S σ xs m0 (mgNode j') (mgFact rt S σ xs m0 j') g' st' ∧ mgμ j' g' st'.data < mgμ j g d

theorem gap_toNat {a h : Nat} (ha : a ≤ h) (hh : h < 2 ^ 64) :
    (-BitVec.ofNat 64 a - -BitVec.ofNat 64 h).toNat = h - a := by
  have e : BitVec.ofNat 64 (h - a) + BitVec.ofNat 64 a = BitVec.ofNat 64 h := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have : -BitVec.ofNat 64 a - -BitVec.ofNat 64 h = BitVec.ofNat 64 (h - a) := by grind
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The regions of a cut of the frame's top: the frame's top. -/
theorem top0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtQ 8 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F' + 8)) :
    (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, hA0, Option.map_some, base_fr hA]

/-- **The loop's step**: one step from each end; the loop again, its end `od`, or the ends met and `memcpy`'s call. -/
theorem mg_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F' k S σ xs m0 mg (PMg rt S σ xs m0) g st) :
    Eventually (step1 Host.exe) (MgNext k S rt σ xs m0 0 g st.data) st := by
  obtain ⟨σc, pre, cur, W, kk, a, b, p, q, hM, hkh, hG⟩ := hA.p
  obtain ⟨g20, g21, g26, g27, g28, g29, g30, g31, g32, g33⟩ := hG
  obtain ⟨hS0, hS1, hend, hoff⟩ := nums hpre
  have hF : F = 384 := rfl
  have hpl : pre.length + cur.length = xs.length := by simpa using hM.perm.length_eq
  have hWl := hM.wl
  have n18 := hM.n18
  have n32 := hM.n32
  have hh : hl cur = cur.length / 2 := rfl
  have hha : hl cur ≤ W.length := by omega
  have hmL : (mT id W (hl cur)).length = W.length := mT_length id hha
  have hoL : (out id W (hl cur)).length = W.length := by rw [out, List.length_map, hmL]
  have ha0 := hM.ha
  have hb0 := hM.hb
  have hp0 := hM.hp
  have hq0 := hM.hq
  -- the step on the lists
  obtain ⟨ha1, hb1, hp1, hq1, ha', hb', hp', hq', hD', hT', -, -, -⟩ :=
    ends_step id (L := W) (V := out id W (hl cur)) hha hM.ls hM.rs hkh (by omega) hM.ha hM.hb hM.hp hM.hq hM.dr hM.tk
      hoL rfl rfl
  obtain ⟨hk, f1, -⟩ := front_step id hM.dr ha1 hb1
  obtain ⟨hj, b1, -⟩ := back_step id hha hM.ls hM.rs (j := W.length - kk) (by omega) hM.tk hp1 hM.hp hq1 hM.hq
  generalize hTF : tle id W a (hl cur + b) = TF at ha' hb' hD' f1
  generalize hTB : tle id W (p - 1) (hl cur + q - 1) = TB at hp' hq' hT' b1
  obtain ⟨hab', hpq'⟩ := ends_counts id hha (by omega) ha' hb' hp' hq' hD' hT'
  -- the cut's regions and values
  have r0 : (mg.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := top0 hA rfl
  have r2 : (mg.envAt k g st.data).regions[2]? = some (g 26, 8) := rfl
  have r3 : (mg.envAt k g st.data).regions[3]? = some (g 27, 8) := rfl
  have r4 : (mg.envAt k g st.data).regions[4]? = some (g 28, 8) := rfl
  have r5 : (mg.envAt k g st.data).regions[5]? = some (g 29, 8) := rfl
  have r6 : (mg.envAt k g st.data).regions[6]? = some (g 30, 8) := rfl
  have r7 : (mg.envAt k g st.data).regions[7]? = some (g 31, 8) := rfl
  have p28 := pred8 (by omega) g28
  have p29 := pred8 (by omega) g29
  have xa := curAt hM.v (i := a) (by omega)
  have xb := curAt hM.v (i := hl cur + b) (by omega)
  have xp := curAt hM.v (i := p - 1) (by omega)
  have xq := curAt hM.v (i := hl cur + q - 1) (by omega)
  have l2 : (mg.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (W.getD a 0) := ld r2 (by rw [g26]; exact xa)
  have l3 : (mg.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (W.getD (hl cur + b) 0) := ld r3
    (by rw [g27, Nat.add_assoc]; exact xb)
  have l4 : (mg.envAt k g st.data).load 4 0 8 = BitVec.ofNat 64 (W.getD (p - 1) 0) :=
    ld r4 (by rw [p28, show pre.length + p - 1 = pre.length + (p - 1) by omega]; exact xp)
  have l5 : (mg.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 (W.getD (hl cur + q - 1) 0) :=
    ld r5 (by rw [p29, show pre.length + hl cur + q - 1 = pre.length + (hl cur + q - 1) by omega]; exact xq)
  have hcF : cF.eval (mg.envAt k g st.data) = !TF := by
    show (SBool.cmp .ult .W64 (.load 3 0 8) (.load 2 0 8)).eval (mg.envAt k g st.data) = _
    rw [ev_ultN (by rw [ev_load, l3]) (by rw [ev_load, l2]) xb.1 xa.1, lt_not_le, ← hTF]
    rfl
  have hcB : cB.eval (mg.envAt k g st.data) = !TB := by
    show (SBool.cmp .ult .W64 (.load 5 0 8) (.load 4 0 8)).eval (mg.envAt k g st.data) = _
    rw [ev_ultN (by rw [ev_load, l5]) (by rw [ev_load, l4]) xq.1 xp.1, lt_not_le, ← hTB]
    rfl
  have hvF : vF.eval (mg.envAt k g st.data) = BitVec.ofNat 64 (W.getD (if TF then a else hl cur + b) 0) := by
    show (if cF.eval (mg.envAt k g st.data) =
      true then (mg.envAt k g st.data).load 3 0 8 else (mg.envAt k g st.data).load 2 0 8) = _
    rw [hcF, l2, l3]
    cases TF <;> rfl
  have hvB : vB.eval (mg.envAt k g st.data) = BitVec.ofNat 64 (W.getD (if TB then hl cur + q - 1 else p - 1) 0) := by
    show (if ((!cB.eval (mg.envAt k g st.data)) && !(SBool.cmp .eq .W64 (.load 5 0 8) (.load 4 0 8)).eval
      (mg.envAt k g st.data)) = true then (mg.envAt k g st.data).load 5 0 8
      else (mg.envAt k g st.data).load 4 0 8) = _
    rw [hcB, ev_eqN (by rw [ev_load, l5]) (by rw [ev_load, l4]) xq.1 xp.1, l4, l5, ← hTB, Bool.not_not, tle_eq]
    exact pick_back W (p - 1) (hl cur + q - 1)
  -- the code's values after the step
  set a' := if TF then a + 1 else a
  set b' := if TF then b else b + 1
  set p' := if TB then p else p - 1
  set q' := if TB then q - 1 else q
  have vA : (Sym.bin .add .W64 (.var 26) (stepF cF.not)).eval (mg.envAt k g st.data) = sl m0 (pre.length + a') := by
    rw [ev_add, ev_stepF, ev_not, hcF, Bool.not_not]
    show g 26 + _ = _
    rw [g26, frontL]
  have vB' : (Sym.bin .add .W64 (.var 27) (stepF cF)).eval (mg.envAt k g st.data) = sl m0
    (pre.length + hl cur + b') := by
    rw [ev_add, ev_stepF, hcF]
    show g 27 + _ = _
    rw [g27, frontR]
  have vP : (Sym.bin .add .W64 (.var 28)
      (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite cB (.lit 1) (.lit 0))) (.lit 8))).eval (mg.envAt k g st.data)
        + BitVec.ofNat 64 8 =
      sl m0 (pre.length + p') := by
    rw [ev_add, ev_mvL, hcB]
    exact backL (by omega) g28 TB
  have vQ : (Sym.bin .add .W64 (.var 29)
      (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite cB (.lit 1) (.lit 0))) (.lit 8))).eval
        (mg.envAt k g st.data) +
      BitVec.ofNat 64 8 = sl m0 (pre.length + hl cur + q') := by
    rw [ev_add, ev_mvR, hcB]
    exact backR (by omega) g29 TB
  -- the leaf's writes: the frame's top, the output's two ends
  have hlim : LimOkS 8 F' S xs m0 mg g (limOf mg) := fun q hq => by
    simp only [show limOf mg = [(0, 0, 48), (6, 0, 8), (7, 0, 8)] from rfl, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨rfl, le_rfl⟩
    · exact .inr ⟨_, _, r6, le_rfl, .inr (by rw [g30]; exact sc_stk hpre hS (by omega))⟩
    · exact .inr ⟨_, _, r7, le_rfl, .inr (by rw [g31]; exact sc_stk hpre hS (by omega))⟩
  have t30 := sc_toNat hpre hS (j := kk) (by omega)
  have t31 := sc_toNat hpre hS (j := cur.length - 1 - kk) (by omega)
  rw [← g30] at t30
  rw [← g31] at t31
  have nlm : ∀ x : BitVec 64, (x.toNat < (rspOf m0).toNat - 48 ∨ (rspOf m0).toNat ≤ x.toNat) →
      (x.toNat < (g 30).toNat ∨ (g 30).toNat + 8 ≤ x.toNat) → (x.toNat < (g 31).toNat ∨ (g 31).toNat + 8 ≤ x.toNat) →
      ¬InLim (mg.envAt k g st.data) (limOf mg) x := fun x h0 h6 h7 => not_inLim fun q hq b n hb => by
    simp only [show limOf mg = [(0, 0, 48), (6, 0, 8), (7, 0, 8)] from rfl, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [r0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only
      rw [rsp_sub (by omega)]
      omega
    · rw [r6] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact h6
    · rw [r7] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact h7
  have tsp : (spU m0).toNat = (rspOf m0).toNat - 304 := rsp_sub (by omega)
  have leaf : ∀ {Sy : SState} {st' : MachineState}, Match (mg.envAt k g st.data) Sy st'.data → writesWithin Sy
    (limOf mg) = true →
      stMg Sy = true → MgSt rt S σ xs m0 st'.data σc pre cur W (kk + 1) a' b' p' q' := by
    intro Sy st' hm hw hst
    have hso := hm.sameOutside_within hA.wf hw
    obtain ⟨-, -, hrt⟩ := leaf_soS hpre (fs_le hS) hA rfl
      (fun q hq => List.mem_singleton.mp hq) hm hw hlim
    simp only [stMg, Bool.and_eq_true] at hst
    have sF := stored hm r6 hst.1 hvF (by split <;> first | exact xa.1 | exact xb.1)
    have sB := stored hm r7 hst.2 hvB (by split <;> first | exact xq.1 | exact xp.1)
    -- the slice, kept
    have hv' : ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre ++ W) :=
      ElemsAt.of_eq usizeAt_local hM.v fun t ht => hso _ (nlm _ (by
        simp only [List.length_append] at ht
        rw [toNat_add_ofNat _ _ (by omega)]; omega) (by
        simp only [List.length_append] at ht
        rw [toNat_add_ofNat _ _ (by omega), t30]; omega) (by
        simp only [List.length_append] at ht
        rw [toNat_add_ofNat _ _ (by omega), t31]; omega))
    -- the output's front, one more
    have hX : (out id W (hl cur))[kk]'(by omega) = W.getD (if TF then a else hl cur + b) 0 := by
      rw [getElem_getD]; exact (out_getD id hk).trans (by rw [f1]; rfl)
    have hY : (out id W (hl cur))[cur.length - 1 - kk]'(by omega) =
        W.getD (if TB then hl cur + q - 1 else p - 1) 0 := by
      rw [getElem_getD, show cur.length - 1 - kk = W.length - kk - 1 by omega]
      exact (out_getD id hj).trans (by rw [b1]; rfl)
    have hfr : ElemsAt UsizeAt 8 st'.data.dmem (spU m0) ((out id W (hl cur)).take (kk + 1)) := by
      rw [List.take_succ_eq_append_getElem (by omega), hX]
      refine ElemsAt.append.mpr ⟨ElemsAt.of_eq usizeAt_local hM.fr fun t ht => hso _ (nlm _ ?_ ?_ ?_), ?_⟩
      · simp only [List.length_take] at ht
        rw [toNat_add_ofNat _ _ (by omega), tsp]; omega
      · simp only [List.length_take] at ht
        rw [toNat_add_ofNat _ _ (by omega), tsp, t30]; omega
      · simp only [List.length_take] at ht
        rw [toNat_add_ofNat _ _ (by omega), tsp, t31]; omega
      · rw [List.length_take, Nat.min_eq_left (by omega)]
        exact elems_one (g30 ▸ sF : UsizeAt _ (sc m0 kk) _)
    -- the output's back, one more
    have hbk : ElemsAt UsizeAt 8 st'.data.dmem (sc m0 (W.length - (kk + 1)))
        ((out id W (hl cur)).drop (W.length - (kk + 1))) := by
      rw [show W.length - (kk + 1) = cur.length - 1 - kk by omega, List.drop_eq_getElem_cons (by omega), hY,
        ← List.singleton_append]
      have tb := sc_toNat hpre hS (j := W.length - kk) (by omega)
      have ea : off (sc m0 (cur.length - 1 - kk)) (8 * [W.getD (if TB then hl cur + q - 1 else p - 1) 0].length) =
          sc m0 (W.length - kk) := by
        rw [List.length_singleton, sc, sc, off, off, off, addr_add, show 8 * (cur.length - 1 - kk) + 8 * 1 =
          8 * (W.length - kk) by omega]
      refine ElemsAt.append.mpr ⟨elems_one (g31 ▸ sB : UsizeAt _ (sc m0 (cur.length - 1 - kk)) _), ?_⟩
      rw [ea, show cur.length - 1 - kk + 1 = W.length - kk by omega]
      refine ElemsAt.of_eq usizeAt_local hM.bk fun t ht => hso _ (nlm _ ?_ ?_ ?_)
      all_goals
        simp only [List.length_drop, hoL] at ht
        rw [toNat_add_ofNat _ _ (by rw [tb]; omega), tb]
        omega
    exact ⟨hrt hM.now, (Coarsen.df_leaf hm).trans hM.df, hv', hM.perm, hM.done, hWl, hM.lp, hM.ls, hM.rp, hM.rs,
      n18, n32, ha', hp', hb', hq', hD', hT', hfr, hbk⟩
  -- the loop's test
  have eL : (SBool.cmp .eq .W64 (.var 33) (.bin .sub .W64 (.var 32) (.lit 1))).eval (mg.envAt k g st.data) = decide
    (hl cur = kk + 1) := by
    rw [ev_eq, ev_dec (show (Sym.var 32).eval (mg.envAt k g st.data) = _ from g32)]
    show decide (g 33 = _) = _
    rw [g33]
    exact decide_eq_decide.mpr (neg_ofNat_inj (by omega) (by omega))
  have eO : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 21) (.lit 1)) (.lit 0)).eval (mg.envAt k g st.data) = decide
    (cur.length % 2 = 0) :=
    ev_odd (show (mg.envAt k g st.data).vars 21 = _ from g21)
  have e18 : g 18 = gotAddr "memcpy" := base_got hA rfl rfl
  have vP' : (Sym.bin .add .W64 (.lit 8) (.bin .add .W64 (.var 28)
      (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite cB (.lit 1) (.lit 0))) (.lit 8)))).eval (mg.envAt k g st.data) =
        sl m0 (pre.length + p') := by
    rw [ev_add, ev_lit, BitVec.add_comm]; exact vP
  have vQ' : (Sym.bin .add .W64 (.lit 8) (.bin .add .W64 (.var 29)
      (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite cB (.lit 1) (.lit 0))) (.lit 8)))).eval
        (mg.envAt k g st.data) =
      sl m0 (pre.length + hl cur + q') := by
    rw [ev_add, ev_lit, BitVec.add_comm]; exact vQ
  -- after `h` steps for an even `n`, the ends met
  have meet : hl cur = kk + 1 → cur.length % 2 = 0 → p' = a' ∧ q' = b' := fun c4 c3 => by
    have hD'' := hD'
    have hT'' := hT'
    rw [hWl, ← c4] at hD'' hT''
    rw [hWl] at hb' hq'
    obtain ⟨-, -, hev, -⟩ := od_lists id (xs := cur) (V := out id W (hl cur)) hWl (by omega)
      ⟨ha', hp', hb', hq', hD'', hT'', by rw [hoL, hWl], rfl, rfl⟩
    exact ⟨(hev c3).1, (hev c3).2.1⟩
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wMg
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, eL, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    have hM' := leaf hm (ww_edge okMgMg) stMg0
    let g' := gOf (σOf mg wMg.S0) (mg.envAt k g st.data)
    have gv : ∀ j, g' j = (sv (σOf mg wMg.S0) j).eval (mg.envAt k g st.data) := fun _ => rfl
    have f17 : g' 17 = g 17 := by rw [gv, σMg]; rfl
    have f18 : g' 18 = g 18 := by rw [gv, σMg]; rfl
    have hG' : MgG m0 pre.length cur.length (hl cur) (kk + 1) a' b' p' q' g' := by
      refine ⟨by rw [gv, σMg]; exact g20, by rw [gv, σMg]; exact g21, by rw [gv, σMg]; exact vA,
        by rw [gv, σMg]; exact vB', by rw [gv, σMg]; exact vP, by rw [gv, σMg]; exact vQ, ?_, ?_, ?_,
        by rw [gv, σMg]; exact g33⟩
      · rw [gv, σMg]
        show BitVec.ofNat 64 8 + g 30 = _
        rw [g30, sc_succ]
      · rw [gv, σMg]
        exact ev_back r0 (t21 := .var 21) g21 (ev_dec (show (Sym.var 32).eval (mg.envAt k g st.data) = _ from g32))
          (by omega)
      · rw [gv, σMg]
        exact ev_dec (show (Sym.var 32).eval (mg.envAt k g st.data) = _ from g32)
    have hA' := into_mg hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hpc okMgMg hlim f17 f18 e18 hM'
      (by omega) (by omega) (by omega) (by omega) (by omega) hG'
    refine .done _ (.inr ⟨0, g', hA', ?_⟩)
    show (g' 32 - g' 33).toNat + 1 < (g 32 - g 33).toNat + 1
    rw [hG'.2.2.2.2.2.2.2.2.1, hG'.2.2.2.2.2.2.2.2.2, g32, g33, gap_toNat (by omega) (by omega),
      gap_toNat (by omega) (by omega)]
    omega
  · -- after `h` steps, an odd `n`: its last element
    have c1 := hc.1
    have c2 := hc.2.1
    dsimp only at c1 c2
    rw [ev_not, eO, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [ev_not, eL, Bool.not_eq_false', decide_eq_true_eq] at c2
    have hM' := leaf hm (ww_edge okMgOd) stMg1
    rw [← c2] at hM'
    let g' := gOf (σOf od wMg.S1) (mg.envAt k g st.data)
    have gv : ∀ j, g' j = (sv (σOf od wMg.S1) j).eval (mg.envAt k g st.data) := fun _ => rfl
    have f17 : g' 17 = g 17 := by rw [gv, σMgOd]; rfl
    have f18 : g' 18 = g 18 := by rw [gv, σMgOd]; rfl
    have hA' := into_od hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hpc okMgOd hlim f17 f18 e18 hM'
      (by omega) (by omega) (by omega) ⟨by show g' _ = _; rw [gv, σMgOd]; exact g20,
        by show g' _ = _; rw [gv, σMgOd]; exact g21, by show g' _ = _; rw [gv, σMgOd]; exact vA,
        by show g' _ = _; rw [gv, σMgOd]; exact vB', by show g' _ = _; rw [gv, σMgOd]; exact vP',
        by show g' _ = _; rw [gv, σMgOd]; exact vQ',
        by show g' _ = _; rw [gv, σMgOd]; show BitVec.ofNat 64 8 + g 30 = _; rw [g30, sc_succ, c2]⟩
    exact .done _ (.inr ⟨1, g', hA', by show 0 < (g 32 - g 33).toNat + 1; omega⟩)
  · -- the ends missed (`mov $1`): ruled out
    have c1 := hc.1
    dsimp only at c1
    rw [ev_test1] at c1
    cases c1
  · -- the left ends missed: ruled out
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    have c4 := hc.2.2.2.1
    dsimp only at c2 c3 c4
    rw [ev_not, eO, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, eL, Bool.not_eq_false', decide_eq_true_eq] at c4
    rw [ev_not, ev_eq, vA, vP', (meet c4 c3).1] at c2
    simp at c2
  · -- the right ends missed: ruled out
    have c1 := hc.1
    have c3 := hc.2.2.1
    have c4 := hc.2.2.2.1
    dsimp only at c1 c3 c4
    rw [ev_not, eO, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, eL, Bool.not_eq_false', decide_eq_true_eq] at c4
    rw [ev_not, ev_testc, Bool.not_not, ev_not, ev_eq, vB', vQ', (meet c4 c3).2] at c1
    simp at c1
  · -- an even `n`, the ends met: `memcpy`'s call
    have c3 := hc.2.2.1
    have c4 := hc.2.2.2.1
    dsimp only at c3 c4
    rw [ev_not, eO, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, eL, Bool.not_eq_false', decide_eq_true_eq] at c4
    have hM' := leaf hm (ww_edge okMgCp) stMg3
    rw [← c4] at hM'
    let g' := gOf (σOf cp wMg.S3) (mg.envAt k g st.data)
    have gv : ∀ j, g' j = (sv (σOf cp wMg.S3) j).eval (mg.envAt k g st.data) := fun _ => rfl
    have f17 : g' 17 = g 17 := by rw [gv, σMgCp]; rfl
    have f18 : g' 18 = g 18 := by rw [gv, σMgCp]; rfl
    obtain ⟨hop, hos⟩ := out_sorted_perm id (xs := cur) hWl hM.lp hM.ls hM.rp hM.rs
    have hout : ElemsAt UsizeAt 8 st'.data.dmem (spU m0) (out id W (hl cur)) := by
      rw [← List.take_append_drop (hl cur) (out id W (hl cur))]
      refine ElemsAt.append.mpr ⟨hM'.fr, ?_⟩
      rw [List.length_take, Nat.min_eq_left (by omega)]
      have bk := hM'.bk
      rw [show W.length - hl cur = hl cur by omega] at bk
      exact bk
    refine .done _ (.inl ⟨g', into_cp hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hpc okMgCp hlim f17 f18
      e18 ⟨hM'.df, σc, pre, cur, _, hM'.now, (ElemsAt.append.mp hM'.v).1, hout, hM.perm, hM.done, hop, hos,
        by show g' 20 = sl m0 pre.length; rw [gv, σMgCp]; exact g20,
        by show g' 21 = _; rw [gv, σMgCp]; exact g21, n32⟩⟩)

/-- **The merge's end** for an odd `n`: the fronts' next to the output's middle, the ends met, `memcpy`'s call. -/
theorem od_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F' k S σ xs m0 od (POd rt S σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtQ 8 F' k S σ xs m0 cp (PCp rt S σ xs m0) g' st') st := by
  obtain ⟨σc, pre, cur, W, a, b, p, q, hM, hodd, g20, g21, g34, g35, g36, g37, g38⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hoff⟩ := nums hpre
  have hF : F = 384 := rfl
  have hpl : pre.length + cur.length = xs.length := by simpa using hM.perm.length_eq
  have hWl := hM.wl
  have n18 := hM.n18
  have n32 := hM.n32
  have hh : hl cur = cur.length / 2 := rfl
  have hha : hl cur ≤ W.length := by omega
  have hmL : (mT id W (hl cur)).length = W.length := mT_length id hha
  have hoL : (out id W (hl cur)).length = W.length := by rw [out, List.length_map, hmL]
  have ha0 := hM.ha
  have hp0 := hM.hp
  -- the ends after `h` steps
  have dr := hM.dr
  have tk := hM.tk
  have hb0 := hM.hb
  have hq0 := hM.hq
  rw [hWl] at dr tk hb0 hq0
  obtain ⟨hab, hpq, -, hodd'⟩ := od_lists id (xs := cur) (V := out id W (hl cur)) hWl (by omega)
    ⟨ha0, hp0, hb0, hq0, dr, tk, by rw [hoL, hWl], rfl, rfl⟩
  obtain ⟨hpick, hlt, hset⟩ := hodd' hodd
  have hx : (out id W (hl cur))[hl cur]'(by omega) = W.getD (if a < p then a else hl cur + b) 0 := by
    have := congrArg (fun l : List Nat => l[hl cur]?) hset
    simp only [List.getElem?_set_self (show hl cur < (out id W (hl cur)).length by omega)] at this
    rw [List.getElem?_eq_getElem (show hl cur < (out id W (hl cur)).length by omega), Option.some.injEq] at this
    exact this.symm
  -- the cut's regions and values
  have r0 : (od.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := top0 hA rfl
  have r2 : (od.envAt k g st.data).regions[2]? = some (g 34, 8) := rfl
  have r3 : (od.envAt k g st.data).regions[3]? = some (g 35, 8) := rfl
  have r4 : (od.envAt k g st.data).regions[4]? = some (g 38, 8) := rfl
  have hbn : hl cur + b < W.length := by split at hpick <;> omega
  have xa := curAt hM.v (i := a) (by omega)
  have xb := curAt hM.v (i := hl cur + b) hbn
  have l2 : (od.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (W.getD a 0) := ld r2 (by rw [g34]; exact xa)
  have l3 : (od.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (W.getD (hl cur + b) 0) :=
    ld r3 (by rw [g35, Nat.add_assoc]; exact xb)
  have hcO : cO.eval (od.envAt k g st.data) = decide (a < p) := by
    show (SBool.cmp .ult .W64 (.var 34) (.var 36)).eval (od.envAt k g st.data) = _
    rw [ev_ult]
    show decide ((g 34).toNat < (g 36).toNat) = _
    rw [g34, g36, sl_toNat hpre (by omega), sl_toNat hpre (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hvO : vO.eval (od.envAt k g st.data) = BitVec.ofNat 64 (W.getD (if a < p then a else hl cur + b) 0) := by
    show (if cO.eval (od.envAt k g st.data) = true then (od.envAt k g st.data).load 2 0 8
      else (od.envAt k g st.data).load 3 0 8) = _
    rw [hcO, l2, l3]
    by_cases hap : a < p <;> simp [hap]
  -- the ends met
  have eqL : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 34) (stepF cO)) (.var 36)).eval (od.envAt k g st.data) =
      true := by
    rw [ev_eq, ev_add, ev_stepF, hcO]
    show decide (g 34 + _ = g 36) = _
    rw [g34, g36]
    refine decide_eq_true ?_
    by_cases hap : a < p
    · simp only [hap, decide_true, ↓reduceIte] at hpick ⊢
      rw [sl_succ, hpick.1, Nat.add_assoc]
    · simp only [hap, decide_false, Bool.false_eq_true, ↓reduceIte] at hpick ⊢
      rw [BitVec.add_zero, hpick.1]
  have eqR : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 35) (stepF cO.not)) (.var 37)).eval (od.envAt k g st.data) =
      true := by
    rw [ev_eq, ev_add, ev_stepF, ev_not, hcO]
    show decide (g 35 + _ = g 37) = _
    rw [g35, g37]
    refine decide_eq_true ?_
    by_cases hap : a < p
    · simp only [hap, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpick ⊢
      rw [BitVec.add_zero, hpick.2]
    · simp only [hap, decide_false, Bool.not_false, ↓reduceIte] at hpick ⊢
      rw [sl_succ, hpick.2, Nat.add_assoc]
  have e18 : g 18 = gotAddr "memcpy" := base_got hA rfl rfl
  have hlim : LimOkS 8 F' S xs m0 od g (limOf od) := fun q hq => by
    simp only [show limOf od = [(0, 0, 48), (4, 0, 8)] from rfl, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, le_rfl⟩
    · exact .inr ⟨_, _, r4, le_rfl, .inr (by rw [g38]; exact sc_stk hpre hS (by omega))⟩
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wOd ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the right ends missed: ruled out
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, ev_testc, Bool.not_not, ev_not, eqR] at c1
    cases c1
  · -- the ends met: the middle element, `memcpy`'s call
    have hw := ww_edge okOdCp
    have hso := hm.sameOutside_within hA.wf hw
    obtain ⟨-, -, hrt⟩ := leaf_soS hpre (fs_le hS) hA rfl (fun q hq => List.mem_singleton.mp hq) hm hw hlim
    have sO := stored hm r4 stOd0 hvO (by split <;> first | exact xa.1 | exact xb.1)
    have t38 := sc_toNat hpre hS (j := hl cur) (by omega)
    rw [← g38] at t38
    have tsp : (spU m0).toNat = (rspOf m0).toNat - 304 := rsp_sub (by omega)
    have nlm : ∀ x : BitVec 64, (x.toNat < (rspOf m0).toNat - 48 ∨ (rspOf m0).toNat ≤ x.toNat) →
        (x.toNat < (g 38).toNat ∨ (g 38).toNat + 8 ≤ x.toNat) → ¬InLim (od.envAt k g st.data) (limOf od) x :=
      fun x h0 h4 => not_inLim fun q hq b n hb => by
        simp only [show limOf od = [(0, 0, 48), (4, 0, 8)] from rfl, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl
        · rw [r0] at hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only
          rw [rsp_sub (by omega)]
          omega
        · rw [r4] at hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          exact h4
    have hv' : ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre ++ W) :=
      ElemsAt.of_eq usizeAt_local hM.v fun t ht => hso _ (nlm _ (by
        simp only [List.length_append] at ht
        rw [toNat_add_ofNat _ _ (by omega)]; omega) (by
        simp only [List.length_append] at ht
        rw [toNat_add_ofNat _ _ (by omega), t38]; omega))
    have hfr : ElemsAt UsizeAt 8 st'.data.dmem (spU m0) ((out id W (hl cur)).take (hl cur)) :=
      ElemsAt.of_eq usizeAt_local hM.fr fun t ht => hso _ (nlm _ (by
        simp only [List.length_take] at ht
        rw [toNat_add_ofNat _ _ (by omega), tsp]; omega) (by
        simp only [List.length_take] at ht
        rw [toNat_add_ofNat _ _ (by omega), tsp, t38]; omega))
    have tb := sc_toNat hpre hS (j := W.length - hl cur) (by omega)
    have hbk : ElemsAt UsizeAt 8 st'.data.dmem (sc m0 (hl cur + 1)) ((out id W (hl cur)).drop (hl cur + 1)) := by
      have bk := hM.bk
      rw [show W.length - hl cur = hl cur + 1 by omega] at bk tb
      refine ElemsAt.of_eq usizeAt_local bk fun t ht => hso _ (nlm _ ?_ ?_)
      all_goals
        simp only [List.length_drop, hoL] at ht
        rw [toNat_add_ofNat _ _ (by rw [tb]; omega), tb]
        omega
    have hout : ElemsAt UsizeAt 8 st'.data.dmem (spU m0) (out id W (hl cur)) := by
      rw [← List.take_append_drop (hl cur) (out id W (hl cur)), List.drop_eq_getElem_cons (by omega), hx,
        ← List.singleton_append]
      refine ElemsAt.append.mpr ⟨hfr, ?_⟩
      rw [List.length_take, Nat.min_eq_left (by omega)]
      refine ElemsAt.append.mpr ⟨elems_one (g38 ▸ sO : UsizeAt _ (sc m0 (hl cur)) _), ?_⟩
      have ea : off (off (spU m0) (8 * hl cur)) (8 * [W.getD (if a < p then a else hl cur + b) 0].length) =
          sc m0 (hl cur + 1) := by
        rw [List.length_singleton, sc, off, off, off, addr_add, show 8 * hl cur + 8 * 1 = 8 * (hl cur + 1) by omega]
      rw [ea]
      exact hbk
    obtain ⟨hop, hos⟩ := out_sorted_perm id (xs := cur) hWl hM.lp hM.ls hM.rp hM.rs
    let g' := gOf (σOf cp wOd.S0) (od.envAt k g st.data)
    have gv : ∀ j, g' j = (sv (σOf cp wOd.S0) j).eval (od.envAt k g st.data) := fun _ => rfl
    have f17 : g' 17 = g 17 := by rw [gv, σOdCp]; rfl
    have f18 : g' 18 = g 18 := by rw [gv, σOdCp]; rfl
    exact .done _ ⟨g', into_cp hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hpc okOdCp hlim f17 f18 e18
      ⟨(Coarsen.df_leaf hm).trans hM.df, σc, pre, cur, _, hrt hM.now, (ElemsAt.append.mp hv').1, hout, hM.perm,
        hM.done, hop, hos, by show g' 20 = sl m0 pre.length; rw [gv, σOdCp]; exact g20,
        by show g' 21 = _; rw [gv, σOdCp]; exact g21, n32⟩⟩
  · -- the ends missed (`mov $1`): ruled out
    have c1 := hc.1
    dsimp only at c1
    rw [ev_test1] at c1
    cases c1
  · -- the left ends missed: ruled out
    have c2 := hc.2.1
    dsimp only at c2
    rw [eqL] at c2
    cases c2

/-! ## From `t653` to the return -/

omit [Host] in
theorem spU_top (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-256) = sc m0 0 := by
  rw [sc, off, spU, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  congr 1

/-- **The merge's start**: from `m653`, the loop with no step from either end. -/
theorem m653_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F' k S σ xs m0 m653 (PT653 rt S σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtQ 8 F' k S σ xs m0 mg (PMg rt S σ xs m0) g' st') st := by
  obtain ⟨hdf, σc, pre, cur, A, B, hrt, hv, hperm, hdone, hAp, hAs, hBp, hBs, n18, n32, g20, g21, g40, g41⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hoff⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hAl : A.length = hl cur := by rw [hAp.length_eq, List.length_take]; omega
  have hBl : B.length = cur.length - hl cur := by rw [hBp.length_eq, List.length_drop]
  set W := A ++ B with hW
  have hWl : W.length = cur.length := by rw [hW, List.length_append, hAl, hBl]; omega
  have hha : hl cur ≤ W.length := by omega
  have hmL : (mT id W (hl cur)).length = W.length := mT_length id hha
  have hoL : (out id W (hl cur)).length = W.length := by rw [out, List.length_map, hmL]
  have htk : W.take (hl cur) = A := by rw [hW, ← hAl, List.take_left]
  have hdr : W.drop (hl cur) = B := by rw [hW, ← hAl, List.drop_left]
  have r0 : (m653.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := top0 hA rfl
  have e18 : g 18 = gotAddr "memcpy" := base_got hA rfl rfl
  have hlim : LimOkS 8 F' S xs m0 m653 g (limOf m653) := fun q hq => by
    rw [show limOf m653 = [(0, 0, 48)] from rfl, List.mem_singleton] at hq
    subst hq
    exact .inl ⟨rfl, le_rfl⟩
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wM653 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw := ww_edge okM653Mg
  obtain ⟨-, -, hrtf⟩ := leaf_soS hpre (fs_le hS) hA rfl (fun q hq => List.mem_singleton.mp hq) hm hw hlim
  have hv' := leaf_keep usizeAt_local hpre (fs_le hS) hA rfl hm hw (fun q hq => by
    rw [show limOf m653 = [(0, 0, 48)] from rfl, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, le_rfl⟩) (Ls := pre ++ W) (by rw [List.length_append, hWl]; omega)
    (by rw [hW, ← List.append_assoc]; exact hv)
  have hM : MgSt rt S σ xs m0 st'.data σc pre cur W 0 0 0 (hl cur) (cur.length - hl cur) :=
    ⟨hrtf hrt, (Coarsen.df_leaf hm).trans hdf, hv', hperm, hdone, hWl, by rw [htk]; exact hAp,
      by rw [htk]; exact hAs, by rw [hdr]; exact hBp, by rw [hdr]; exact hBs, n18, n32, Nat.zero_le _, le_rfl,
      Nat.zero_le _, by omega, by simp only [List.drop_zero]; rfl,
      by rw [Nat.sub_zero, List.take_of_length_le (by omega), List.take_of_length_le (by rw [lT_length]),
        List.take_of_length_le (by rw [rT_length]; omega)]; rfl,
      fun i hi => by simp at hi, by rw [Nat.sub_zero, List.drop_of_length_le (by omega)]; exact fun i hi =>
        by simp at hi⟩
  let g' := gOf (σOf mg wM653.S0) (m653.envAt k g st.data)
  have gv : ∀ j, g' j = (sv (σOf mg wM653.S0) j).eval (m653.envAt k g st.data) := fun _ => rfl
  have f17 : g' 17 = g 17 := by rw [gv, σM653]; rfl
  have f18 : g' 18 = g 18 := by rw [gv, σM653]; rfl
  have z8 : BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 8 = 0#64 := by decide
  have hG : MgG m0 pre.length cur.length (hl cur) 0 0 0 (hl cur) (cur.length - hl cur) g' := by
    refine ⟨by rw [gv, σM653]; exact g20, by rw [gv, σM653]; exact g21, by rw [gv, σM653]; exact g20,
      by rw [gv, σM653, Nat.add_zero]; exact g41, ?_, ?_, ?_, ?_, by rw [gv, σM653]; show BitVec.ofNat 64 0 =
        _; decide, ?_⟩
    · rw [gv, σM653]
      show (Sym.bin .add .W64 (.var 41) (.lit 18446744073709551608)).eval _ + _ = _
      rw [ev_add, ev_lit]
      show g 41 + _ + _ = _
      rw [g41, BitVec.add_assoc, z8, BitVec.add_zero]
    · rw [gv, σM653]
      show (Sym.bin .add .W64 (.lit 18446744073709551608)
        (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8)))).eval _ + _ = _
      rw [ev_add, ev_lit, ev_add, ev_mul, ev_lit]
      show _ + (g 20 + g 21 * _) + _ = _
      rw [g20, g21, show pre.length + hl cur + (cur.length - hl cur) = pre.length + cur.length by omega]
      show _ = reg m0 .rdi + BitVec.ofNat 64 (8 * (pre.length + cur.length))
      simp only [off]
      have e : BitVec.ofNat 64 (8 * (pre.length + cur.length)) =
          BitVec.ofNat 64 (8 * pre.length) + BitVec.ofNat 64 cur.length * BitVec.ofNat 64 8 := by
        rw [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_add]
        congr 1
        omega
      rw [e]
      grind
    · rw [gv, σM653]
      exact (ev_ptr0 r0 (-256)).trans (spU_top m0)
    · rw [gv, σM653]
      exact ev_back r0 (t21 := .var 21) (t32 := .lit 0) g21 (by show BitVec.ofNat 64 0 = _; decide) (by omega)
    · rw [gv, σM653]
      show (Sym.un .neg .W64 (.var 40)).eval _ = _
      rw [ev_neg]
      show -g 40 = _
      rw [g40]
  exact .done _ ⟨g', into_mg hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hpc okM653Mg hlim f17 f18 e18 hM
    (by omega) (by omega) (by omega) (by omega) (by omega) hG⟩

/-- `PT653` does not read the frame's base. -/
theorem pt653_setG {x : BitVec 64} {d : MachineData} (h : PT653 rt S σ xs m0 g d) :
    PT653 rt S σ xs m0 (setG g 17 x) d := by
  obtain ⟨hdf, σc, pre, cur, A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g20, g21, g40, g41⟩ := h
  exact ⟨hdf, σc, pre, cur, A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, (setG_ne (by decide)).trans g20,
    (setG_ne (by decide)).trans g21, (setG_ne (by decide)).trans g40, (setG_ne (by decide)).trans g41⟩

/-- `PCp` does not read the frame's base. -/
theorem pcp_setG {x : BitVec 64} {d : MachineData} (h : PCp rt S σ xs m0 g d) : PCp rt S σ xs m0 (setG g 17 x) d := by
  obtain ⟨hdf, σc, pre, cur, W, h1, h2, h3, h4, h5, h6, h7, g20, g21, h32⟩ := h
  exact ⟨hdf, σc, pre, cur, W, h1, h2, h3, h4, h5, h6, h7, (setG_ne (by decide)).trans g20,
    (setG_ne (by decide)).trans g21, h32⟩

/-- **From `t653` to the function's end**: the merge in the frame's top (`AtQ.shrink`), `memcpy` back with the
whole frame (`AtQ.grow`, `cp_step`), the return (`cr_step`). -/
theorem mg_done (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {Sc : Nat} (hcpy : MemcpySpec Sc)
    (hSc : Sc + F ≤ S) (hA : AtQ 8 F k S σ xs m0 t653 (PT653 rt S σ xs m0) g st) :
    Eventually (step1 Host.exe) (DoneP UsizeAt 8 Le rt S σ xs m0) st := by
  have hF' : F' ≤ F := by decide
  have hM := AtQ.shrink hpre hS hF' hA shrT653 (P' := PT653 rt S σ xs m0) (pt653_setG hA.p)
  refine Eventually.bind (m653_step hp hpre hS hM) fun st1 ⟨g1, h1⟩ => ?_
  refine Eventually.bind (Cfg.spec2 mgNode (fun _ => Qs.H 8 xs m0) (mgFact rt S σ xs m0) mgμ
    (Q := fun st' => ∃ g', AtQ 8 F' k S σ xs m0 cp (PCp rt S σ xs m0) g' st') (fun j g st hA => ?_) (j := 0) h1)
    fun st2 ⟨g2, h2⟩ => ?_
  · match j, hA with
    | 0, hA => exact mg_step hp hpre hS hA
    | j + 1, hA => exact (od_step hp hpre hS hA).mono fun _ h => .inl h
  · have hcF := AtQ.grow hpre hS hF' shrCpF rfl rfl rfl h2 (P' := PCp rt S σ xs m0) (pcp_setG h2.p)
    refine Eventually.bind (cp_step hp hpre hS hcpy hSc hcF) fun st3 h3 => ?_
    rcases h3 with ⟨g3, h3⟩ | h3
    · exact cr_step hp hpre hS h3
    · exact .done _ (.inr h3)

end

end

end ProverAsm.Bus.X64.Sort.QsU.Small
