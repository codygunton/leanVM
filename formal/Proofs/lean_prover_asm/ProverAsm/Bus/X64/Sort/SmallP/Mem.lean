module

public import ProverAsm.Bus.X64.Sort.IpnKey.Key

/-!
# `small_sort_general`'s elements in memory, for any element

What both monomorphs' leaves do with whole elements, for any `At` that moves (`Moves`) over `sz` mapped bytes:
copy one word by word from another region (`copy_elem`), store one by the leaf's writes (`cpB`, `put_elem`), and
join two runs of elements (`eat_append`); and the symbolic arithmetic and region facts both use, with the flags the
code tests as bytes (`ev_testc`, `ev_test1`, `ev_odd`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey

@[expose] public section

/-- An element's first `m` bytes stored at byte `o` of region `r`, word `w` the value `src w`. -/
def cpB (S : SState) (r o m : Nat) (src : Nat → Sym) : Bool :=
  (List.range m).all fun i => findWrite r (o + i) S.mem == some (src (i / 8), i % 8)

/-! ## Arithmetic and regions -/

/-! ## Flags as bytes -/

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

section
variable [Kraken.Labels] {E : Env}

/-- `setne` into a byte, then `test`: the condition. -/
theorem ev_testc (x : Sym) (c : SBool) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))
      (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))) (.lit 0)).eval E = !c.eval E := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (x.eval E)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 (x.eval E)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low8_replaceLow]
  cases c.eval E <;> decide

/-- A byte set to `1`, then `test`: not zero. -/
theorem ev_test1 (x : Sym) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.lit 1)) (.bin .merge .W8 x (.lit 1))) (.lit 0)).eval E =
      false := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (x.eval E) (BitVec.ofNat 64 1))
    (BinOp.apply .merge .W8 (x.eval E) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low8_replaceLow]
  decide

/-- A value's parity, as `test $1`. -/
theorem ev_oddX {x : Sym} {n : Nat} (h : x.eval E = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 x (.lit 1)) (.lit 0)).eval E = decide (n % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (x.eval E) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [BinOp.apply, CmpOp.apply, low, ext]
  by_cases h : n % 2 = 0
  · rw [decide_eq_true h]
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits] at this
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod] at this
    omega

/-- The length's parity, as `test $1`. -/
theorem ev_odd {j n : Nat} (h4 : E.vars j = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval E = decide (n % 2 = 0) :=
  ev_oddX (x := .var j) h4

/-- A run's step from a flag: `16` when it is set. -/
theorem ev_step (c : SBool) :
    (Sym.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.lit 4)).eval E =
      if c.eval E then BitVec.ofNat 64 16 else BitVec.ofNat 64 0 := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 4) = _
  cases c.eval E <;> decide

end

section
variable [Kraken.Labels] {E : Env}

theorem ev_mul (a b : Sym) : (Sym.bin .mul .W64 a b).eval E = a.eval E * b.eval E := by
  show BinOp.apply .mul .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_shr1 (a : Sym) : (Sym.bin .shr .W64 a (.lit 1)).eval E = a.eval E >>> 1 := Coarsen.shr1 _

/-- A frame pointer: region 0's base plus `o`. -/
theorem ev_ptr0 {b : BitVec 64} {n : Nat} (h0 : E.regions[0]? = some (b, n)) (o : Int) :
    (Sym.ptr 0 o).eval E = b + BitVec.ofInt 64 o := by
  show E.base 0 + _ = _
  rw [Env.base_eq h0]

/-- An unsigned comparison of small numbers. -/
theorem ev_ultN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval E = decide (x < y) := by
  rw [ev_ult, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

end

/-- No byte lies in no range. -/
theorem noLim0 [Kraken.Labels] {env : Env} {a : BitVec 64} : ¬InLim env [] a := fun ⟨_, hq, _⟩ => by cases hq

theorem z0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x

theorem ww_edge {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ' A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h; exact h.1.1.2

theorem ww_exit {fsz : Nat} {A : Cut} {Sy : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A Sy a lim = true) : writesWithin Sy lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h; exact h.2

theorem regions_of {B : Cut2} {g' : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (B.regions g')[r]? = some (b, n)) : ∃ p, B.rs[r]? = some p ∧ g' p.1 = b ∧ p.2 = n := by
  rw [Cut.regions_get] at h
  cases hp : B.rs[r]? with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p, rfl, h.1, h.2⟩

/-! ## Elements -/

/-- A word copied by `ite`: the word of `r1` or `r2` by the condition. -/
theorem ev_iteLoad [Kraken.Labels] {E : Env} (c : SBool) (r1 r2 o : Nat) :
    (Sym.ite c (.load r1 o 8) (.load r2 o 8)).eval E = E.load (if c.eval E then r1 else r2) o 8 := by
  show (if c.eval E then _ else _) = _
  split <;> rfl

section
variable {β : Type} {At : DataMem → BitVec 64 → β → Prop} {sz : Nat}

/-- **An element by its bytes**: each byte at `a` that of the element at byte `o'` of region `r'`, word by word. -/
theorem copy_bytes [Kraken.Labels] (hmv : Moves At sz) (hmap : ElemMapped At sz) {E : Env} {d : DataMem}
    {a : BitVec 64} {r' o' : Nat}
    (hb : ∀ i < sz, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (E.load r' (o' + 8 * (i / 8)) 8) (i % 8)))
    {x : β} (hx : At E.mem0 (E.base r' + BitVec.ofNat 64 o') x) : At d a x := by
  have hmp := hmap _ _ _ hx
  refine hmv _ _ _ _ _ hx fun i hi => ?_
  rw [hb i hi, byteOf_load (Nat.mod_lt _ (by decide)) (by decide), addr_add,
    show o' + 8 * (i / 8) + i % 8 = o' + i by omega]
  have := hmp i hi
  rw [addr_add] at this
  revert this
  cases E.mem0.get? (E.base r' + BitVec.ofNat 64 (o' + i)) <;> simp

/-- **An element copied word by word**: region `r`'s bytes `[o, o + sz)` after a leaf are the words its writes give,
each word `w` the load of word `w` of an element at byte `o'` of region `r'`. -/
theorem copy_elem [Kraken.Labels] (hmv : Moves At sz) (hmap : ElemMapped At sz) (h8 : sz % 8 = 0) {E : Env}
    {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r r' o o' n : Nat} {b : BitVec 64}
    (hr : E.regions[r]? = some (b, n)) (ho : o + sz ≤ n)
    (hw : ∀ w < sz / 8, ∃ v : Sym, (∀ t < 8, findWrite r (o + 8 * w + t) Sy.mem = some (v, t)) ∧
      v.eval E = E.load r' (o' + 8 * w) 8)
    {x : β} (hx : At E.mem0 (E.base r' + BitVec.ofNat 64 o') x) :
    At d.dmem (b + BitVec.ofNat 64 o) x :=
  copy_bytes hmv hmap (fun i hi => by
    obtain ⟨v, hf, hv⟩ := hw (i / 8) (by omega)
    rw [addr_add, hm.mem _ _ _ hr (o + i) (by omega)]
    unfold memByte
    rw [show o + i = o + 8 * (i / 8) + i % 8 by omega, hf _ (Nat.mod_lt _ (by decide))]
    dsimp only
    rw [hv]) hx

/-- The bytes a leaf's writes `src` give at byte `o` of region `r`. -/
theorem put_bytes [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o m n : Nat}
    {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {src : Nat → Sym} (hc : cpB Sy r o m src = true)
    (hon : o + m ≤ n) :
    ∀ i < m, d.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf ((src (i / 8)).eval E) (i % 8)) := by
  intro i hi
  have hf := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [beq_iff_eq] at hf
  rw [hm.mem _ _ _ hr (o + i) (by omega)]
  unfold memByte
  rw [hf]

/-- **An element a leaf stores**: its words `src`, each the load of a word of an element at byte `o'` of region
`r'`. -/
theorem put_elem [Kraken.Labels] (hmv : Moves At sz) (hmap : ElemMapped At sz) {E : Env} {Sy : SState}
    {d : MachineData} (hm : Match E Sy d) {r o n : Nat} {b : BitVec 64} (hr : E.regions[r]? = some (b, n))
    {src : Nat → Sym} (hc : cpB Sy r o sz src = true) (hon : o + sz ≤ n) {r' o' : Nat}
    (hsrc : ∀ w, 8 * w < sz → (src w).eval E = E.load r' (o' + 8 * w) 8) {x : β}
    (hx : At E.mem0 (E.base r' + BitVec.ofNat 64 o') x) : At d.dmem (b + BitVec.ofNat 64 o) x :=
  copy_bytes hmv hmap (fun i hi => by
    rw [addr_add, put_bytes hm hr hc hon i hi, hsrc _ (by omega)]) hx

/-- Elements at `a` and after them. -/
theorem eat_append {d : DataMem} {a : BitVec 64} {L R : List β} (h1 : ElemsAt At sz d a L)
    (h2 : ElemsAt At sz d (a + BitVec.ofNat 64 (sz * L.length)) R) : ElemsAt At sz d a (L ++ R) := fun j hj => by
  rcases Nat.lt_or_ge j L.length with h | h
  · rw [List.getElem_append_left h]; exact h1 j h
  · rw [List.getElem_append_right h]
    have hjR : j - L.length < R.length := by simp only [List.length_append] at hj; omega
    have := h2 (j - L.length) hjR
    rwa [off, addr_add, ← Nat.mul_add, Nat.add_sub_cancel' h] at this

end

end

end ProverAsm.Bus.X64.Sort.SmallP
