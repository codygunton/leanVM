module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortMem
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Base

/-!
# `Program::new`'s sort: the cuts' facts and the edges' common obligations

The facts of the insertion sort's cuts (`PSs`, `PSi`, `PSi2`, `PSw`): `SortG` over the entries
`es` at `srt` and those `ys` in the buffer, a permutation of `es` (with the entry `s` taken out
put back at the hole, `ys.set h s`), the loop's indices (`LoopG`).

An edge between two cuts of the phase (`mk`'s base regions, region `11` in the `Vec`'s buffer,
born) owes the same obligations: the base regions kept (`base_keep`), the frame and `TABLES`
covered, region `11`'s writes the heap's (`cov_sort`), the frame's alignment facts (`al_frame`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

variable {rel : Option (BitVec 64 → Prop)}

/-! ## The facts -/

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- The entry taken out, `s`: its length (ghost `96`), key (`98`), capacity (`99`) and buffer
(`100`); its length within its capacity, below `2^63`. -/
def SOk (s : Ent) (g : Nat → BitVec 64) : Prop :=
  g 96 = BitVec.ofNat 64 s.2.2.2 ∧ g 98 = BitVec.ofNat 64 s.1 ∧ g 99 = BitVec.ofNat 64 s.2.1 ∧
    g 100 = BitVec.ofNat 64 s.2.2.1 ∧ s.1 < 2 ^ 64 ∧ s.2.2.1 < 2 ^ 64 ∧ s.2.2.2 ≤ s.2.1 ∧
    s.2.1 < 2 ^ 63

/-- The outer loop at entry `i` of `L`: `2 ≤ L ≤ 20`, `i + 1 < L`; ghost `92` the buffer's end,
`93` `32 (i + 1)`. -/
def LoopG (i L : Nat) (g : Nat → BitVec 64) : Prop :=
  2 ≤ L ∧ L ≤ 20 ∧ i + 1 < L ∧ g 92 = g 73 + BitVec.ofNat 64 (32 * L) ∧
    g 93 = BitVec.ofNat 64 (32 * (i + 1))

/-- **At `ss`**, entry `i`: the buffer a permutation of `es`; region `11` at entry `i`. -/
def PSs (cj i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ es ys, SortG rt r cj es ys g d ∧ ys.Perm es ∧ LoopG i es.length g ∧
    g 91 = g 73 + BitVec.ofNat 64 (32 * i)

/-- **At `si`**, entry `i`, the hole at `h`: the buffer with `s` at the hole a permutation of
`es`; region `11` at entry `h - 1`; ghost `97` entry `i + 1`'s address. -/
def PSi (cj i h : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ es ys s, SortG rt r cj es ys g d ∧ (ys.set h s).Perm es ∧ SOk s g ∧ LoopG i es.length g ∧
    1 ≤ h ∧ h ≤ i + 1 ∧ g 95 = BitVec.ofNat 64 (32 * h) ∧
    g 94 = g 73 + BitVec.ofNat 64 (32 * (h - 1)) ∧ g 97 = g 73 + BitVec.ofNat 64 (32 * (i + 1))

/-- **At `si2`**, the hole at `h - 1`, `2 ≤ h`; region `11` at entry `h - 2`. -/
def PSi2 (cj i h : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ es ys s, SortG rt r cj es ys g d ∧ (ys.set (h - 1) s).Perm es ∧ SOk s g ∧
    LoopG i es.length g ∧ 2 ≤ h ∧ h ≤ i + 1 ∧ g 95 = BitVec.ofNat 64 (32 * h) ∧
    g 103 = g 73 + BitVec.ofNat 64 (32 * (h - 2)) ∧ g 97 = g 73 + BitVec.ofNat 64 (32 * (i + 1))

/-- **At `sw`**, the hole at `j`; region `11` the hole, ghost `102` its end. -/
def PSw (cj i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ es ys s, SortG rt r cj es ys g d ∧ (ys.set j s).Perm es ∧ SOk s g ∧ LoopG i es.length g ∧
    j ≤ i + 1 ∧ g 101 = g 73 + BitVec.ofNat 64 (32 * j) ∧ g 102 = g 101 + BitVec.ofNat 64 32 ∧
    g 97 = g 73 + BitVec.ofNat 64 (32 * (i + 1))

end

/-! ## The edges' obligations -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
theorem baseRs_lt : ∀ j < 11, ∀ q, baseRs[j]? = some q → q.1 < 26 := by
  intro j hj q h
  interval_cases j <;> simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h <;> subst h <;> decide

/-- **The base regions kept** by an edge whose `σ` gives no base ghost. -/
theorem base_keep {A B : Cut2} {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64}
    (hg : ∀ j, j < 26 → gOf σ env j = g j) (hA : ∀ j < 11, A.rs[j]? = baseRs[j]?)
    (hB : ∀ j < 11, B.rs[j]? = baseRs[j]?) :
    ∀ j < 11, (B.regions (gOf σ env))[j]? = (A.regions g)[j]? := by
  intro j hj
  rw [Cut.regions_get, Cut.regions_get, hB j hj, ← hA j hj]
  cases hq : A.rs[j]? with
  | none => rfl
  | some q =>
    rw [hA j hj] at hq
    simp only [Option.map_some, hg q.1 (baseRs_lt j hj q hq)]

omit [Host] in
/-- The ghosts below `26` that `σ` does not give. -/
theorem gOf_lt26 [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} (h : ∀ j < 26, σ.lookup j = none) :
    ∀ j, j < 26 → gOf σ env j = env.vars j := fun j hj => gOf_none (h j hj)

/-- The frame's base after an edge whose `σ` does not give ghost `17`. -/
theorem base0_of {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) {σ : List (Nat × Sym)} {d' : MachineData}
    (hB : B.rs[0]? = some (17, fsz + 8)) (hσ : σ.lookup 17 = none) :
    (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) d').base 0 = rspOf r.m0 - BitVec.ofNat 64 fsz := by
  rw [Env.base_eq (n := fsz + 8) (by show (B.regions _)[0]? = _; rw [Cut.regions_get, hB]; rfl),
    gOf_none hσ]
  exact base17 hA

/-- **A frame slot `o` is 16-aligned** when `o + 8` is a multiple of `16`: the entry's RSP is `8`
modulo `16`. -/
theorem al_frame (hr : r.Ok rt S) (hS : fsz ≤ S) {E : Env}
    (hb : E.base 0 = rspOf r.m0 - BitVec.ofNat 64 fsz) {o : Nat} (ho : o < 552)
    (h16 : (o + 8) % 16 = 0) : ((alignFactAt 0 o 16).1.eval E).toNat < (alignFactAt 0 o 16).2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hr.2
  have hal := hr.2.2.2.1
  have hf : fsz = 544 := rfl
  have h1 : (rspOf r.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf r.m0).toNat - fsz :=
    toNat_sub_ofNat (by omega)
  have h2 : (rspOf r.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o).toNat =
      (rspOf r.m0).toNat - fsz + o := by
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), h1]
  simp only [alignFactAt, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.ofInt_natCast, hb, BitVec.toNat_and, h2]
  rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The sort's alignment facts. -/
theorem bd_sort (hr : r.Ok rt S) (hS : fsz ≤ S) {E : Env}
    (hb : E.base 0 = rspOf r.m0 - BitVec.ofNat 64 fsz) : ∀ q ∈ sAl, (q.1.eval E).toNat < q.2 := by
  intro q hq
  simp only [sAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact al_frame hr hS hb (by decide) (by decide)

omit [Host] in
/-- `x << 5` of a value below `2^14`. -/
theorem shl5 {L : Nat} (hL : L ≤ 2 ^ 14) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * L) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hc, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L * 2 ^ 5 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 32 * L < 2 ^ 64 by omega)]
  omega

/-- **An edge's writes**: the frame and `TABLES` are covered, region `11`'s bytes (born) the
heap's. -/
theorem cov_sort {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A P g st rel) {σ : List (Nat × Sym)} {d' : MachineData}
    {lim l1 l2 : List (Nat × Nat × Nat)} (hl : A.dirty ++ lim = l1 ++ l2)
    (hc : l1.all (covered σ [] A B) = true)
    (hl2 : l2.all (fun q ↦ A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hH : ∀ a, H g a → H' (gOf σ (A.envAt k g st.data)) a)
    (hU : ∀ a, Unm m0 a → H' (gOf σ (A.envAt k g st.data)) a) :
    ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) d') B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a := by
  intro a h
  rcases h with h | h
  · rw [hl, inLim_append] at h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hc h)
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      have hq' := List.all_eq_true.mp hl2 q hq
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hq'
      replace hb : (A.regions g)[q.1]? = some (b, sz) := hb
      have hsz := sizeAt_of hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      rcases hA.born q.1 hq'.1 b sz hb i hi with h | h
      · exact .inr (.inr h)
      · exact .inr (.inl (hU _ (by unfold Unm; rw [h]; rfl)))
  · exact .inr (.inl (hH a h))


end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
