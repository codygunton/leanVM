module

public import ProverAsm.Bus.X64.Sort.Move

/-!
# `small_sort_general`'s elements in memory, for any element

What both monomorphs' leaves do with whole elements, for any `At` that moves (`Moves`) over `sz` mapped bytes:
copy one word by word from another region (`copy_elem`), store one by the leaf's writes (`cpB`, `put_elem`), and
join two runs of elements (`eat_append`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort

@[expose] public section

/-- An element's first `m` bytes stored at byte `o` of region `r`, word `w` the value `src w`. -/
def cpB (S : SState) (r o m : Nat) (src : Nat → Sym) : Bool :=
  (List.range m).all fun i => findWrite r (o + i) S.mem == some (src (i / 8), i % 8)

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
