module

public import ProverAsm.Bus.X64.Sort.SmallP.Into

/-!
# `small_sort_general<(usize, Placement)>`: the insertions' lists and the scratch's memory

The insertion's steps on lists (`ins_step`, from `Model.Sort.holeAt`), the presort's groups as its first steps
(`ins_grp`), and the elements a leaf stores (`put_elem`: by the leaf's writes, `cpB`) or keeps in the scratch
(`sp_keep`: a byte the leaf's ranges miss).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Lists -/

/-! ## Elements a leaf stores -/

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
theorem put_elem [Kraken.Labels] {β : Type} {At : DataMem → BitVec 64 → β → Prop} {sz : Nat} (hmv : Moves At sz)
    (hmap : ElemMapped At sz) {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat}
    {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {src : Nat → Sym} (hc : cpB Sy r o sz src = true)
    (hon : o + sz ≤ n) {r' o' : Nat} (hsrc : ∀ w, 8 * w < sz → (src w).eval E = E.load r' (o' + 8 * w) 8) {x : β}
    (hx : At E.mem0 (E.base r' + BitVec.ofNat 64 o') x) : At d.dmem (b + BitVec.ofNat 64 o) x :=
  copy_bytes hmv hmap (fun i hi => by
    rw [addr_add, put_bytes hm hr hc hon i hi, hsrc _ (by omega)]) hx

/-! ## The scratch kept -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- A scratch byte, as a number. -/
theorem sp_add_toNat (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {j : Nat} (hj : j ≤ 1152) :
    (sp m0 + BitVec.ofNat 64 j).toNat = (sp m0).toNat + j := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  exact toNat_add_ofNat _ _ (by rw [sp_toNat (by omega)]; omega)

/-- **A scratch byte a leaf keeps**: outside its range `[lo, hi)` of region `r` (the scratch's element `t` on), and
not the frame's. -/
theorem sp_keep (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r t n lo hi : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hr : E.regions[r]? = some (el (sp m0) t, n))
    (hhi : 24 * t + hi ≤ 1152) {j : Nat} (hj : j < 1152) (hout : j < 24 * t + lo ∨ 24 * t + hi ≤ j) :
    ¬InLim E (frD ++ [(r, lo, hi)]) (sp m0 + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  rintro ⟨q, hq, b', n', hb', h1, h2⟩
  simp only [frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rw [sp_add_toNat hpre hSt (by omega)] at h1 h2
  have hsp := sp_toNat (m0 := m0) (by omega)
  rcases hq with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [rsp_sub (by omega)] at h1
    simp only at h1
    omega
  · rw [hr, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [el_sp_toNat hpre hSt (by omega)] at h1 h2
    simp only at h1 h2
    omega

/-- **Scratch elements a leaf keeps.** -/
theorem sp_eat_keep (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r t n lo hi : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hr : E.regions[r]? = some (el (sp m0) t, n))
    (hhi : 24 * t + hi ≤ 1152) {d d' : DataMem} (hso : SameOutside d d' (InLim E (frD ++ [(r, lo, hi)])))
    {o : Nat} {M : List T} (hM : 24 * (o + M.length) ≤ 1152)
    (hdis : 24 * (o + M.length) ≤ 24 * t + lo ∨ 24 * t + hi ≤ 24 * o) (hv : ElemsAt TripleAt 24 d (el (sp m0) o) M) :
    ElemsAt TripleAt 24 d' (el (sp m0) o) M :=
  ElemsAt.of_eq tripleAt_local hv fun i hi => by
    rw [addr_add]
    exact hso _ (sp_keep hpre hSt h0 hr hhi (by omega) (by omega))

/-- **A scratch element a leaf appends**: slot `M.length`, the leaf's range `[24, 48)` of region `r` at the scratch's
element `o + M.length - 1`. -/
theorem sp_eat_snoc (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r n : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) {o : Nat} {M : List T} (hM1 : 1 ≤ M.length)
    (hr : E.regions[r]? = some (el (sp m0) (o + M.length - 1), n)) (hM : 24 * (o + M.length) + 24 ≤ 1152)
    {d d' : DataMem} (hso : SameOutside d d' (InLim E (frD ++ [(r, 24, 48)])))
    (hv : ElemsAt TripleAt 24 d (el (sp m0) o) M) {x : T} (hx : TripleAt d' (el (el (sp m0) o) M.length) x) :
    ElemsAt TripleAt 24 d' (el (sp m0) o) (M ++ [x]) := by
  have hk := sp_eat_keep hpre hSt h0 hr (by omega) hso (by omega) (.inl (by omega)) hv
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j M.length with h | h
  · rw [List.getElem_append_left h]; exact hk j h
  · obtain rfl : j = M.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hx

end

end

end ProverAsm.Bus.X64.Sort.SmallP
