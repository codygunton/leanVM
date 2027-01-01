module

public import ProverAsm.Bus.X64.Sort.SmallP.Into

/-!
# `small_sort_general<(usize, Placement)>`: the scratch's memory

The scratch's elements a leaf keeps (`sp_keep`: a byte the leaf's ranges miss) or appends (`sp_eat_snoc`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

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
