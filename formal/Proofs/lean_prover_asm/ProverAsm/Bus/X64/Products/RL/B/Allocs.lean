module

public import ProverAsm.Bus.X64.Products.RL.B.Frees

/-!
# `RL`'s scalar message (part b): the allocations' walks

The new values' `__rust_alloc` of `96 ⌈n / 8⌉` (6371, to 6394 or with no group to 6399); a
`coarsen`'s `malloc(64)` (6427 to 6431, 6518 to 6522) and a full `Vec`'s growth, by
`__rust_realloc` (6453 to 6475, 6544 to 6566) or, with no block, by `__rust_alloc` of `16 c` (6476
to 6480, 6567 to 6571): walks between `Plain` cuts (`b_plainStep`, `plainOk`), the new `Vec`
joining part b's blocks (`b_rustAlloc`, `b_malloc`, `b_rustRealloc`), the counts' ranges from part
b's and the leaf's branch (`bdS`: the tree's values' length at its turn below `2^59`, the new
capacity from `4` to below `2^59`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

@[expose] public section

theorem tgts_at : ∀ t < 3, ∀ i ∈ [6394, 6399, 6431, 6475, 6476, 6480, 6522, 6566, 6567, 6571], (tgts t).find? (·.i == i) = some (cutAt t i)
  | 0, _, _, hi | 1, _, _, hi | 2, _, _, hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 3, h, _, _ => absurd h (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **The new values' `__rust_alloc`** of tree `t` (6371): at 6394 with the new values' `Vec`
(guarded by the null check), at 6399 with no group, or at a stop. -/
theorem b_vals (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr)
    {t : Nat} (ht : t < 3) {st : MachineState} (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6371) st) :
    Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6394) s ∨
      BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6399) s ∨ AtStop s) st := by
  obtain ⟨g, hA⟩ := hA
  cases hr : run code jumpTargets (stops t) (cutAt t 6371).i (cutAt t 6371).S with
  | none => have h := p6371 t ht; rw [hr] at h; cases h
  | some lv =>
    have hw := e6371 t ht
    have hpl := p6371 t ht
    rw [hr] at hw hpl
    refine (b_plainWalk hp hpre hS hSr hfree hal hmal hral hA hr hw hpl).mono fun s h => ?_
    rcases h with ⟨n, hn, B, hB, h⟩ | h
    · have hi : B.i = n := by have h := List.find?_some hB; simpa using h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · rw [hi, tB_ne (by decide)] at h; rw [tgts_at t ht 6394 (by simp)] at hB; cases hB; exact .inl h
      · rw [hi, tB_ne (by decide)] at h; rw [tgts_at t ht 6399 (by simp)] at hB; cases hB; exact .inr (.inl h)
    · exact .inr (.inr h)

/-- **A `coarsen`'s steps between `Plain` cuts with one way on** of tree `t`, from `i` to `o`: the
`malloc(64)` (6427 to 6431, 6518 to 6522), the growth by `__rust_alloc` (6476 to 6480, 6567 to
6571), after the growth by `__rust_realloc` (6475 to 6480, 6566 to 6571); the new `Vec` guarded by
the null check, or a stop. -/
theorem b_coStep (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {t i o : Nat} (ht : t < 3)
    (hio : (i, o) ∈ [(6427, 6431), (6518, 6522), (6476, 6480), (6567, 6571), (6475, 6480), (6566, 6571)])
    {st : MachineState} (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t i) st) :
    Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t o) s ∨ AtStop s) st := by
  have step := fun {i o : Nat} {B : Cut2} hw hpl hB {st : MachineState} hA =>
    b_plainStep (t := t) (i := i) (o := o) (B := B) hp hpre hS hSr hfree hal hmal hral hw hpl hB (st := st) hA
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hio
  rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact step (e6427 t ht) (p6427 t ht) (tgts_at t ht 6431 (by simp)) hA
  · exact step (e6518 t ht) (p6518 t ht) (tgts_at t ht 6522 (by simp)) hA
  · exact step (e6476 t ht) (p6476 t ht) (tgts_at t ht 6480 (by simp)) hA
  · exact step (e6567 t ht) (p6567 t ht) (tgts_at t ht 6571 (by simp)) hA
  · exact step (e6475 t ht) (p6475 t ht) (tgts_at t ht 6480 (by simp)) hA
  · exact step (e6566 t ht) (p6566 t ht) (tgts_at t ht 6571 (by simp)) hA

/-- **A full `Vec`'s growth** of tree `t` (`co.puC`, 6453 or 6544): by `__rust_realloc` to `o1`
(6475, 6566; the grown `Vec` guarded by the null check), to `__rust_alloc`'s cut `o2` (6476, 6567)
when the `Vec` has no block, or a stop. -/
theorem b_grow (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {t i o1 o2 : Nat} (ht : t < 3)
    (hio : (i, o1, o2) = (6453, 6475, 6476) ∨ (i, o1, o2) = (6544, 6566, 6567)) {st : MachineState}
    (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t i) st) :
    Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t o1) s ∨
      BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t o2) s ∨ AtStop s) st := by
  obtain ⟨g, hA⟩ := hA
  have go : ∀ {lv : List Leaf}, run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S = some lv →
      walkOk t (cutAt t i) (tgts t) (some lv) = true → plainOk t (cutAt t i) (tgts t) [o1, o2] (some lv) = true →
      (tgts t).find? (·.i == o1) = some (cutAt t o1) → (tgts t).find? (·.i == o2) = some (cutAt t o2) →
      o1 ≠ 6371 → o2 ≠ 6371 → Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0
        (cutAt t o1) s ∨ BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t o2) s ∨ AtStop s) st :=
    fun hr hw hpl h1 h2 n1 n2 => (b_plainWalk hp hpre hS hSr hfree hal hmal hral hA hr hw hpl).mono fun s h => by
      rcases h with ⟨n, hn, B, hB, h⟩ | h
      · have hi : B.i = n := by have h := List.find?_some hB; simpa using h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · rw [h1] at hB; cases hB; rw [hi, tB_ne n1] at h; exact .inl h
        · rw [h2] at hB; cases hB; rw [hi, tB_ne n2] at h; exact .inr (.inl h)
      · exact .inr (.inr h)
  rcases hio with h | h <;> obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
  · cases hr : run code jumpTargets (stops t) (cutAt t 6453).i (cutAt t 6453).S with
    | none => have h := p6453 t ht; rw [hr] at h; cases h
    | some lv =>
      have hw := e6453 t ht
      have hpl := p6453 t ht
      rw [hr] at hw hpl
      exact go hr hw hpl (tgts_at t ht 6475 (by simp)) (tgts_at t ht 6476 (by simp)) (by decide) (by decide)
  · cases hr : run code jumpTargets (stops t) (cutAt t 6544).i (cutAt t 6544).S with
    | none => have h := p6544 t ht; rw [hr] at h; cases h
    | some lv =>
      have hw := e6544 t ht
      have hpl := p6544 t ht
      rw [hr] at hw hpl
      exact go hr hw hpl (tgts_at t ht 6566 (by simp)) (tgts_at t ht 6567 (by simp)) (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.Products.RL.B
