module

public import ProverAsm.Bus.X64.Products.RL.B.Frees

/-!
# `RL`'s scalar message (part b): the allocations' walks

The new values' `__rust_alloc` of `96 ⌈n / 8⌉` (6371, to 6394 or with no group to 6399) and a
`coarsen`'s growth by `__rust_alloc` of `16 c` (6476 to 6480, 6567 to 6571): walks between `Plain`
cuts (`b_plainStep`, `plainOk`), the new `Vec` joining part b's blocks (`b_rustAlloc`), the counts'
ranges from part b's (`bdS`: the tree's values' length at its turn below `2^59`, the new capacity
from `4` to below `2^59`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

@[expose] public section

theorem tgts_at : ∀ t < 3, ∀ i ∈ [6394, 6399, 6480, 6571], (tgts t).find? (·.i == i) = some (cutAt t i)
  | 0, _, _, hi | 1, _, _, hi | 2, _, _, hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  | _ + 3, h, _, _ => absurd h (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **The new values' `__rust_alloc`** of tree `t` (6371): at 6394 with the new values' `Vec`
(guarded by the null check), at 6399 with no group, or at a stop. -/
theorem b_vals (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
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
    refine (b_plainWalk hp hpre hS hSr hfree hal hA hr hw hpl).mono fun s h => ?_
    rcases h with ⟨n, hn, B, hB, h⟩ | h
    · have hi : B.i = n := by have h := List.find?_some hB; simpa using h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · rw [hi, tB_ne (by decide)] at h; rw [tgts_at t ht 6394 (by simp)] at hB; cases hB; exact .inl h
      · rw [hi, tB_ne (by decide)] at h; rw [tgts_at t ht 6399 (by simp)] at hB; cases hB; exact .inr (.inl h)
    · exact .inr (.inr h)

/-- **A `coarsen`'s growth by `__rust_alloc`** of tree `t` (from `i`, 6476 or 6567, to `o`, 6480 or
6571): the grown `Vec` guarded by the null check, or a stop. -/
theorem b_grow (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    {t i o : Nat} (ht : t < 3) (hio : (i, o) = (6476, 6480) ∨ (i, o) = (6567, 6571)) {st : MachineState}
    (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t i) st) :
    Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t o) s ∨ AtStop s) st := by
  rcases hio with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · have h := b_plainStep hp hpre hS hSr hfree hal (e6476 t ht) (p6476 t ht) (tgts_at t ht 6480 (by simp)) hA
    rwa [tB_ne (by decide : (6480 : Nat) ≠ 6371)] at h
  · have h := b_plainStep hp hpre hS hSr hfree hal (e6567 t ht) (p6567 t ht) (tgts_at t ht 6571 (by simp)) hA
    rwa [tB_ne (by decide : (6571 : Nat) ≠ 6371)] at h

end

end

end ProverAsm.Bus.X64.Products.RL.B
