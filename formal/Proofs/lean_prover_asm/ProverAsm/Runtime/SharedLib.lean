module

public import ProverAsm.Runtime.SharedAlloc
public import ProverAsm.Runtime.SharedRealloc
public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Heavy

/-!
# `posix_memalign`, `__cxa_thread_atexit_impl` and `LoneLib` at the runtime that owns the shared memory

As in `SharedAlloc.lean`: the library's contracts at `rt` give the same ones at `plainRt rt Sh`, for every shared memory `Sh`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Host] {rt : Runtime} {S : Nat}

theorem CxaThreadAtexitSpec.plain (h : CxaThreadAtexitSpec rt S) (Sh : Shared) : CxaThreadAtexitSpec (plainRt rt Sh) S := fun σ m hp h1 h2 ↦ by
  obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hp
  exact (h r m hr h1 h2).mono fun _ ↦ .imp_left fun ⟨a, b, ⟨r', hA, hl, hh⟩, c⟩ ↦ ⟨a, b, ⟨plainView r' H,
    plain_post hs hA (fun q hq ↦ hst q (.inl hq)) (fun b hb _ ↦ hl ▸ hb) fun b hb ↦ .inl (hl ▸ hb), by simp only [view, hl], hh⟩, c⟩

theorem PosixMemalignSpec.plain (h : PosixMemalignSpec rt S) (Sh : Shared) : PosixMemalignSpec (plainRt rt Sh) S :=
  fun σ m ⟨⟨hp, h1, h2, h3, h4, h5, h6⟩, h7⟩ ↦ by
  obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hp
  have hst' : ∀ q, HeldMem r H q → ¬ scratchRet m S q := fun q hq ↦ hst q (.inl hq)
  refine (h r m ⟨⟨hr, h1, h2, h3, fun i hi ↦ ⟨fun ho ↦ (h4 i hi).1 (.inl ho), (h4 i hi).2⟩, h5, h6⟩, h7⟩).mono
    fun st ⟨a, b, ⟨r', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨plainView r' H, ?_, hh⟩, c⟩
  rcases hA with ⟨e, q, hA, hn, hw, ⟨c1, c2, c3⟩, e1, hl, -⟩ | ⟨e, hA, hl, -⟩
  · -- a byte that the allocator had is not held
    have hoff : ∀ i < (reg m .rdx).toNat, ¬ HeldMem r H (q + BitVec.ofNat 64 i) := fun i hi hx ↦ by
      obtain ⟨o1, o2, -⟩ := heldMem_off hs hr.2.2.1 hr.2.2.2.2.1.2.1 hx
      rcases (c3 i hi).1 with h | h | h
      · exact o2 h
      · exact isNone_absurd o1 h
      · exact h
    have hnm : ¬ Meets H (q, (reg m .rdx).toNat) := fun ⟨p, hp, hin⟩ ↦ by
      obtain ⟨i, hi, rfl⟩ := range_exists hin
      exact hoff i hi (.inl hp)
    have hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b := fun b hb' ↦ by
      rcases List.mem_cons.mp (hl ▸ hb') with rfl | h
      · exact .inr hnm
      · exact .inl h
    have hs' := shared_of_post hs hA hst' (fun p hp hin ↦ by
      obtain ⟨i, hi, rfl⟩ := range_exists hin
      exact (h4 i hi).1 (.inr (.inl (.inl hp)))) (fun b hb _ ↦ hl ▸ List.mem_cons_of_mem _ hb) hnew
    refine .inl ⟨e, q, rtPostRel_view hA.toCall hs' fixed_plain (fun _ ↦ .inl) (fun _ ↦ .inl)
      (fun p hp ↦ .inr (.inr (.inl (heldMem_sub hnew hp)))),
      fun p hp ↦ hp.elim (fun hp ↦ (hn p hp).imp_left .inl) fun hp ↦ hp.elim (fun hp ↦ .inl (.inr (.inl (heldMem_sub hnew hp)))) False.elim,
      hw, ⟨c1, c2, fun i hi ↦ ⟨(c3 i hi).1.imp_left .inl, fun hx ↦ hx.elim (c3 i hi).2.1 fun hx ↦
        hoff i hi (heldMem_sub hnew (hx.resolve_right id)), (c3 i hi).2.2⟩⟩, e1, ?_⟩
    simp only [view, hl]
    rw [List.filter_cons_of_pos (by simpa using hnm)]
  · exact .inr ⟨e, plain_post hs hA hst' (fun b hb _ ↦ hl ▸ hb) fun b hb ↦ .inl (hl.1 ▸ hb), by simp only [view, hl]⟩

/-- **The library that a dispatch or a table takes**, for every shared memory. -/
theorem LoneLib.plain {tb : BitVec 64} (L : LoneLib rt tb) (Sh : Shared) : LoneLib (plainRt rt Sh) tb where
  mem := L.mem.of_inv fun _ _ ⟨r, _, d₁, e, h1, _, _, h2⟩ ↦
    ⟨r, d₁, h1, fun q hq ↦ ⟨by rw [e]; exact .inl hq, h2 q (by rw [e]; exact .inl hq)⟩⟩
  plt := L.plt
  tls := L.tls.plain Sh
  cxa := L.cxa.plain Sh
  memalign := L.memalign.plain Sh
  malloc := L.malloc.plain Sh
  calloc := L.calloc.plain Sh
  free := L.free.shared Sh _ _
  realloc := L.realloc.plain Sh

end

#guard_axioms CxaThreadAtexitSpec.plain
#guard_axioms PosixMemalignSpec.plain
#guard_axioms LoneLib.plain

end ProverAsm.Runtime
