module

public import ProverAsm.Runtime.SharedAlloc
import ProverAsm.Heavy

/-!
# `realloc` at the runtime that owns the shared memory

`ReallocSpec.plain`, beside `SharedAlloc`'s: the caller's block is live there, so it has no shared byte; each byte of the new
block was the runtime's, not data memory or the old block's.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

theorem ReallocSpec.plain [Host] {rt : Runtime} {S : Nat} (h : ReallocSpec rt S) (Sh : Shared) :
    ReallocSpec (plainRt rt Sh) S := fun σ n0 m ⟨hp, hbl, hmap, hnw, hoff0, hn, hdf⟩ ↦ by
  obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hp
  obtain ⟨hb, hm⟩ := mem_view.mp hbl
  have hst' : ∀ q, HeldMem r H q → ¬ scratchRet m S q := fun q hq ↦ hst q (.inl hq)
  refine (h r n0 m ⟨hr, hb, hmap, hnw, hoff0, hn, hdf⟩).mono fun st ⟨a, b, ⟨r', hA, hh⟩, c⟩ ↦
    ⟨a, b, ⟨plainView r' H, ?_, hh⟩, c⟩
  rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, ⟨h1, h2, h3⟩, hal, hby, hl⟩
  · exact .inl ⟨e, plain_post hs hA hst' (fun b hb _ ↦ hl.1 ▸ hb) fun b hb ↦ .inl (hl.1 ▸ hb), by simp only [view, hl.1], hl.2⟩
  -- a byte of the new block is not held
  have hoff : ∀ i < (reg m .rsi).toNat, ¬ HeldMem r H (reg st.data .rax + BitVec.ofNat 64 i) := fun i hi hx ↦ by
    obtain ⟨o1, o2, -⟩ := heldMem_off hs hr.2.2.1 hr.2.2.2.2.1.2.1 hx
    rcases (h3 i hi).1 with h | h | h
    · exact o2 h
    · exact isNone_absurd o1 h
    · exact free_off hr.2.2.1 hb hm h hx
  have hnm : ¬ Meets H (reg st.data .rax, (reg m .rsi).toNat) := fun ⟨q, hq, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact hoff i hi (.inl hq)
  have hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b := fun b hb' ↦ by
    rcases List.mem_cons.mp (hl ▸ hb') with rfl | h
    · exact .inr hnm
    · exact .inl (List.mem_of_mem_erase h)
  have hs' := shared_of_post hs hA hst' (fun q hq hin ↦ hm ⟨q, hq, hin⟩) (fun b hb hmb ↦ hl ▸ List.mem_cons_of_mem _
    ((List.mem_erase_of_ne fun he ↦ hm (by rw [he] at hmb; exact hmb)).mpr hb)) hnew
  refine .inr ⟨e, rtPostRel_view hA.toCall hs' fixed_plain (fun _ ↦ .inl) (fun _ ↦ .inl)
    (fun q hq ↦ .inr (.inr (.inl (heldMem_sub hnew hq)))), ⟨h1, h2, fun i hi ↦ ?_⟩, hal, hby, ?_⟩
  · obtain ⟨c1, c2, c3⟩ := h3 i hi
    exact ⟨c1.imp_left .inl, fun hx ↦ hx.elim c2 fun hx ↦ hoff i hi (heldMem_sub hnew (hx.resolve_right id)), c3⟩
  · simp only [view, hl]
    rw [List.filter_cons_of_pos (by simpa using hnm)]
    exact congrArg _ List.erase_filter.symm

end

#guard_axioms ReallocSpec.plain

end ProverAsm.Runtime
