module

public import ProverAsm.Runtime.SharedRt
import ProverAsm.Heavy

/-!
# The allocator and `__tls_get_addr` at the runtime that owns the shared memory

`sharedRt rt Sh` owns the shared memory too. The library's contracts at `rt` give the same ones there: a block that the
allocator hands out has no shared byte, because each of its bytes was the runtime's or not data memory.

Here `Fixed` says nothing (`K` is empty and `P` is all bytes): a walk that states no source of its blocks.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

section
variable [Host] {rt : Runtime} {S n : Nat} {r r' : RtState} {H : BitVec 64 → Prop} {m m' : MachineData}
  {p : BitVec 64} {Sh : Shared}

/-- The runtime `sharedRt` with an empty `K` and each byte in `P`. -/
noncomputable abbrev plainRt (rt : Runtime) (Sh : Shared) : Runtime := sharedRt rt Sh (fun _ ↦ False) fun _ ↦ True

/-- The state `r` there. -/
noncomputable abbrev plainView (r : RtState) (H : BitVec 64 → Prop) : RtState := view r H fun _ ↦ False

theorem fixed_plain {d : DataMem} : Fixed (fun _ ↦ False) (fun _ ↦ True) r d := ⟨fun _ h ↦ h.elim, fun _ _ _ _ ↦ trivial⟩

/-- **A call that takes and gives nothing**, seen at `plainRt`. -/
theorem plain_post (hs : Sh.At r m.dmem H) (h : RtPostRel rt S r r' (fun _ ↦ False) (fun _ ↦ False) m m')
    (hst : ∀ q, HeldMem r H q → ¬ scratchRet m S q) (hlive : ∀ b ∈ r.live, Meets H b → b ∈ r'.live)
    (hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b) :
    RtPostRel (plainRt rt Sh) S (plainView r H) (plainView r' H) (fun _ ↦ False) (fun _ ↦ False) m m' :=
  rtPostRel_view h.toCall (shared_of_post hs h hst (fun _ _ h ↦ h) hlive hnew) fixed_plain (fun _ ↦ .inl)
    (fun _ ↦ .inl) fun _ hq ↦ .inr (.inr (.inl (heldMem_sub hnew hq)))

/-- **An allocation**, seen at `plainRt`. -/
theorem Allocated.plain {align : BitVec 64 → Prop} (h : Allocated rt S r r' m m' p n align Host.refuses) (hr : RtPre rt S r m)
    (hs : Sh.At r m.dmem H) (hst : ∀ q, HeldMem r H q → ¬ scratchRet m S q) :
    Allocated (plainRt rt Sh) S (plainView r H) (plainView r' H) m m' p n align Host.refuses := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h2 with ⟨e, hl⟩ | ⟨a, ⟨hm, hnw, hb⟩, b, hl⟩
  · exact ⟨plain_post hs h1 hst (fun b hb _ ↦ hl.1 ▸ hb) fun b hb ↦ .inl (hl.1 ▸ hb),
      .inl ⟨e, by simp only [view, hl.1], hl.2⟩, h3⟩
  -- a byte that the allocator had is not held
  have hoff : ∀ i < n, ¬ HeldMem r H (p + BitVec.ofNat 64 i) := fun i hi hx ↦ by
    obtain ⟨o1, o2, -⟩ := heldMem_off hs hr.2.2.1 hr.2.2.2.2.1.2.1 hx
    rcases (hb i hi).1 with h | h | h
    · exact o2 h
    · exact isNone_absurd o1 h
    · exact h
  have hnm : ¬ Meets H (p, n) := fun ⟨q, hq, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact hoff i hi (.inl hq)
  have hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b := fun b hb' ↦ by
    rcases List.mem_cons.mp (hl ▸ hb') with rfl | h
    · exact .inr hnm
    · exact .inl h
  refine ⟨plain_post hs h1 hst (fun b hb _ ↦ hl ▸ List.mem_cons_of_mem _ hb) hnew, .inr ⟨a, ⟨hm, hnw, fun i hi ↦ ?_⟩, b, ?_⟩,
    h3⟩
  · obtain ⟨c1, c2, c3⟩ := hb i hi
    exact ⟨c1.imp_left .inl, fun hx ↦ hx.elim c2 fun hx ↦ hoff i hi (heldMem_sub hnew (hx.resolve_right id)), c3⟩
  · simp only [view, hl, List.filter_cons, hnm, not_false_eq_true, decide_true, ↓reduceIte]

end

section
variable [Host] {rt : Runtime} {S : Nat}

theorem MallocSpec.plain (h : MallocSpec rt S) (Sh : Shared) : MallocSpec (plainRt rt Sh) S := fun σ m ⟨hp, h1, h2⟩ ↦ by
  obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hp
  exact (h r m ⟨hr, h1, h2⟩).mono fun _ ⟨a, b, ⟨r', hA⟩, c⟩ ↦
    ⟨a, b, ⟨plainView r' H, hA.plain hr hs fun q hq ↦ hst q (.inl hq)⟩, c⟩

theorem CallocSpec.plain (h : CallocSpec rt S) (Sh : Shared) : CallocSpec (plainRt rt Sh) S := fun σ m ⟨hp, h1, h2⟩ ↦ by
  obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hp
  exact (h r m ⟨hr, h1, h2⟩).mono fun _ ⟨a, b, ⟨r', hA, hz⟩, c⟩ ↦
    ⟨a, b, ⟨plainView r' H, hA.plain hr hs fun q hq ↦ hst q (.inl hq), hz⟩, c⟩

theorem TlsGetAddrSpec.plain {tb : BitVec 64} (h : TlsGetAddrSpec rt S tb) (Sh : Shared) :
    TlsGetAddrSpec (plainRt rt Sh) S tb := fun σ m ⟨hp, h1⟩ ↦ by
  obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hp
  exact (h r m ⟨hr, h1⟩).mono fun _ ⟨a, b, ⟨r', hA, hl, e, hh⟩, c⟩ ↦ ⟨a, b, ⟨plainView r' H,
    plain_post hs hA (fun q hq ↦ hst q (.inl hq)) (fun b hb _ ↦ hl ▸ hb) fun b hb ↦ .inl (hl ▸ hb),
    by simp only [view, hl], e, hh⟩, c⟩

end

end

#guard_axioms MallocSpec.plain
#guard_axioms CallocSpec.plain
#guard_axioms TlsGetAddrSpec.plain

end ProverAsm.Runtime
