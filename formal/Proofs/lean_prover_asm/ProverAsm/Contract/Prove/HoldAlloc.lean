module

public import ProverAsm.Contract.Prove.Hold
import ProverAsm.Heavy

/-!
# The library's contracts for the runtime that holds the image's bytes

Each contract of the C library and the loader that names the runtime's state holds for `Runtime.hold F d₀` if it holds
for `rt`: `malloc`, `calloc`, `realloc`, `posix_memalign`, `free`, `__tls_get_addr`, `__cxa_thread_atexit_impl`. The
allocator hands out only memory that was the runtime's or unmapped, or the block that the caller gives, and a held byte
is none of these. The contracts of `memcpy`, `memmove`, `memset` and `bcmp` do not name the runtime.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S : Nat} {σ σ' : RtState}
  {m m' : MachineData} {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat}

/-- A block that a call hands out holds no byte of `F`. -/
theorem Handed.off (h : Handed S σ σ' G m m' p n) (hF : HeldAt F d₀ S σ m) (hG : ∀ q, F q → ¬ G q) :
    ∀ i < n, ¬ F (p + BitVec.ofNat 64 i) := fun i hi hf ↦ by
  rcases (h.2.2 i hi).1 with hx | hx | hx
  · exact hF.own _ hf hx
  · exact hF.not_new hf (.inr hx)
  · exact hG _ hf hx

theorem Handed.hold (h : Handed S σ σ' G m m' p n) (hF : HeldAt F d₀ S σ m) (hG : ∀ q, F q → ¬ G q) :
    Handed S (σ.hold F) (σ'.hold F) G m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_left .inl,
    fun ho ↦ ho.elim (h.2.2 i hi).2.1 (h.off hF hG i hi), (h.2.2 i hi).2.2⟩⟩

theorem live_cons (hF : HeldAt F d₀ S σ m) (hp : ∀ i < n, ¬ F (p + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ σ'.live, b = (p, n) ∨ b ∈ σ.live) : ∀ b ∈ σ'.live, ∀ i < b.2, ¬ F (b.1 + BitVec.ofNat 64 i) :=
  fun b hb ↦ by
    rcases hl b hb with rfl | hb
    · exact hp
    · exact hF.live b hb

theorem Allocated.hold {align : BitVec 64 → Prop} (h : Allocated rt S σ σ' m m' p n align) (hF : HeldAt F d₀ S σ m) :
    Allocated (rt.hold F d₀) S (σ.hold F) (σ'.hold F) m m' p n align := by
  obtain ⟨h1, h2, h3⟩ := h
  have hG : ∀ q, F q → ¬ (fun _ : BitVec 64 ↦ False) q := fun _ _ h ↦ h
  refine ⟨RtPostRel.hold h1 hF hG ?_, ?_, h3⟩
  · rcases h2 with ⟨-, hl⟩ | ⟨-, hh, -, hl⟩
    · exact fun b hb ↦ hF.live b (hl ▸ hb)
    · exact live_cons hF (hh.off hF hG) fun b hb ↦ List.mem_cons.mp (hl ▸ hb)
  · exact h2.imp id fun ⟨a, hh, b, hl⟩ ↦ ⟨a, hh.hold hF hG, b, hl⟩

/-- A block that is live holds no byte of `F`. -/
theorem HeldAt.block (hF : HeldAt F d₀ S σ m) (hb : (p, n) ∈ σ.live) : ∀ q, F q → ¬ InRange p n q :=
  fun _ hq ↦ hF.not_live hb hq

end

section
variable [Host] {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S : Nat}

theorem MallocSpec.hold (h : MallocSpec rt S) : MallocSpec (rt.hold F d₀) S := fun σ m ⟨hp, h1, h2⟩ ↦ by
  obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
  exact (h r m ⟨hr, h1, h2⟩).mono fun _ ⟨a, b, ⟨σ', hA⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold F, hA.hold hF⟩, c⟩

theorem CallocSpec.hold (h : CallocSpec rt S) : CallocSpec (rt.hold F d₀) S := fun σ m ⟨hp, h1, h2⟩ ↦ by
  obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
  exact (h r m ⟨hr, h1, h2⟩).mono fun _ ⟨a, b, ⟨σ', hA, hz⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold F, hA.hold hF, hz⟩, c⟩

theorem ReallocSpec.hold (h : ReallocSpec rt S) : ReallocSpec (rt.hold F d₀) S :=
  fun σ n0 m ⟨hp, hb, h1, h2, h3, h4, h5⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    have hG := hF.block hb
    refine (h r n0 m ⟨hr, hb, h1, h2, h3, h4, h5⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦
      ⟨a, b, ⟨σ'.hold F, ?_, hh⟩, c⟩
    rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hH, e1, e2, hl⟩
    · exact .inl ⟨e, RtPostRel.hold hA hF (fun _ _ h ↦ h) fun b hb ↦ hF.live b (hl ▸ hb), hl⟩
    · exact .inr ⟨e, RtPostRel.hold hA hF hG (live_cons hF (hH.off hF hG) fun b hb ↦
        (List.mem_cons.mp (hl ▸ hb)).imp_right List.mem_of_mem_erase), hH.hold hF hG, e1, e2, hl⟩

theorem PosixMemalignSpec.hold (h : PosixMemalignSpec rt S) : PosixMemalignSpec (rt.hold F d₀) S :=
  fun σ m ⟨⟨hp, h1, h2, h3, h4, h5, h6⟩, h7⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    have hG : ∀ q, F q → ¬ InRange (reg m .rdi) 8 q := fun q hq hin ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact (h4 i hi).1 (.inr hq)
    have h0 : ∀ q, F q → ¬ (fun _ : BitVec 64 ↦ False) q := fun _ _ h ↦ h
    refine (h r m ⟨⟨hr, h1, h2, h3, fun i hi ↦ ⟨fun ho ↦ (h4 i hi).1 (.inl ho), (h4 i hi).2⟩, h5, h6⟩, h7⟩).mono
      fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold F, ?_, hh⟩, c⟩
    rcases hA with ⟨e, q, hA, hn, hw, hH, e1, hl⟩ | ⟨e, hA, hl⟩
    · exact .inl ⟨e, q, RtPostRel.hold hA hF hG (live_cons hF (hH.off hF h0) fun b hb ↦ List.mem_cons.mp (hl ▸ hb)),
        fun p hp ↦ hp.elim (fun hp ↦ (hn p hp).imp_left .inl) fun hp ↦ .inl (.inr hp), hw, hH.hold hF h0, e1, hl⟩
    · exact .inr ⟨e, RtPostRel.hold hA hF h0 fun b hb ↦ hF.live b (hl ▸ hb), hl⟩

theorem FreeSpec.hold (h : FreeSpec rt S) : FreeSpec (rt.hold F d₀) S := fun σ n m ⟨⟨hp, hb⟩, h1⟩ ↦ by
  obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
  refine (h r n m ⟨⟨hr, hb⟩, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨σ'.hold F, ?_, hh⟩, c⟩
  rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hl⟩
  · exact .inl ⟨e, RtPostRel.hold hA hF (fun _ _ h ↦ h) fun b hb ↦ hF.live b (hl ▸ hb), hl⟩
  · exact .inr ⟨e, RtPostRel.hold hA hF (hF.block (hb.resolve_left e).1) fun b hb ↦
      hF.live b (List.mem_of_mem_erase (hl ▸ hb)), hl⟩

theorem TlsGetAddrSpec.hold {tb : BitVec 64} (h : TlsGetAddrSpec rt S tb) : TlsGetAddrSpec (rt.hold F d₀) S tb :=
  fun σ m ⟨hp, h1⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    exact (h r m ⟨hr, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hl, e⟩, c⟩ ↦ ⟨a, b,
      ⟨σ'.hold F, RtPostRel.hold hA hF (fun _ _ h ↦ h) fun b hb ↦ hF.live b (hl ▸ hb), hl, e⟩, c⟩

theorem CxaThreadAtexitSpec.hold (h : CxaThreadAtexitSpec rt S) : CxaThreadAtexitSpec (rt.hold F d₀) S :=
  fun σ m ⟨hp, h1⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    exact (h r m ⟨hr, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hl, e⟩, c⟩ ↦ ⟨a, b,
      ⟨σ'.hold F, RtPostRel.hold hA hF (fun _ _ h ↦ h) fun b hb ↦ hF.live b (hl ▸ hb), hl, e⟩, c⟩

end

end

#guard_axioms MallocSpec.hold
#guard_axioms CallocSpec.hold
#guard_axioms ReallocSpec.hold
#guard_axioms PosixMemalignSpec.hold
#guard_axioms FreeSpec.hold
#guard_axioms TlsGetAddrSpec.hold
#guard_axioms CxaThreadAtexitSpec.hold

end ProverAsm.Runtime
