module

public import ProverAsm.Runtime.X64.TlsWeak
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.SharedAlloc
public import ProverAsm.Contract.Prove.HoldAlloc

/-!
# The weaker contract of `__tls_get_addr` in another runtime

`TlsGetAddrSpec.up`, `.plain` and `.hold` carry the contract to more stack, to a runtime with shared blocks and to one
that holds blocks back. The same maps carry `TlsGetAddrWeak`: each acts on the memory that the contract gives, and the
return address's slot stays apart.
-/

namespace ProverAsm.Runtime.TlsPair

open ProverAsm.Runtime NativeRustcX64

public section
variable [Host] {rt : Runtime} {S S' : Nat} {tb : BitVec 64}

theorem TlsGetAddrWeak.up (h : TlsGetAddrWeak rt S tb) (hle : S ≤ S') : TlsGetAddrWeak rt S' tb := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ ↦ ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨d, ⟨⟨σ', p, l, x⟩, c⟩, h1, h2⟩ ↦ ⟨d, ⟨⟨σ', RtPost.up hm.1.1 hle p, l, x⟩, c⟩, h1, h2⟩

theorem TlsGetAddrWeak.plain (h : TlsGetAddrWeak rt S tb) (Sh : Shared) : TlsGetAddrWeak (plainRt rt Sh) S tb :=
  fun σ m ⟨hp, h1⟩ ↦ by
    obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hp
    exact (h r m ⟨hr, h1⟩).mono fun _ ⟨a, b, d, ⟨⟨r', hA, hl, e, hh⟩, c⟩, h2, h3⟩ ↦ ⟨a, b, d, ⟨⟨plainView r' H,
      plain_post hs hA (fun q hq ↦ hst q (.inl hq)) (fun b hb _ ↦ hl ▸ hb) fun b hb ↦ .inl (hl ▸ hb),
      by simp only [view, hl], e, hh⟩, c⟩, h2, h3⟩

theorem TlsGetAddrWeak.hold {H : HoldSet} (h : TlsGetAddrWeak rt S tb) : TlsGetAddrWeak (rt.hold H) S tb :=
  fun σ m ⟨hp, h1⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    exact (h r m ⟨hr, h1⟩).mono fun _ ⟨a, b, d, ⟨⟨σ', hA, hl, e, hh⟩, c⟩, h2, h3⟩ ↦ ⟨a, b, d,
      ⟨⟨σ'.hold H, RtPostRel.hold hA hF (fun _ _ h ↦ h) (hF.end_same hh hl), hold_live_eq hl, e, hh⟩, c⟩, h2, h3⟩

end

end ProverAsm.Runtime.TlsPair
