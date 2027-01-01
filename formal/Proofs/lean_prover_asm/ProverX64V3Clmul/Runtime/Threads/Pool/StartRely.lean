import ProverX64V3Clmul.Runtime.Threads.Start.Lift

/-!
# A rely for a worker's start (threads, step 2: `OffHyp.start` from `StartSafe`)

`StartSafe` takes a rely `R` that meets `StartHyp` (`Start/Statement.lean`). `StartR K tp` is one: the other threads
keep the bytes `K`; std's `DTORS` key stays as it is unless it was `0` (another thread's `lazy_init` sets it only from
`0`); `DTORS` and the handle's count at `tp` stay mapped. `startR_hyp`: it meets `StartHyp` for any `W`, given that the
library's states own none of `K`, `DTORS` and the count. `wr` needs `DtorsWhole X`: a write to part of the key could
make a zero key nonzero on one side only.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start

section
variable [Kraken.Labels]

/-- std's `DTORS` key's 8 bytes. -/
abbrev DtorsB (q : BitVec 64) : Prop := InRange (addrOf dtorsKeyLabel) 8 q

/-- **The rely of a worker's start**: from `d` to `d'` the bytes `K` are kept, `DTORS` is kept unless it was `0`, and
`DTORS` and the count's 8 bytes at `tp` stay mapped. -/
def StartR (K : BitVec 64 → Prop) (tp : BitVec 64) (d d' : DataMem) : Prop :=
  (∀ q, K q → d'.get? q = d.get? q) ∧
    ((∀ q, DtorsB q → d'.get? q = d.get? q) ∨ WordAt d (addrOf dtorsKeyLabel) 8 0) ∧
    ∀ q, DtorsB q ∨ InRange tp 8 q → (d.get? q).isSome → (d'.get? q).isSome

/-- Memories that agree on `DTORS` agree on whether it is `0`. -/
theorem dtors_zero_of {d d' : DataMem} (h : ∀ q, DtorsB q → d'.get? q = d.get? q)
    (hz : WordAt d (addrOf dtorsKeyLabel) 8 0) : WordAt d' (addrOf dtorsKeyLabel) 8 0 :=
  hz.of_agree fun _ hi ↦ h _ (LibcWitness.inRange_ofNat hi (by decide))

variable {G : Type} {Call : LibCalls G} {Lg : G → Prop} {K W : BitVec 64 → Prop} {tp : BitVec 64}

theorem startR_trans {a b c : DataMem} (h₁ : StartR K tp a b) (h₂ : StartR K tp b c) : StartR K tp a c := by
  obtain ⟨k₁, d₁, m₁⟩ := h₁
  obtain ⟨k₂, d₂, m₂⟩ := h₂
  refine ⟨fun q hq ↦ (k₂ q hq).trans (k₁ q hq), ?_, fun q hq ha ↦ m₂ q hq (m₁ q hq ha)⟩
  rcases d₁ with s₁ | z₁
  · rcases d₂ with s₂ | z₂
    · exact .inl fun q hq ↦ (s₂ q hq).trans (s₁ q hq)
    · exact .inr (dtors_zero_of (fun q hq ↦ (s₁ q hq).symm) z₂)
  · exact .inr z₁

/-- **`StartR` meets `StartHyp`**, for any `W`, the library's states owning none of `K`, `DTORS` and the count. -/
theorem startR_hyp (hown : ∀ g, Lg g → ∀ q, K q ∨ DtorsB q ∨ InRange tp 8 q → ¬ Call.own g q) :
    StartHyp Call Lg (StartR K tp) tp K W where
  refl _ := ⟨fun _ _ ↦ rfl, .inl fun _ _ ↦ rfl, fun _ _ h ↦ h⟩
  trans _ _ _ := startR_trans
  keep _ _ h := h.1
  dtors _ _ h hn hz := h.2.1.elim (fun hs ↦ hn (dtors_zero_of (fun q hq ↦ (hs q hq).symm) hz)) hn
  wr X _ hD d₁ d₂ e₁ e₂ hR h₁ h₂ hX := by
    obtain ⟨hk, hd, hm⟩ := hR
    -- a byte outside `X` is `d`'s on both sides, one in it is the same on both sides
    have out : ∀ q, ¬ X q → d₂.get? q = d₁.get? q → e₂.get? q = e₁.get? q := fun q hq he ↦ by
      rw [h₂ q hq, h₁ q hq, he]
    refine ⟨fun q hq ↦ ?_, ?_, fun q hq ha ↦ ?_⟩
    · by_cases hx : X q
      · exact hX q hx
      · exact out q hx (hk q hq)
    · rcases hD with hall | hnone
      · exact .inl fun q hq ↦ hX q (hall q hq)
      · rcases hd with hs | hz
        · exact .inl fun q hq ↦ out q (hnone q hq) (hs q hq)
        · exact .inr (dtors_zero_of (fun q hq ↦ h₁ q (hnone q hq)) hz)
    · by_cases hx : X q
      · rw [hX q hx]; exact ha
      · rw [h₂ q hx]; rw [h₁ q hx] at ha; exact hm q hq ha
  lib g _ _ _ hg hR h3 := by
    obtain ⟨hk, hd, hm⟩ := hR
    have e : ∀ q, K q ∨ DtorsB q ∨ InRange tp 8 q → _ := fun q hq ↦ h3 q (hown g hg q hq)
    refine ⟨fun q hq ↦ (e q (.inl hq)).trans (hk q hq), hd.imp (fun hs q hq ↦ (e q (.inr (.inl hq))).trans (hs q hq)) id,
      fun q hq ha ↦ ?_⟩
    rw [e q (hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h))]
    exact hm q hq ha
  mapped _ _ h := h.2.2

end

end ProverAsm.Threads.Pool
