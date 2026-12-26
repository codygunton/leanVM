module

public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Runtime.X64.Fmt.Grow

/-!
# `alloc`'s `finish_grow` for bytes, in the spawn loop's form

`ProverAsm/Runtime/X64/Fmt/Grow.lean` proves the function (`grow_spec`); this is its contract as an `Eff`.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.X64
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

public section

/-- **`finish_grow` meets the spawn loop's contract**, `S0` bytes of stack left to the allocator. -/
theorem grow_bytes_spec [Host] {rt : Runtime} {S S0 k : Nat} {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0)
    (hS : S0 + 48 ≤ S) : GrowBytesSpecR tr rt S := by
  rintro σ m ⟨⟨⟨h1, h2, -⟩, ⟨R, hR⟩, h3⟩, h4, h5, h6, h7⟩
  -- The buffer, its bytes read from memory.
  generalize hc : (reg m .rsi).toNat = cap at h3 h5 h6 hR ⊢
  generalize hq : reg m .rdx = p at h3 h5 hR ⊢
  have hlive : cap ≠ 0 → (p, cap) ∈ σ.live := fun h0 ↦ hR.mem_iff.mpr (List.mem_append_left _ (by
    rw [bufBlk, ite_eq_right h0]
    exact List.mem_singleton_self _))
  have hmap : Mapped m.dmem p cap := fun i hi ↦ (h1.2.2.1.2.2 _ (hlive (by omega))).1 i hi
  let b : Fmt.SBuf := ⟨cap, p, bytesOf m.dmem p cap⟩
  have hlen : b.text.length = cap := by simp [b, bytesOf]
  have hbytes : BytesAt m.dmem p b.text := fun i hi ↦ by
    rw [hlen] at hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    simp only [b, bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]
  have hin : ∀ q, InRange p cap q → InBlks (bufBlk p cap) q := fun q hq ↦ by
    have h0 : cap ≠ 0 := fun h0 ↦ by rw [h0] at hq; exact absurd hq (Nat.not_lt_zero _)
    rw [bufBlk, ite_eq_right h0]
    exact inBlks_single.mpr hq
  have hout : ∀ q, InBlks (bufBlk p cap) q → InRange p cap q := fun q hq ↦ by
    by_cases h0 : cap = 0
    · rw [bufBlk, ite_eq_left h0] at hq
      exact absurd hq not_inBlks_nil
    · rw [bufBlk, ite_eq_right h0] at hq
      exact inBlks_single.mp hq
  have hpre : Fmt.Grow.GrowPre rt S σ (if cap = 0 then σ.live else σ.live.erase (p, cap)) b m :=
    { df := h2, rt := h1, cap := hc, ptr := hq, le := Nat.le_of_eq hlen, bytes := hbytes
      live := by
        by_cases h0 : cap = 0
        · exact .inl ⟨h0, ite_eq_left h0⟩
        · exact .inr ⟨h0, hlive h0, ite_eq_right h0⟩
      off := fun q hq ↦ h3 q (hin q hq)
      pos := h7, len := by rw [hlen]; exact h6, nw := h4.1.2.1, got := h4.2
      out := fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_off hq
        exact ⟨h4.1.1 i hi, (h4.1.2.2 i hi).1, (h4.1.2.2 i hi).2, fun h ↦ h5 i hi (hin _ h)⟩ }
  refine (Fmt.Grow.grow_spec hp hmal hre hS m hpre).monoR fun st h ↦ h.imp (fun ⟨h9, h10, h11⟩ ↦ ⟨h9, h10, ?_⟩) id
  rcases h11.res with h12 | ⟨h12, h13, -, σ', q, h14, h15, ⟨h16, h17⟩, h18, h19, h20⟩
  · exact .inl ⟨h12, h11.saved, h11.df⟩
  refine .inr ⟨h12, σ', q, h14, ?_, fun i hi ↦ ?_⟩
  · rw [hc, hq]
    have hz : ∀ r, (σ.own r ∨ NativeRustcX64.Sym.Cfg.Unm m r ∨ b.In r) → Zone σ (bufBlk p cap) m r := fun r h ↦
      h.imp id fun h ↦ h.imp id (hin r)
    refine ⟨⟨h11.saved, h16.1.1, h16.1.2.1, fun r hr ↦ h11.same r fun h' ↦ hr ?_, fun r hr ↦ ?_, h16.1.2.2, h16.2⟩,
      fun r hr ↦ hz r (h17 r hr), fun R' hR' ↦ ⟨[], ?_⟩, fun x hx r hr ↦ ?_, h13, h11.df,
      fun x hx ↦ ?_⟩
    · exact h'.imp id fun h' ↦ h'.imp id fun h' ↦ h'.imp (fun h' ↦ h'.imp id (hin r)) id
    · exact (hz r (h17 r hr)).imp id fun h ↦ h.imp id .inr
    · rw [h19]
      refine List.Perm.cons _ ?_
      by_cases h0 : cap = 0
      · rw [ite_eq_left h0]
        rwa [bufBlk, ite_eq_left h0] at hR'
      · rw [ite_eq_right h0]
        rw [bufBlk, ite_eq_right h0] at hR'
        have := hR'.erase (p, cap)
        rwa [List.singleton_append, List.erase_cons_head] at this
    · rw [List.mem_singleton] at hx
      subst hx
      exact hz r (h20 r hr)
    · rw [h19] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr fun r hr ↦ hz r (h20 r hr)
      · refine .inl ?_
        by_cases h0 : cap = 0
        · rwa [ite_eq_left h0] at hx
        · rw [ite_eq_right h0] at hx
          exact List.mem_of_mem_erase hx
  · rw [hc] at hi
    rw [hq]
    have h21 := h18 i (by rw [hlen]; exact hi)
    rw [h21, hbytes i (by rw [hlen]; exact hi)]

end

end ProverAsm.Runtime.Spawn
