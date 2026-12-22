module

public import ProverX64V3Clmul.Hints.Insert.GrowCall

/-!
# `Index::insert`'s growth: the last slots and `calloc` (x86-64)

The remainder loop's last step (`w14.S1`) zeroes the last two slots, writes the slots' header
(`2 n`, the new block, `2 n`) and calls `calloc(2 n, 1)` for the tags.

- `lim_win`: a growth walk's write, in the frame's first `80` bytes, the `Index` or the window.
- `cal_walk`: the facts after the walk.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat}

/-- **A growth walk's write**, as numbers: in the frame's first `80` bytes, the `Index` or the
window (region `5`, its first `w` bytes). -/
theorem lim_win {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hrs : c.rs.take 5 = base5)
    (hB : B5 m0 g) {w : Nat} {lim : List (Nat × Nat × Nat)} (hl : limOk w lim = true)
    {q : BitVec 64} (hq : InLim (c.envAt k g d) lim q) :
    ((rspOf m0 - 80#64).toNat ≤ q.toNat ∧ q.toNat < (rspOf m0 - 80#64).toNat + 80) ∨
      ((aOf m0).toNat ≤ q.toNat ∧ ∃ pr ∈ lim, pr.1 = 1 ∧ q.toNat < (aOf m0).toNat + pr.2.2) ∨
      ∃ b n, (c.envAt k g d).regions[5]? = some (b, n) ∧ b.toNat ≤ q.toNat ∧
        q.toNat < b.toNat + w := by
  obtain ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ := hq
  have hpc := List.all_eq_true.mp hl pr hpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
  rcases hpc with (⟨h0, hh⟩ | ⟨h0, hh⟩) | ⟨h0, hh⟩
  · rw [h0] at hb
    rcases base5_regions hrs hB (by decide) hb with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨by omega, by omega⟩
    · omega
    · omega
  · rw [h0] at hb
    rcases base5_regions hrs hB (by decide) hb with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · omega
    · exact .inr (.inl ⟨by omega, pr, hpr, h0, by omega⟩)
    · omega
  · rw [h0] at hb
    exact .inr (.inr ⟨b, sz, hb, by omega, by omega⟩)

/-- **After the remainder loop's last step**: the new block tracked and all zero, the slots' header
new, the tags' header old. -/
theorem cal_walk {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 80 (OG S σ m0 hc t) (HG S σ m0 hc t) l14C (P14 rt S σ hc t m0) g st)
    (h1 : (g 40).toNat = 1) (hm : Match (l14C.envAt k g st.data) w14.S1 st1.data) :
    GC rt S σ hc t m0 (LS σ [] [nblk g t]) (nblk g t :: hc.blocks t.slots.size) st1.data ∧
      (∀ i < 2 * t.slots.size, SlotAt st1.data.dmem (g 29 + BitVec.ofNat 64 (16 * i)) (0, 0)) ∧
      VecHdrAt st1.data.dmem (aOf m0) ⟨BitVec.ofNat 64 (2 * t.slots.size), g 29⟩
        (2 * t.slots.size) ∧
      VecHdrAt st1.data.dmem (aOf m0 + 24#64) ⟨BitVec.ofNat 64 t.slots.size, hc.tags⟩
        t.slots.size := by
  obtain ⟨j, z, h31, -, heq⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have G := z.gc.geo
  have hN := two_le_size z.gc.pre.2.2.2.1
  have hj : j = 2 * t.slots.size - 2 := by omega
  obtain ⟨hnw, hiA, hoA⟩ := nblk_apart z.gc
  have hIB : indexBytes = 56 := rfl
  unfold Apart at hiA
  have hb5 : (l14C.envAt k g st.data).regions[5]? =
      some (g 29 + BitVec.ofNat 64 (16 * j), 32) := by rw [← h31]; rfl
  have hb1 : (l14C.envAt k g st.data).regions[1]? = some (aOf m0, 56) := by
    rw [← hB.a]; rfl
  have hv : (l14C.envAt k g st.data).vars 21 = BitVec.ofNat 64 t.slots.size := z.n
  have hso := hm.sameOutside_within hA.wf w14_S1_writes
  have hlim : ∀ q, InLim (l14C.envAt k g st.data) limCal q →
      ((rspOf m0 - 80#64).toNat ≤ q.toNat ∧ q.toNat < (rspOf m0 - 80#64).toNat + 80) ∨
        ((aOf m0).toNat ≤ q.toNat ∧ q.toNat < (aOf m0).toNat + 24) ∨
        ((g 29).toNat + 16 * j ≤ q.toNat ∧ q.toNat < (g 29).toNat + 16 * j + 32) := fun q hq ↦ by
    rcases lim_win (w := 32) rfl hB (by decide) hq with h | h | ⟨b, n, hb, h2, h3⟩
    · exact .inl h
    · obtain ⟨h0, pr, hpr, h1, h2⟩ := h
      have : pr.2.2 = 24 := by
        simp only [limCal, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl <;> simp_all
      exact .inr (.inl ⟨h0, by omega⟩)
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [toNat_off (by omega)] at h2 h3
      exact .inr (.inr ⟨h2, h3⟩)
  -- The frame is apart from the new block and the `Index`'s last `32` bytes.
  have hIF : insertFrame = 80 := rfl
  have hs := z.gc.pre.1.1.1
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  have hsN : Apart (stackRegion m0 (S + insertFrame)).1 (stackRegion m0 (S + insertFrame)).2
      (g 29) (32 * t.slots.size) :=
    (List.pairwise_cons.mp z.gc.apart.2).1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold Apart stackRegion at hsN
  rw [hst] at hsN
  have := G.r8; have := G.a; have := G.a_st
  refine ⟨GC.walk hA z.gc rfl hB (w := 32) (fun b n hb q hq ↦ ?_) hm w14_S1_writes (by decide),
    fun i hi ↦ ?_, ?_, ?_⟩
  · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨inRegions_of_win (List.mem_cons_self ..) hnw (by omega) hq, fun hq' ↦ ?_⟩
    rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at hq
    rw [Runtime.inRange_iff (by have := G.sl; omega)] at hq'
    have hsl := hoA _ (List.mem_cons_self ..)
    unfold Apart at hsl
    dsimp only at hsl
    omega
  · by_cases hij : i < j
    · refine SlotAt.of_agree (z.zero i hij) fun jj hjj ↦ hso _ fun hx ↦ ?_
      have hq : (g 29 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 jj).toNat =
          (g 29).toNat + 16 * i + jj := by
        rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
      rcases hlim _ hx with h | h | h <;> rw [hq] at h <;> omega
    · obtain ⟨hk8, hx4⟩ := zw_spec w14_S1_zero (s := i - j) (by omega)
      have := zslot hm hb5 (by omega) hk8 hx4
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 16 * (i - j) = 16 * i by omega]
        at this
  · obtain ⟨w0, w8, w16⟩ := w14_S1_hdr
    have e2 : ((n2S.eval (l14C.envAt k g st.data)).toNat % 256 ^ 8) = 2 * t.slots.size := by
      rw [ev_n2 hv, BitVec.toNat_ofNat]; omega
    have e29 : ((Sym.var 29).eval (l14C.envAt k g st.data)).toNat % 256 ^ 8 = (g 29).toNat := by
      show (g 29).toNat % 256 ^ 8 = _
      exact Nat.mod_eq_of_lt (g 29).isLt
    have a0 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 0) (n := 8) (by decide) w0)
    have a8 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 8) (n := 8) (by decide) w8)
    have a16 := wordAt_of_bytes (hm.bytesAt_write hb1 (o := 16) (n := 8) (by decide) w16)
    rw [e2, show aOf m0 + BitVec.ofNat 64 0 = aOf m0 from BitVec.add_zero _] at a0
    rw [e29] at a8
    rw [e2] at a16
    refine ⟨?_, a8, a16, ?_⟩
    · show WordAt _ _ 8 (BitVec.ofNat 64 (2 * t.slots.size)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact a0
    · show 2 * t.slots.size ≤ (BitVec.ofNat 64 (2 * t.slots.size)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨a0, a8, a16, hle⟩ := z.idx.2.1
    have hag : ∀ o, o < 24 → ∀ i, i < 8 → o + i < 32 →
        st1.data.dmem.get? (aOf m0 + 24#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
          st.data.dmem.get? (aOf m0 + 24#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o ho i hi hoi ↦ hso _ fun hx ↦ by
        have hq : (aOf m0 + 24#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
            (aOf m0).toNat + 24 + o + i := by
          have := (aOf m0).isLt
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rcases hlim _ hx with h | h | h <;> rw [hq] at h <;> omega
    refine ⟨a0.of_agree fun i hi ↦ ?_, a8.of_agree fun i hi ↦ ?_, a16.of_agree fun i hi ↦ ?_, hle⟩
    · have := hag 0 (by decide) i hi (by omega)
      rwa [show aOf m0 + 24#64 + BitVec.ofNat 64 0 = aOf m0 + 24#64 from BitVec.add_zero _] at this
    · exact hag 8 (by decide) i hi (by omega)
    · exact hag 16 (by decide) i hi (by omega)

end

end ProverX64V3Clmul.Hints.Insert
