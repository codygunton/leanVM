module

public import ProverX64V3Clmul.Hints.Extend.Loop

/-!
# `GPow::extend`: the stride stored, at `insert`'s call

`atIns_of`: after `b5`'s stores (the return address, the length `L + i + 1`, the product at
`strides[L + i]`), from a state where the run kept the table `ext i`: `AtIns`, the stride stored.
Both paths to `b5` (with room, and after `grow_one`) end here.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverAsm.FieldE

public section

/-- A word stored by the walk: the newest write covering its bytes. -/
theorem wordAt_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz)
    {v : Sym} (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  wordAt_of_kword (hm.bytesAt_write hb hle hw)

theorem kOf_lane' (w : BitVec 64) : (kOf w).lane.toNat = w.toNat := rfl

variable [Kraken.Labels] {c : Call}

/-- **The stride stored**, at `insert`'s call. -/
theorem atIns_of (C : Ctx c) (hU : c.U < 2 ^ 24) {i : Nat} {σ : RtState} {h : GPowHdr}
    {d0 : MachineData} (cr : Carry c σ h (c.ext i) d0) (hroom : c.len0 + i < h.cap.toNat)
    (hmore : c.len0 + i ≤ c.U) (hc0 : Consts c d0.dmem)
    {env : Env} (hwf : env.WF) (hm0 : env.mem0 = d0.dmem)
    (hb0 : env.regions[0]? = some (stackBelow c.m0 extendFrame, 120))
    (hb1 : env.regions[1]? = some (c.a, gpowBytes))
    {r : Nat} (hbr : env.regions[r]? = some (eltAt h (c.len0 + i), 8)) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {S : SState} {d : MachineData} (hm : Match env S d) {lenS prod : Sym}
    (hmem : S.mem = [⟨0, 0, 8, .retAddr⟩, ⟨1, 16, 8, lenS⟩, ⟨r, 0, 8, prod⟩])
    (hlen : lenS.eval env = BitVec.ofNat 64 (c.len0 + i + 1)) {x : BitVec 64}
    (hx : kOf x = (c.ext i).strides[c.len0 - 1 + i]!) (hprod : prod.eval env = mul64 x stepV)
    (hrsp : rspOf d = stackBelow c.m0 extendFrame) (hregs : LoopRegs c i d)
    (hrdi : reg d .rdi = c.a + BitVec.ofNat 64 coarseOff) (hrsi : reg d .rsi = prod.eval env)
    (hrdx : ((reg d .rdx).setWidth 32).toNat = 64 * (c.len0 + i)) (hdf : d.df = false) :
    AtIns c i σ h d := by
  have hLi : c.len0 + i < 2 ^ 24 := by omega
  have hl0 : c.len0 = c.t0.strides.size := rfl
  obtain ⟨hinv, hsz⟩ := ext_inv C.inv0 i (by omega)
  change (c.ext i).Inv at hinv
  change (c.ext i).strides.size = c.len0 + i at hsz
  obtain ⟨hp, -, -, hinv'⟩ := inv_push hinv (by omega)
  rw [hsz] at hp hinv'
  have hL := C.inv0.strides_pos
  -- The product is the stride.
  have hkw : kOf (prod.eval env) = strideK (c.len0 + i) := by
    rw [hprod, kOf_mul64, hx, kOf_step, show c.len0 - 1 + i = c.len0 + i - 1 by omega, hp]
  -- What the walk wrote, and the rest.
  have hdisj := cr.disj
  have hanw := C.a_noWrap
  have hbase := C.base_toNat
  have hbnw := hwf.noWrap 0 _ _ hb0
  have hrnw := hwf.noWrap r _ _ hbr
  have hsame : ∀ q, ¬ InRange (stackBelow c.m0 extendFrame) 8 q → ¬ InRange (c.a + 16#64) 8 q →
      ¬ InRange (eltAt h (c.len0 + i)) 8 q → d.dmem.get? q = d0.dmem.get? q := fun q n1 n2 n3 ↦ by
    rw [← hm0]
    refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hbw, h1, h2⟩ ↦ ?_
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only at hbw h1 h2
    · rw [hb0] at hbw; cases hbw
      exact n1 (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
    · rw [hb1] at hbw; cases hbw
      exact n2 (by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_iff hanw (by decide) (by decide)]
        omega)
    · rw [hbr] at hbw; cases hbw
      exact n3 (by rw [ProverX64V3Clmul.Runtime.inRange_iff hrnw]; omega)
  have hk : Kept d0.dmem d.dmem := hm0 ▸ hm.kept hwf
  -- The two words stored.
  have hwlen : WordAt d.dmem (c.a + 16#64) 8 (c.len0 + i + 1) := by
    have := wordAt_write hm hb1 (o := 16) (by decide) (v := lenS) fun j hj ↦ by
      rw [hmem]; simp only [findWrite]; split_ifs <;> first | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hwp : WordAt d.dmem (eltAt h (c.len0 + i)) 8 (strideK (c.len0 + i)).lane.toNat := by
    have := wordAt_write hm hbr (o := 0) (by decide) (v := prod) fun j hj ↦ by
      rw [hmem]; simp only [findWrite]; split_ifs <;> first | (exfalso; omega) | simp_all
    rw [BitVec.add_zero] at this
    rw [← hkw, kOf_lane']
    exact this
  -- The stack's bytes are none of the `GPow`'s or the strides'.
  have hsb := strides_mem h (c.ext i)
  have hsnw : NoWrap h.strides (8 * h.cap.toNat) := hdisj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsb))
  have hstk : ∀ q, InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q →
      ¬ InRange (c.a + 16#64) 8 q ∧ ¬ InRange (eltAt h (c.len0 + i)) 8 q := fun q hq ↦
    ⟨fun h2 ↦ not_inRange_of_apart C.stk_noWrap hanw C.stk_a hq (inRange_sub (o := 16) (by decide) h2),
      fun h3 ↦ not_inRange_of_apart C.stk_noWrap hsnw
        (List.rel_of_pairwise_cons hdisj.2 (List.mem_cons_of_mem _ hsb)) hq
        (inRange_sub (by omega) h3)⟩
  have hfr8 : ∀ q, InRange (stackBelow c.m0 extendFrame) 8 q →
      InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q := fun q hq ↦
    hin' C (inRange_mono hq (by decide))
  have hnf : ∀ q, (InRange c.a gpowBytes q ∨ InRegions (h.blocks (c.ext i)) q) →
      ¬ InRange (stackBelow c.m0 extendFrame) 8 q := fun q hq h1 ↦ by
    have hs := hfr8 q h1
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact not_inRange_of_apart C.stk_noWrap hanw C.stk_a hs hq
    · exact not_inRange_of_apart C.stk_noWrap (hdisj.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
        (List.rel_of_pairwise_cons hdisj.2 (List.mem_cons_of_mem _ hb)) hs hq
  have hda : Disjoint ((c.a, gpowBytes) :: h.blocks (c.ext i)) :=
    ⟨fun r hr' ↦ hdisj.1 r (List.mem_cons_of_mem _ hr'), (List.pairwise_cons.mp hdisj.2).2⟩
  have hgp := GPowAt.push (p := strideK (c.len0 + i)) cr.gp hda (by rw [hsz]; exact hroom)
    (fun q hq n2 n3 ↦ hsame q (hnf q hq) n2 (by rw [hsz] at n3; exact n3)) (by rw [hsz]; exact hwlen)
    (by rw [hsz]; exact hwp)
  refine ⟨hrsp, hrdi, ?_, ?_, hregs, hdf, hmore, ?_, cr.write C (W := fun q ↦
      InRange (c.a + 16#64) 8 q ∨ InRange (eltAt h (c.len0 + i)) 8 q) hk ?_ ?_ hgp hinv' rfl⟩
  · show kOf (reg d .rsi) = _
    rw [hrsi, hkw]
  · show ((reg d .rdx).setWidth 32).toNat = _
    rw [hrdx, stride_eq, Nat.mul_comm]
  · obtain ⟨h1, h2⟩ := hc0
    have hw : ∀ o, 8 ≤ o → o + 8 ≤ 120 → ∀ j < 8,
        d.dmem.get? (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
          d0.dmem.get? (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
      fun o ho ho' j hj ↦ by
        have hs : InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2
            (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
          (frame_word C (show o + j < 120 by omega)).1
        refine hsame _ (fun h8 ↦ ?_) (hstk _ hs).1 (hstk _ hs).2
        rw [add_off, ProverX64V3Clmul.Runtime.inRange_iff (by omega),
          toNat_add_of_lt (by omega)] at h8
        omega
    exact ⟨h1.of_agree (hw 24 (by decide) (by decide)), h2.of_agree (hw 40 (by decide) (by decide))⟩
  · intro q hq
    by_cases h1 : InRange (stackBelow c.m0 extendFrame) 8 q
    · exact absurd (.inl (inRange_mono h1 (by decide))) hq
    by_cases h2 : InRange (c.a + 16#64) 8 q
    · exact absurd (.inr (.inl h2)) hq
    by_cases h3 : InRange (eltAt h (c.len0 + i)) 8 q
    · exact absurd (.inr (.inr h3)) hq
    exact hsame q h1 h2 h3
  · rintro q (hq | hq)
    · exact .inl (inRange_sub (o := 16) (by decide) hq)
    · exact .inr ⟨_, strides_mem h _, inRange_sub (by omega) hq⟩

end

end ProverX64V3Clmul.Hints.ExtendProof
