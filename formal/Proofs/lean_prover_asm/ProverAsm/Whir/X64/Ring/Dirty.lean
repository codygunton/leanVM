module

public import ProverAsm.Whir.X64.Ring.Slots

/-!
# The ring switch at its stop: the dirty ranges

`dirtyZ`: a byte of the stop's dirty ranges is the callees' return slot below RSP, one of `openRingLoc`'s frame
slots (`frame_slot`), the states' `Vec` or the sponge.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Bus.X64.LayoutTables (known_usize)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open Statement.TranscriptTier (duplexStack DuplexSpec)

set_option Elab.async false

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

omit [Host] in
/-- A byte of the frame below the weights, `[lo, hi)` past the frame's base, in `openRingLoc`'s slot
`(lo - 8, hi - lo)`. -/
theorem frame0 (hR8 : 8 ≤ (rspOf m0).toNat) (hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) {b a : BitVec 64}
    (hb : b.toNat = (rspOf m0).toNat - 8) {lo hi : Nat}
    (hs : (lo - 8, hi - lo) ∈ [(24, 16), (56, 16), (96, 8), (152, 24), (192, 8), (640, 24), (9888, 384), (10280, 1536)])
    (h8 : 8 ≤ lo) (hlh : lo ≤ hi) (hsn : hi ≤ 18016) (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    InRegions (openRingLoc.frame m0) a :=
  frame_slot hRnw hs (by omega) (by omega) (by omega)

omit [Host] in
/-- A byte of the frame past the weights, `[lo, hi)` past `9856(%rsp)`, in `openRingLoc`'s slot
`(9856 + lo, hi - lo)`. -/
theorem frame8 (hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) {b a : BitVec 64}
    (hb : b.toNat = (rspOf m0).toNat + 9856) {lo hi : Nat}
    (hs : (9856 + lo, hi - lo) ∈ [(24, 16), (56, 16), (96, 8), (152, 24), (192, 8), (640, 24), (9888, 384),
      (10280, 1536)]) (hlh : lo ≤ hi) (hsn : hi ≤ 8152) (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    InRegions (openRingLoc.frame m0) a :=
  frame_slot hRnw hs (by omega) (by omega) (by omega)

omit [Host] in
/-- The callees' return slot below RSP is scratch. -/
theorem ret_scratch {S : Nat} (hS : 8 ≤ S) (hSr : S ≤ (rspOf m0).toNat) (hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64)
    {b a : BitVec 64} (hb : b.toNat = (rspOf m0).toNat - 8) (h1 : b.toNat + 0 ≤ a.toNat) (h2 : a.toNat < b.toNat + 8) :
    scratch m0 S a := by
  have e := sub_toNat (x := rspOf m0) hSr
  refine (inRange_iff (by rw [e]; omega)).mpr ?_
  rw [e]
  omega

omit [Host] in
/-- The states' `Vec` at `232(%rsp)`. -/
theorem states_in (hR8 : 8 ≤ (rspOf m0).toNat) (hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) {b a : BitVec 64}
    (hb : b.toNat = (rspOf m0).toNat - 8) (h1 : b.toNat + 240 ≤ a.toNat) (h2 : a.toNat < b.toNat + 264) :
    InRange (openRingLoc.states m0) 24 a := by
  have ho : (openRingLoc.states m0).toNat = (rspOf m0).toNat + 232 := toNat_add_ofNat _ _ (by omega)
  exact (inRange_iff (by rw [ho]; omega)).mpr ⟨by rw [ho]; omega, by rw [ho]; omega⟩

omit [Host] in
theorem inRange_of {p a : BitVec 64} {n : Nat} (hnw : p.toNat + n ≤ 2 ^ 64) (h1 : p.toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < p.toNat + n) : InRange p n a :=
  (inRange_iff hnw).mpr ⟨by omega, h2⟩

omit [Host] in
/-- The frame past the weights' base, `9856(%rsp)`. -/
theorem base160 (hR8 : 8 ≤ (rspOf m0).toNat) (hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) {x : BitVec 64}
    (h : x = fragBase m0 + BitVec.ofNat 64 9864) : x.toNat = (rspOf m0).toNat + 9856 := by
  have hfb := fragBase_toNat (m := m0) hR8
  rw [h, toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb]
  omega

/-- **A byte of the stop's dirty ranges**: the callees' return slot below RSP, a frame slot of `openRingLoc`, the
states' `Vec` or the sponge. -/
theorem dirtyZ (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cZ P g st (rtRel σ0.own)) (h28 : g 28 = openRingLoc.ps m0)
    (h160 : g 160 = fragBase m0 + BitVec.ofNat 64 9864) {a : BitVec 64}
    (ha : InLim (cZ.envAt k g st.data) cZ.dirty a) :
    scratch m0 S a ∨ InRegions [(openRingLoc.ps m0, Statement.Transcript.stateSize), (openRingLoc.states m0, 24),
      (openRingLoc.weights m0, coordinateWeightsBytes)] a ∨ InRegions (openRingLoc.frame m0) a := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hSr : S ≤ (rspOf m0).toNat := h.1.1.1
  have h0n : (g 17).toNat = (rspOf m0).toNat - 8 := by rw [base17 hA]; exact fragBase_toNat hR8
  have h160n : (g 160).toNat = (rspOf m0).toNat + 9856 := base160 hR8 hRnw h160
  have hpsnw : (openRingLoc.ps m0).toNat + 240 ≤ 2 ^ 64 := (ps_apart h hS).2.1
  clear h160
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := ha
  have e0 : (cZ.envAt k g st.data).regions[0]? = some (g 17, 5256) := rfl
  have e4 : (cZ.envAt k g st.data).regions[4]? = some (g 28, 240) := rfl
  have e8 : (cZ.envAt k g st.data).regions[8]? = some (g 160, 8152) := rfl
  simp only [show cZ.dirty = dirtyL from rfl, dirtyL_eq, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at hb' h1 h2 <;> (first | rw [e0] at hb' | rw [e4] at hb' | rw [e8] at hb') <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  · exact .inl (ret_scratch hS hSr hRnw h0n h1 h2)
  · exact .inr (.inr (frame0 hR8 hRnw h0n (lo := 32) (hi := 48) (by decide) (by decide) (by decide) (by decide) h1 h2))
  · exact .inr (.inr (frame0 hR8 hRnw h0n (lo := 64) (hi := 80) (by decide) (by decide) (by decide) (by decide) h1 h2))
  · exact .inr (.inr (frame0 hR8 hRnw h0n (lo := 104) (hi := 112) (by decide) (by decide) (by decide) (by decide) h1
        h2))
  · exact .inr (.inr (frame0 hR8 hRnw h0n (lo := 160) (hi := 184) (by decide) (by decide) (by decide) (by decide) h1
        h2))
  · exact .inr (.inr (frame0 hR8 hRnw h0n (lo := 200) (hi := 208) (by decide) (by decide) (by decide) (by decide) h1
        h2))
  · exact .inr (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, states_in hR8 hRnw h0n h1 h2⟩)
  · exact .inr (.inr (frame0 hR8 hRnw h0n (lo := 648) (hi := 672) (by decide) (by decide) (by decide) (by decide) h1
        h2))
  · exact .inr (.inr (frame8 hRnw h160n (lo := 32) (hi := 416) (by decide) (by decide) (by decide) h1 h2))
  · exact .inr (.inr (frame8 hRnw h160n (lo := 424) (hi := 1960) (by decide) (by decide) (by decide) h1 h2))
  · rw [h28] at h1 h2
    exact .inr (.inl ⟨_, List.mem_cons_self, inRange_of hpsnw h1 h2⟩)

end

end ProverAsm.Whir.X64.Ring
