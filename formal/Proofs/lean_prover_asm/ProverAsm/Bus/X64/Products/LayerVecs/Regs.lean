module

public import ProverAsm.Bus.X64.Products.LayerVecs.Edge

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: the cuts' shapes and regions

`cutOk`: what the proofs read of the cuts of tree `t`, by tree. `regOk_H`, `regOk_O`, `regOk_T`:
each region of a cut is the frame or bytes the glue only reads.
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Commit.X64.Finish

set_option Elab.async false

@[expose] public section

/-- The next tree's header, in `cO t`, `t < 2`. -/
def nextRs (t : Nat) : List (Nat × Nat) := if t < 2 then [(23, 24)] else []

/-- What the proofs read of tree `t`'s cuts. -/
structure CutOk (t : Nat) : Prop where
  hRs : (cH t).rs = baseRs t ++ [(19, 16)]
  cRs : (cC t).rs = baseRs t ++ [(19, 16)]
  oRs : (cO t).rs = baseRs t ++ nextRs t
  irLen : (baseRs t).length = ir t
  hIr : (cH t).rs[ir t]? = some (19, 16)
  cIr : (cC t).rs[ir t]? = some (19, 16)
  got : ∀ c ∈ [cH t, cC t, cO t], c.rs[0]? = some (17, 56) ∧ c.rs[2]? = some (18, 8) ∧
    c.S.labels.lookup (gotLabel "free") = some 2 ∧ DirtyF 48 c = true ∧ c.born = [] ∧ c.bounds = [] ∧
    c.aliases = hdrAl t ∧ c.dirty = [(0, 0, 48)]
  hr1 : (baseRs t)[1]? = some (r1 t)
  hFresh : ((cH t).ro.contains (ir t) &&
    (List.range (cH t).rs.length).all fun r => r == 0 || (cH t).ro.contains r) = true
  oFresh : t < 2 → (cO t).rs[(baseRs t).length]? = some (23, 24) ∧ (cO t).rs.length = (baseRs t).length + 1 ∧
    ((cO t).ro.contains (baseRs t).length &&
      (List.range (cO t).rs.length).all fun r => r == 0 || (cO t).ro.contains r) = true
  oLen : 2 ≤ t → (cO t).rs.length = (baseRs t).length
  hLen : (cH t).rs.length = ir t + 1
  base3 : 0 < t → (baseRs t)[3]? = some (20, 24)

theorem cutOk {t : Nat} (ht : t < 3) : CutOk t := by
  match t, ht with
  | 0, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
      fun h => absurd h (by decide), rfl, fun h => absurd h (by decide)⟩
  | 1, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
      fun h => absurd h (by decide), rfl, fun _ => rfl⟩
  | 2, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel,
      fun h => absurd h (by decide), fun _ => rfl, rfl, fun _ => rfl⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- **The regions of `cH t` and `cC t`**, inner header `j` at ghost 19. -/
theorem regOk_H (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 Out H c P g st) {t : Nat} (ht : t < 3)
    (hrs : c.rs = baseRs t ++ [(19, 16)]) (hl : c.S.labels.lookup (gotLabel "free") = some 2) {j : Nat}
    (hj : j < nT m0 t) (h19 : g 19 = off (pT m0 t) (24 * j)) (h20 : 0 < t → g 20 = off (reg m0 .rdi) (24 * t))
    {kx : Nat} (hkx : kx ≤ sT m0 t + j + 1) {d : MachineData} (r : Nat) (b : BitVec 64) (n : Nat)
    (h : (c.envAt k g d).regions[r]? = some (b, n)) : RegOk σ0 S m0 (Xk (hsOf m0) vs kx) 48 b n := by
  obtain ⟨x, hx, rfl, rfl⟩ := regions_mem (c := c) rfl h
  rw [hrs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · refine regOk_base hpre hA ht (by rw [hrs]; simp [baseRs]) hl (fun h0 => ?_) (fun _ => ?_) h20 hx
    · subst h0; simp only [sT] at hkx; omega
    · omega
  · obtain rfl := List.mem_singleton.mp hx
    rw [h19]
    exact regOk_hdr hpre (hdr_inner m0 ht hj) hkx (by decide)

/-- **The regions of `cO t`**, the next tree's header at ghost 23. -/
theorem regOk_O (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 Out H c P g st) {t : Nat} (ht : t < 3)
    (hrs : c.rs = baseRs t ++ nextRs t) (hl : c.S.labels.lookup (gotLabel "free") = some 2)
    (h20 : 0 < t → g 20 = off (reg m0 .rdi) (24 * t)) (h23 : t < 2 → g 23 = off (reg m0 .rdi) (24 * (t + 1)))
    {kx : Nat} (hkx : kx ≤ sT m0 t + nT m0 t + 1) {d : MachineData} (r : Nat) (b : BitVec 64) (n : Nat)
    (h : (c.envAt k g d).regions[r]? = some (b, n)) : RegOk σ0 S m0 (Xk (hsOf m0) vs kx) 48 b n := by
  obtain ⟨x, hx, rfl, rfl⟩ := regions_mem (c := c) rfl h
  rw [hrs] at hx
  rcases List.mem_append.mp hx with hx | hx
  · refine regOk_base hpre hA ht (by rw [hrs]; simp [baseRs]) hl (fun h0 => ?_) (fun _ => hkx) h20 hx
    subst h0; simpa only [sT, Nat.zero_add] using hkx
  · unfold nextRs at hx
    split at hx
    · next h2 =>
      obtain rfl := List.mem_singleton.mp hx
      rw [h23 h2]
      refine regOk_hdr hpre (hdr_outer m0 (t := t + 1) (by omega)) ?_ le_rfl
      have := sT_mono m0 (Nat.le_refl (t + 1))
      show kx ≤ sT m0 t + nT m0 t + 1 + nT m0 (t + 1) + 1
      omega
    · cases hx

/-- **The regions of `cT t`**. -/
theorem regOk_T (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 Out H c P g st) {t : Nat} (ht : t < 3)
    (hrs : c.rs = baseRs t) (hl : c.S.labels.lookup (gotLabel "free") = some 2)
    (h20 : 0 < t → g 20 = off (reg m0 .rdi) (24 * t)) {kx : Nat} (hkx : kx ≤ sT m0 t + 1) {d : MachineData}
    (r : Nat) (b : BitVec 64) (n : Nat) (h : (c.envAt k g d).regions[r]? = some (b, n)) :
    RegOk σ0 S m0 (Xk (hsOf m0) vs kx) 48 b n := by
  obtain ⟨x, hx, rfl, rfl⟩ := regions_mem (c := c) rfl h
  rw [hrs] at hx
  exact regOk_base hpre hA ht (by rw [hrs]; simp [baseRs]) hl (fun h0 => by subst h0; simp only [sT] at hkx; omega)
    (fun _ => by omega) h20 hx

/-- The aliases of a cut of tree `t`, its regions `baseRs t` and more. -/
theorem hal_cut {t : Nat} (ht : t < 3) {c : Cut2} {X : List (Nat × Nat)} (hrs : c.rs = baseRs t ++ X)
    (hal : c.aliases = hdrAl t) {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {L : BitVec 64} (h5 : g 5 = L)
    (h20 : 0 < t → g 20 = off L (24 * t)) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  rw [hal]
  refine hal_hdr (L := L) ht ?_ fun h0 => ?_
  · have : c.rs[1]? = some (5, (r1 t).2) := by
      rw [hrs, List.getElem?_append_left (by simp [baseRs])]
      unfold baseRs r1; split <;> rfl
    rw [base_rs this, h5]
  · have : c.rs[3]? = some (20, 24) := by
      rw [hrs, List.getElem?_append_left (by simp [baseRs, Nat.pos_iff_ne_zero.mp h0]), (cutOk ht).base3 h0]
    rw [base_rs this, h20 h0]

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
