module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit.Call

/-!
# A sort of the slice with a scratch: a callee on a window of the slice

The sorts call a sort or `memcpy` on a window `M` of the slice, which holds `P ++ M ++ R`, with the
scratch. The callee writes the window, the scratch, its stack and the runtime's memory, and what was
not data memory (`CallFoot`). After it, the slice holds `P ++ M' ++ R` when the window holds `M'`
(`window_after`), and the frame's bytes below the return address are as before (`frame_after`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

set_option Elab.async false

@[expose] public section

/-- What a callee entered at `d1` with `S'` bytes of stack may write: the runtime's memory, its stack,
the window `n` bytes from `w` and the scratch at `m0`'s RDX, and what was not data memory. -/
def CallFoot (σ : RtState) (S' : Nat) (m0 d1 : MachineData) (w : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  σ.own a ∨ scratch d1 S' a ∨ (InRange w n a ∨ InRange (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) a) ∨
    (d1.dmem.get? a).isNone

section
variable [Host] {rt : Runtime} {S S' F : Nat} {σ : RtState} {xs : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData}

/-- A byte of the slice is not the scratch's. -/
theorem slice_not_scr (hb : Base rt S σ xs rm m0) {j : Nat} (hj : j < 32 * xs.length) :
    ¬InRange (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) (reg m0 .rdi + BitVec.ofNat 64 j) := by
  have hap := List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
  have hnw := hb.v_end
  have hnws := hb.s_region.1.1
  unfold Apart at hap
  simp only at hap
  rw [inRange_iff hnws, toNat_add_ofNat _ _ (by omega)]
  have := hnws
  unfold NoWrap at this
  omega

/-- **The frame's bytes below the return address after a call** entered at the frame's base. -/
theorem frame_after (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hS' : S' + F ≤ S) {d1 d2 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) (hk01 : Kept m0.dmem d1.dmem) {w : BitVec 64}
    {n : Nat} (hw : ∀ a, InRange w n a → VS m0 a)
    (hso : SameOutside d1.dmem d2.dmem (CallFoot σ S' m0 d1 w n)) {a : BitVec 64} (ha : FrameByte F m0 a) :
    d2.dmem.get? a = d1.dmem.get? a := by
  obtain ⟨hsr, hmap, hown, hout⟩ := ha.ok hb hS
  refine hso a fun h => ?_
  rcases h with h | h | (h | h) | h
  · exact hown h
  · have := (callee_scratch hb hS' hrsp h).2.1; have := ha.1; omega
  · exact hout (.inr (.inr (hw a h)))
  · exact hout (.inr (.inr (.inr h)))
  · have := hk01 a hmap; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- **The slice after a call on its window `M`**, `P` before it, `R` after: `P ++ M' ++ R` when the
window holds `M'`. -/
theorem window_after (hb : Base rt S σ xs rm m0) (hS' : S' + F ≤ S) {d1 d2 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {P M M' R : List Ent}
    (hlen : (P ++ M ++ R).length = xs.length) (hv : ElemsAt EntAt 32 d1.dmem (reg m0 .rdi) (P ++ M ++ R))
    (hso : SameOutside d1.dmem d2.dmem
      (CallFoot σ S' m0 d1 (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length)) (32 * M.length)))
    (hM : ElemsAt EntAt 32 d2.dmem (reg m0 .rdi + BitVec.ofNat 64 (32 * P.length)) M')
    (hl : M'.length = M.length) : ElemsAt EntAt 32 d2.dmem (reg m0 .rdi) (P ++ M' ++ R) := by
  have hnw := hb.v_end
  simp only [List.length_append] at hlen
  have hmv := ElemsAt.mapped entAt_mapped hv
  -- a byte of the slice outside the window keeps its value
  have kept : ∀ j, j < 32 * xs.length → (j < 32 * P.length ∨ 32 * (P.length + M.length) ≤ j) →
      d2.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) = d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) :=
    fun j hj hout => hso _ fun h => by
      have hVS : VS m0 (reg m0 .rdi + BitVec.ofNat 64 j) := .inl (by
        rw [inRange_iff (by rw [hb.2.2.1]; omega), hb.2.2.1, toNat_add_ofNat _ _ (by omega)]; omega)
      rcases h with h | h | (h | h) | h
      · exact (VS.ok (F := F) hb hVS).1 h
      · exact (VS.ok (F := F) hb hVS).2.1 (callee_scratch hb hS' hrsp h).2.2
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
      · exact slice_not_scr hb (by omega) h
      · have := hmv j (by simp only [List.length_append]; omega)
        rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  obtain ⟨hPM, hR⟩ := elems_split hv
  obtain ⟨hP, -⟩ := elems_split hPM
  have hP' : ElemsAt EntAt 32 d2.dmem (reg m0 .rdi) P :=
    ElemsAt.of_eq entAt_local hP fun j hj => kept j (by omega) (.inl hj)
  have hR' : ElemsAt EntAt 32 d2.dmem (off (reg m0 .rdi) (32 * (P ++ M').length)) R := by
    have hR0 : ElemsAt EntAt 32 d1.dmem (off (reg m0 .rdi) (32 * (P ++ M').length)) R := by
      rwa [List.length_append, hl, ← List.length_append]
    refine ElemsAt.of_eq entAt_local hR0 fun j hj => ?_
    simp only [off, addr_add, List.length_append, hl]
    exact kept _ (by omega) (.inr (by omega))
  refine elems_append (elems_append hP' (by rwa [off])) hR'

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit
