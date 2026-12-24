module

public import ProverAsm.Prove.Exec.G6.Run

/-!
# `cpu::prove_execution`, pieces G6 to G9: the base regions

The first `15` regions of every cut of G6 to G9 (`G6.rsBase`) are G0's (`G0.frameRs`: the frame, the result, the
run, `keccak_blocks`' `Vec`, `free`'s GOT slot), then `roRs`: the GOT slots of `malloc`, `memcpy`, `memset`,
`.LCPI325_8`, the column starts and the five tables' vtables (`mk_regions`). They are the function's bytes
(`base_ent`): G0's by `Hyp`, the GOT slots by the runtime's precondition, the read-only data by `hro` (the
environment's read-only data, `ProveEnv`'s, none of the runtime's, off the stack and off the blocks `fr`).
-/

namespace ProverAsm.Prove.Exec.G6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Prove.Exec
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Prove.Exec.G0 (Hyp frameRs objs)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The base's read-only data: `.LCPI325_8`, the column starts, the five vtables' first `32` bytes. -/
def roData [Kraken.Labels] : List (BitVec 64 × Nat) :=
  (labAddr ".LCPI325_8", 16) :: (labAddr ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222", 48) ::
    nccLabels.map fun p ↦ (labAddr p.1, 32)

/-- The base's regions past G0's: the GOT slots of `malloc`, `memcpy`, `memset`, then `roData`. -/
def roRs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  (gotAddr "malloc", 8) :: (gotAddr "memcpy", 8) :: (gotAddr "memset", 8) :: roData

/-- The base's regions. -/
def baseRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) := frameRs m0 ++ roRs

section
variable [Host] {k : Nat} {m0 : MachineData} {O : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The regions of a cut of G6 to G9**: `baseRs`, then `extra`'s. -/
theorem mk_regions {i ret : Nat} {regs : List (Reg64 × Sym)} {extra : List (Nat × Nat)} {words : List Write}
    {born : List Nat} {aliases : List (Sym × Nat × Int)} {bounds : List (Sym × Nat)}
    {vregs : List (RegMm × List Sym)}
    (hA : At2 k m0 frameSize O H (mk i regs extra words ret born aliases bounds vregs) P g st) :
    (mk i regs extra words ret born aliases bounds vregs).regions g =
      baseRs m0 ++ extra.map fun q ↦ (g q.1, q.2) := by
  have lab : ∀ (l : Label) (r j n : Nat), labsBase.lookup l = some r →
      ((mk i regs extra words ret born aliases bounds vregs).envAt k g st.data).regions[r]? = some (g j, n) →
      g j = labAddr l := fun l r j n hl hr ↦ by
    have h := hA.m.labels l r hl
    rw [Env.base_eq hr] at h
    exact h
  have e18 := lab (gotLabel "free") 4 18 8 rfl rfl
  have e19 := lab (gotLabel "malloc") 5 19 8 rfl rfl
  have e20 := lab (gotLabel "memcpy") 6 20 8 rfl rfl
  have e21 := lab (gotLabel "memset") 7 21 8 rfl rfl
  have e23 := lab ".LCPI325_8" 8 23 16 rfl rfl
  have e24 := lab ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222" 9 24 48 rfl rfl
  have e33 := lab ".Lanon.fa7bb112913a791c48da4d7d7df50f96.256" 10 33 32 rfl rfl
  have e34 := lab ".Lanon.fa7bb112913a791c48da4d7d7df50f96.258" 11 34 32 rfl rfl
  have e35 := lab ".Lanon.fa7bb112913a791c48da4d7d7df50f96.259" 12 35 32 rfl rfl
  have e36 := lab ".Lanon.fa7bb112913a791c48da4d7d7df50f96.260" 13 36 32 rfl rfl
  have e37 := lab ".Lanon.fa7bb112913a791c48da4d7d7df50f96.261" 14 37 32 rfl rfl
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show (g 17, frameSize + 8) :: (g 5, 296) :: (g 3, 296) :: (g 2, 24) :: (g 18, 8) :: (g 19, 8) :: (g 20, 8) ::
    (g 21, 8) :: (g 23, 16) :: (g 24, 48) :: (g 33, 32) :: (g 34, 32) :: (g 35, 32) :: (g 36, 32) :: (g 37, 32) ::
    extra.map (fun q ↦ (g q.1, q.2)) = _
  rw [h17, e18, e19, e20, e21, e23, e24, e33, e34, e35, e36, e37, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi,
    show g 3 = reg m0 .rdx from hA.fixed.regs .rdx, show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]
  rfl

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-- A runtime function's GOT slot is the function's. -/
theorem got_ent (h : Hyp rt S Sc σ0 m0 fr) {l : Label} (hl : l ∈ runtimeSyms) :
    NoWrap (gotAddr l) 8 ∧ ∀ i < 8, Ent σ0 S m0 fr (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, ⟨hgs, hglive, -⟩, hgoff⟩ := id h.rt
  exact ⟨(hgs _ hl).2.1, fun i hi ↦ ent_of_obj h.hS0 (hgs _ hl).1.1 (hgs _ hl).2.2
    (fun j hj ↦ hgoff _ hl j hj) (fun j hj ⟨b, hb, hin⟩ ↦ hglive b (h.frLive b hb) _ hl j hj hin) hi⟩

/-- **The base regions are the function's bytes**, given the read-only data's (`hro`). -/
theorem base_ent (h : Hyp rt S Sc σ0 m0 fr)
    (hro : ∀ q ∈ roData, NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent σ0 S m0 fr (q.1 + BitVec.ofNat 64 i))
    {q : BitVec 64 × Nat} (hq : q ∈ baseRs m0) :
    NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent σ0 S m0 fr (q.1 + BitVec.ofNat 64 i) := by
  rcases List.mem_append.mp hq with hq | hq
  · exact h.frame_facts.1 q hq
  · simp only [roRs, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact got_ent h (by decide)
    · exact got_ent h (by decide)
    · exact got_ent h (by decide)
    · exact hro q hq

/-- The ranges a G6 to G9 leaf may write in the frame, the result, the run and the `Vec` (regions `0` to `3`). -/
def limQ (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize + 8)) || (q.1 == 1 && decide (q.2.2 ≤ 296)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 296)) || (q.1 == 3 && decide (q.2.2 ≤ 24))

/-- **A leaf's writes in regions `0` to `3` are the function's bytes**, none of the GOT slots (`LimOk`). -/
theorem limOk_base (h : Hyp rt S Sc σ0 m0 fr) {env : Env} {X : List (BitVec 64 × Nat)}
    (henv : env.regions = baseRs m0 ++ X) {L : List (Nat × Nat × Nat)} (hL : L.all limQ = true) :
    LimOk σ0 S m0 fr env L := by
  rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
  have hq' := List.all_eq_true.mp hL q hq
  have hr : ∀ r, r < 5 → env.regions[r]? = (frameRs m0)[r]? := fun r hr ↦ by
    have hlen : r < (frameRs m0).length := by simp only [frameRs, List.length_cons, List.length_nil]; omega
    rw [henv, baseRs, List.append_assoc, List.getElem?_append_left hlen]
  have hS := h.hS0
  obtain ⟨-, -, -, -, -, hgoff⟩ := id h.rt
  -- the byte is `j` past the region's base, the region one of `frameRs`, the range inside it
  have key : ∀ r, r < 5 → q.1 = r → q.2.2 ≤ sz → ∃ j < sz, a = b + BitVec.ofNat 64 j ∧ (b, sz) ∈ frameRs m0 :=
    fun r hr5 hqr hsz ↦ by
      rw [hqr, hr r hr5] at hb
      obtain ⟨j, hj, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      exact ⟨j, hj, rfl, List.mem_of_getElem? hb⟩
  have hsz : ∀ r, r < 5 → q.1 = r → env.regions[r]? = some (b, sz) := fun r _ hqr ↦ hqr ▸ hb
  simp only [limQ, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have obj : ∀ r, 1 ≤ r → r < 4 → q.1 = r → q.2.2 ≤ sz →
      Ent σ0 S m0 fr a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := fun r hr1 hr4 hqr hle ↦ by
    obtain ⟨j, hj, rfl, hmem⟩ := key r (by omega) hqr hle
    have hent := (h.frame_facts.1 _ hmem).2 j hj
    have hob : (b, sz) ∈ objs m0 := by
      have e := hsz r (by omega) hqr
      rw [hr r (by omega)] at e
      have : (frameRs m0)[r]? = (objs m0)[r - 1]? := by
        rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;> rfl
      rw [this] at e
      exact List.mem_of_getElem? e
    exact ⟨hent, fun l hl i hi he ↦ h.got _ hob l hl i hi (he ▸ inRange_add hj)⟩
  rcases hq' with ((⟨hq0, hle⟩ | ⟨hq1, hle⟩) | ⟨hq2, hle⟩) | ⟨hq3, hle⟩
  · have e := hsz 0 (by omega) hq0
    rw [hr 0 (by omega)] at e
    obtain ⟨rfl, rfl⟩ : base m0 = b ∧ frameSize + 8 = sz := by
      simpa only [frameRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] using e
    obtain ⟨j, hj, rfl, -⟩ := key 0 (by omega) hq0 hle
    exact ⟨ent_frame h.rt hS h.frStack hj, fun l hl i hi he ↦
      hgoff l hl i hi (he ▸ scratchRet_frame h.rt hS hj)⟩
  · have e := hsz 1 (by omega) hq1
    rw [hr 1 (by omega)] at e
    obtain ⟨-, rfl⟩ : reg m0 .rdi = b ∧ 296 = sz := by
      simpa only [frameRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] using e
    exact obj 1 (by omega) (by omega) hq1 hle
  · have e := hsz 2 (by omega) hq2
    rw [hr 2 (by omega)] at e
    obtain ⟨-, rfl⟩ : reg m0 .rdx = b ∧ 296 = sz := by
      simpa only [frameRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] using e
    exact obj 2 (by omega) (by omega) hq2 hle
  · have e := hsz 3 (by omega) hq3
    rw [hr 3 (by omega)] at e
    obtain ⟨-, rfl⟩ : reg m0 .rcx = b ∧ 24 = sz := by
      simpa only [frameRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] using e
    exact obj 3 (by omega) (by omega) hq3 hle

end

end

end ProverAsm.Prove.Exec.G6
