module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.NewRoot

/-!
# A new root: the block, the root written, `NewRoot`

- `nm_step`: `malloc` returned (`NM`): a null result calls `handle_alloc_error` (a stop); else the
  block is `NB`'s region `13`.
- `nb_step`: the new root written, to the key's entry `PG`. The panic `.LBB188_344` is dead (the
  height plus one does not overflow: `LinksX.height_lt`), so is `.LBB188_345` (`PNR`'s
  `g 90 = g 70`).
- `new_root`: `NewRoot`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-- A range inside a larger one from the same base. -/
theorem inRange_le {b a : BitVec 64} {n m : Nat} (h : InRange b n a) (hm : n ≤ m) : InRange b m a :=
  Nat.lt_of_lt_of_le h hm

/-- Two live blocks with distinct pairs, of positive size, have distinct bases. -/
theorem base_ne_of_apart {x y : HeapBlock} (h : Apart x.1 x.2 y.1 y.2) (hx : 0 < x.2) (hy : 0 < y.2) :
    x.1 ≠ y.1 := by
  intro he
  unfold Apart at h
  rw [he] at h
  omega

/-- The height plus one, when it does not overflow. -/
theorem toNat_add_one {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`malloc` returned** (`NM`): a null result calls `handle_alloc_error`; else the block is
`NB`'s region `13`. -/
theorem nm_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S NM (PNM rt r cj w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ r.In S NB (PNB rt r cj w) st') st := by
  refine At2.walk hr.1 hA (cuts := ccuts) (jt := jt) wNM ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `malloc` failed: `handle_alloc_error(8, 464)`
    refine (stop_leafAlloc hA (b := g 17) (n := fsz + 8) rfl (by decide) hm rsp_NS (d := nrStop)
      (fun st1 hpc1 h8 hmap => stop_callAlloc hr.1 wNS (d' := 2171) (fun lf hlf => ?_) hpc1 h8 hmap)
      hpc).mono fun _ h => .inl h
    simp only [List.mem_singleton] at hlf
    subst hlf
    exact ⟨_, by simp [allocFailureEntries], rfl⟩
  · -- the block
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 96) (g 96)) (BitVec.ofNat 64 0) =
        false := hc.1
    rw [Chunk.and64, Chunk.eq64] at hc1
    have h96 : g 96 ≠ 0 := fun h => by rw [h] at hc1; exact absurd hc1 (by decide)
    have hP := hA.p h96
    obtain ⟨ns, nL, nR, nT, v, hB, hl, he, hat, hT, hTa, hTv, hTh, hL, hLa, hLh, h9070, hR, hRa, hRh,
      hRp, h9569, hmid⟩ := hP
    have hrt := hB.1.2.2.2.2.2.2.2.2.2.2.2
    have hrt0 := hrt
    obtain ⟨-, σ, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt0
    set nb := (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
        (flatBlocks ns ++ (vecBlock 2 (g 91).toNat (g 92).toNat ++ [(g 96, 464)])) with hnb
    have hxN : ((g 96, 464) : HeapBlock) ∈ nb := List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))
    have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
    have hndF : ∀ y ∈ flatBlocks ns, y ≠ (g 96, 464) := by
      intro y hy he
      have h2 := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
      exact (List.nodup_append.mp h2).2.2 y hy _ (List.mem_append_right _ (List.mem_singleton_self _)) he
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨_, hA.next (B := NB) hm hpc (σ := []) (p := 13) (lim := []) ok_NMB ?_
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov_NMB
        (by rwa [List.append_nil] at h))) .inr)
      ⟨h96, pnrx_leaf hr hS hA rfl hm (.inr rfl) ww_NM (hA.p h96)⟩⟩)
    refine fresh_in hr.2 hS hA (by decide +kernel) (B := NB) (p := 13) (by omega) rfl (by decide)
      (fun j hj => by interval_cases j <;> rfl) hrt hxN (o := 0) (n := 464) (by simp) (by decide)
      (by show some (g 96, 464) = some (g 96 + BitVec.ofNat 64 0, 464); rw [BitVec.add_zero])
      (fun q b m hq hq13 hb => ?_) hk
    have hsz := fun (y : FNode) => y.size_ge
    interval_cases q
    · have : (NB.regions (gOf [] (NM.envAt r.k g st.data)))[11]? = some (g 69, 368) := rfl
      rw [this, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(nL.a, nL.size), hflat _ (node_mem_flat hL), hndF _ (node_mem_flat hL), 0,
        by simp only; have := hsz nL; omega, by rw [BitVec.add_zero, hLa]⟩
    · have : (NB.regions (gOf [] (NM.envAt r.k g st.data)))[12]? = some (g 95, 368) := rfl
      rw [this, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(nR.a, nR.size), hflat _ (node_mem_flat hR), hndF _ (node_mem_flat hR), 0,
        by simp only; have := hsz nR; omega, by rw [BitVec.add_zero, hRa]⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
