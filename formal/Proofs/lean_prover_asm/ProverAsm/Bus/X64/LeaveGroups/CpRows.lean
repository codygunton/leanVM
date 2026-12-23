module

public import ProverAsm.Bus.X64.LeaveGroups.OnStep

/-!
# `leave_groups`: a copy's rows

Copy `j` of a written group `gi` moves lane `p` of its `F192x8` `j` to row `64 gi + j + 8 p` (`Inp.cp_row`): the
leaf wrote limb `l` of the row (`cpWords`) as the word it loaded from the `F192x8`, the group's bytes as at the
entry (`GrpKept`), lane `p`'s limb `l` there (`group_byte`). The copy's ranges (`cpLim`) are the frame's and the
rows' (`Inp.cp_R`); a row of the block outside them is kept (`Inp.cp_not_lim`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.ProductsInto (limbW)
open ProverAsm.Commit.X64.Absorb (usizeAt_unique)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- A range of `cpLim` over region 6. -/
theorem cpLim_mem {q : Nat × Nat × Nat} (hq : q ∈ cpLim) :
    q = (0, 0, 256) ∨ ∃ p < 8, q = (6, 192 * p, 192 * p + 24) := by
  simp only [cpLim, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨p, hp, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨p, hp, rfl⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- The groups at the entry, at `b.gp`. -/
theorem Inp.grp_at {gi : Nat} (hgi : gi < nG ly) :
    GroupAt R m0.dmem (off b.gp (1536 * gi)) ly.groups[gi] := by
  obtain ⟨-, -, ⟨gp, hgv, hgs⟩, -⟩ := I.lay
  have hgp : gp = b.gp := BitVec.eq_of_toNat_eq
    (usizeAt_unique (by have := hgv.choose_spec.2.1; rwa [show off (off (reg m0 .rdi) 24) 8 = off (reg m0 .rdi) 32
      from addr_add _ 24 8] at this) I.bufs.2.2.2.1)
  exact hgp ▸ hgs gi hgi

/-- **Row `64 gi + j + 8 p`**, written by a copy's leaf. -/
theorem Inp.cp_row {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) (hw : cpWords Sy = true)
    {gi j : Nat} {grp : ProverAsm.Model.Gkr.Vertical.Group} (hgi : gi < nG ly) (hj : j < 8)
    (hgrp : ly.groups[gi]? = some (some grp))
    (hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false)
    {p0 : BitVec 64} (hb6 : E.regions[6]? = some (p0 + BitVec.ofNat 64 (1536 * gi + 24 * j), 1368))
    (hb7 : E.regions[7]? = some (b.gp + BitVec.ofNat 64 (1536 * gi + 192 * j), 192))
    (hkept : ∀ i < 1536 * b.gcap, E.mem0.get? (b.gp + BitVec.ofNat 64 i) = m0.dmem.get? (b.gp + BitVec.ofNat 64 i))
    (hnw6 : NoWrap (p0 + BitVec.ofNat 64 (1536 * gi + 24 * j)) 1368)
    {p : Nat} (hp : p < 8) : RowAt ly d.dmem p0 (64 * gi + j + 8 * p) := by
  have hgi' : gi < ly.groups.size := hgi
  have hsome : ly.groups[gi] = some grp := by
    rw [Array.getElem?_eq_getElem hgi'] at hgrp; exact Option.some.inj hgrp
  have hpos : 0 < nG ly := by omega
  obtain ⟨hle, -⟩ := I.grp_mem hpos
  have hga : GroupAt R m0.dmem (off b.gp (1536 * gi)) (some grp) := hsome ▸ I.grp_at hgi
  have hrow : rowOf ly (64 * gi + j + 8 * p) = grp ⟨j, hj⟩ ⟨p, hp⟩ := by
    rw [rowOf_eq ly (by omega), show (64 * gi + j + 8 * p) / 64 = gi by omega, hcv]
    simp only [Bool.false_eq_true, ite_false]
    rw [written_some hgi' hsome]
    congr 2 <;> omega
  have hlimb : ∀ l (hl : l < 3), UsizeAt d.dmem (p0 + BitVec.ofNat 64 (24 * (64 * gi + j + 8 * p)) + BitVec.ofNat 64 (8 * l))
      (limbW (grp ⟨j, hj⟩ ⟨p, hp⟩) ⟨l, by omega⟩).toNat := fun l hl ↦ by
    have hw' := List.all_eq_true.mp (List.all_eq_true.mp hw p (List.mem_range.mpr hp)) l (List.mem_range.mpr hl)
    have hb := bytes_at hm hb6 (off := 192 * p + 8 * l) (w := 8) (by omega) (wrote_spec hw')
    have hload : E.load 7 (96 * (p / 4) + 32 * l + 8 * (p % 4)) 8 = limbW (grp ⟨j, hj⟩ ⟨p, hp⟩) ⟨l, hl⟩ := by
      refine load_of_bytes fun i hi ↦ ?_
      rw [Env.base_eq hb7, addr_add, addr_add, hkept _ (by omega)]
      have := group_byte hga hj hp hl hi
      rw [off, addr_add] at this
      rw [← this]
      congr 3
      omega
    refine usizeAt_of_bytes fun t ht ↦ ?_
    have := hb t ht
    simp only [Sym.eval] at this
    rw [hload] at this
    have e : ∀ X Y : Nat, X = Y → d.dmem.get? (p0 + BitVec.ofNat 64 X) = d.dmem.get? (p0 + BitVec.ofNat 64 Y) :=
      fun X Y h ↦ by rw [h]
    rw [← this, addr_add, addr_add, addr_add, addr_add]
    exact e _ _ (by omega)
  unfold RowAt
  rw [hrow]
  have hnw : NoWrap (p0 + BitVec.ofNat 64 (24 * (64 * gi + j + 8 * p))) 24 := by
    unfold NoWrap at hnw6 ⊢
    rw [show 24 * (64 * gi + j + 8 * p) = 1536 * gi + 24 * j + 192 * p by omega, ← addr_add,
      toNat_add_ofNat _ _ (by omega)]
    omega
  have := esAt_of_limbs (d := d.dmem) (x := grp ⟨j, hj⟩ ⟨p, hp⟩) hnw fun l ↦ hlimb l.1 l.2
  rw [← flatMap_one]
  exact this.2

omit I in
/-- What `cp` knows: the group, the copy's index, its two regions. -/
theorem cp_facts (hA : AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g st) :
    ∃ gi j grp, InGroup rt σ0 m0 ly b gi g st.data ∧ j < 8 ∧ ly.groups[gi]? = some (some grp) ∧
      ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false ∧
      g 50 = BitVec.ofNat 64 (184 + 192 * j) ∧ g 51 = BitVec.ofNat 64 (64 * gi + j) ∧
      g 52 = g 26 + BitVec.ofNat 64 (1536 * gi + 24 * j) ∧ g 53 = b.gp + BitVec.ofNat 64 (1536 * gi + 192 * j) ∧
      (∀ j' < j, ∀ p < 8, RowAt ly st.data.dmem (g 26) (64 * gi + j' + 8 * p)) ∧
      (cp.envAt k g st.data).regions[6]? = some (g 26 + BitVec.ofNat 64 (1536 * gi + 24 * j), 1368) ∧
      (cp.envAt k g st.data).regions[7]? = some (b.gp + BitVec.ofNat 64 (1536 * gi + 192 * j), 192) := by
  obtain ⟨gi, j, grp, hG, hj, hgrp, hcv, h50, h51, h52, h53, hrows⟩ := hA.p
  exact ⟨gi, j, grp, hG, hj, hgrp, hcv, h50, h51, h52, h53, hrows,
    by show some (g 52, 1368) = _; rw [h52], by show some (g 53, 192) = _; rw [h53]⟩

/-- **A byte of the block a copy's leaf leaves alone.** -/
theorem Inp.cp_not_lim (hS : 256 ≤ S) {E : Env} {σ : RtState} {d : MachineData} {p : BitVec 64}
    (hB : NewBlk σ0 m0 σ d p (1536 * nG ly))
    (hb0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264)) {c n6 : Nat}
    (hb6 : E.regions[6]? = some (p + BitVec.ofNat 64 c, n6)) (hc : c + 1368 ≤ 1536 * nG ly)
    {o : Nat} (ho : o < 1536 * nG ly) (hout : ∀ q < 8, ¬(c + 192 * q ≤ o ∧ o < c + 192 * q + 24)) :
    ¬InLim E cpLim (p + BitVec.ofNat 64 o) := by
  have hBnw := hB.2.1
  unfold NoWrap at hBnw
  have hpo : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  rintro ⟨q, hq, x, sz, hx, h1, h2⟩
  rcases cpLim_mem hq with rfl | ⟨q', hq', rfl⟩
  · exact I.blk_not_lim hS (hi := 0) hB hb0 hb6 (by omega) ho (by omega)
      ⟨_, List.mem_cons_self, x, sz, hx, h1, h2⟩
  · rw [hb6, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp only at h1 h2
    rw [hpo, toNat_add_ofNat _ _ (by omega)] at h1 h2
    exact hout q' hq' ⟨by omega, by omega⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
