import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Carry
import ProverAsm.Contract.Prove.WarmDrop
import ProverAsm.Heavy

/-!
# The `Witness` at the packet (3748, x86-64)

`witness_carried`: the `Witness` that the build leaves at 2656 is there at 3748, at the same place, in the same blocks with the same bytes: the stack, the two lists of virtual columns, the 63 columns and the `Layout`. Each block is live, no scratch's line, and no later stage writes it.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Contract.Bus.Callees

variable [Host] {rt : Runtime} {S T : Nat} {σ σ' σe : RtState} {pool wp tb cell : BitVec 64} {off' : Nat} {sc : Scratches}
  {lines : Nat → BitVec 64 × Nat} {hold bs : List (BitVec 64 × Nat)} {m m2 m' : MachineData} {a : BuildArgs} {w : ProverAsm.Model.Witness.Columns.StackWitness}
  {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64}

theorem witness_carried (E : EndAt rt S σ σ' T pool wp tb off' sc a w Q iv pi p hold bs m m2) (C : Carried rt S σ' T pool wp cell sc bs m2 σe lines m') (hbs : ∀ b ∈ bs, b ∈ σ'.live)
    (hf : ∀ i < 312, m'.dmem.get? (frameAt m2 1824 + BitVec.ofNat 64 i) = m2.dmem.get? (frameAt m2 1824 + BitVec.ofNat 64 i)) :
    (∀ b ∈ witnessBlocks m2.dmem (frameAt m2 1824) ++ layoutBlocks a.layout m2.dmem (frameAt m2 1896), (b ∈ σe.live ∧ b ∉ ({ sc with lines := lines } : Scratches).blocks T) ∧
      ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m2.dmem.get? q ∧ Untouched S σe T pool wp { sc with lines := lines } [] m' q) ∧
    witnessBlocks m'.dmem (frameAt m2 1824) = witnessBlocks m2.dmem (frameAt m2 1824) ∧
    layoutBlocks a.layout m'.dmem (frameAt m2 1896) = layoutBlocks a.layout m2.dmem (frameAt m2 1896) ∧
    ProverAsm.Contract.Bus.Callees.LayoutAt m'.dmem (frameAt m2 1896) a.layout ∧ WitnessKept a w m' := by
  have ew : proveBuildLoc.witness m = frameAt m2 1824 := by
    show rspOf m + _ = rspOf m2 + _
    rw [E.rsp]
  have hold := E.owned
  have hoff := E.witnessOff
  have hpl := E.witnessPool
  rw [ew] at hold hoff hpl
  have hla := E.state.rt.2.2.1
  have hall : ∀ b ∈ witnessBlocks m2.dmem (frameAt m2 1824) ++ layoutBlocks a.layout m2.dmem (frameAt m2 1896), b ∉ bs ∧
      ∀ q, InRange b.1 b.2 q → ¬ scratchRet m2 S q ∧ ¬ PoolLate σ' pool wp T sc.tbs m2.dmem q ∧ ¬ InRegions (sc.regions T) q := fun b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨(hoff b hb).1, fun q hq ↦ ⟨(hoff b hb).2 q hq, hpl b hb q hq⟩⟩
    · rw [E.layoutSame] at hb
      exact ⟨E.layoutFree b hb, E.layoutPool b hb⟩
  have hblk : ∀ b ∈ witnessBlocks m2.dmem (frameAt m2 1824) ++ layoutBlocks a.layout m2.dmem (frameAt m2 1896), (b ∈ σe.live ∧ b ∉ ({ sc with lines := lines } : Scratches).blocks T) ∧
      ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m2.dmem.get? q ∧ Untouched S σe T pool wp { sc with lines := lines } [] m' q := fun b hb ↦ by
    have hl := hold b (List.mem_append_left _ hb)
    obtain ⟨hn, hp⟩ := hall b hb
    have h0 : 0 < b.2 := (hla.2.2 b hl).2.2.2.2.1
    refine C.block hla hl h0 hn (fun hx ↦ ?_) hbs (fun q hq ↦ ⟨fun h ↦ (hp q hq).2.1 (.inl h), fun h ↦ (hp q hq).2.1 (.inr h), (hp q hq).2.2⟩) fun q hq hx ↦ ?_
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 hx
      refine (hp b.1 (inRange_self h0)).2.2 (line_regions (List.mem_range.1 hi) ?_)
      rw [show lineBlock (sc.lines i) = b from e]
      exact inRange_self h0
    · exact hx.elim (hp q hq).1 fun hx ↦ Fragment.not_apart (hla.2.2 b hl).2.1 E.state.frame.noWrap hq hx (E.state.frame.stackOffLive b hl)
  have hb := fun b hb ↦ hblk b (List.mem_append_left _ hb)
  have hlay := fun q (h : InRegions (layoutBlocks a.layout m2.dmem (frameAt m2 1896)) q) ↦ let ⟨b, hb, hq⟩ := h; ((hblk b (List.mem_append_right _ hb)).2 q hq).1
  have hsame : ∀ {k : Nat}, k + 16 ≤ 312 → ProverAsm.Contract.Prove.Moved m2.dmem m'.dmem (frameAt m2 (1824 + k)) (frameAt m2 (1824 + k)) 16 := fun {k} hk i hi ↦ by
    have := hf (k + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, show frameAt m2 1824 + BitVec.ofNat 64 k = frameAt m2 (1824 + k) from frameAt_add m2 1824 k] at this
  have f2 : off (frameAt m2 1824) 24 = frameAt m2 1848 := frameAt_add m2 1824 24
  have f3 : off (frameAt m2 1824) 48 = frameAt m2 1872 := frameAt_add m2 1824 48
  have inner : ∀ {k c : Nat}, vecBlock m2.dmem (frameAt m2 k) 24 ∈ witnessBlocks m2.dmem (frameAt m2 1824) → frameWord m2 k = c → ∀ j < c,
      vecBlock m'.dmem (off (vecBlock m2.dmem (frameAt m2 k) 24).1 (24 * j)) 8 = vecBlock m2.dmem (off (vecBlock m2.dmem (frameAt m2 k) 24).1 (24 * j)) 8 := fun {k c} hk hc j hj ↦ by
    refine vecBlock_same fun i hi ↦ ?_
    have hb2 : (vecBlock m2.dmem (frameAt m2 k) 24).2 = 24 * c := congrArg (24 * ·) hc
    show m'.dmem.get? (_ + BitVec.ofNat 64 (24 * j) + _) = m2.dmem.get? (_ + BitVec.ofNat 64 (24 * j) + _)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ((hb _ hk).2 _ (inRange_offset (by rw [hb2]; omega))).1
  have hw : witnessBlocks m'.dmem (frameAt m2 1824) = witnessBlocks m2.dmem (frameAt m2 1824) := by
    have i2 := inner (k := 1848) (by
      unfold witnessBlocks
      rw [f2]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))) E.caps.1
    have i3 := inner (k := 1872) (by
      unfold witnessBlocks
      rw [f3]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) E.caps.2
    have e1 := vecBlock_same (k := 8) (hsame (k := 0) (by decide))
    have e2 := vecBlock_same (k := 24) (hsame (k := 24) (by decide))
    have e3 := vecBlock_same (k := 24) (hsame (k := 48) (by decide))
    simp only [Nat.add_zero, Nat.reduceAdd] at e1 e2 e3
    unfold witnessBlocks
    simp only [f2, f3, e1, e2, e3]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_
    · exact List.map_congr_left fun j hj ↦ i2 j (List.mem_range.mp hj)
    · exact List.map_congr_left fun j hj ↦ i3 j (List.mem_range.mp hj)
  have hmv : ProverAsm.Contract.Prove.Moved m2.dmem m'.dmem (frameAt m2 1896) (frameAt m2 1896) 208 := fun i hi ↦ by
    have := hf (72 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, show frameAt m2 1824 + BitVec.ofNat 64 72 = frameAt m2 1896 from frameAt_add m2 1824 72] at this
  have hL := layoutAt_move E.layoutAt hmv hlay
  exact ⟨hblk, hw, layoutBlocks_move E.layoutAt hmv hlay, hL, E.witness.of_same C.rsp E.caps.1 E.caps.2 hf (fun b hx q hq ↦ ((hb b hx).2 q hq).1) hw hL⟩

#guard_axioms witness_carried

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
