module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.PagesGrow

/-!
# `Mem::reserve` (x86-64): the pages pushed, as a run on the `Mem`

`pagesPush`: a run that pushed zeroed pages and left `used` alone is a run on the `Mem` (`MemCallPost`), as
`Mem::grow`'s (`Swap.memGrow_run`), which also sets `used`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Swap

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt inRange_of_off wAgree0 CellAt.agree VecHdrAt.agree
  vec_elem_agree)
open ProverX64V3Clmul.Execute.SegRun (PagesAt CellAt cellAddr cellBytes pageCells)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## The push -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {hm : MemHdrs} {x : Mem GPow}
  {tb : Option GPowHdr} {m m' : MachineData} {h' : VecHdr} {ps : List (BitVec 64)}

/-- **Pages pushed**: the run from `m` to `m'` swapped the page table's block for `h'`'s and the zeroed pages `ps`, and
left `used` as it was. -/
theorem pagesPush (P : MemCallPre0 rt (S + Grow.growFrame) σ (reg m .rdi) hm x tb m) (hlk : ∀ c, ∀ q ∈ x.links c, q < x.used)
    (hrt : RtPostRel rt (S + Grow.growFrame) σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨
      InRange (reg m .rdi + 736#64) 8 p ∨ InRegions (hm.pt.block 8) p) (InRegions (hm.pt.block 8)) m m')
    (hiff : ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ hm.pt.block 8) ∨ b ∈ h'.block 8 ∨ b ∈ ps.map (·, Grow.pageBytes))
    (hno : NotOwned σ' [(reg m .rdi, Grow.memBytes)]) (hdf : m'.df = false) (hnd : ps.Nodup)
    (hne : ∀ p ∈ ps, (p, Grow.pageBytes) ∉ h'.block 8)
    (hsrc : ∀ q, InRegions (h'.block 8 ++ ps.map (·, Grow.pageBytes)) q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (hm.pt.block 8) q)
    (hused : WordAt m'.dmem (reg m .rdi + 736#64) 8 x.used)
    (hhdr : ProverAsm.Statement.RawVec.RawVecAt m'.dmem (reg m .rdi) h')
    (hlen : WordAt m'.dmem (reg m .rdi + 16#64) 8 (x.pages + ps.length)) (hle : x.pages + ps.length ≤ h'.cap.toNat)
    (hcap : 8 * h'.cap.toNat < 2 ^ 63) (hal : h' = hm.pt ∨ h'.ptr.toNat % 8 = 0) (hpos : 0 < ps.length)
    (hold : BytesAt m'.dmem h'.ptr (NativeRustcX64.bytesOf m.dmem hm.pt.ptr (8 * x.pages)))
    (hnew : ∀ i (hi : i < ps.length), WordAt m'.dmem (h'.ptr + BitVec.ofNat 64 (8 * (x.pages + i))) 8 ps[i].toNat ∧
      BytesAt m'.dmem ps[i] (List.replicate Grow.pageBytes 0)) :
    MemCallPost rt (S + Grow.growFrame) σ (reg m .rdi) hm x tb { x with pages := x.pages + ps.length } (fun _ ↦ False) []
      (fun _ _ ↦ True) m m' := by
  have hform : h'.ptr ≠ 0 ∧ h'.ptr.toNat % 8 = 0 := hal.elim (fun e ↦ e ▸ P.full.ptForm) fun e ↦ by
    have hbn : (h'.ptr, 8 * h'.cap.toNat) ∈ h'.block 8 := by
      have hc : h'.cap ≠ 0 := fun h0 ↦ by
        have h00 : h'.cap.toNat = 0 := by rw [h0]; rfl
        omega
      unfold VecHdr.block
      rw [ite_eq_right hc]
      exact List.mem_singleton_self _
    exact ⟨(hrt.2.2.1.2.2 _ ((hiff _).2 (.inr (.inl hbn)))).2.2.1, e⟩
  have R := growRun P hrt hiff hno hdf hnd hne hsrc
  have hnwM := P.noWrap
  have hnot : ∀ i < memBytes, 24 ≤ i → (i < 736 ∨ 744 ≤ i) →
      ¬ growW (reg m .rdi) (reg m .rdi + BitVec.ofNat 64 i) := fun i hi h1 h2 hw ↦ by
    rcases hw with hw | hw
    · refine struct_not_in (o := 0) (k := 24) hnwM hi (by decide) (.inr (by omega)) ?_
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact struct_not_in (o := 736) (k := 8) hnwM hi (by decide) (by omega) hw
  have hK : ∀ {r}, r ∈ tailRegs hm x → AgreeAt m.dmem m'.dmem r.1 r.2 := fun hr ↦
    R.keep_agree P (List.mem_append_right _ hr)
  have hpages : PagesAt m'.dmem (reg m .rdi) h' (grownPg hm.pg x.pages ps) (x.pages + ps.length) x.cells :=
    growPages P.full.mem.pages P.full.fresh hhdr hlen hle hold hnew fun i hi ↦
      R.keep_agree P (r := (hm.pg i, pageBytes)) (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  have hreads : MemReadsAt m'.dmem (reg m .rdi + 24#64) hm.rd x.unwrittenReads := by
    obtain ⟨hrd, hrde⟩ := P.full.reads
    refine ⟨VecHdrAt.agree hrd (R.struct_agree P (o := 24) (k := 24) (by decide) fun i h1 h2 ↦
      hnot i (by unfold memBytes; omega) h1 (.inl (by omega))), fun i hi ↦ wAgree0 (hrde i hi)
      (vec_elem_agree (fun r hr ↦ hK (by simp [tailRegs, hr])) hrd.2.2.2 hi) (by decide)⟩
  have hfull := P.full.regrow (fun h0 ↦ (P.emptyGroup h0).2.1) (fun i hi h1 h2 ↦ R.struct_same P hi (hnot i hi (by
      omega) h2))
    (fun r hr ↦ hK (by simp [tailRegs, hr])) (fun r hr ↦ hK (by simp [tailRegs, hr]))
    (fun r hr ↦ hK (by simp [tailRegs, hr])) (R.empty_agree P) hpages (Nat.le_add_right _ _) hcap hform hused hlk
    (Nat.le_trans P.full.mem.usedLe (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) hreads
  exact MemCallPost.of_swap P R hfull (blocks_grown hm x h' ps x.used) rfl rfl trivial

end

end

end ProverX64V3Clmul.Execute.WalkMem.Swap
