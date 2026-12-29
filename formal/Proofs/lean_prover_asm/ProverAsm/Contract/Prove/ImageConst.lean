module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Contract.Prove.HoldWarm
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.GPowersSite
import ProverAsm.Heavy

/-!
# The constant that the build's first dispatch reads

`layout::build` dispatches the filling of `g_pow`'s powers. Its closure reads the 16-byte constant `.LCPI766_0`
(`gPowersConst`) while the pool's threads run. So the build asks that no byte of it is one that the fragment or a thread
writes. The image has the constant (`gPowersTables`), and `HeldTo` keeps each byte of the image:

- `gPowersConst_word`, `gPowersConst_align`: its word and its alignment, from the image;
- `gPowersConst_off`: the clause of the build's precondition, at any state where `HeldTo` holds and the pool is ready.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable {cold : Option Nat}
variable [Kraken.Labels] {S T : Nat} {σ σe : RtState} {pool wp cell tb : BitVec 64} {off n unit : Nat}
  {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {sc : Scratches} {rs : List (BitVec 64 × Nat)}
  {m me mE : MachineData} {d : DataMem}

/-! ## The heap blocks of the pool -/

theorem poolMem_live (hP : PoolAtStart cold σ T pool wp cell sc d) {q : BitVec 64} (h : PoolMem pool wp T d q) :
    ∃ b ∈ σ.live, InRange b.1 b.2 q := by
  obtain ⟨hT, hq⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := hP.live hT
  rcases hq with hq | hq | ⟨i, hi, ho, hq⟩
  · exact ⟨_, h1, hq⟩
  · exact ⟨_, h2, hq⟩
  · exact ⟨_, (h3 i hi ho).1, inRange_parker hq⟩

theorem line_live (hP : PoolAtStart cold σ T pool wp cell sc d) {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) : lineBlock (sc.lines i) ∈ σ.live := by
  refine (hP.tls i hi).2.1 (Nat.pos_of_ne_zero fun h0 => ?_)
  have h : (q - (sc.lines i).1).toNat < lineBytes * (sc.lines i).2 := h
  rw [h0, Nat.mul_zero] at h
  exact Nat.not_lt_zero _ h

/-! ## The constant -/

omit [Kraken.Labels] in
theorem gPowers_mem : gPowersTables.head (by decide) ∈ proveImageAll.tables := by
  refine List.mem_append_right _ ?_
  show _ ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  exact List.mem_append_right _ (List.head_mem _)

theorem gPowers_fixed : (addrOf gPowersConst, 16) ∈ proveImageAll.fixed := table_fixed gPowers_mem

/-- **The constant's word**, in a memory with the image's bytes. -/
theorem gPowersConst_word (h : FileAt proveImageAll d) :
    ProverAsm.Runtime.WordAt d (addrOf gPowersConst) 16 gPowersConstWord := by
  have hb : ∀ i < 16, d.get? (addrOf gPowersConst + BitVec.ofNat 64 i) =
      some ((gPowersTables.head (by decide)).2.getD i 0) := fun i hi => by
    refine ((h.table _ gPowers_mem).1 i hi).trans (congrArg some ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  refine ⟨fun i hi => by rw [hb i hi]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun i => ((gPowersTables.head (by decide)).2.getD i 0).toNat * 256 ^ i) fun i hi => by
    rw [hb i (List.mem_range.mp hi)]
    rfl]
  decide +kernel

theorem gPowersConst_align (h : LinkOk proveImageAll) : (addrOf gPowersConst).toNat % 16 = 0 :=
  h.align (gPowersConst, 16) (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- **The constant is off all that the build's fragment and the pool's threads write**: the stack with the frame, the
GOT
slots, the scratches, the pool's bytes and its threads', and the live blocks `rs`. `mE` is the state `m` with RSP at the
end of the frame, as the fragment's own proof writes the first clause. -/
theorem gPowersConst_off (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hH : HeldTo me S σ T sc m)
    (hP : PoolAtStart cold σ T pool wp cell sc m.dmem) (hstk : StackOk m S) (hS : 8 ≤ S) (hnw : NoWrap (rspOf m) 2888)
    (hrs : ∀ b ∈ rs, b ∈ σ.live) (hE : rspOf mE = rspOf m + 2880#64) :
    ∀ q, InRange (addrOf gPowersConst) 16 q → ¬ scratchRet mE (S + 2880) q ∧ GotApart q 1 ∧
      ¬ InRegions (sc.regions T) q ∧ ¬ PoolBytes σ T pool wp cell sc.tbs m.dmem q ∧ ¬ InRegions rs q := by
  intro q hq
  have hF : FixedByte q := ⟨_, gPowers_fixed, hq⟩
  have hlive : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := (hH.heap q hF).2
  have hT1 : 0 < T := hP.pos
  have hstat : ∀ l ∈ proveImageAll.statics, ¬ InRange (addrOf l.1) l.2 q := fun l hl hx =>
    h.link.off _ gPowers_fixed (addrOf l.1, l.2) (List.mem_map.mpr ⟨l, hl, rfl⟩) q hq hx
  have hready : ∀ l ∈ readyStatics, ¬ InRange (addrOf l.1) l.2 q := fun l hl =>
    hstat l (proveImageAll_statics.statics l hl)
  refine ⟨fun hx => ?_, (h.link.got _ (List.mem_append_left _ gPowers_fixed)).at_byte hq, fun ⟨r, hr, hx⟩ => ?_, ?_,
    fun ⟨b, hb, hx⟩ => hlive b (hrs b hb) hx⟩
  · have hS0 := hstk.1
    have hsub := Fragment.sub_toNat hS0
    unfold NoWrap at hnw
    unfold scratchRet at hx
    have e : rspOf mE - BitVec.ofNat 64 (S + 2880) = rspOf m - BitVec.ofNat 64 S := by
      rw [hE, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 S = s
      bv_omega
    have hn : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 2880 + 8) := by
      unfold NoWrap
      rw [hsub, Nat.add_assoc S, ← Nat.add_assoc, Nat.sub_add_cancel hS0]
      exact hnw
    rw [e, NativeRustcX64.Sym.inRange_iff hn, hsub, Nat.add_assoc S, ← Nat.add_assoc, Nat.sub_add_cancel hS0] at hx
    obtain ⟨hx1, hx⟩ := hx
    have hx : q.toNat < (rspOf m).toNat + 2888 := hx
    by_cases hlt : q.toNat < (rspOf m).toNat
    · refine (hH.stack q hF).1 ?_
      unfold scratch
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub]
      omega
    · refine (hH.stack q hF).2 ?_
      have h8 : 8 ≤ (rspOf m).toNat := Nat.le_trans hS hS0
      unfold Fragment.InFrag
      rw [NativeRustcX64.Sym.inRange_iff (by rw [Fragment.fragBase_toNat h8]; omega), Fragment.fragBase_toNat h8]
      omega
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hH.workers i hi q (.inl hx) hF
    · obtain rfl := List.mem_singleton.mp hr
      exact hlive _ (line_live hP hi hx) hx
  · rintro ((hx | hx | hx | hx | hx) | (⟨i, hi, ⟨h2, -, ho, hx⟩ | hx⟩ | ⟨h2, ⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩⟩))
    · obtain ⟨b, hb, hx⟩ := poolMem_live hP hx
      exact hlive b hb hx
    · exact hready (topologyLabel, 24) (by decide +kernel) (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide))
    · exact hready (poolLabel, 16) (by decide +kernel) (Nat.lt_of_lt_of_le hx (show poolStaticBytes ≤ 16 by decide))
    · exact hH.workers 0 hT1 q (.inr (.inl (hP.cellEq ▸ hx))) hF
    · exact hready (globalPanicCountLabel, 8) (by decide +kernel) hx
    · exact hlive _ ((hP.live h2).2.2.1 i hi ho).1 hx
    · exact hH.workers i hi q (.inr (.inl hx)) hF
    · exact hlive _ ((hP.live h2).2.2.2 i h0 hi).1 hx
    · exact hH.workers i hi q (.inr (.inr ⟨h0, hx⟩)) hF
    · exact hstat l (proveImageAll_statics.starts l hl) hx

end

end

#guard_axioms gPowersConst_word
#guard_axioms gPowersConst_align
#guard_axioms gPowersConst_off

end ProverAsm.Contract.Prove.EntryImage
