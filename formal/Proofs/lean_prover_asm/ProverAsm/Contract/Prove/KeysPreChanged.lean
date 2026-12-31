module

public import ProverAsm.Contract.Prove.StartStaticsAt
import ProverAsm.Runtime.X64.OutFrame
import ProverAsm.Heavy

/-!
# The precondition of `RandomState::new`'s contract in another memory (x86-64)

`keysPre_changed`, `rtPre_changed`: `KeysPre` and `RtPre` hold in each memory with the same bytes mapped that agrees with the first on the runtime's bytes, on its GOT slots and on what `KeysPre` reads with a value
(`valued`), if the statics are valid there. The 16 bytes at `.LCPI1124_0` are not in this list: the contract asks only that they are mapped.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (InRegions stackRegion)
open ProverX64V3Clmul.Shim.StartK (KeysPre)

public section

section
variable [Kraken.Labels]

/-- What the contract's precondition reads with a value. -/
@[expose] def valued : List (BitVec 64 × Nat) :=
  [ProverX64V3Clmul.Shim.ProgramNew.tablesRegion, (addrOf keysTlsIndexLabel, 16), (addrOf hrkDeviceVtable + 32#64, 8), (addrOf hrkOsTable, 24), (addrOf ".LJTI1119_0", 152), (addrOf ".LJTI1119_1", 152)] ++
    (hrkLibcSyms ++ ["getrandom", "open64"]).map fun l ↦ (gotAddr l, 8)

private theorem mem_tables : ProverX64V3Clmul.Shim.ProgramNew.tablesRegion ∈ valued := List.mem_append_left _ (.head _)
private theorem mem_idx : (addrOf keysTlsIndexLabel, 16) ∈ valued := List.mem_append_left _ (.tail _ (.head _))
private theorem mem_vt : (addrOf hrkDeviceVtable + 32#64, 8) ∈ valued := List.mem_append_left _ (.tail _ (.tail _ (.head _)))
private theorem mem_os : (addrOf hrkOsTable, 24) ∈ valued := List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))
private theorem mem_j0 : (addrOf ".LJTI1119_0", 152) ∈ valued := List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private theorem mem_j1 : (addrOf ".LJTI1119_1", 152) ∈ valued := List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private theorem jump_same {d d' : DataMem} {t : Label} {f : Nat → Label} (h : JumpAt d t f) (e : ∀ q, InRange (addrOf t) 152 q → d'.get? q = d.get? q) : JumpAt d' t f := fun i hi ↦ by
  obtain ⟨v, hv, h2⟩ := h i hi
  refine ⟨v, hv.of_agree fun j hj ↦ e _ ?_, h2⟩
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

end

/-- **`KeysPre` in a memory that agrees with the first on what the precondition reads with a value** (`valued`), with the same bytes mapped and valid statics. -/
theorem keysPre_changed [Host] {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ : RtState} {m m' : MachineData} {S : Nat} {objs : List (BitVec 64 × Nat)} (h : KeysPre SM tb σ m S)
    (hs : ProverX64V3Clmul.Shim.StartK.StartStatics σ m.dmem (stackRegion m S) objs) (hsp : rspOf m' = rspOf m) (hsome : ∀ p, (m'.dmem.get? p).isSome = (m.dmem.get? p).isSome)
    (hv : ∀ r ∈ valued, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q) (hr : RandomStatics m'.dmem) : KeysPre SM tb σ m' S := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hsc : ∀ p, scratchRet m' S p ↔ scratchRet m S p := fun p ↦ by unfold scratchRet; rw [hsp]
  have hsc' : ∀ p, scratch m' S p ↔ scratch m S p := fun p ↦ by unfold scratch; rw [hsp]
  have hmap : ∀ {a n}, Mapped m.dmem a n → Mapped m'.dmem a n := fun h i hi ↦ by rw [hsome]; exact h i hi
  have hw : ∀ {a : BitVec 64} {n o k v : Nat}, (a, n) ∈ valued → o + k ≤ n → ProverAsm.Runtime.WordAt m.dmem (a + BitVec.ofNat 64 o) k v →
      ProverAsm.Runtime.WordAt m'.dmem (a + BitVec.ofNat 64 o) k v := fun hm hk h ↦ h.of_agree fun i hi ↦ hv _ hm _ (by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega))
  have hw0 : ∀ {a : BitVec 64} {n v : Nat}, (a, n) ∈ valued → ProverAsm.Runtime.WordAt m.dmem a n v → ProverAsm.Runtime.WordAt m'.dmem a n v := fun hm h ↦
    h.of_agree fun i hi ↦ hv _ hm _ (ProverAsm.Runtime.inRange_add hi)
  have hgot : ∀ {l}, l ∈ hrkLibcSyms ++ ["getrandom", "open64"] → (gotAddr l, 8) ∈ valued := fun hl ↦ List.mem_append_right _ (List.mem_map_of_mem hl)
  have ht : ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem = ProverAsm.Statement.Build.X64.gPowBlocks m.dmem :=
    ProverX64V3Clmul.Shim.StartK.gPowBlocks_congr fun i hi ↦ hv _ mem_tables _ (ProverAsm.Runtime.inRange_add (n := 56) hi)
  have hst : ProverX64V3Clmul.Shim.StartK.staticsIn m'.dmem = ProverX64V3Clmul.Shim.StartK.staticsIn m.dmem := congrArg (ProverX64V3Clmul.Shim.StartK.staticRegions ++ ·) ht
  refine ⟨⟨hmap h1, hw (o := 8) (n := 16) mem_idx (by decide) h2, hmap h3, h4⟩, h5, fun i hi hx ↦ h6 i hi ((hsc _).1 hx), fun r hr ↦ ?_, fun σs stk objs' hs' d' hd ↦ ?_, fun p hp hx ↦
    h9 p hp (hst ▸ hx), ?_, h11⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h7 r hr
    exact ⟨hmap a1, a2, a3, fun i hi ↦ ⟨(a4 i hi).1, fun hx ↦ (a4 i hi).2.1 ((hsc _).1 hx), (a4 i hi).2.2⟩⟩
  · refine startStatics_same hs' fun r hr i hi ↦ hd _ ?_
    have hr : r ∈ ProverX64V3Clmul.Shim.StartK.staticsIn m.dmem := hst ▸ hr
    have hx := ProverAsm.Runtime.inRange_add (a := r.1) hi
    obtain ⟨b1, b2⟩ := hs.2.2.2 r hr
    rintro (hp | hp | hp | hp)
    · exact h9 _ hp ⟨r, hr, hx⟩
    · exact b2 i hi hp
    · exact ((hs.2.2.1 r hr).2.2 i hi).1 (Nat.lt_of_lt_of_le ((hsc' _).1 hp) (Nat.le_add_right S 8))
    · have h := hsome (r.1 + BitVec.ofNat 64 i)
      rw [b1 i hi, Option.isNone_iff_eq_none.mp hp] at h
      cases h
  · obtain ⟨-, c2, c3, ⟨c4, c5⟩, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := h10
    exact ⟨hr, hw0 mem_vt c2, hw (o := 16) (n := 24) mem_os (by decide) c3,
      ⟨fun l hl ↦ hw0 (hgot (List.mem_append_left _ hl)) (c4 l hl), c5.imp (hw0 (hgot (by simp))) (hw0 (hgot (by simp)))⟩, c6, c7,
      fun r hr ↦ ⟨(c8 r hr).1, fun i hi ↦ ⟨fun hx ↦ ((c8 r hr).2 i hi).1 ((hsc _).1 hx), ((c8 r hr).2 i hi).2⟩⟩, by rw [hsp]; exact c9, c10, hw0 (hgot (by simp)) c11,
      jump_same c12 (hv _ mem_j0), jump_same c13 (hv _ mem_j1), hmap c14, hmap c15, c16⟩

/-- `RtPre` with less stack, in a memory that differs off the runtime's bytes and off its GOT slots. -/
theorem rtPre_changed [Host] {rt : Runtime} {σ : RtState} {m m' : MachineData} {S S' : Nat} (h : RtPre rt S σ m) (hS : S' ≤ S) (hsp : rspOf m' = rspOf m)
    (hsome : ∀ p, (m'.dmem.get? p).isSome = (m.dmem.get? p).isSome) (ho : ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p)
    (hg : ∀ l ∈ runtimeSyms, ∀ q, InRange (gotAddr l) 8 q → m'.dmem.get? q = m.dmem.get? q) : RtPre rt S' σ m' := by
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6, h7⟩, h8⟩ := id h
  have hd : rspOf m' = rspOf m - BitVec.ofNat 64 0 := hsp.trans (BitVec.sub_zero _).symm
  have hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ.own) m.dmem m'.dmem := by
    rcases rtRel_cases with e | e <;> rw [e σ.own]
    · exact fun p hp ↦ (hsome p).trans hp
    · exact fun p _ hp ↦ (hsome p).trans hp
  have hg' : GotSlots σ m'.dmem := by
    refine ⟨fun l hl ↦ ?_, h6, h7⟩
    obtain ⟨g1, g2⟩ := h5 l hl
    exact ⟨g1.of_agree fun i hi ↦ hg l hl _ (ProverAsm.Runtime.inRange_add hi), g2⟩
  exact ProverAsm.Runtime.X64.OutFrame.rtpre_callee h (fsz := 0) hS hd hk (rt.inv_frame _ _ _ h2 ho) hg'

end

#guard_axioms keysPre_changed
#guard_axioms rtPre_changed

end ProverAsm.Contract.Prove.EntryImage
