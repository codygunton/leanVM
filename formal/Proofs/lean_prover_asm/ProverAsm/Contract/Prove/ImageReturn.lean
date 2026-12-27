module

public import ProverAsm.Contract.Prove.ImageProject
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The immutable image at a return (draft for a review)

`CallImage` is `LoadedImage` without the statics' values: the linked addresses, the static bytes, the loader's words and
where the objects lie. It holds at a cold call and at a later one.

- `CallImage.after`: at a return, the static bytes and the loader's words are as at the entry. The frame of the return
  is enough: the output, the stack, the runtime's memory, the statics' memory `W` and bytes that were unmapped.
- `statics_same`, `topology_stays`: the frame of `Returns` (`Statement/Prove.lean`) has no `W`. With it a return keeps
  each writable static of the image, so after a cold call `TOPOLOGY` is still not detected at such a return. The code
  detects it on the first use of the pool. So two clauses conflict under the draft premise: `HeldApart`, which puts the
  statics off the runtime's memory, and that frame.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (TableDataAt OutRegion)

@[expose] public section

section
variable [Kraken.Labels] {I : Image} {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R W : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m : MachineData} {d d' : DataMem}

/-- **The image at a call**, cold or not: `LoadedImage` without the values of the statics. -/
structure CallImage (I : Image) (σ : RtState) (tb : BitVec 64) (off n unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  link : LinkOk I
  file : FileAt I m.dmem
  loader : LoaderAt I off m
  held : HeldApart I σ tb n unit R buf cap m

theorem LoadedImage.callImage (h : LoadedImage I σ tb off n unit R buf cap m) :
    CallImage I σ tb off n unit R buf cap m := ⟨h.link, h.file, h.loader, h.held⟩

/-! ## The objects' bytes -/

theorem part_fixed {p : Label × Nat × List UInt8} (hp : p ∈ I.parts) :
    (addrOf p.1 + BitVec.ofNat 64 p.2.1, p.2.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))

theorem jump_fixed {j : Label × List Label} (hj : j ∈ I.jumps) : (addrOf j.1, 4 * j.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩))))

theorem weak_fixed {l : Label} (hl : l ∈ I.weak) : (gotAddr l, 8) ∈ I.fixed :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_append_right _ hl, rfl⟩))

/-- **The static bytes survive** a change of memory that keeps the image's fixed bytes. -/
theorem FileAt.of_same (h : FileAt I d) (he : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) :
    FileAt I d' where
  table t ht :=
    ⟨fun i hi => (he _ (table_fixed ht) _ (ProverAsm.Runtime.inRange_add hi)).trans ((h.table t ht).1 i hi),
      (h.table t ht).2⟩
  part p hp i hi := (he _ (part_fixed hp) _ (ProverAsm.Runtime.inRange_add hi)).trans (h.part p hp i hi)
  slot s hs := (h.slot s hs).of_agree fun _ hk => he _ (slot_fixed hs) _ (ProverAsm.Runtime.inRange_add hk)
  jump j hj i hi := by
    obtain ⟨v, hv, e⟩ := h.jump j hj i hi
    refine ⟨v, hv.of_agree fun k hk => ?_, e⟩
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact he _ (jump_fixed hj) _ (ProverAsm.Runtime.inRange_add (show 4 * i + k < 4 * j.2.length by omega))

/-- **The loader's words survive** it too. -/
theorem LoaderAt.of_same {m' : MachineData} (h : LoaderAt I off m)
    (he : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q) : LoaderAt I off m' where
  got l hl := ProverAsm.Runtime.WordAt.of_agree (h.got l hl) fun _ hk =>
    he _ (got_fixed hl) _ (ProverAsm.Runtime.inRange_add hk)
  weak l hl := (h.weak l hl).imp
    (fun hw => ProverAsm.Runtime.WordAt.of_agree hw fun _ hk =>
      he _ (weak_fixed hl) _ (ProverAsm.Runtime.inRange_add hk))
    fun hw => ProverAsm.Runtime.WordAt.of_agree hw fun _ hk =>
      he _ (weak_fixed hl) _ (ProverAsm.Runtime.inRange_add hk)
  tls l hl := (h.tls l hl).of_agree fun k hk => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact he _ (tls_fixed hl) _ (ProverAsm.Runtime.inRange_add (show 8 + k < 16 by omega))
  scratch := h.scratch
  cxa := h.cxa

/-! ## The frame of a return -/

/-- **The bytes that a call may change**: the output's written words and buffer, the stack, the runtime's memory `own`,
the statics' memory `W`, and bytes that were unmapped at the entry `m`. `Returns` has the same bytes without `W`. -/
def RetFrame (n unit : Nat) (own W : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData)
    (p : BitVec 64) : Prop :=
  OutRegion (reg m .rsi) buf cap unit p ∨ InRange (rspOf m - BitVec.ofNat 64 n) n p ∨ own p ∨ W p ∨
    (m.dmem.get? p).isNone

/-- A byte of the image is not in the frame, but for the statics' memory. -/
theorem HeldApart.off_frame (h : HeldApart I σ tb n unit R buf cap m) {r : BitVec 64 × Nat}
    (hr : r ∈ I.fixed ++ I.writable) {q : BitVec 64} (hq : InRange r.1 r.2 q) (hW : ¬ W q) :
    ¬ RetFrame n unit σ.own W buf cap m q := by
  obtain ⟨hmap, hoff⟩ := h.held r hr
  obtain ⟨hown, -, hcall⟩ := hoff q hq
  rintro (hx | hx | hx | hx | hx)
  · rcases hx with hx | hx
    · have hx : InRange (reg m .rsi + BitVec.ofNat 64 16) 16 q := hx
      refine hcall (.inr (.inl ?_))
      unfold InRange at hx ⊢
      bv_omega
    · exact hcall (.inr (.inr (.inl hx)))
  · refine hcall (.inr (.inr (.inr ?_)))
    unfold scratchRet
    unfold InRange at hx ⊢
    omega
  · exact hown hx
  · exact hW hx
  · have hm := BarFix.mapped hmap hq
    rw [Option.isNone_iff_eq_none] at hx
    rw [hx] at hm
    cases hm

/-- **A return keeps the immutable image**: the static bytes and the loader's words, at the state `m'` of a return with
the frame `RetFrame`, for a statics' memory `W` that holds no fixed byte of the image. -/
theorem CallImage.after (h : CallImage I σ tb off n unit R buf cap m) {m' : MachineData}
    (hs : SameOutside m.dmem m'.dmem (RetFrame n unit σ.own W buf cap m))
    (hW : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → ¬ W q) : FileAt I m'.dmem ∧ LoaderAt I off m' := by
  have he : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq =>
    hs q (h.held.off_frame (List.mem_append_left _ hr) hq (hW r hr q hq))
  exact ⟨h.file.of_same he, h.loader.of_same he⟩

/-! ## The frame of `Returns` has no place for the statics -/

/-- **With the frame of `Returns`, a return keeps each writable static** of the image. The premise is that frame, as
`Statement/Prove.lean` spells it. -/
theorem statics_same (h : CallImage I σ tb off n unit R buf cap m)
    (hs : SameOutside m.dmem d' (fun p ↦ OutRegion (reg m .rsi) buf cap unit p ∨
      InRange (rspOf m - BitVec.ofNat 64 n) n p ∨ σ.own p ∨ (m.dmem.get? p).isNone)) :
    ∀ r ∈ I.writable, ∀ q, InRange r.1 r.2 q → d'.get? q = m.dmem.get? q := fun _ hr q hq =>
  hs q fun hx => h.held.off_frame (W := fun _ => False) (List.mem_append_right _ hr) hq id
    (hx.imp_right fun hx => hx.imp_right fun hx => hx.imp_right .inr)

/-- **After a cold call, `TOPOLOGY` is not detected** at a return with the frame of `Returns`. -/
theorem topology_stays (h : LoadedImage I σ tb off n unit R buf cap m) (hst : (topologyLabel, 24) ∈ I.statics)
    (ho : (topologyLabel, 16) ∈ I.onces)
    (hs : SameOutside m.dmem d' (fun p ↦ OutRegion (reg m .rsi) buf cap unit p ∨
      InRange (rspOf m - BitVec.ofNat 64 n) n p ∨ σ.own p ∨ (m.dmem.get? p).isNone)) (T : Nat) :
    ¬ TopologyAt T d' := by
  have h3 : ProverAsm.Runtime.WordAt d' (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 :=
    (h.first.once _ ho).of_agree fun i hi => by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact statics_same h.callImage hs (addrOf topologyLabel, 24) (List.mem_map.mpr ⟨_, hst, rfl⟩) _
        (ProverAsm.Runtime.inRange_add (show 16 + i < 24 by omega))
  rintro ⟨-, -, -, -, h0, -⟩
  exact absurd (h3.2.symm.trans h0.2) (by decide)

end

end

#guard_axioms CallImage.after
#guard_axioms statics_same
#guard_axioms topology_stays

end ProverAsm.Contract.Prove.EntryImage
