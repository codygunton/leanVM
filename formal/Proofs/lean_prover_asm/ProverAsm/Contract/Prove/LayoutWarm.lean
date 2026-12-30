module

public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Contract.Prove.HoldMore
public import ProverAsm.Contract.Prove.LayoutHeld
import ProverAsm.Heavy

/-!
# `layout_of`'s contract in a warm call

`WarmBaseAt.holdsLayout`: the warm set has the image's bytes that `layout_of` reads, and so has a larger set
(`HoldsImage.add`). So `prove_execution_to_build` and the theorems on it take `LayoutOfImageSpec` at `rt`, the contract
that is to be proved from the code of `layout_of` (`layoutOfSpec_hold`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit.X64 (Scratches)

public section
variable [Kraken.Labels] {I J : Image}

/-- Fewer objects, for the clauses that hold at every call. -/
theorem LinkOk.of_sub (h : LinkOk J) (hs : I.Sub J) : LinkOk I where
  noWrap r hr := h.noWrap r (hs.all hr)
  got r hr := h.got r (hs.all hr)
  off r hr w hw := h.off r (hs.fixed hr) w (hs.writable hw)
  align a ha := h.align a (hs.aligns ha)
  apart a ha b hb := h.apart a (hs.statics ha) b (hs.statics hb)
  gotOff r hr l hl := h.gotOff r (append_sub hs.readOnly (map_sub _ hs.tls) hr) l (append_sub hs.got hs.weak hl)
  tlsOff l hl r hr := h.tlsOff l (hs.tls hl) r (hs.readOnly hr)
  groups g hg := h.groups g (hs.groups hg)

theorem FileAt.of_sub {d : DataMem} (h : FileAt J d) (hs : I.Sub J) : FileAt I d where
  table t ht := h.table t (hs.tables ht)
  part p hp := h.part p (hs.parts hp)
  slot s hx := h.slot s (hs.slots hx)
  jump j hj := h.jump j (hs.jumps hj)

theorem ImageLink.of_sub {tb : BitVec 64} (h : ImageLink J tb) (hs : I.Sub J) : ImageLink I tb where
  link := h.link.of_sub hs
  cellsNoWrap r hr := h.cellsNoWrap r (hs.cells tb hr)
  cellsGot r hr := h.cellsGot r (hs.cells tb hr)
  cellsOff r hr c hc := h.cellsOff r (hs.all hr) c (hs.cells tb hc)
  cellsApart a ha b hb := h.cellsApart a (hs.locals ha) b (hs.locals hb)
  path := h.path

end

public section
variable [Host] {σ₀ : RtState} {m₀ : MachineData} {R : BitVec 64 → Prop} {tb cell pool wp buf : BitVec 64}
  {off n unit cap T : Nat} {sc : Scratches} {H : HoldSet} {E : BitVec 64 → Prop} {d : DataMem} {I : Image}

/-- The warm set holds what `layout_of` reads. -/
theorem WarmBaseAt.holdsLayout {cold : Option Nat} (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    :
    HoldsImage layoutImage (warmHold σ₀ tb T pool wp sc m₀.dmem) where
  link := W.image.link.of_sub layout_sub_proveAll
  file := W.image.file.of_sub layout_sub_proveAll
  held r hr q hq := by
    have hx : FixedByte q := ⟨r, layout_sub_proveAll.fixed hr, hq⟩
    exact ⟨.inr (.inl (.inl hx)), hole_isSome W.hole (fixedByte_isSome W.image hx)⟩

/-- More held bytes, in a memory `d` where the first ones are as before, hold the image too. -/
theorem HoldsImage.add (h : HoldsImage I H) (hs : ∀ q, H.F q → d.get? q = H.d₀.get? q) : HoldsImage I (H.add E d) where
  link := h.link
  file := h.file.of_same fun r hr q hq ↦ hs q (h.held r hr q hq).1
  held r hr q hq := ⟨.inl (h.held r hr q hq).1, (h.held r hr q hq).2⟩

end

#guard_axioms WarmBaseAt.holdsLayout
#guard_axioms HoldsImage.add

end ProverAsm.Contract.Prove.EntryImage
