module

public import ProverAsm.Contract.Prove.HoldWarm
public import ProverAsm.Contract.Prove.LayoutHeld
import ProverAsm.Heavy

/-!
# `layout_of`'s contract in a warm call

`WarmStart.layoutOf`: `prove_execution_to_build` and the theorems on it take `LayoutOfSpec` at the runtime that holds
the warm set. The warm set has the image's bytes, so this premise follows from `LayoutOfImageSpec` at `rt`, the contract
that is to be proved from the code of `layout_of`.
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

end

public section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {R : BitVec 64 → Prop} {tb cell pool wp : BitVec 64} {off T : Nat}
  {sc : Scratches} {rt : Runtime} {S : Nat}

/-- The warm set holds what `layout_of` reads. -/
theorem WarmStart.holdsLayout (W : WarmStart b R tb off T pool wp cell sc) :
    HoldsImage layoutImage (WarmStart.set b tb T pool wp sc) where
  link := W.image.link.of_sub layout_sub_prove
  file := W.image.file.of_sub layout_sub_prove
  held r hr q hq := by
    have hx : FixedByte q := ⟨r, layout_sub_prove.fixed hr, hq⟩
    exact ⟨.inr (.inl (.inl hx)), hole_isSome W.hole (fixedByte_isSome W.image hx)⟩

/-- **`layout_of`'s contract in a warm call**, from the contract that reads the image. -/
theorem WarmStart.layoutOf (W : WarmStart b R tb off T pool wp cell sc) (h : LayoutOfImageSpec rt S) :
    LayoutOfSpec (rt.hold (WarmStart.set b tb T pool wp sc)) S := layoutOfSpec_hold h W.holdsLayout

end

#guard_axioms WarmStart.holdsLayout
#guard_axioms WarmStart.layoutOf

end ProverAsm.Contract.Prove.EntryImage
