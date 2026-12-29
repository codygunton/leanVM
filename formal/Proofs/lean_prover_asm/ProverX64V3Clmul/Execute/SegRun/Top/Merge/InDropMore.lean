module

public import ProverX64V3Clmul.Execute.Ends.DropPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropPart

/-!
# Part of `InDrop` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDrop`:
`of_held`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (outBytes)

@[expose] public section

/-- **The drops' site from the outputs held** (`OutsHeld`), the blocks `xb` freed first. -/
theorem DropSite.of_held [Host] {c : Ctx} {yp : WalkState GPow} {L : Nat} {ob : BitVec 64}
    {obl : Nat → List Region} {own xb lv : List Region} {σ : RtState} {tb : Option GPowHdr}
    {d : DataMem} (hs : Sofar c σ lv tb d) (he : RunEnv c σ tb d) (hown : ∀ b ∈ own, b ∈ lv)
    (hob : (ob, outBytes * L) ∈ own) (hO : OutsHeld c yp own ob obl L d) (hx : ∀ b ∈ xb, b ∈ lv)
    (hxo : ∀ b ∈ xb, b ∉ own)
    (hxk : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → ¬ InRegions xb q) :
    DropSite c L ob obl xb lv σ tb d where
  sofar := hs
  env := he
  block := hown _ hob
  low := (hs.apart.2.2 _ (hs.live_of_lv (hown _ hob))).2.2.2.2.2
  sub := fun i hi b hb ↦ hown b (hO.sub i hi hb)
  fresh := hO.fresh
  apart := hO.apart
  kitOff := hO.kitOff
  xSub := hx
  xOff := fun b hb ↦ ⟨fun e ↦ hxo b hb (e ▸ hob), fun i hi hbi ↦ hxo b hb (hO.sub i hi hbi)⟩
  xKit := hxk

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
