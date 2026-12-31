module

public import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Heavy

/-!
# The linked addresses with all objects of a group pairwise apart

`LinkOk` lets two tables of equal bytes of one group be at one address (`GroupApart`). `LinkOkPairwise` asks that all objects of a group are pairwise apart, in the same words else. It asks more:
`LinkOkPairwise.linkOk`, `ImageLinkPairwise.imageLink`. A linker that puts equal constants at one address can make it false.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (tableRegions)

@[expose] public section

variable [Kraken.Labels]

/-- **`LinkOk` with the objects of a group pairwise apart.** -/
structure LinkOkPairwise (I : Image) : Prop where
  noWrap : ∀ r ∈ I.fixed ++ I.writable, NoWrap r.1 r.2
  got : ∀ r ∈ I.fixed ++ I.writable, GotApart r.1 r.2
  off : ∀ r ∈ I.fixed, ∀ w ∈ I.writable, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q
  align : ∀ a ∈ I.aligns, (addrOf a.1).toNat % a.2 = 0
  apart : ∀ a ∈ I.statics, ∀ b ∈ I.statics, a ≠ b → Apart (addrOf a.1) a.2 (addrOf b.1) b.2
  gotOff : ∀ r ∈ I.readOnly ++ I.tls.map (fun l ↦ (addrOf l, 16)), ∀ l ∈ I.got ++ I.weak,
    Apart r.1 r.2 (gotAddr l) 8
  tlsOff : ∀ l ∈ I.tls, ∀ r ∈ I.readOnly, Apart (addrOf l) 16 r.1 r.2
  groups : ∀ g ∈ I.groups,
    (tableRegions g.1 ++ g.2.map fun s : Label × Nat ↦ (addrOf s.1 + BitVec.ofNat 64 s.2, 8)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2

/-- **`ImageLink` with `LinkOkPairwise`.** -/
structure ImageLinkPairwise (I : Image) (tb : BitVec 64) : Prop where
  link : LinkOkPairwise I
  cellsNoWrap : ∀ r ∈ I.cells tb, NoWrap r.1 r.2
  cellsGot : ∀ r ∈ I.cells tb, GotApart r.1 r.2
  cellsOff : ∀ r ∈ I.fixed ++ I.writable, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q
  cellsApart : ∀ a ∈ I.locals, ∀ b ∈ I.locals, a ≠ b →
    ∀ q, InRange (tb + addrOf a.1) a.2 q → ¬ InRange (tb + addrOf b.1) b.2 q
  path : addrOf hrkPathError ≠ 0

end

public section

variable [Kraken.Labels] {I : Image} {tb : BitVec 64}

theorem LinkOkPairwise.linkOk (h : LinkOkPairwise I) : LinkOk I :=
  { h with groups := fun g hg ↦ .of_pairwise (h.groups g hg) }

theorem ImageLinkPairwise.imageLink (h : ImageLinkPairwise I tb) : ImageLink I tb :=
  { h with link := h.link.linkOk }

end

#guard_axioms ImageLinkPairwise.imageLink

end ProverAsm.Contract.Prove.EntryImage
