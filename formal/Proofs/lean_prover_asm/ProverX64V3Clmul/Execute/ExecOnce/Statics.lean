module

public import ProverX64V3Clmul.Execute.ExecOnce.Image

/-!
# The read-only data `segments::run` reads, as `execute_once` carries them

`ExecOnceStatics σ d stk objs` is `execute_once`'s analogue of `start`'s `StartStatics`: the image's
read-only data that `segments::run` and its callees read (`SegRunImage`), and where they lie. Each
region of `segRunImageRegions` is data memory, does not wrap around, is apart from the GOT slots,
is none of the runtime's, and is `Apart` from the stack `stk`, the caller's objects `objs`, every
live block and `TABLE`. `execute_once`'s contract is to take it the way `StartPre` takes
`StartStatics`. Its proof carries the data to `segments::run`'s call by `ExecOnceStatics.frame`,
and `SegRunPlaced.of_statics` (`ExecOnce/Placed.lean`) turns them into `segments::run`'s
`SegRunImage` and `SegRunPlaced` there.

- `RegionIn r r'`: the range `r` lies inside `r'`; `apart_regionIn`: apart from `r'`, apart from
  `r`.
- `ExecOnceStatics.frame`: kept in memory that keeps the mapped bytes mapped and agrees on the
  regions, the runtime owning nothing new there, every new live block apart from the regions, a
  smaller stack, and each new object inside the old stack, an old object, or apart from the
  regions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

@[expose] public section

/-- The range `r` lies inside the range `r'`. -/
def RegionIn (r r' : Region) : Prop :=
  r'.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ r'.1.toNat + r'.2

/-- A range apart from `r'` is apart from a range inside it. -/
theorem apart_regionIn {a : BitVec 64} {n : Nat} {r r' : Region} (h : Apart a n r'.1 r'.2)
    (hw : RegionIn r r') : Apart a n r.1 r.2 := by
  unfold Apart at h ⊢
  unfold RegionIn at hw
  omega

/-- **The read-only data `segments::run` reads, where they lie**, the runtime at `σ`, the stack
`stk`, the caller's objects `objs`: what they hold (`SegRunImage`), and each region of
`segRunImageRegions` data memory, not wrapping around, apart from the GOT slots, none of the
runtime's, apart from the stack, the objects, every live block and `TABLE`. -/
structure ExecOnceStatics [Host] (σ : RtState) (d : DataMem) (stk : Region) (objs : List Region) :
    Prop where
  image : SegRunImage d
  mapped : ∀ r ∈ segRunImageRegions, Mapped d r.1 r.2
  noWrap : ∀ r ∈ segRunImageRegions, NoWrap r.1 r.2
  got : ∀ r ∈ segRunImageRegions, GotApart r.1 r.2
  notOwned : NotOwned σ segRunImageRegions
  offStack : ∀ r ∈ segRunImageRegions, Apart r.1 r.2 stk.1 stk.2
  offObjs : ∀ r ∈ segRunImageRegions, ∀ o ∈ objs, Apart r.1 r.2 o.1 o.2
  offLive : ∀ r ∈ segRunImageRegions, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2
  offTable : ∀ r ∈ segRunImageRegions, Apart r.1 r.2 (addrOf tableLabel) tableBytes

/-- **The data kept**: from `d` to memory `d'` that keeps the mapped bytes mapped and agrees on
the regions; from the runtime at `σ` to `σ'`, owning nothing new in the regions, each new live
block apart from them; to a stack `stk'` inside `stk` and objects `objs'`, each inside `stk`, one of
`objs`, or apart from the regions. -/
theorem ExecOnceStatics.frame [Host] {σ σ' : RtState} {d d' : DataMem} {stk stk' : Region}
    {objs objs' : List Region} (h : ExecOnceStatics σ d stk objs) (hk : Kept d d')
    (hd : ∀ p, InRegions segRunImageRegions p → d'.get? p = d.get? p)
    (hown : ∀ p, σ'.own p → σ.own p ∨ ¬ InRegions segRunImageRegions p)
    (hlive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ r ∈ segRunImageRegions, Apart r.1 r.2 b.1 b.2)
    (hstk : RegionIn stk' stk)
    (hobj : ∀ o ∈ objs', RegionIn o stk ∨ o ∈ objs ∨
      ∀ r ∈ segRunImageRegions, Apart r.1 r.2 o.1 o.2) :
    ExecOnceStatics σ' d' stk' objs' where
  image := h.image.of_agree hk hd
  mapped := fun r hr i hi ↦ hk _ (h.mapped r hr i hi)
  noWrap := h.noWrap
  got := h.got
  notOwned := fun p hp ho ↦ (hown p ho).elim (h.notOwned p hp) fun hn ↦ hn hp
  offStack := fun r hr ↦ apart_regionIn (h.offStack r hr) hstk
  offObjs := fun r hr o ho ↦ by
    rcases hobj o ho with hw | ho' | hap
    · exact apart_regionIn (h.offStack r hr) hw
    · exact h.offObjs r hr o ho'
    · exact hap r hr
  offLive := fun r hr b hb ↦ (hlive b hb).elim (h.offLive r hr b) fun hap ↦ hap r hr
  offTable := h.offTable

end

end ProverX64V3Clmul.Execute.ExecOnce
