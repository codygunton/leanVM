module

public import ProverAsm.Bus.X64.Products.R.Facts

/-!
# `gkr::prove_products_with`: the layers' loop's invariant

From `LH`'s exit on, the code runs `while layer > 0` over the trees' layers, the point `Vec` in
registers or words (its capacity, pointer and length), the three values at `2944(%rsp)`. The spec's
walk is `gkrLayersA` from `D` levels above the leaves down (`afterRoots`); after it has walked to `n`
levels, at the state `s`, what remains of `productsA` is `fromLayer a n s`.

- `fromLayer`: the rest of `productsA` from `n` levels above the leaves, the walk's state `s`;
  `afterRoots` is it from `D` with the roots (`afterRoots_eq`), and at `0` it returns the point and
  the values (`fromLayer_zero`);
- `PointAt`: the point's `Vec` holding `s.point`, its block (none at capacity `0`) live, handed out
  during the call as the result's `Owned` asks, none of the call's blocks (`CallBlk`) nor the proof's;
- `PLoop`: at the loop's head (`lp`, `.LBB384_177`, directive 1435), the layer ghost 152: `PR` with
  `fromLayer` at the layer and `PointAt` (ghosts 150, 151 the point's capacity and pointer, 153 its
  length) at the runtime's state, the values at 2944.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **What remains of `productsA`** from the layers `n` levels above the leaves, the walk's state
`s`: the rest of the walk, then the point and the values. -/
def fromLayer (a : ProductsArgs) (n : Nat) (s : GkrState) : Script (List E × List E) :=
  ((gkrLayersA (treeLayers a.D (a.P 0)) (treeLayers a.D (a.P 1)) (treeLayers a.D (a.P 2)) n s).bind
    fun s => .ret (root a 2, s.point, s.values)).bind fun g => .ret g.2

/-- `afterRoots` is the walk from the roots, `D` levels above the leaves. -/
theorem afterRoots_eq (a : ProductsArgs) :
    afterRoots a = fromLayer a a.D ⟨[root a 0, root a 0, root a 2], []⟩ := rfl

/-- At the leaves the walk is done: the point and the values. -/
theorem fromLayer_zero (a : ProductsArgs) (s : GkrState) : fromLayer a 0 s = .ret (s.point, s.values) := rfl

/-- **The run done**: at the leaves, `productsA` ran to the walk's point and values, the sponge `sp`,
the bytes sent. -/
theorem Rest.done {a : ProductsArgs} {s : GkrState} {sp : Sponge} {bytes : List UInt8}
    (h : Rest a (fromLayer a 0 s) sp bytes) :
    transcriptRun (productsA a.D a.P) a.ps.sponge = some ((s.point, s.values), sp, bytes) := by
  unfold Rest at h
  rw [h, fromLayer_zero]
  simp [transcriptRun]

/-- **The point's `Vec`** (capacity `cap`, pointer `p`) holding `xs`, at the runtime's `σ`: its block
none when the capacity is `0`, else a live block handed out during the call (`Handed`, from the
runtime's memory, unmapped memory or what the call may free, as the result's `Owned` asks), none of
the call's blocks (`CallBlk`) and not the proof's block. -/
def PointAt [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches)
    (a : ProductsArgs) (cap p : BitVec 64) (xs : List E) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  xs.length ≤ cap.toNat ∧ EsAt d.dmem p xs ∧
    (cap = 0 ∨ (p, 24 * cap.toNat) ∈ σ.live ∧ Handed S σ0 σ (a.freed T sc) m0 d p (24 * cap.toNat) ∧
      ¬CallBlk T sc a g d (p, 24 * cap.toNat) ∧
      ∀ h : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 h.cap.toNat →
        WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 h.ptr.toNat → (p, 24 * cap.toNat) ∉ h.block 1)

/-- The point's `Vec` with no block: capacity `0`, the point empty. -/
theorem PointAt.empty [Kraken.Labels] {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat} {sc : Scratches}
    {a : ProductsArgs} (p : BitVec 64) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) :
    PointAt S σ0 m0 T sc a 0 p [] σ g d :=
  ⟨Nat.zero_le _, ⟨by unfold NoWrap; simp; exact (p.isLt).le, fun i hi => absurd hi (by simp)⟩, .inl rfl⟩

/-- **The point's `Vec` across writes to the stack** (`R` in the entry's stack, missing the proof's
header), under ghosts whose blocks of the call's were blocks of the call's before (`hcb`, as `PR.stack`
gives). -/
theorem PointAt.stack [Kraken.Labels] {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat} {sc : Scratches}
    {a : ProductsArgs} {cap p : BitVec 64} {xs : List E} {σ : RtState} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PointAt S σ0 m0 T sc a cap p xs σ g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ x, R x → scratchRet m0 S x)
    (hhdr : ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i)))
    (hcb : ∀ b, CallBlk T sc a g' d' b → CallBlk T sc a g d b) : PointAt S σ0 m0 T sc a cap p xs σ g' d' := by
  obtain ⟨hle, hes, hc⟩ := h
  have hs' : SameOutside d'.dmem d.dmem R := fun q hq => (hs q hq).symm
  refine ⟨hle, EsAt.keep hes hs fun i hi hr => ?_, hc.imp_right fun ⟨hl, hh, hnc, hpr⟩ => ⟨hl, ?_, fun h => hnc (hcb _ h),
    fun hv w0 w8 => hpr hv (ProverAsm.Transcript.X64Tier.WordAt.keep w0 hs' fun i hi => by
      rw [addr_add]; exact hhdr i (by omega))
      (ProverAsm.Transcript.X64Tier.WordAt.keep w8 hs' fun i hi => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr _ (by omega))⟩⟩
  · rcases hc with h0 | ⟨-, hh, -⟩
    · rw [h0] at hle; simp at hle; subst hle; simp at hi
    · exact (hh.2.2 i (by omega)).2.2 (hR _ hr)
  · exact ⟨fun i hi => hk _ (hh.1 i hi), hh.2.1, hh.2.2⟩

/-- **At the layers' loop's head** (`lp`), `s` the walk's state, the transcript at the sponge `sp`
after the bytes `bytes`: the layer (ghost 152) between `1` and `D`; `PR` with what remains of
`productsA` from the layer (`fromLayer`), the `ProverState` holding `sp`, and the point's `Vec`
(ghosts 150, 151; its length ghost 153) holding the walk's point (`PointAt`); the walk's values at
`2944(%rsp)`; the layer `D` or even (the binary layer only first), the point one coordinate per level
walked, at the layer `D` the point's `Vec` the empty one of capacity `0` (`bin`'s), three values. -/
def PLoop [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (s : GkrState) (sp : Sponge)
    (bytes : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (fromLayer a (g 152).toNat s) sp bytes sp g d
      (fun σ g d => PointAt S σ0 m0 T sc a (g 150) (g 151) s.point σ g d) (some (g 152).toNat) ∧
    0 < (g 152).toNat ∧ (g 152).toNat ≤ a.D ∧ (g 153).toNat = s.point.length ∧
    EsAt d.dmem (g 24 + BitVec.ofNat 64 2944) s.values ∧ ((g 152).toNat = a.D ∨ (g 152).toNat % 2 = 0) ∧
    s.point.length = a.D - (g 152).toNat ∧ ((g 152).toNat = a.D → g 150 = 0) ∧ s.values.length = 3

end

end ProverAsm.Bus.X64.Products.R
