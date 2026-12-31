module

public import ProverAsm.Runtime.X64.Eprint.PoolSite
public import ProverAsm.Runtime.X64.PoolInit.TurnTail
import ProverAsm.Heavy

/-!
# The message for a refused worker thread, from the closure's entry

`Site` (`Site.lean`) is what `__eprint` needs of the state at the call. Here it comes from the run of the closure up to there:

- `StderrEntry`: what the closure's entry has of `stderr` and of the image's words for the message, besides `ClosurePre` and `SpawnReady`.
- **`site_of_run`**: `Site` and `PoolMsg` at the way after a refused thread, from the run's effect `Fr`, which writes what a turn writes (`VT`) and
  `OS_FUNCTIONS`. The ids of the threads, which the run draws, are a premise on the state there.
- **`site_of_turn`**: the same for a turn (`TurnAt`).
-/

namespace ProverAsm.Runtime.Eprint.PoolSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff not_isNone_of_isSome)

@[expose] public section

/-- A region that neither the closure's run nor `__eprint` writes. -/
def EntryRead [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  ReadOnly Sc σ c P tb m r ∧ ∀ q, InRange r.1 r.2 q → ¬ InRegions (eprintStatics tb) q

/-- **What the closure's entry has for a message on `stderr`**: `stderr` free and kept by the run; the statics that `__eprint` writes, off the
stack and none of the runtime's; the image's words and the message's constants. -/
structure StderrEntry [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (cst : List (BitVec 64 × List UInt8)) : Prop where
  free : StderrFree m.dmem
  kept : ReadOnly Sc σ c P tb m (addrOf stderrLabel, 24) ∧ ∀ q, InRange (addrOf stderrLabel) 24 q → ¬ InRange (addrOf hrkOsFunctions) 8 q
  statics : ∀ r ∈ eprintStatics tb, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ¬ scratchRet m (Sc + 736) q
  apart : (eprintStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  index : EntryRead Sc σ c P tb m (addrOf idIndexLabel, 16) ∧ WordAt m.dmem (addrOf idIndexLabel + 8#64) 8 0
  words : ∀ w ∈ writerWords, EntryRead Sc σ c P tb m (w.1, 8) ∧ WordAt m.dmem w.1 8 w.2.toNat
  digits : EntryRead Sc σ c P tb m (addrOf fmtDigitsLabel, 200)
  consts : ∀ x ∈ (addrOf poolTemplateLabel, fmtTemplate poolPieces) :: cst, EntryRead Sc σ c P tb m (x.1, x.2.length) ∧ BytesAt m.dmem x.1 x.2

end

public section

variable [Kraken.Labels] {rt : Runtime} {Sc S : Nat} {σ σ1 : RtState} {c P tb : BitVec 64} {T : Nat} {m d : MachineData} {W : BitVec 64 → Prop}
  {cst : List (BitVec 64 × List UInt8)}

/-- **The state after a refused thread**, from the run up to it. -/
theorem site_of_run (h : ClosurePre rt Sc σ c P T m) (hE : StderrEntry Sc σ c P tb m cst) (hf : Fr rt σ σ1 W m d)
    (hW : ∀ q, W q → VT Sc σ c P tb m q ∨ InRange (addrOf hrkOsFunctions) 8 q) (hdf : d.df = false) (hr : rspOf d = fb m + 8#64) (hS : S ≤ Sc)
    (hids : wordOf d.dmem (idCell tb) 8 = 0 → wordOf d.dmem (addrOf counterLabel) 8 + 1 < 2 ^ 64) :
    Site rt S σ1 tb 272 d ∧ PoolMsg σ1 S tb d cst := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have hal := h.al
  have hfb := fb_toNat h.rtp
  have hr' : (rspOf d).toNat = (rspOf m).toNat - 728 := by
    rw [hr, show fb m + 8#64 = fb m + BitVec.ofNat 64 8 from rfl, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  have hsc : ∀ {p}, scratchRet d (S + 8) p ∨ InRange (rspOf d) 272 p → scratchRet m (Sc + 736) p := fun {p} hp ↦ by
    rw [sr_iff h.rtp]
    rcases hp with hp | hp
    · rw [scratchRet_iff (by omega) (by omega)] at hp
      omega
    · rw [Sym.inRange_iff (by omega)] at hp
      omega
  -- a byte off the stack that was data memory and not the runtime's
  have off : ∀ {p}, (m.dmem.get? p).isSome → ¬ σ.own p → ¬ scratchRet m (Sc + 736) p → SiteOff σ1 S 272 d p := fun hm ho hs ↦
    ⟨hf.1 _ (fun h' ↦ h'.elim ho id) hm, frame_own hf hm ho, fun hp ↦ hs (hsc (.inl hp)), fun hp ↦ hs (hsc (.inr hp))⟩
  -- a byte that the run does not write
  have ro : ∀ {r : BitVec 64 × Nat}, ReadOnly Sc σ c P tb m r → ∀ {q}, InRange r.1 r.2 q → SiteOff σ1 S 272 d q ∧
      (¬ InRange (addrOf hrkOsFunctions) 8 q → d.dmem.get? q = m.dmem.get? q) := fun {r} hr {q} hq ↦ by
    obtain ⟨-, -, h3, h4⟩ := hr
    have hm : (m.dmem.get? q).isSome := mapped_inRange h3 hq
    have ho : ¬ σ.own q := fun h' ↦ (h4 q hq).1 (.inl (.inr (.inr (.inl h'))))
    exact ⟨off hm ho (h4 q hq).2, fun hos ↦ hf.get_eq ho (fun hw ↦ (hW q hw).elim (h4 q hq).1 hos) id hm⟩
  have hosm : (addrOf hrkOsFunctions, 8) ∈ eprintStatics tb := .tail _ (.tail _ (.tail _ (.head _)))
  have rd : ∀ {r : BitVec 64 × Nat}, EntryRead Sc σ c P tb m r → ∀ {q}, InRange r.1 r.2 q → SiteRead σ1 S 272 tb d q ∧ d.dmem.get? q = m.dmem.get? q := fun {r} hr {q} hq ↦
    ⟨⟨(ro hr.1 hq).1, hr.2 q hq⟩, (ro hr.1 hq).2 fun hos ↦ hr.2 q hq ⟨_, hosm, hos⟩⟩
  have rb : ∀ {r : BitVec 64 × Nat}, EntryRead Sc σ c P tb m r → ∀ i < r.2, SiteRead σ1 S 272 tb d (r.1 + BitVec.ofNat 64 i) ∧
      d.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun hr i hi ↦ rd hr (inRange_at hr.1.2.1 hi)
  have se : ∀ i < 24, d.dmem.get? (addrOf stderrLabel + BitVec.ofNat 64 i) = m.dmem.get? (addrOf stderrLabel + BitVec.ofNat 64 i) := fun i hi ↦
    have hq := inRange_at hE.kept.1.2.1 hi; (ro hE.kept.1 hq).2 (hE.kept.2 _ hq)
  have hfrm : ∀ {p}, scratchRet m (Sc + 736) p → (d.dmem.get? p).isSome ∧ ¬ σ1.own p := fun hp ↦
    have hm := stack_mine h.rtp hp; ⟨hf.1 _ (fun h' ↦ h'.elim hm.2 id) hm.1, frame_own hf hm.1 hm.2⟩
  have hroom : NoWrap (rspOf d) 272 := by unfold NoWrap; omega
  have hgot : ∀ {l}, l ∈ runtimeSyms → ∀ i < 8, ¬ scratchRet m (Sc + 736) (gotAddr l + BitVec.ofNat 64 i) := fun {l} hl i hi ↦ h.rtp.2.2.2.2.2 l hl i hi
  refine ⟨⟨⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, hf.2.1, hf.2.2.1, fun p hp ↦ (hfrm (hsc (.inl hp))).2, hf.2.2.2.2.2.1, fun l hl i hi hp ↦ hgot hl i hi (hsc (.inl hp))⟩, hdf, by omega, hroom,
    fun o ho ↦ hfrm (hsc (.inr (inRange_at hroom ho))), fun l hl i hi hp ↦ hgot hl i hi (hsc (.inr hp)), ⟨?_, ?_, ?_, ?_⟩, hids,
    fun r hr ↦ ?_, hE.apart, ⟨hE.index.1.1.2.1, ?_, fun i hi ↦ (rb hE.index.1 i hi).1⟩, fun w hw ↦ ⟨(hE.words w hw).2.of_agree fun i hi ↦ (rb (hE.words w hw).1 i hi).2,
      fun i hi ↦ (rb (hE.words w hw).1 i hi).1⟩⟩, fun x hx ↦ ⟨fun i hi ↦ ((rb (hE.consts x hx).1 i hi).2).trans ((hE.consts x hx).2 i hi), (hE.consts x hx).1.1.2.1,
      fun i hi ↦ (rb (hE.consts x hx).1 i hi).1⟩, hE.digits.1.2.1, fun i hi ↦ (rb hE.digits i hi).1⟩
  · refine (hfrm (hsc (.inl ?_))).1
    unfold scratchRet InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · exact hE.free.owner.of_agree fun i hi ↦ se i (by omega)
  · refine hE.free.futex.of_agree fun i hi ↦ ?_
    rw [show addrOf stderrLabel + 8#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
    exact se _ (by omega)
  · refine hE.free.count.of_agree fun i hi ↦ ?_
    rw [show addrOf stderrLabel + 12#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
    exact se _ (by omega)
  · refine hE.free.borrow.of_agree fun i hi ↦ ?_
    rw [show addrOf stderrLabel + 16#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
    exact se _ (by omega)
  · obtain ⟨h3, h4, h5, h6⟩ := hE.statics r hr
    exact ⟨h4, h5, fun i hi ↦ off (h3 i hi) (h6 _ (inRange_at h4 hi)).1 (h6 _ (inRange_at h4 hi)).2⟩
  · refine hE.index.2.of_agree fun i hi ↦ ?_
    rw [show addrOf idIndexLabel + 8#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
    exact (rb hE.index.1 (8 + i) (by show 8 + i < 16; omega)).2

/-- **The same for a turn.** -/
theorem site_of_turn {off i : Nat} {p wp : BitVec 64} {tbs : Nat → BitVec 64} {Bs R : List Topo.Blk} (h : ClosurePre rt Sc σ c P T m)
    (hE : StderrEntry Sc σ c P tb m cst) (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hr : rspOf d = fb m + 8#64) (hS : S ≤ Sc)
    (hids : wordOf d.dmem (idCell tb) 8 = 0 → wordOf d.dmem (addrOf counterLabel) 8 + 1 < 2 ^ 64) : Site rt S σ1 tb 272 d ∧ PoolMsg σ1 S tb d cst :=
  site_of_run h hE hi.fr (fun _ ↦ .inl) hi.df hr hS hids

end

#guard_axioms site_of_run
#guard_axioms site_of_turn

end ProverAsm.Runtime.Eprint.PoolSite
