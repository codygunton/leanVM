module

public import ProverAsm.Runtime.X64.PoolInit.TurnCall

/-!
# The memory a walk of a turn runs in (x86-64)

A stretch of a turn between two calls reads and writes the closure's frame, some of the turn's heap blocks (`Us`) and
std's statics, and reads some bytes that nothing in the closure's run writes (`ReadOnly`: a GOT slot, a constant).

- `ReadOnly`, `readOnly_got`: those bytes, from the closure's entry; `TurnAt.ro_keep`: they are as at the entry;
- `TurnAt.apart`, `TurnAt.sized`: the turn's blocks are pairwise apart, mapped and do not wrap around;
- `TurnAt.wf`: the walk's environment is well formed.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul.KeccakGkr (Frame.get_eq not_isNone_of_isSome)

public section

variable [Host] {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d : MachineData} {Bs R : List Topo.Blk}

/-- A GOT slot of the runtime's is read only. -/
theorem readOnly_got (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) {l : Label}
    (hl : l ∈ runtimeSyms) : ReadOnly Sc σ c P tb m (gotAddr l, 8) := by
  obtain ⟨hw, hn, -⟩ := h.rtp.2.2.2.2.1.1 l hl
  refine ⟨show 0 < 8 by decide, hn, hw.1, fun q hq ↦ ?_⟩
  have hg := got_mine h.rtp hl hq
  obtain ⟨j, hj, rfl⟩ := exists_of_inRange hq
  refine ⟨fun hv ↦ ?_, hg.2.2⟩
  rcases hv with (hv | (hv | hv) | hv | hv) | ⟨r, hr, hv⟩
  · exact hg.2.2 ((sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 hv; omega))
  · exact h.cGot l hl j hj hv
  · exact h.pGot l hl j hj hv
  · exact hg.2.1 hv
  · exact not_isNone_of_isSome hg.1 hv
  · exact (hs.std r hr).2.2 l hl j hj hv

/-- **Read-only bytes are as at the closure's entry.** -/
theorem TurnAt.ro_keep (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) {r : BitVec 64 × Nat}
    (hr : ReadOnly Sc σ c P tb m r) {q : BitVec 64} (hq : InRange r.1 r.2 q) : d.dmem.get? q = m.dmem.get? q := by
  have hv := (hr.2.2.2 q hq).1
  exact hi.fr.get_eq (fun h ↦ hv (.inl (.inr (.inr (.inl h))))) hv id (mapped_inRange hr.2.2.1 hq)

/-- Read-only bytes stay data memory. -/
theorem TurnAt.ro_map (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) {r : BitVec 64 × Nat}
    (hr : ReadOnly Sc σ c P tb m r) : Mapped d.dmem r.1 r.2 := fun t ht ↦ by
  have h1 : r.1.toNat + r.2 ≤ 2 ^ 64 := hr.2.1
  exact hi.fr.off _ (fun ho ↦ (hr.2.2.2 _ (inRange_ofNat ht (by omega))).1 (.inl (.inr (.inr (.inl ho))))) (hr.2.2.1 t ht)

/-- std's statics stay data memory. -/
theorem TurnAt.std_map (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hs : SpawnReady Sc σ c P tb m)
    {r : BitVec 64 × Nat} (hr : r ∈ spawnStatics tb) : Mapped d.dmem r.1 r.2 := fun t ht ↦ by
  have h1 : r.1.toNat + r.2 ≤ 2 ^ 64 := (hs.std r hr).2.1
  exact hi.fr.off _ (fun ho ↦ (hs.stdOff _ ⟨r, hr, inRange_ofNat ht (by omega)⟩).1 (.inr (.inr (.inl ho)))) ((hs.std r hr).1 t ht)

/-- A word of read-only bytes. -/
theorem TurnAt.ro_word (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) {a : BitVec 64} {n v : Nat}
    (hr : ReadOnly Sc σ c P tb m (a, n)) (hw : WordAt m.dmem a n v) : WordAt d.dmem a n v :=
  hw.of_agree fun t ht ↦ hi.ro_keep hr (inRange_ofNat ht (by
    have h1 : a.toNat + n ≤ 2 ^ 64 := hr.2.1
    omega))

/-- **The turn's blocks are pairwise apart.** -/
theorem TurnAt.apart (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) :
    Bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  have hd : σ1.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hi.fr.2.2.1.2.1
  have h1 := (hi.live.pairwise_iff fun h ↦ Or.symm h).1 hd
  exact (List.pairwise_append.1 h1).1

/-- The turn's blocks are data memory and do not wrap around. -/
theorem TurnAt.sized (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) {b : Topo.Blk} (hb : b ∈ Bs) :
    Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := by
  have h1 := hi.fr.2.2.1.2.2 b (hi.live.mem_iff.2 (List.mem_append_left _ hb))
  exact ⟨h1.1, h1.2.1⟩

/-- No block of the turn's is at `0`. -/
theorem TurnAt.ne_zero (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) {b : Topo.Blk} (hb : b ∈ Bs) : b.1 ≠ 0 :=
  (hi.fr.2.2.1.2.2 b (hi.live.mem_iff.2 (List.mem_append_left _ hb))).2.2.1

/-- **The environment of a turn's walk** is well formed: region `0` the frame, then the blocks `Us` of the turn's, then
the read-only `Rs`. -/
theorem TurnAt.wf (h : ClosurePre rt Sc σ c P T m) (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d)
    {env : Env} {Us Rs : List (BitVec 64 × Nat)} (he : env.regions = ((fb m, 744) :: Us) ++ Rs)
    (hd : env.mem0 = d.dmem) (hro : ∀ r, r ∉ env.roRegions → r < Us.length + 1 + Rs.length → r < Us.length + 1)
    (hU : ∀ b ∈ Us, b ∈ Bs ∧ 0 < b.2) (hUU : Us.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hR : ∀ r ∈ Rs, ReadOnly Sc σ c P tb m r) : env.WFRo := by
  have hnew : ∀ b ∈ Us, ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone := fun b hb q hq ↦
    (hi.blk q ⟨b, (hU b hb).1, hq⟩).1.1
  refine wfro_split he (fun r h1 h2 ↦ ?_) (fun x hx ↦ ?_) ?_ fun x hx y hy ↦ ?_
  · rw [List.length_append, List.length_cons] at h2
    rw [List.length_cons]
    exact hro r h1 h2
  · rw [hd]
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨fb_noWrap h.rtp, fb_mapped h.rtp hi.fr.off⟩
      · exact (hi.sized (hU x hx).1).symm
    · exact ⟨(hR x hx).2.1, hi.ro_map (hR x hx)⟩
  · refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_, hUU⟩
    refine apart_of_inRange (show 0 < 744 by decide) (hU b hb).2 (fb_noWrap h.rtp) (hi.sized (hU b hb).1).2 fun q hq hq' ↦ ?_
    have hm := stack_mine h.rtp (fb_sr0 h.rtp hq)
    exact (hnew b hb q hq').elim hm.2 (not_isNone_of_isSome hm.1)
  · have hy' := hR y hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact apart_of_inRange (show 0 < 744 by decide) hy'.1 (fb_noWrap h.rtp) hy'.2.1 fun q hq hq' ↦
        (hy'.2.2.2 q hq').2 (fb_sr0 h.rtp hq)
    · exact apart_of_inRange (hU x hx).2 hy'.1 (hi.sized (hU x hx).1).2 hy'.2.1 fun q hq hq' ↦
        (hy'.2.2.2 q hq').1 (.inl (.inr (.inr (hnew x hx q hq))))

end

end ProverAsm.Runtime.X64.PoolInit
