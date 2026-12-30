module

public import ProverAsm.Runtime.X64.PoolInit.TurnEnv
public import ProverAsm.Runtime.X64.PoolInit.TurnClosure

/-!
# At the entry of a call of a turn (x86-64)

A turn's call is entered at the frame's base. What the contracts of the called functions ask for there:

- `TurnAt.entry`: `CallOk`, the blocks the call takes among the turn's;
- `TurnAt.frame_out`, `TurnAt.std_out`: the frame's bytes above the return address and std's statics are the caller's, in no
  GOT slot of the runtime's (`OutOk`);
- `TurnAt.ro_bytes`: so are the bytes the run does not write;
- `frame_turnW`: the frame's bytes that a call may write.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome scratchRet_iff)

@[expose] public section

/-- The frame's bytes at `o`, `n` of them, hold none of the words the loop reads. -/
def offKeep (o n : Nat) : Bool := keepOffs.all fun k ↦ decide (k + 8 ≤ o) || decide (o + n ≤ k)

end

public section

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d : MachineData} {Bs B R take : List Topo.Blk}

/-- The stack of a call entered at the frame's base. -/
theorem call_stack (h : ClosurePre rt Sc σ c P T m) (hr : rspOf d = fb m) {q : BitVec 64} : scratchRet d Sc q ↔
    (rspOf m).toNat - 736 - Sc ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 736 + 8 := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  rw [scratchRet_iff (by rw [hr, fb_toNat h.rtp]; omega) (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp]

/-- It is a part of the closure's. -/
theorem call_stack_sub (h : ClosurePre rt Sc σ c P T m) (hr : rspOf d = fb m) {q : BitVec 64} (hq : scratchRet d Sc q) :
    scratchRet m (Sc + 736) q := (sr_iff h.rtp).2 (by have := (call_stack h hr).1 hq; omega)

/-- **The entry of a call** that takes the blocks `take` of the turn's. -/
theorem TurnAt.entry (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (take ++ B) R d) (hr : rspOf d = fb m) :
    CallOk rt Sc σ1 take d := by
  refine ⟨⟨rtPre_below h.rtp hi.fr hr (Nat.le_refl _), hi.df, ?_⟩, ⟨B ++ R, by rw [← List.append_assoc]; exact hi.live⟩,
    fun q ⟨b, hb, hin⟩ hc ↦ (new_off h hs (hi.blk q ⟨b, List.mem_append_left _ hb, hin⟩).1.1).1 (call_stack_sub h hr hc)⟩
  have h1 := h.rtp.1.1
  have h2 := h.al
  rw [hr, fb_toNat h.rtp]
  omega

/-- Bytes of the closure's stack or of std's statics are none of the runtime's during the turn. -/
theorem TurnAt.mine (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) {q : BitVec 64}
    (h1 : (m.dmem.get? q).isSome) (h2 : ¬ σ.own q) : (d.dmem.get? q).isSome ∧ ¬ σ1.own q :=
  ⟨hi.fr.off q h2 h1, frame_own hi.fr h1 h2⟩

/-- A part of the frame does not wrap around. -/
theorem fb_part (h : RtPre rt (Sc + 736) σ m) {o n : Nat} (hn : o + n ≤ 744) :
    NoWrap (fb m + BitVec.ofNat 64 o) n := by
  have := fb_noWrap h
  unfold NoWrap at this ⊢
  have e : (fb m + BitVec.ofNat 64 o).toNat ≤ (fb m).toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
  omega

/-- **The frame's bytes above the return address** are the caller's at a call. -/
theorem TurnAt.frame_out (h : ClosurePre rt Sc σ c P T m) (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d)
    (hr : rspOf d = fb m) {o n : Nat} (h0 : 0 < n) (h8 : 8 ≤ o) (hn : o + n ≤ 744) :
    OutOk σ1 Sc d (fb m + BitVec.ofNat 64 o) n := by
  have hin : ∀ i < n, InRange (fb m + BitVec.ofNat 64 o) n (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_ofNat hi (by omega)
  have hsr : ∀ {q}, InRange (fb m + BitVec.ofNat 64 o) n q → scratchRet m (Sc + 736) q := fun hq ↦
    fb_sr h.rtp hn (by omega) hq
  refine ⟨⟨fun i hi' ↦ ?_, fb_part h.rtp hn, fun i hi' ↦ ?_⟩, fun l hl j hj hq ↦ ?_⟩
  · have hm := stack_mine h.rtp (hsr (hin i hi'))
    exact (hi.mine hm.1 hm.2).1
  · have hm := stack_mine h.rtp (hsr (hin i hi'))
    refine ⟨(hi.mine hm.1 hm.2).2, fun hc ↦ ?_⟩
    have h1 := h.rtp.1.1
    have e1 := (fb_in h.rtp hn (by omega)).1 (hin i hi')
    have e2 := (call_stack h hr).1 hc
    omega
  · exact (got_mine h.rtp hl (inRange_ofNat hj (by omega))).2.2 (hsr hq)

/-- **std's statics** are the caller's at a call. -/
theorem TurnAt.std_out (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hr : rspOf d = fb m) {r : BitVec 64 × Nat}
    (hm : r ∈ spawnStatics tb) : OutOk σ1 Sc d r.1 r.2 := by
  obtain ⟨-, h2, h3⟩ := hs.std r hm
  have hin : ∀ i < r.2, InStatics (spawnStatics tb) (r.1 + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨r, hm, inRange_ofNat hi (by unfold NoWrap at h2; omega)⟩
  refine ⟨⟨hi.std_map hs hm, h2, fun i hi' ↦ ?_⟩, h3⟩
  have ht := turnW_mine h hs (.inr (hin i hi'))
  exact ⟨(hi.mine ht.2.1 ht.2.2).2, fun hc ↦ (hs.stdOff _ (hin i hi')).2 (call_stack_sub h hr hc)⟩

/-- **The bytes the run does not write** are the caller's at a call. -/
theorem TurnAt.ro_bytes (h : ClosurePre rt Sc σ c P T m) (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d)
    (hr : rspOf d = fb m) {r : BitVec 64 × Nat} (hro : ReadOnly Sc σ c P tb m r) : CallerBytes σ1 Sc d r.1 r.2 := by
  have hmap := hi.ro_map hro
  obtain ⟨-, h2, h1, h3⟩ := hro
  refine ⟨hmap, h2, fun i hi' ↦ ?_⟩
  have hq := h3 _ (inRange_ofNat hi' (by unfold NoWrap at h2; omega))
  exact ⟨(hi.mine (h1 i hi') fun ho ↦ hq.1 (.inl (.inr (.inr (.inl ho))))).2, fun hc ↦ hq.2 (call_stack_sub h hr hc)⟩

/-- **The frame's bytes a call may write**: above the return address, off the words the loop reads. -/
theorem frame_turnW (h : ClosurePre rt Sc σ c P T m) {o n : Nat} (hn : o + n ≤ 736) (ho : o < 736)
    (hk : offKeep o n = true) {q : BitVec 64} (hq : InRange (fb m + BitVec.ofNat 64 o) n q) : TurnW Sc tb m q := by
  have e := (fb_in h.rtp (by omega) (by omega)).1 hq
  have h1 := h.rtp.1.1
  refine .inl ⟨(s_iff h.rtp).2 (by omega), fun k hk' hq' ↦ ?_⟩
  have e' := (fb_in h.rtp (by have := keepOffs_le k hk'; omega) (by have := keepOffs_le k hk'; omega)).1 hq'
  have := List.all_eq_true.1 hk k hk'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- The frame's bytes are apart from std's statics. -/
theorem frame_std (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) {o n : Nat} (hn : o + n ≤ 744)
    (ho : o < 744) {q : BitVec 64} (hq : InRange (fb m + BitVec.ofNat 64 o) n q) : ¬ InStatics (spawnStatics tb) q := fun hc ↦
  (hs.stdOff q hc).2 (fb_sr h.rtp hn ho hq)

/-- Bytes the run does not write are apart from the frame and from std's statics. -/
theorem ro_apart (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) {r : BitVec 64 × Nat}
    (hro : ReadOnly Sc σ c P tb m r) :
    (∀ o n, 0 < n → o + n ≤ 744 → Apart (fb m + BitVec.ofNat 64 o) n r.1 r.2) ∧
      ∀ x ∈ spawnStatics tb, 0 < x.2 → Apart x.1 x.2 r.1 r.2 :=
  ⟨fun o n h0 hn ↦ apart_of_inRange h0 hro.1 (fb_part h.rtp hn) hro.2.1 fun q hq hq' ↦
      (hro.2.2.2 q hq').2 (fb_sr h.rtp hn (by omega) hq),
    fun x hx h0 ↦ apart_of_inRange h0 hro.1 (hs.std x hx).2.1 hro.2.1 fun q hq hq' ↦
      (hro.2.2.2 q hq').1 (.inr ⟨x, hx, hq⟩)⟩

end

end ProverAsm.Runtime.X64.PoolInit
