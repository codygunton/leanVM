module

public import ProverAsm.Runtime.X64.PoolInit.TurnEnv

/-!
# A walk of a turn (x86-64)

One step for every stretch of a turn between two calls, in the environment of `TurnEnv` (region `0` the closure's frame,
then the blocks `Us` of the turn's, then read-only bytes):

- `turnOk`: a check, by evaluation, that a walk's writes are in the frame off `keepOffs`, or in one of the blocks;
- `walk_same`: so what the walk changes; `TurnAt.walk`: the turn after the walk;
- `word_kept`: a word of a region that no write touches; `word_blk`, `word_blk0`: a word of a block that keeps its bytes;
- `TurnAt.blk_same`, `TurnAt.std_same`: the turn's other blocks, and std's statics, are as they were.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo

@[expose] public section

/-- One write is allowed: in the frame below the return address and off the words the loop reads, or in a block, region
`j + 1` of size `sz[j]`. -/
def writeOk (sz : List Nat) (w : Write) : Bool :=
  if w.r = 0 then decide (w.off + w.n ≤ 736) && keepOffs.all fun o ↦ decide (w.off + w.n ≤ o ∨ o + 8 ≤ w.off)
  else match sz[w.r - 1]? with
    | some s => decide (w.off + w.n ≤ s)
    | none => false

/-- A walk's writes are allowed, `sz` the sizes of the blocks among its regions. -/
def turnOk (sz : List Nat) (ws : List Write) : Bool := ws.all (writeOk sz)

/-- What a walk of a turn changes: the closure's stack off `keepOffs`, and the blocks `Us`. -/
def WalkW (Sc : Nat) (m : MachineData) (Us : List Topo.Blk) (q : BitVec 64) : Prop :=
  (scratch m (Sc + 736) q ∧ OffKeep m q) ∨ InBlks Us q

end

public section

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d d' : MachineData} {Bs R Us : List Topo.Blk}
  {env : Env} {Rs : List (BitVec 64 × Nat)} {Sy : SState}

/-- **What a walk of a turn changes.** -/
theorem walk_same (h : ClosurePre rt Sc σ c P T m) (hwf : env.WFRo) (he : env.regions = ((fb m, 744) :: Us) ++ Rs)
    (hd : env.mem0 = d.dmem) (hm : Match env Sy d') {sz : List Nat} (hsz : Us.map (·.2) = sz)
    (hok : turnOk sz Sy.mem = true) : SameOutside d.dmem d'.dmem (WalkW Sc m Us) := by
  intro q hq
  rw [← hd]
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, s, hb, h1, h2⟩ ↦ hq ?_
  have hk : writeOk sz w = true := List.all_eq_true.mp hok w hw
  unfold writeOk at hk
  have hq64 := q.isLt
  have hlo := h.rtp.1.1
  have hhi := h.rtp.1.2.1
  by_cases h0 : w.r = 0
  · rw [he, h0] at hb
    simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
    rw [fb_toNat h.rtp] at h1 h2
    refine .inl ⟨(s_iff h.rtp).2 (by omega), fun o ho hin ↦ ?_⟩
    have hb := keepOffs_le o ho
    have e := (fb_in h.rtp (by omega) (by omega)).1 hin
    have := hk.2 o ho
    omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [he, hj, List.cons_append, Nat.succ_eq_add_one, List.getElem?_cons_succ] at hb
    rw [ite_eq_right h0, hj, Nat.succ_eq_add_one, Nat.add_sub_cancel, ← hsz, List.getElem?_map] at hk
    cases hu : Us[j]? with
    | none =>
      rw [hu] at hk
      simp at hk
    | some u =>
      rw [hu] at hk
      simp only [Option.map_some, decide_eq_true_eq] at hk
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hu
      rw [List.getElem?_append_left hl, hu, Option.some.injEq] at hb
      subst hb
      refine .inr ⟨_, List.mem_of_getElem? hu, ?_⟩
      have hk' : w.off + w.n ≤ s := hk
      show (q - b).toNat < s
      rw [BitVec.toNat_sub]
      omega

/-- **The turn after a walk** of its own instructions. -/
theorem TurnAt.walk (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hwf : env.WFRo)
    (he : env.regions = ((fb m, 744) :: Us) ++ Rs) (hd : env.mem0 = d.dmem) (hU : ∀ b ∈ Us, b ∈ Bs)
    (hm : Match env Sy d') {sz : List Nat} (hsz : Us.map (·.2) = sz) (hok : turnOk sz Sy.mem = true)
    (hdf : d'.df = false) : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d' :=
  hi.step h hs (by rw [← hd]; exact hm.kept_ro hwf) (walk_same h hwf he hd hm hsz hok)
    (fun _ hq ↦ hq.imp .inl fun ⟨b, hb, hq⟩ ↦ ⟨b, hU b hb, hq⟩) (hole_walk hm hwf hd) hdf

/-- **A word of a region that no write of the walk touches.** -/
theorem word_kept (hm : Match env Sy d') {r o w x n : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, n))
    (ho : o + w ≤ n) (hf : ∀ t < w, findWrite r (o + t) Sy.mem = none)
    (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) w x) : WordAt d'.dmem (b + BitVec.ofNat 64 o) w x :=
  hw.of_agree fun t ht ↦ by
    rw [addr_add, hm.mem r b n hb (o + t) (by omega)]
    unfold memByte
    rw [hf t ht]

omit [Kraken.Labels] in
/-- A block's word where the block agrees. -/
theorem word_blk {d d' : DataMem} {a : BitVec 64} {o w n x : Nat} (ho : o + w ≤ n) (hn : n < 2 ^ 64)
    (he : ∀ q, InRange a n q → d'.get? q = d.get? q) (h : WordAt d (a + BitVec.ofNat 64 o) w x) :
    WordAt d' (a + BitVec.ofNat 64 o) w x := h.of_agree fun j hj ↦ he _ (by
  rw [addr_add]; exact inRange_ofNat (by omega) (by omega))

omit [Kraken.Labels] in
/-- A block's first word where the block agrees. -/
theorem word_blk0 {d d' : DataMem} {a : BitVec 64} {w n x : Nat} (ho : w ≤ n) (hn : n < 2 ^ 64)
    (he : ∀ q, InRange a n q → d'.get? q = d.get? q) (h : WordAt d a w x) : WordAt d' a w x :=
  h.of_agree fun j hj ↦ he _ (inRange_ofNat (by omega) (by omega))

/-- **The turn's other blocks after a walk.** -/
theorem TurnAt.blk_same (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hw : SameOutside d.dmem d'.dmem (WalkW Sc m Us))
    {q : BitVec 64} (hq : InBlks Bs q) (hU : ¬ InBlks Us q) : d'.dmem.get? q = d.dmem.get? q :=
  hw q fun hq' ↦ hq'.elim (fun ⟨hsc, _⟩ ↦ (new_off h hs (hi.blk q hq).1.1).1
    ((sr_iff h.rtp).2 (by have := (s_iff h.rtp).1 hsc; omega))) hU

/-- **The turn's blocks after a walk** whose blocks are std's statics. -/
theorem TurnAt.blk_std (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) (hw : SameOutside d.dmem d'.dmem (WalkW Sc m Us))
    (hU : ∀ b ∈ Us, b ∈ spawnStatics tb) {q : BitVec 64} (hq : InBlks Bs q) : d'.dmem.get? q = d.dmem.get? q :=
  hi.blk_same h hs hw hq fun ⟨b, hb, hin⟩ ↦ (new_off h hs (hi.blk q hq).1.1).2.2 ⟨b, hU b hb, hin⟩

/-- **std's statics after a walk** whose blocks are the turn's. -/
theorem TurnAt.std_same (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) (hw : SameOutside d.dmem d'.dmem (WalkW Sc m Us))
    (hU : ∀ b ∈ Us, b ∈ Bs) {q : BitVec 64} (hq : InStatics (spawnStatics tb) q) : d'.dmem.get? q = d.dmem.get? q :=
  hw q fun hq' ↦ hq'.elim (fun ⟨hsc, _⟩ ↦ (hs.stdOff q hq).1 (.inl hsc)) fun ⟨b, hb, hin⟩ ↦
    (new_off h hs (hi.blk q ⟨b, hU b hb, hin⟩).1.1).2.2 hq

end

end ProverAsm.Runtime.X64.PoolInit
