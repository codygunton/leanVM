module

public import ProverX64V3Clmul.Execute.Links.Call
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access
public import ProverX64V3Clmul.Execute.SegWalk.GrowL
public import ProverX64V3Clmul.Hash.Ctx
import ProverAsm.Heavy

/-!
# `link` under a run (x86-64): the bytes of the links

A run `E` that calls `link` has the stack, `self`, the pools and the links' blocks.

- `LAcc E c`: the fixed regions of `LCtx` are the run's;
- `LThaws`: no byte that a run on the links' blocks may change becomes frozen; `LThaws.step`: a step keeps it;
- `LE`: the links held (`LH`), nothing of them frozen; `LE.step`, `LE.has`: a step keeps it, a block is the run's;
- `lenv_in`, `walk_acc`: a walk under the run;
- `LE.tblIn`, `LE.growIn`: what `reserve_rehash` and `grow_one` take.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Link

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.Links ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

@[expose] public section

/-- **The fixed regions are the run's**: the callees' stack with the frame, `self`, the two pools. -/
structure LAcc [Host] (E : RunCfg) (c : LCtx) : Prop where
  ok : E.Ok
  rt : c.rt = E.rt
  stk : ∀ q, InRange c.stk.1 c.stk.2 q → E.Stk q
  self : Owns E (InRange c.a c.L.sz)
  pool : Reads E (InRange (addrOf c.L.pool) 16)
  lpool : Reads E (InRange (addrOf linksPoolLabel) 16)

/-- **What a run on the blocks `B` may change** from memory `d`. -/
def LMay (c : LCtx) (σ : RtState) (B : List Region) (d : DataMem) (p : BitVec 64) : Prop :=
  σ.own p ∨ c.Wr p ∨ InRegions B p ∨ (d.get? p).isNone

/-- **None of that becomes frozen** while only that changes. -/
def LThaws (E : RunCfg) (c : LCtx) (σ : RtState) (B : List Region) (d : DataMem) : Prop :=
  ∀ d', SameOutside d d' (LMay c σ B d) → ∀ q, LMay c σ B d q → ¬ E.Frozen d' q

/-- **The links held by the run `E`**: `LH`, nothing of them frozen, an empty table's static group read. -/
structure LE [Kraken.Labels] (E : RunCfg) (c : LCtx) (σ : RtState) (d : DataMem) (ctrl : BitVec 64) (g : LinkG)
    (mp : UInt32 → Option (List Nat)) (lvh : Nat → VecHdr) : Prop extends LH c σ d ctrl g mp lvh where
  thaw : LThaws E c σ (lb ctrl g lvh) d
  empE : g.mask = 0 → Reads E (InRange ctrl 16)

/-- **The links' `reserve_rehash`** under the run `E`, for a table of at most `B` entries, which may stop where `E` may. -/
def LinksRehashFor [Host] (E : RunCfg) (B S : Nat) : Prop :=
  ∀ σ ctrl (t : RawTable UInt32 (Vector UInt8 28)) mp, t.items ≤ B → E.FnOr E.Stp S (Kraken.label! linksRehashLabel)
    (fun m ↦ TablePre 32 (bytesE enc32) foldHash32 linksPools (fun _ ↦ True) E.rt S σ ctrl t mp m ∧
      ProverX64V3Clmul.Hash.TblIn E σ S 32 linksPools ctrl t.mask m)
    (fun m m' ↦ TablePost 32 (bytesE enc32) foldHash32 1 E.rt S σ ctrl t mp m m' ∧ HoleKept m m')

end

public section

/-! ## Walks -/

/-- **The environment's regions are the run's**, the further ones `rs` as `RAcc` says. -/
theorem lenv_in {E : RunCfg} {F a : BitVec 64} {sz : Nat} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {ret : BitVec 64} (hF : Owns E (InRange F frameBytes)) (ha : Owns E (InRange a sz)) (hrs : RAcc E st.dmem ro rs) :
    OIn E (lenv F a sz st rs ro ret) := by
  intro r b n h i hi
  match r, h with
  | 0, h => cases h; exact (hF _ _ (inRange_off0 hi)).imp_right fun h _ ↦ h
  | 1, h => cases h; exact (ha _ _ (inRange_off0 hi)).imp_right fun h _ ↦ h
  | r + 2, h => exact hrs r b n h i hi

/-- **A walk under the run whose leaves are the expected ones**, the continuation given for each. -/
theorem walk_acc [Host] {E : RunCfg} (hE : E.Ok) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env}
    (hp : Placed code k) {i : Nat} {S : SState} {es : List Exp} (hw : chk (run code jt cuts i S) es = true) (hwf : env.WFRo)
    (hin : OIn E env) (hret : AllOf (fun e ↦ e.stop.RetOk env k) es) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun e ↦ ∀ S, e.ok S = true → ∀ st', Match env S st'.data → CondsOk env e.conds → e.stop.Ok env k st' →
      Eventually E.tr R st') es) (hd : env.mem0 = st.data.dmem := by rfl) : Eventually E.tr R st := by
  unfold chk at hw
  split at hw
  · rename_i lv hlv
    refine walk_in hE hp hlv hwf hin (allOf_of_chkL hw ?_) hpc hm (allOf_of_chkL hw ?_) hd
    · exact allOf_mono' (fun e h _ _ ↦ h) hret
    · exact allOf_mono' (fun e h S hS st' ⟨h1, h2, h3⟩ ↦ h S hS st' h1 h2 h3) cont
  · cases hw

/-! ## Entries -/

/-- **At most `2^32` entries**: the keys are distinct `u32`s. -/
theorem items_le32 {V : Type} {hash : UInt32 → Nat} {t : RawTable UInt32 V} {mp : UInt32 → Option V} (hr : t.Rep hash mp) :
    t.items ≤ 2 ^ 32 := by
  rw [hr.items, RawTable.count_none_eq]
  set L := (List.range (t.mask + 1)).filter (fun j ↦ decide ((t.ctrl j).toNat < 0x80)) with hL
  have hm : ∀ j ∈ L, j ≤ t.mask ∧ t.Full j := fun j hj ↦
    have h := List.mem_filter.1 hj
    ⟨Nat.le_of_lt_succ (List.mem_range.1 h.1), of_decide_eq_true h.2⟩
  have hnd : (L.map fun j ↦ (t.key j).toNat).Nodup := (List.nodup_range.filter _).map_on fun i hi j hj he ↦
    hr.uniq i (hm i hi).1 j (hm j hj).1 (hm i hi).2 (hm j hj).2 (UInt32.toNat_inj.1 he)
  have h := (hnd.subperm (l₂ := List.range (2 ^ 32)) fun x hx ↦
    have ⟨j, _, e⟩ := List.mem_map.1 hx
    List.mem_range.2 (e ▸ (t.key j).toNat_lt)).length_le
  rwa [List.length_map, List.length_range] at h

/-! ## The links -/

section
variable [Host] {E : RunCfg} {c : LCtx} {σ σ' : RtState} {d : DataMem} {ctrl ctrl' : BitVec 64} {g g' : LinkG}
  {mp mp' : UInt32 → Option (List Nat)} {lvh lvh' : Nat → VecHdr} {m m' : MachineData} {B B' : List Region}

/-- The frame is the run's. -/
theorem LAcc.frame (A : LAcc E c) (G : c.Geo) : Owns E (InRange c.F frameBytes) := fun d q hq ↦
  A.ok.stk d q (A.stk q (by
    rw [LH.F_base G] at hq
    exact inRange_part (LH.stkNw G) (by simp only [LCtx.stk]; omega) hq))

/-- The callees' stack is the run's. -/
theorem LAcc.onStk (A : LAcc E c) (hrsp : rspOf m = c.F) : E.OnStk c.S m := fun q hq ↦ A.stk q (by
  unfold scratchRet at hq
  rw [hrsp] at hq
  exact inRange_mono hq (by simp only [LCtx.stk, frameBytes]; omega))

/-- **A step keeps it.** -/
theorem LThaws.step (h : LThaws E c σ B m.dmem) (hs : LStep c σ B σ' B' m m') : LThaws E c σ' B' m'.dmem := by
  have hsub : ∀ p, LMay c σ' B' m'.dmem p → LMay c σ B m.dmem p := by
    rintro p (hp | hp | hp | hp)
    · exact (hs.frame.2.2.2.2.1 p hp).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inl hp)
    · exact (hs.src p hp).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl h))
    · by_contra hn
      rw [hs.frame.2.2.2.1 p hn] at hp
      exact hn (.inr (.inr (.inr hp)))
  exact fun d' hd q hq ↦ h d' (fun p hp ↦ (hd p fun h ↦ hp (hsub p h)).trans (hs.frame.2.2.2.1 p hp)) q (hsub q hq)

/-- **The links held after a step** that leaves a table with buckets, or the same empty one. -/
theorem LE.step (H : LE E c σ m.dmem ctrl g mp lvh) (hs : LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') m m')
    (H' : LH c σ' m'.dmem ctrl' g' mp' lvh') (hm : g'.mask = 0 → g.mask = 0 ∧ ctrl' = ctrl) : LE E c σ' m'.dmem ctrl' g' mp' lvh' :=
  ⟨H', H.thaw.step hs, fun h0 ↦ (hm h0).2 ▸ H.empE (hm h0).1⟩

/-- **After a step, a block of the links is the run's.** -/
theorem LThaws.acc (h : LThaws E c σ B m.dmem) (A : LAcc E c) (hs : LStep c σ B σ' B' m m') {b : Region} (hb : b ∈ B') {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : E.Rd m'.dmem q ∧ E.Wr m'.dmem q :=
  (A.ok.live σ' _ (A.rt ▸ hs.frame.2.1) hs.frame.2.2.1 q ⟨b, (hs.live b).2 (.inr hb), hq⟩).imp_right fun h' ↦
    h' (h.step hs _ (fun _ _ ↦ rfl) q (.inr (.inr (.inl ⟨b, hb, hq⟩))))

/-- **A block of the links is the run's.** -/
theorem LE.has (H : LE E c σ d ctrl g mp lvh) (A : LAcc E c) {b : Region} (hb : b ∈ lb ctrl g lvh) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : E.Rd d q ∧ E.Wr d q :=
  (A.ok.live σ d (A.rt ▸ H.inv) H.la q ⟨b, H.live b hb, hq⟩).imp_right fun h ↦ h (H.thaw d (fun _ _ ↦ rfl) q (.inr (.inr (.inl ⟨b, hb, hq⟩))))

/-- A part of a block. -/
theorem LE.has_part (H : LE E c σ d ctrl g mp lvh) (A : LAcc E c) {b : Region} (hb : b ∈ lb ctrl g lvh) {o n : Nat} (hle : o + n ≤ b.2)
    {i : Nat} (hi : i < n) :
    E.Rd d (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧ E.Wr d (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  H.has A hb (inRange_part (H.blk hb).2.1 hle (inRange_off0 hi))

omit [Host] in
/-- A control byte's address, in the table's block. -/
theorem ctrl_at (ctrl : BitVec 64) (mask j : Nat) :
    ctrl + BitVec.ofNat 64 j = (tblk ctrl mask).1 + BitVec.ofNat 64 (32 * (mask + 1) + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ctrl_base]

/-- **A group of the control bytes** is the run's to read. -/
theorem LE.grp (H : LE E c σ d ctrl g mp lvh) (A : LAcc E c) {pos : Nat} (hpos : pos ≤ g.mask) {i : Nat} (hi : i < 16) :
    E.Rd d (ctrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i) := by
  by_cases hm : g.mask = 0
  · obtain rfl : pos = 0 := by omega
    rw [BitVec.add_zero]
    exact H.empE hm d _ (inRange_off0 hi)
  · rw [ctrl_at ctrl g.mask pos]
    exact (H.has_part A (LH.mem_tblk hm) (n := 16) (by simp only [tblk]; omega) hi).1

/-- **A bucket** is the run's. -/
theorem LE.bucket (H : LE E c σ d ctrl g mp lvh) (A : LAcc E c) (hm : g.mask ≠ 0) {j : Nat} (hj : j ≤ g.mask) {i : Nat} (hi : i < 32) :
    E.Rd d (linkBucket ctrl j + BitVec.ofNat 64 i) ∧ E.Wr d (linkBucket ctrl j + BitVec.ofNat 64 i) := by
  rw [bucket_base ctrl hj]
  exact H.has_part A (LH.mem_tblk hm) (n := 32) (by simp only [tblk]; omega) hi

/-- **What `reserve_rehash` takes.** -/
theorem LE.tblIn (H : LE E c σ m.dmem ctrl g mp lvh) (A : LAcc E c) (G : c.Geo) (hrsp : rspOf m = c.F) (hrdi : reg m .rdi = c.hdr) :
    ProverX64V3Clmul.Hash.TblIn E σ c.S 32 linksPools ctrl g.mask m where
  hdr d q hq := A.self d q (inRange_part G.selfNw G.hdrIn (by rw [hrdi] at hq; exact hq))
  pools d q := by
    rintro ⟨r, hr, hq⟩
    rw [show HashTable.poolRegions linksPools = [(addrOf linksPoolLabel, 16)] from rfl, List.mem_singleton] at hr
    subst hr
    exact A.lpool d q hq
  thaw := by
    have hsub : ∀ p, CallW σ c.S m (fun q ↦ InRange (reg m .rdi) 32 q ∨ InRegions (block 32 ctrl g.mask) q) p →
        LMay c σ (lb ctrl g lvh) m.dmem p := by
      rintro p (hp | hp | (hp | ⟨b, hb, hp⟩) | hp)
      · exact .inl hp
      · refine .inr (.inl (.inl (stk_wr (m := m) G ?_ hrsp)))
        unfold scratch at hp
        exact inRange_mono hp (by omega)
      · exact .inr (.inl (.inr (hrdi ▸ hp)))
      · exact .inr (.inr (.inl ⟨b, List.mem_append_left _ hb, hp⟩))
      · exact .inr (.inr (.inr hp))
    exact fun d hd q hq ↦ H.thaw d (hd.mono hsub) q (hsub q hq)

/-- **What `grow_one` on bucket `i`'s `Vec` takes.** -/
theorem LE.growIn (H : LE E c σ m.dmem ctrl g mp lvh) (A : LAcc E c) (G : c.Geo) (hrsp : rspOf m = c.F) {i : Nat} (hi : i ≤ g.mask)
    (hf : g.Full i) (hrdi : reg m .rdi = linkBucket ctrl i + 8#64)
    (hfit : AnyStop E ∨ ProverX64V3Clmul.Runtime.GrowFits 4 (lvh i)) : GrowInL E σ c.S 4 (lvh i) m := by
  have hm := H.mask_ne hi hf
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm
  have hin : ∀ p, InRange (reg m .rdi) 16 p → InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p := fun p hp ↦ by
    rw [hrdi, bucket_base ctrl hi, BitVec.add_assoc] at hp
    exact inRange_part (H.blk hT).2.1 (o := 32 * (g.mask + 1) - 32 * (i + 1) + 8) (k := 16) (by simp only [tblk]; omega)
      (by rw [BitVec.ofNat_add]; exact hp)
  refine ⟨A.onStk hrsp, fun q hq ↦ .inr ⟨_, H.live _ hT, fun hb ↦ ?_, hin q hq⟩, ?_, hfit⟩
  · have hpw := H.disj
    rw [lb, List.pairwise_append, tableBlock_eq hm] at hpw
    exact not_apart_self (H.blk hT).2.2.1 (hpw.2.2 _ (List.mem_singleton_self _) _ (mem_gBlocks.2 ⟨i, hi, hf, hb⟩))
  · have hsub : ∀ p, CallW σ c.S m (fun q ↦ InRange (reg m .rdi) 16 q ∨ InRegions ((lvh i).block 4) q) p →
        LMay c σ (lb ctrl g lvh) m.dmem p := by
      rintro p (hp | hp | (hp | ⟨b, hb, hp⟩) | hp)
      · exact .inl hp
      · refine .inr (.inl (.inl (stk_wr (m := m) G ?_ hrsp)))
        unfold scratch at hp
        exact inRange_mono hp (by omega)
      · exact .inr (.inr (.inl ⟨_, hT, hin p hp⟩))
      · exact .inr (.inr (.inl ⟨b, List.mem_append_right _ (mem_gBlocks.2 ⟨i, hi, hf, hb⟩), hp⟩))
      · exact .inr (.inr (.inr hp))
    exact fun d hd q hq ↦ H.thaw d (hd.mono hsub) q (hsub q hq)

end

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Link
