module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Held
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Segment::over` (x86-64): the call of the overlay's `reserve_rehash`

- `OH.tab_agree`, `OH.keep`: the overlay held where memory changed only in the stack's part of
  `OCtx.Wr` and the `abandoned` byte.
- `OH.rtPre`: the runtime's precondition at a call, RSP the frame's base.
- `OH.tablePre`: `reserve_rehash`'s precondition; `OH.rehash`: its step, the same map in another
  table with room for one more entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (bytesE TablePre TablePost)
open ProverAsm.Model.Segments (foldHash)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange base_off apart_of_bytes encOver)
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome)
open ProverX64V3Clmul.Hints (inRange_off0 apart_symm)
open ProverX64V3Clmul.Execute.Links (withVal valMap)

public section

variable [Kraken.Labels] {c : OCtx} {σ σ' : RtState} {d d' : DataMem} {ctrl ctrl' : BitVec 64}
  {g g' : OverG} {mp mp' : Nat → Option OverV} {m m' : MachineData}

omit [Kraken.Labels] in
/-- The callee's stack is written. -/
theorem stk_wr {p : BitVec 64} (h : scratchRet m c.S p) (hrsp : rspOf m = c.F) : c.Wr p := by
  unfold scratchRet at h
  rw [hrsp] at h
  exact .inl (inRange_mono h (by omega))

namespace OH

/-- **The overlay's table where memory agrees** on the header, the block and the empty table's static
group. -/
theorem tab_agree (h : OH c σ d ctrl g mp) (hhdr : AgreeAt d d' c.hdr 32)
    (hag : ∀ p, InRegions (ob ctrl g) p → d'.get? p = d.get? p)
    (hemp : g.mask = 0 → AgreeAt d d' ctrl 16) : OTab d' c.hdr ctrl g mp := by
  refine h.tab.agree hhdr ?_ fun i hi hf ↦ ?_
  · by_cases hm : g.mask = 0
    · have := hemp hm
      simpa [HashTable.ctrlLen, hm] using this
    · have hb := mem_tblk (ctrl := ctrl) hm
      refine AgreeAt.of_inRange fun p hp ↦ hag p ⟨_, hb, ?_⟩
      rw [ctrl_base ctrl g.mask] at hp
      exact inRange_part (h.blk hb).2.1 (by simp only [tblk, HashTable.ctrlLen]; omega) hp
  · have hb := mem_tblk (ctrl := ctrl) (h.mask_ne hi hf)
    refine AgreeAt.of_inRange fun p hp ↦ hag p ⟨_, hb, ?_⟩
    rw [bucket_base ctrl hi] at hp
    exact inRange_part (h.blk hb).2.1 (by simp only [tblk]; omega) hp

omit [Kraken.Labels] in
theorem hdr_nw (hnw : NoWrap c.a 272) : NoWrap c.hdr 32 := by
  unfold NoWrap at hnw ⊢
  rw [OCtx.hdr, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega

/-- The header is off the stack and the `abandoned` byte. -/
theorem hdr_off (G : c.Geo) {p : BitVec 64} (h1 : InRange c.hdr 32 p) :
    ¬ InRange c.stk.1 (c.S + 176) p ∧ ¬ InRange (c.a + BitVec.ofNat 64 264) 1 p := by
  refine ⟨fun h2 ↦ not_inRange_of_apart' (stkNw G) G.selfNw G.stkSelf
    (inRange_mono h2 (by simp only [OCtx.stk]; omega)) (inRange_part G.selfNw (by decide) h1), fun h2 ↦ ?_⟩
  have hnw := G.selfNw
  have hn := hdr_nw hnw
  have hn2 : NoWrap (c.a + BitVec.ofNat 64 264) 1 := by
    unfold NoWrap at hnw ⊢
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hn] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff hn2] at h2
  unfold NoWrap at hnw
  rw [OCtx.hdr, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at h1
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at h2
  omega

/-- **The overlay held where memory changed only on the stack and in the `abandoned` byte.** -/
theorem keep (h : OH c σ m.dmem ctrl g mp) (G : c.Geo) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem fun p ↦
      InRange c.stk.1 (c.S + 176) p ∨ InRange (c.a + BitVec.ofNat 64 264) 1 p) :
    OStep c σ (ob ctrl g) σ (ob ctrl g) m m' ∧ OH c σ m'.dmem ctrl g mp := by
  have hs := h.writes G (B' := ob ctrl g) hk
    (fun p hp ↦ hw p fun h' ↦ hp (.inl (h'.elim .inl fun h'' ↦ .inr (.inr h'')))) fun _ ↦ Iff.rfl
  have hst : ∀ p, InRange c.stk.1 (c.S + 176) p ∨ InRange (c.a + BitVec.ofNat 64 264) 1 p → c.Core p :=
    fun p hp ↦ hp.elim (fun h1 ↦ .inl (inRange_mono h1 (by simp only [OCtx.stk]; omega)))
      fun h1 ↦ .inr (.inl (inRange_part G.selfNw (by decide) h1))
  exact ⟨hs, h.next G hs (h.tab_agree
    (AgreeAt.of_inRange fun p hp ↦ hw p fun h' ↦ h'.elim (hdr_off G hp).1 (hdr_off G hp).2)
    (fun p hp ↦ hw p fun h' ↦ (h.off p (.inl (hst p h'))).2.2 hp)
    fun hm ↦ AgreeAt.of_inRange fun p hp ↦ hw p fun h' ↦ (h.emp hm).2.1 p hp (hst p h')) h.emp⟩

/-- **The runtime's precondition** at a call. -/
theorem rtPre (h : OH c σ m.dmem ctrl g mp) (G : c.Geo) (hrsp : rspOf m = c.F) :
    RtPre c.rt c.S σ m := by
  refine ⟨⟨by rw [hrsp]; exact G.S_le, by rw [hrsp]; have := G.top; omega,
    fun i hi ↦ ?_⟩, h.inv, h.la, fun p hp ↦ (h.off p (G.wr (stk_wr hp hrsp))).2.1, h.got,
    fun l hl i hi hp ↦ G.gotStk l hl i hi ?_⟩
  · rw [hrsp]
    exact (h.off _ (.inl (.inl (inRange_off0 (b := c.stk.1) (n := c.stk.2)
      (by simp only [OCtx.stk]; omega))))).1
  · unfold scratchRet at hp
    rw [hrsp] at hp
    exact inRange_mono hp (by simp only [OCtx.stk]; omega)

/-- What the table reads besides its header is one region, off the fixed ones. -/
theorem regions_one (h : OH c σ d ctrl g mp) :
    ∃ r, HashTable.regions 48 ctrl g.mask = [r] ∧ NoWrap r.1 r.2 ∧
      ∀ (p : BitVec 64) (n : Nat), NoWrap p n → 0 < n → (∀ q, InRange p n q → c.Core q) →
        Apart p n r.1 r.2 := by
  by_cases hm : g.mask = 0
  · obtain ⟨hnw, he, -⟩ := h.emp hm
    exact ⟨(ctrl, 16), by simp only [HashTable.regions, hm, ↓reduceIte], hnw, fun p n h1 h2 h3 ↦
      apart_of_bytes (x := (p, n)) (b := (ctrl, 16)) h1 hnw h2 (Nat.succ_pos 15) fun q hq hq' ↦
        he q hq' (h3 q hq)⟩
  · have hb := mem_tblk (ctrl := ctrl) hm
    exact ⟨tblk ctrl g.mask, by simp only [HashTable.regions, hm, ↓reduceIte, tableBlock_eq hm],
      (h.blk hb).2.1, fun p n h1 h2 h3 ↦ h.apart_blk hb h1 h2 fun q hq ↦ .inl (h3 q hq)⟩

omit [Kraken.Labels] in
/-- Four regions pairwise apart. -/
theorem disjoint4 {a b r e : Region} (ha : NoWrap a.1 a.2) (hb : NoWrap b.1 b.2)
    (hr : NoWrap r.1 r.2) (he : NoWrap e.1 e.2) (hab : Apart a.1 a.2 b.1 b.2)
    (har : Apart a.1 a.2 r.1 r.2) (hae : Apart a.1 a.2 e.1 e.2) (hbr : Apart b.1 b.2 r.1 r.2)
    (hbe : Apart b.1 b.2 e.1 e.2) (hre : Apart r.1 r.2 e.1 e.2) :
    Disjoint (a :: b :: ([r] ++ [e])) := by
  constructor
  · intro q hq
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      false_implies, implies_true]
    exact ⟨⟨hab, har, hae⟩, ⟨hbr, hbe⟩, hre⟩

/-- **`reserve_rehash`'s precondition.** -/
theorem tablePre (h : OH c σ m.dmem ctrl g mp) (G : c.Geo) (hrsp : rspOf m = c.F)
    (hdf : m.df = false) (hrdi : reg m .rdi = c.hdr) :
    TablePre 48 (bytesE encOver) foldHash overRehashPools (fun _ ↦ True) c.rt c.S σ ctrl
      (withVal g (bytesO m.dmem ctrl)) (valMap g (bytesO m.dmem ctrl)) m := by
  obtain ⟨hb1, hb2⟩ := h.tab.bytes
  obtain ⟨r, hr, hrn, hra⟩ := h.regions_one
  obtain ⟨hpn, hpa, hps, hpself⟩ := G.pool
  have hhn : NoWrap c.hdr 32 := hdr_nw G.selfNw
  have hsn : NoWrap c.stk.1 (c.S + 8) := by
    have := stkNw G; unfold NoWrap at this ⊢; simp only [OCtx.stk] at this ⊢; omega
  have hhS : ∀ q, InRange c.hdr 32 q → c.Core q := fun q hq ↦
    .inr (.inl (inRange_part G.selfNw (by decide) hq))
  have hsS : ∀ q, InRange c.stk.1 (c.S + 8) q → c.Core q := fun q hq ↦
    .inl (inRange_mono hq (by simp only [OCtx.stk]; omega))
  have hpS : ∀ q, InRange (addrOf overRehashPoolLabel) 16 q → c.Core q := fun q hq ↦ .inr (.inr hq)
  unfold TablePre
  simp only [hrdi]
  refine ⟨(by call_rule hdf), h.rtPre G hrsp, hb1, hb2, fun b hb ↦ ⟨h.live b hb, (h.blk hb).1,
    (h.blk hb).2.1⟩, fun p hp ↦ ?_, ?_, ?_, fun l hl i hi hp ↦
      G.gotSelf l hl i hi (inRange_part G.selfNw (by decide) hp), trivial⟩
  · rw [overRehashPools, List.mem_singleton] at hp
    subst hp
    exact ⟨h.rpool, hpa⟩
  · have es : stackRegion m c.S = (c.stk.1, c.S + 8) := by unfold stackRegion; rw [hrsp]; rfl
    have ep : HashTable.poolRegions overRehashPools = [(addrOf overRehashPoolLabel, 16)] := rfl
    show Disjoint ((c.hdr, 32) :: stackRegion m c.S :: (HashTable.regions 48 ctrl g.mask ++
      HashTable.poolRegions overRehashPools))
    rw [es, ep, hr]
    have ap : ∀ {a b : BitVec 64} {n k : Nat}, NoWrap a n → NoWrap b k → 0 < n → 0 < k →
        (∀ q, InRange a n q → InRange b k q → False) → Apart a n b k :=
      fun {a b n k} h1 h2 h3 h4 h5 ↦ apart_of_bytes (x := (a, n)) (b := (b, k)) h1 h2 h3 h4 h5
    have h12 : Apart c.hdr 32 c.stk.1 (c.S + 8) :=
      ap hhn hsn (Nat.succ_pos 31) (Nat.succ_pos _) fun q h1 h2 ↦
        (hdr_off G h1).1 (inRange_mono h2 (by omega))
    have h14 : Apart c.hdr 32 (addrOf overRehashPoolLabel) 16 :=
      ap hhn hpn (Nat.succ_pos 31) (Nat.succ_pos 15) fun q h1 h2 ↦
        not_inRange_of_apart' G.selfNw hpn hpself (inRange_part G.selfNw (by decide) h1) h2
    have h24 : Apart c.stk.1 (c.S + 8) (addrOf overRehashPoolLabel) 16 :=
      ap hsn hpn (Nat.succ_pos _) (Nat.succ_pos 15) fun q h1 h2 ↦
        not_inRange_of_apart' (stkNw G) hpn hps
          (inRange_mono h1 (by simp only [OCtx.stk]; omega)) h2
    exact disjoint4 (a := (c.hdr, 32)) (b := (c.stk.1, c.S + 8)) (e := (addrOf overRehashPoolLabel, 16))
      hhn hsn hrn hpn h12 (hra _ _ hhn (Nat.succ_pos 31) hhS) h14 (hra _ _ hsn (Nat.succ_pos _) hsS)
      h24 (apart_symm (hra _ _ hpn (Nat.succ_pos 15) hpS))
  · rintro p ⟨q, hq, hp⟩
    have ep : HashTable.poolRegions overRehashPools = [(addrOf overRehashPoolLabel, 16)] := rfl
    rw [ep] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (h.off p (.inl (hhS p hp))).2.1
    · exact (h.off p (.inl (hpS p hp))).2.1

/-- **The rehash's stack** is the run's. -/
theorem onStk (G : c.Geo) (hrsp : rspOf m = c.F) : c.E.OnStk c.S m := fun q hq ↦ G.stkE q (by
  unfold scratchRet at hq
  rw [hrsp] at hq
  exact inRange_mono hq (by simp only [OCtx.stk]; omega))

/-- **What `reserve_rehash` takes** beside it, on a run from `m1` that may freeze nothing it changes. -/
theorem tblIn {σ1 : RtState} {B1 : List Region} {m1 : MachineData} (G : c.Geo) (hs : OStep c σ1 B1 σ (ob ctrl g) m1 m)
    (hT : c.Thaws σ1 B1 m1) (hrsp : rspOf m = c.F) (hrdi : reg m .rdi = c.hdr) :
    ProverX64V3Clmul.Hash.TblIn c.E σ c.S 48 overRehashPools ctrl g.mask m where
  hdr d q hq := G.own d q (.inr (inRange_part (o := 120) (k := 32) G.selfNw (by decide) (by rw [hrdi] at hq; exact hq)))
  pools d q := fun ⟨r, hr, hq⟩ ↦ by
    obtain rfl : r = (addrOf overRehashPoolLabel, 16) := List.mem_singleton.1 hr
    exact G.poolE d q hq
  thaw d hd q hq := by
    have hsub : ∀ p, CallW σ c.S m (fun q ↦ InRange (reg m .rdi) 32 q ∨ InRegions (HashTable.block 48 ctrl g.mask) q) p →
        c.May σ1 B1 m1 p := by
      have hsrc : ∀ p, σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions B1 p → c.May σ1 B1 m1 p := fun p h ↦
        h.elim .inl fun h ↦ .inr (.inr h.symm)
      rintro p (h | h | (h | h) | h)
      · exact hsrc p (hs.frame.2.2.2.2.1 p h)
      · refine .inr (.inl (stk_wr (m := m) ?_ hrsp))
        unfold scratch at h
        exact inRange_mono h (by omega)
      · exact .inr (.inl (.inr (.inl (hrdi ▸ h))))
      · exact hsrc p (hs.src p h)
      · rcases hs.frame.none_at h with (h | h) | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
    exact hT d (fun p hp ↦ (hd p fun h ↦ hp (hsub p h)).trans (hs.frame.2.2.2.1 p hp)) q (hsub q hq)

omit [Kraken.Labels] in
/-- A block moved: what it was, or bytes handed out. -/
theorem moved_src {S : Nat} {old new : List Region} (h : Moved S σ σ' m m' old new) :
    ∀ p, InRegions new p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p := by
  rintro p ⟨b, hb, hp⟩
  rcases h with rfl | h
  · exact .inr (.inr ⟨b, hb, hp⟩)
  · exact (SegWalk.handed_byte (h b hb) hp).1

/-- **`reserve_rehash` on the overlay held**: a step to the same map in another table, with room for
one more entry. -/
theorem rehash (h : OH c σ m.dmem ctrl g mp) (G : c.Geo) (hrsp : rspOf m = c.F)
    (hrdi : reg m .rdi = c.hdr)
    (hp : TablePost 48 (bytesE encOver) foldHash 1 c.rt c.S σ ctrl (withVal g (bytesO m.dmem ctrl))
      (valMap g (bytesO m.dmem ctrl)) m m') (hhole : HoleKept m m') :
    ∃ σ' ctrl' g', OStep c σ (ob ctrl g) σ' (ob ctrl' g') m m' ∧
      OH c σ' m'.dmem ctrl' g' mp ∧ 1 ≤ g'.growth := by
  unfold TablePost at hp
  simp only [hrdi] at hp
  obtain ⟨-, σ', ctrl', t', hrp, hown, hat, hrep, hgr, hbl, hlv, hmv, -, -⟩ := hp
  obtain ⟨g', ht', hm', hg'⟩ := h.tab.rehash hat hrep
  have hsrc := moved_src hmv
  have hB' : HashTable.block 48 ctrl' t'.mask = ob ctrl' g' := by rw [ob, hm']
  obtain ⟨hsv, hinv, hla, hso, -, hgs⟩ := hrp
  have hs : OStep c σ (ob ctrl g) σ' (ob ctrl' g') m m' := by
    refine ⟨⟨hsv.2, hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_, hown, hgs⟩, fun b ↦ ?_, ?_, hhole⟩
    · rcases h' with h' | h' | (h' | h') | h'
      · exact .inl h'
      · refine .inr (.inl (stk_wr (m := m) ?_ hrsp))
        unfold scratch at h'
        exact inRange_mono h' (by omega)
      · exact .inr (.inl (.inr (.inl h')))
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
    · rw [hlv.mem_iff, List.mem_append, hB',
        mem_foldl_erase' (old := HashTable.block 48 ctrl (withVal g (bytesO m.dmem ctrl)).mask)
          h.la.2.1 (tableBlock_form ctrl g.mask)]
      exact or_comm
    · rw [← hB']; exact hsrc
  refine ⟨σ', ctrl', g', hs, h.next G hs ht' fun h0 ↦ ?_, by rw [hg']; exact hgr⟩
  have := (ht'.rep.empty h0).2.1
  rw [hg'] at this
  omega

end OH

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
