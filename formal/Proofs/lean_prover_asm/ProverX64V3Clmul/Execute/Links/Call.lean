module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Execute.Links.Held
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `link` (x86-64): the calls of a push

- `CallAt c σ m`: the machine at a call: RSP the frame's base, the direction flag clear; with the
  links held (`LH`) the runtime's precondition (`LH.rtPre`).
- `ret_writes`: a leaf at a call writes only its return address.
- `LH.keep`: the links held where memory changed only on the callees' stack.
- `LStep.of_post`: a runtime call that takes the blocks `old` to `new` is a step.
- `LinksRehashKept`: the links' `reserve_rehash`, the hole left alone; `LH.tablePre` its
  precondition, `LH.rehash` its step.
-/

namespace ProverX64V3Clmul.Execute.Links

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32 enc32 bytesE linksPoolLabel linksPools linksRehashLabel
  TablePre TablePost)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange vec_agree base_off apart_of_bytes)

open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome)

open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- **The links' `reserve_rehash`**, the hole left alone. -/
def LinksRehashKept [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ctrl (t : HashTable.RawTable UInt32 (Vector UInt8 28)) mp,
    SpecOrAbort (Kraken.label! linksRehashLabel)
      (TablePre 32 (bytesE enc32) foldHash32 linksPools (fun _ ↦ True) rt S σ ctrl t mp)
      (fun m m' ↦ TablePost 32 (bytesE enc32) foldHash32 1 rt S σ ctrl t mp m m' ∧ HoleKept m m')

end

public section

/-- **A call's leaf writes only its return address**, the frame's first 8 bytes. -/
theorem ret_writes [Kraken.Labels] {F a : BitVec 64} {sz : Nat} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} {s : Bool} {ks : List Reg64} {vr : List (RegMm × List Sym)}
    {rv : List (Reg64 × Sym)} {S : SState} {st st' : MachineData}
    (hwf : (lenv F a sz st rs ro ret).WFRo) (hF : NoWrap F frameBytes)
    (O : OkAt (lenv F a sz st rs ro ret) s 0 ks vr rv [⟨0, 0, 8, .retAddr⟩] S st') :
    Kept st.dmem st'.dmem ∧ SameOutside st.dmem st'.dmem (InRange F 8) := by
  refine ⟨O.hm.kept_ro hwf, fun p hp ↦ O.hm.sameOutside_ro hwf p ?_⟩
  rintro ⟨w, hw, b, n, hb, h1, h2⟩
  rw [O.mem, List.mem_singleton] at hw
  subst hw
  have e : (lenv F a sz st rs ro ret).regions[0]? = some (F, frameBytes) := rfl
  rw [e, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  dsimp only at h1 h2
  exact hp ((ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap frameBytes at hF; omega)).2
    ⟨by omega, by omega⟩)

variable [Kraken.Labels] {c : LCtx} {σ σ' : RtState} {d d' : DataMem} {ctrl ctrl' : BitVec 64}
  {g g' : LinkG} {mp mp' : UInt32 → Option (List Nat)} {lvh lvh' : Nat → VecHdr}
  {m m' : MachineData}

/-- The callees' stack. -/
theorem stk_wr (_G : c.Geo) {p : BitVec 64} (h : scratchRet m c.S p) (hrsp : rspOf m = c.F) :
    InRange c.stk.1 (c.S + 8) p := by
  unfold scratchRet at h
  rw [hrsp] at h
  exact h

theorem ret_wr (G : c.Geo) {p : BitVec 64} (h : InRange c.F 8 p) : InRange c.stk.1 (c.S + 8) p := by
  rw [LH.F_base G] at h
  have hn := LH.stkNw G
  exact inRange_part (by unfold NoWrap at hn ⊢; simp only [LCtx.stk, frameBytes] at hn ⊢; omega)
    le_rfl h

namespace LH

/-- **A full bucket and its `Vec`** where memory agrees on the blocks. -/
theorem agree_full (h : LH c σ d ctrl g mp lvh)
    (hag : ∀ p, InRegions (lb ctrl g lvh) p → d'.get? p = d.get? p) {i : Nat} (hi : i ≤ g.mask)
    (hf : g.Full i) : AgreeAt d d' (linkBucket ctrl i) 32 ∧
      AgreeAt d d' (lvh i).ptr (4 * (g.val i).length) := by
  have hm := h.mask_ne hi hf
  have hb := mem_tblk (ctrl := ctrl) (lvh := lvh) hm
  refine ⟨AgreeAt.of_inRange fun p hp ↦ hag p ⟨_, hb, ?_⟩, vec_agree (fun b hb' ↦
    AgreeAt.of_inRange fun p hp ↦ hag p ⟨b, List.mem_append_right _ (mem_gBlocks.2 ⟨i, hi, hf, hb'⟩),
      hp⟩) (h.tab.hdr i hi hf).2.2.2⟩
  rw [bucket_base ctrl hi] at hp
  exact inRange_part (h.blk hb).2.1 (by simp only [tblk]; omega) hp

/-- **The links' table where memory agrees** on the header, the blocks and the empty table's static
group. -/
theorem tab_agree (h : LH c σ d ctrl g mp lvh)
    (hhdr : AgreeAt d d' c.hdr 32) (hag : ∀ p, InRegions (lb ctrl g lvh) p → d'.get? p = d.get? p)
    (hemp : g.mask = 0 → AgreeAt d d' ctrl 16) : LTab d' c.hdr ctrl g mp lvh := by
  refine h.tab.agree hhdr ?_ fun i hi hf ↦ h.agree_full hag hi hf
  by_cases hm : g.mask = 0
  · have := hemp hm
    simpa [HashTable.ctrlLen, hm] using this
  · have hb := mem_tblk (ctrl := ctrl) (lvh := lvh) hm
    refine AgreeAt.of_inRange fun p hp ↦ hag p ⟨_, hb, ?_⟩
    rw [ctrl_base ctrl g.mask] at hp
    exact inRange_part (h.blk hb).2.1 (by simp only [tblk, HashTable.ctrlLen]; omega) hp

/-- The header is off the callees' stack. -/
theorem hdr_off (G : c.Geo) {p : BitVec 64} (h1 : InRange c.hdr 32 p)
    (h2 : InRange c.stk.1 (c.S + 8) p) : False :=
  not_inRange_of_apart' (stkNw G) G.selfNw G.stkSelf
    (inRange_mono h2 (by simp only [LCtx.stk, frameBytes]; omega))
    (inRange_part G.selfNw G.hdrIn h1)

/-- **The links held where memory changed only on the callees' stack.** -/
theorem keep (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem (InRange c.stk.1 (c.S + 8))) :
    LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) m m' ∧ LH c σ m'.dmem ctrl g mp lvh := by
  have hs := h.writes G (B' := lb ctrl g lvh) hk
    (fun p hp ↦ hw p fun h' ↦ hp (.inl (.inl h'))) fun _ ↦ Iff.rfl
  have hst : ∀ p, InRange c.stk.1 (c.S + 8) p → c.Stat p := fun p hp ↦ G.wr (.inl hp)
  exact ⟨hs, h.next G hs (h.tab_agree
    (AgreeAt.of_inRange fun p hp ↦ hw p fun h' ↦ hdr_off G hp h')
    (fun p hp ↦ hw p fun h' ↦ (h.off p (hst p h')).2.2 hp)
    fun hm ↦ AgreeAt.of_inRange fun p hp ↦ hw p fun h' ↦ (h.emp hm).2 p hp (hst p h')) h.disj h.emp⟩

/-- **The runtime's precondition** at a call. -/
theorem rtPre (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hrsp : rspOf m = c.F) :
    RtPre c.rt c.S σ m := by
  refine ⟨⟨by rw [hrsp]; exact G.S_le, by rw [hrsp]; have := G.top; unfold frameBytes at this; omega,
    fun i hi ↦ ?_⟩, h.inv, h.la, fun p hp ↦ (h.off p (G.wr (.inl (stk_wr G hp hrsp)))).2.1, h.got,
    fun l hl i hi hp ↦ G.gotStk l hl i hi (inRange_mono (stk_wr G hp hrsp)
      (by simp only [LCtx.stk, frameBytes]; omega))⟩
  rw [hrsp]
  exact (h.off _ (G.wr (.inl (inRange_off0 (b := c.stk.1) hi)))).1

/-- What the table reads besides its header is one region, off the fixed ones. -/
theorem regions_one (h : LH c σ d ctrl g mp lvh) :
    ∃ r, HashTable.regions 32 ctrl g.mask = [r] ∧ NoWrap r.1 r.2 ∧
      ∀ (p : BitVec 64) (n : Nat), NoWrap p n → 0 < n → (∀ q, InRange p n q → c.Stat q) →
        Apart p n r.1 r.2 := by
  by_cases hm : g.mask = 0
  · obtain ⟨hnw, he⟩ := h.emp hm
    exact ⟨(ctrl, 16), by simp only [HashTable.regions, hm, ↓reduceIte], hnw, fun p n h1 h2 h3 ↦
      apart_of_bytes (x := (p, n)) (b := (ctrl, 16)) h1 hnw h2 (Nat.succ_pos 15) fun q hq hq' ↦
        he q hq' (h3 q hq)⟩
  · have hb := mem_tblk (ctrl := ctrl) (lvh := lvh) hm
    exact ⟨tblk ctrl g.mask, by simp only [HashTable.regions, hm, ↓reduceIte, tableBlock_eq hm],
      (h.blk hb).2.1, fun p n h1 h2 h3 ↦ h.apart_blk hb h1 h2 h3⟩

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
theorem tablePre (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hrsp : rspOf m = c.F)
    (hdf : m.df = false) (hrdi : reg m .rdi = c.hdr) :
    TablePre 32 (bytesE enc32) foldHash32 linksPools (fun _ ↦ True) c.rt c.S σ ctrl
      (withVal g (bytesV m.dmem ctrl)) (valMap g (bytesV m.dmem ctrl)) m := by
  obtain ⟨hb1, hb2⟩ := h.tab.bytes
  obtain ⟨r, hr, hrn, hra⟩ := h.regions_one
  obtain ⟨hpn, hpa, hps, hpself⟩ := G.pool _ (.inr rfl)
  have hhn : NoWrap c.hdr 32 := by
    have h1 := G.selfNw; have h2 := G.hdrIn
    unfold NoWrap at h1 ⊢
    rw [LCtx.hdr, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega
  have hsn : NoWrap c.stk.1 (c.S + 8) := by
    have := stkNw G; unfold NoWrap at this ⊢; simp only [LCtx.stk, frameBytes] at this ⊢; omega
  have hhS : ∀ q, InRange c.hdr 32 q → c.Stat q := fun q hq ↦ G.wr (.inr hq)
  have hsS : ∀ q, InRange c.stk.1 (c.S + 8) q → c.Stat q := fun q hq ↦ G.wr (.inl hq)
  have hpS : ∀ q, InRange (addrOf linksPoolLabel) 16 q → c.Stat q := fun q hq ↦ .inr (.inr (.inr hq))
  have hbl : ∀ b ∈ HashTable.block 32 ctrl g.mask, b ∈ lb ctrl g lvh := fun b hb ↦
    List.mem_append_left _ hb
  unfold TablePre
  simp only [hrdi]
  refine ⟨(by call_rule hdf), h.rtPre G hrsp, hb1, hb2, fun b hb ↦ ⟨h.live b (hbl b hb), (h.blk (hbl b hb)).1,
    (h.blk (hbl b hb)).2.1⟩, fun p hp ↦ ?_, ?_, ?_, fun l hl i hi hp ↦
      G.gotSelf l hl i hi (inRange_part G.selfNw G.hdrIn hp), trivial⟩
  · rw [linksPools, List.mem_singleton] at hp
    subst hp
    exact ⟨h.lpool, hpa⟩
  · have es : stackRegion m c.S = (c.stk.1, c.S + 8) := by unfold stackRegion; rw [hrsp]; rfl
    have ep : HashTable.poolRegions linksPools = [(addrOf linksPoolLabel, 16)] := rfl
    show Disjoint ((c.hdr, 32) :: stackRegion m c.S :: (HashTable.regions 32 ctrl g.mask ++
      HashTable.poolRegions linksPools))
    rw [es, ep, hr]
    have ap : ∀ {a b : BitVec 64} {n k : Nat}, NoWrap a n → NoWrap b k → 0 < n → 0 < k →
        (∀ q, InRange a n q → InRange b k q → False) → Apart a n b k :=
      fun {a b n k} h1 h2 h3 h4 h5 ↦ apart_of_bytes (x := (a, n)) (b := (b, k)) h1 h2 h3 h4 h5
    have h12 : Apart c.hdr 32 c.stk.1 (c.S + 8) :=
      ap hhn hsn (Nat.succ_pos 31) (Nat.succ_pos _) fun q h1 h2 ↦ hdr_off G h1 h2
    have h14 : Apart c.hdr 32 (addrOf linksPoolLabel) 16 :=
      ap hhn hpn (Nat.succ_pos 31) (Nat.succ_pos 15) fun q h1 h2 ↦
        not_inRange_of_apart' G.selfNw hpn hpself (inRange_part G.selfNw G.hdrIn h1) h2
    have h24 : Apart c.stk.1 (c.S + 8) (addrOf linksPoolLabel) 16 :=
      ap hsn hpn (Nat.succ_pos _) (Nat.succ_pos 15) fun q h1 h2 ↦
        not_inRange_of_apart' (stkNw G) hpn hps
          (inRange_mono h1 (by simp only [LCtx.stk, frameBytes]; omega)) h2
    exact disjoint4 (a := (c.hdr, 32)) (b := (c.stk.1, c.S + 8)) (e := (addrOf linksPoolLabel, 16))
      hhn hsn hrn hpn h12 (hra _ _ hhn (Nat.succ_pos 31) hhS) h14 (hra _ _ hsn (Nat.succ_pos _) hsS)
      h24 (apart_symm (hra _ _ hpn (Nat.succ_pos 15) hpS))
  · rintro p ⟨q, hq, hp⟩
    have ep : HashTable.poolRegions linksPools = [(addrOf linksPoolLabel, 16)] := rfl
    rw [ep] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (h.off p (hhS p hp)).2.1
    · exact (h.off p (hpS p hp)).2.1

end LH

/-- **A runtime call on some of the links' blocks**: the blocks `old` taken to `new` and the bytes
`Gw` (the header's or a block's) written, the blocks `keep` untouched. -/
theorem LStep.of_post (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hrsp : rspOf m = c.F)
    {Gw : BitVec 64 → Prop} {old new keep B' : List Region}
    {Gr : BitVec 64 → Prop} (hp : RtPostRel c.rt c.S σ σ' (fun q ↦ Gw q ∨ InRegions old q) Gr m m')
    (hGr : ∀ p, Gr p → InRegions old p)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p)
    (hhole : HoleKept m m') (hGw : ∀ q, Gw q → c.Wr q ∨ InRegions (lb ctrl g lvh) q)
    (hsp : ∀ b, b ∈ lb ctrl g lvh ↔ b ∈ old ∨ b ∈ keep) (hdis : ∀ b ∈ old, b ∉ keep)
    (hl : ∀ b, b ∈ σ'.live ↔ b ∈ new ∨ (b ∈ σ.live ∧ b ∉ old))
    (hB' : ∀ b, b ∈ B' ↔ b ∈ new ∨ b ∈ keep)
    (hsrc : ∀ p, InRegions new p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p) :
    LStep c σ (lb ctrl g lvh) σ' B' m m' := by
  have hol : ∀ p, InRegions old p → InRegions (lb ctrl g lvh) p := fun p ⟨b, hb, hpb⟩ ↦
    ⟨b, (hsp b).2 (.inl hb), hpb⟩
  obtain ⟨hsv, hinv, hla, hso, -, hgs⟩ := hp
  refine ⟨⟨fun p hp ↦ hsv.2 p fun h ↦ hp (h.imp_right fun h ↦ hol p (hGr p h)), hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩, fun b ↦ ?_,
    fun p ⟨b, hb, hpb⟩ ↦ ?_, hhole⟩
  · rcases h' with h' | h' | (h' | h') | h'
    · exact .inl h'
    · refine .inr (.inl (.inl (stk_wr (m := m) G ?_ hrsp)))
      unfold scratch at h'
      exact inRange_mono h' (by omega)
    · rcases hGw p h' with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inl (hol p h')))
    · exact .inr (.inr (.inr h'))
  · rcases hown p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (hol p h'))
  · rw [hl b, hB' b]
    constructor
    · rintro (hb | ⟨h1, h2⟩)
      · exact .inr (.inl hb)
      · by_cases hk : b ∈ keep
        · exact .inr (.inr hk)
        · exact .inl ⟨h1, fun h' ↦ ((hsp b).1 h').elim h2 hk⟩
    · rintro (⟨h1, h2⟩ | hb | hb)
      · exact .inr ⟨h1, fun h' ↦ h2 ((hsp b).2 (.inl h'))⟩
      · exact .inl hb
      · exact .inr ⟨h.live b ((hsp b).2 (.inr hb)), fun h' ↦ hdis b h' hb⟩
  · rcases (hB' b).1 hb with hb | hb
    · rcases hsrc p ⟨b, hb, hpb⟩ with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (hol p h'))
    · exact .inr (.inr ⟨b, (hsp b).2 (.inr hb), hpb⟩)

omit [Kraken.Labels] in
/-- A block moved: what it was, or bytes handed out. -/
theorem moved_src {S : Nat} {old new : List Region} (h : Moved S σ σ' m m' old new) :
    ∀ p, InRegions new p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p := by
  rintro p ⟨b, hb, hp⟩
  rcases h with rfl | h
  · exact .inr (.inr ⟨b, hb, hp⟩)
  · exact (SegWalk.handed_byte (h b hb) hp).1

/-- **`reserve_rehash` on the links held**: a step to the same map in another table, with room for
one more entry, every register the callee saves kept. -/
theorem LH.rehash (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hrsp : rspOf m = c.F)
    (hrdi : reg m .rdi = c.hdr)
    (hp : TablePost 32 (bytesE enc32) foldHash32 1 c.rt c.S σ ctrl (withVal g (bytesV m.dmem ctrl))
      (valMap g (bytesV m.dmem ctrl)) m m') (hhole : HoleKept m m') :
    ∃ σ' ctrl' g' lvh', LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') m m' ∧
      LH c σ' m'.dmem ctrl' g' mp lvh' ∧ 1 ≤ g'.growth := by
  unfold TablePost at hp
  simp only [hrdi] at hp
  obtain ⟨-, σ', ctrl', t', hrp, hown, hat, hrep, hgr, hbl, hlv, hmv, -, -⟩ := hp
  have hsub : ∀ b ∈ gBlocks g lvh, b ∈ lb ctrl g lvh := fun b hb ↦ List.mem_append_right _ hb
  have hsubT : ∀ b ∈ HashTable.block 32 ctrl g.mask, b ∈ lb ctrl g lvh := fun b hb ↦
    List.mem_append_left _ hb
  have hpw := h.disj
  rw [lb, List.pairwise_append] at hpw
  -- The `Vec`s' blocks keep their bytes.
  have hvec : ∀ p, InRegions (gBlocks g lvh) p → m'.dmem.get? p = m.dmem.get? p := by
    rintro p ⟨b, hb, hpb⟩
    have hbk := h.blk (hsub b hb)
    refine hrp.2.2.2.1 p ?_
    rintro (h' | h' | (h' | ⟨r, hr, h'⟩) | h')
    · have := h.la.1 b (h.live b (hsub b hb)) _ hpb
      rw [base_off] at this
      exact this h'
    · refine (h.off p (G.wr (.inl (stk_wr (m := m) G ?_ hrsp)))).2.2 ⟨b, hsub b hb, hpb⟩
      unfold scratch at h'
      exact inRange_mono h' (by omega)
    · exact (h.off p (G.wr (.inr h'))).2.2 ⟨b, hsub b hb, hpb⟩
    · exact not_inRange_of_apart' (h.blk (hsubT r hr)).2.1 hbk.2.1 (hpw.2.2 r hr b hb) h' hpb
    · exact not_isNone_of_isSome (SegWalk.mapped_byte hbk.1 hpb) h'
  obtain ⟨g', lvh', ht', hm', hg', hperm⟩ := h.tab.rehash hat hrep fun i hi hf ↦
    vec_agree (fun b hb ↦ AgreeAt.of_inRange fun p hp ↦
      hvec p ⟨b, mem_gBlocks.2 ⟨i, hi, hf, hb⟩, hp⟩) (h.tab.hdr i hi hf).2.2.2
  have hB' : ∀ b, b ∈ lb ctrl' g' lvh' ↔ b ∈ HashTable.block 32 ctrl' t'.mask ∨ b ∈ gBlocks g lvh := by
    intro b
    rw [lb, List.mem_append, hm', hperm.mem_iff]
  have hsrc := moved_src hmv
  have hs : LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') m m' :=
    LStep.of_post h G hrsp hrp (fun _ ↦ id) hown hhole (fun q hq ↦ .inl (.inr hq)) (keep := gBlocks g lvh)
      (fun b ↦ List.mem_append) (fun b hb hb' ↦
        not_apart_self (h.blk (hsub b hb')).2.2.1 (hpw.2.2 b hb b hb'))
      (fun b ↦ by
        rw [hlv.mem_iff, List.mem_append,
          mem_foldl_erase' (old := HashTable.block 32 ctrl (withVal g (bytesV m.dmem ctrl)).mask)
            h.la.2.1 (tableBlock_form ctrl g.mask)]) hB' hsrc
  refine ⟨σ', ctrl', g', lvh', hs, h.next G hs ht' ?_ fun h0 ↦ ?_, by rw [hg']; exact hgr⟩
  · rw [lb, List.pairwise_append]
    refine ⟨?_, hperm.symm.pairwise hpw.2.1 fun hab ↦ apart_symm hab, fun b hb b' hb' ↦ ?_⟩
    · rcases tableBlock_form ctrl' g'.mask with e | ⟨r, e, -⟩ <;> rw [e]
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
    · have hb'2 := hperm.mem_iff.1 hb'
      have hk' := h.blk (hsub b' hb'2)
      rw [hm'] at hb
      obtain ⟨hbl1, -, hbn⟩ := hbl b hb
      have hpos : 0 < b.2 := (hrp.2.2.1.2.2 b hbl1).2.2.2.2.1
      refine apart_of_bytes hbn hk'.2.1 hpos hk'.2.2.1 fun p h1 h2 ↦ ?_
      rcases hsrc p ⟨b, hb, h1⟩ with h' | h' | ⟨r, hr, h'⟩
      · have := h.la.1 b' (h.live b' (hsub b' hb'2)) _ h2
        rw [base_off] at this
        exact this h'
      · exact not_isNone_of_isSome (SegWalk.mapped_byte hk'.1 h2) h'
      · exact not_inRange_of_apart' (h.blk (hsubT r hr)).2.1 hk'.2.1 (hpw.2.2 r hr b' hb'2) h' h2
  · have := (ht'.rep.empty h0).2.1
    rw [hg'] at this
    omega

end

end ProverX64V3Clmul.Execute.Links
