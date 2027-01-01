module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopNew
public import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
public import ProverAsm.Runtime.X64.CallRule
import ProverX64V3Clmul.Execute.ExecOnce.LoopIds
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): a new name's pushes, the states between them

- `MidOk`, `MidG`, `AtMid`: the buffers while `streams`, `pops` and the map have different counts;
- `leaf_W`, `edge_W`: a leaf that writes the frame and windows on the function's blocks;
- `held_off_blk`: a byte held by other blocks is off a block;
- `strs_move`, `strs_push`, `pops_move`: the streams and pops in a moved buffer, one more stream;
- `grow_pre`, `grow_post`: `grow_one` on a buffer whose header is in the frame.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr NotOwned stackRegion)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash NoDeleted)

@[expose] public section

/-- **The buffers with `nS` streams, `nP` pops** and the map `tm`. -/
structure MidOk [Kraken.Labels] (c : Call) (bl0 : List Region) (M0 : DataMem → Prop) (h : StrHdr) (nS nP : Nat)
    (tm : String → Option Nat) : Prop where
  sLe : nS ≤ h.s.cap.toNat
  pLe : nP ≤ h.p.cap.toNat
  sLt : 40 * h.s.cap.toNat < 2 ^ 63
  pLt : 8 * h.p.cap.toNat < 2 ^ 63
  s32 : nS < 2 ^ 32
  p32 : nP < 2 ^ 32
  rep : h.t.Rep strFoldHash tm
  noDel : NoDeleted h.t
  al : h.ctrl.toNat % 16 = 0
  room : 0 < h.t.growth
  key : ∀ i ≤ h.t.mask, h.t.Full i → NameOk c (h.kq i) (h.t.key i)
  nd : (h.blocks ++ bl0).Nodup
  held : HeldM c bl0 M0

/-- **The ghosts 56 to 65**, with `nS` streams and `nP` pops. -/
structure MidG (h : StrHdr) (nS nP : Nat) (g : Nat → BitVec 64) : Prop where
  g56 : g 56 = h.s.cap
  g57 : g 57 = h.s.ptr
  g58 : g 58 = BitVec.ofNat 64 nS
  g59 : g 59 = h.p.cap
  g60 : g 60 = h.p.ptr
  g61 : g 61 = BitVec.ofNat 64 nP
  g62 : g 62 = h.ctrl
  g63 : g 63 = BitVec.ofNat 64 h.t.mask
  g64 : g 64 = BitVec.ofNat 64 h.t.growth
  g65 : g 65 = BitVec.ofNat 64 h.t.items

/-- **At a cut `B` between the pushes.** -/
structure AtMid [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (B : Cut2) (g0 g1 : Nat → BitVec 64)
    (bl0 : List Region) (M0 : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (h : StrHdr) (ss : List StrE)
    (ps : List Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  new : NewG g1 e p s v g
  mid : MidG h ss.length ps.length g
  at' : AtD k c D B (PAft c g0 (h.blocks ++ bl0) (StrM c M0 h ss ps)) g st

end

public section

theorem MidG.of {h : StrHdr} {nS nP : Nat} {g g' : Nat → BitVec 64} (hG : MidG h nS nP g)
    (hk : ∀ i, 56 ≤ i → i ≤ 65 → g' i = g i) : MidG h nS nP g' :=
  ⟨(hk 56 (by decide) (by decide)).trans hG.g56, (hk 57 (by decide) (by decide)).trans hG.g57,
    (hk 58 (by decide) (by decide)).trans hG.g58, (hk 59 (by decide) (by decide)).trans hG.g59,
    (hk 60 (by decide) (by decide)).trans hG.g60, (hk 61 (by decide) (by decide)).trans hG.g61,
    (hk 62 (by decide) (by decide)).trans hG.g62, (hk 63 (by decide) (by decide)).trans hG.g63,
    (hk 64 (by decide) (by decide)).trans hG.g64, (hk 65 (by decide) (by decide)).trans hG.g65⟩

/-! ## The buffers' bytes, moved -/

section
variable {c : Call} {d d' : DataMem} {ss : List StrE} {ps : List Nat}

/-- A word at offset `o` of a buffer, moved. -/
theorem word_move {x x' : BitVec 64} {o n v : Nat} (hw : WordAt d (x + BitVec.ofNat 64 o) n v)
    (hs : ∀ i < n, d'.get? (x' + BitVec.ofNat 64 (o + i)) = d.get? (x + BitVec.ofNat 64 (o + i))) :
    WordAt d' (x' + BitVec.ofNat 64 o) n v := by
  have hs' : ∀ i < n, d'.get? (x' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add, addr_add]
    exact hs i hi
  refine ⟨fun i hi ↦ by rw [hs' i hi]; exact hw.1 i hi, Eq.trans ?_ hw.2⟩
  unfold wordOf
  exact congrArg _ (List.map_congr_left fun i hi ↦ by rw [hs' i (List.mem_range.mp hi)])

/-- **The streams, moved** to `x'`. -/
theorem strs_move {x x' : BitVec 64} (h : StrsAt c d x ss)
    (hb : ∀ i < 40 * ss.length, d'.get? (x' + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i))
    (ha : ∀ b n, c.fr.Area b n → ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    StrsAt c d' x' ss := fun i hi ↦ by
  obtain ⟨⟨q, h1, hq⟩, h2, h3, h4⟩ := h i hi
  refine ⟨⟨q, h1.same hq (fun j hj ↦ ?_) ha, hq⟩, word_move h2 fun j hj ↦ hb _ (by omega),
    fun h0 ↦ word_move (h3 h0) fun j hj ↦ hb _ (by omega), word_move h4 fun j hj ↦ hb _ (by omega)⟩
  rw [addr_add, addr_add]
  exact hb _ (by omega)

/-- **The pops, moved** to `x'`. -/
theorem pops_move {x x' : BitVec 64} (h : PopsAt d x ps)
    (hb : ∀ i < 8 * ps.length, d'.get? (x' + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) : PopsAt d' x' ps :=
  fun i hi ↦ word_move (h i hi) fun j hj ↦ hb _ (by omega)

/-- **One more stream**, the others there. -/
theorem strs_push {x : BitVec 64} (h : StrsAt c d x ss) {en : StrE}
    (he : (∃ q, StrRefP d (x + BitVec.ofNat 64 (40 * ss.length)) q en.1 ∧ NameOk c q en.1) ∧
      WordAt d (x + BitVec.ofNat 64 (40 * ss.length + 16)) 8 en.2.1.toNat ∧
      (en.2.1 ≠ 0 → WordAt d (x + BitVec.ofNat 64 (40 * ss.length + 24)) 8 en.2.2) ∧
      WordAt d (x + BitVec.ofNat 64 (40 * ss.length + 32)) 8 0) : StrsAt c d x (ss ++ [en]) := fun i hi ↦ by
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
  · rw [List.getElem_append_left hi']
    exact h i hi'
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact he

/-- **One more pops' word**, the others there. -/
theorem pops_push {x : BitVec 64} (h : PopsAt d x ps) {w : Nat}
    (hw : WordAt d (x + BitVec.ofNat 64 (8 * ps.length)) 8 w) : PopsAt d x (ps ++ [w]) := fun i hi ↦ by
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
  · rw [List.getElem_append_left hi']
    exact h i hi'
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hw

end

section
variable [Kraken.Labels] {c : Call} {bl bl0 rest : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {σ' : RtState} {d : MachineData} {nS nP : Nat}

theorem StrA.midOk (hS : StrA c bl0 M0 h ss ps tm) (hr : 0 < h.t.growth) :
    MidOk c bl0 M0 h ss.length ps.length tm where
  sLe := hS.ok.sLe
  pLe := hS.ok.len ▸ hS.ok.pLe
  sLt := hS.ok.sLt
  pLt := hS.ok.pLt
  s32 := hS.ok.lt32
  p32 := hS.ok.len ▸ hS.ok.lt32
  rep := hS.ok.rep
  noDel := hS.ok.noDel
  al := hS.ok.al
  room := hr
  key := hS.ok.key
  nd := hS.nd
  held := hS.held

/-- A table with room has a block. -/
theorem MidOk.mask (hO : MidOk c bl0 M0 h nS nP tm) : h.t.mask ≠ 0 := fun h0 ↦
  absurd (hO.rep.empty h0).2.1 (Nat.ne_of_gt hO.room)

/-- **The buffers' facts read only the function's blocks and areas of the entry.** -/
theorem MidOk.heldM (hO : MidOk c bl0 M0 h nS nP tm) (h1 : ss.length = nS) (h2 : ps.length = nP) :
    HeldM c (h.blocks ++ bl0) (StrM c M0 h ss ps) := fun d d' hs hM ↦
  ⟨hO.held d d' (fun a ha ↦ hs a (ha.mono fun _ hX ↦ List.mem_append_right _ hX)) hM.1,
    (strs_held (h1 ▸ hO.sLe)).mono (fun _ ↦ mem_s) d d' hs hM.2.str,
    (pops_held (h2 ▸ hO.pLe)).mono (fun _ ↦ mem_p) d d' hs hM.2.pop,
    (tab_held hO.rep (fun h0 ↦ absurd h0 hO.mask) hO.key).mono (fun _ ↦ mem_t) d d' hs hM.2.tab⟩

theorem MidOk.tab (hO : MidOk c bl0 M0 h nS nP tm) :
    TabIn (h.blocks ++ bl0) (StrM c M0 h ss ps) h.ctrl h.t tm where
  rep := hO.rep
  blk := mem_t (tab_block hO.mask)
  bytes _ hd := hd.2.tab.bytes

/-- **A byte of an area, or of other blocks, is off a block.** -/
theorem held_off_blk (he : Entry c) (hrt : c.fr.RtNow σ' bl d) {X : Region} (hX : X ∈ bl)
    (hsub : ∀ Y ∈ rest, Y ∈ bl) (hne : X ∉ rest) {a : BitVec 64} (ha : Held c rest a) : ¬ InRange X.1 X.2 a := by
  intro hin
  obtain ⟨j, hj, hja⟩ := SegRun.inRange_addr hin
  rcases ha with ⟨Y, hY, hY'⟩ | ⟨b, n, hb, hb'⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hY'
    exact Apart.not_inRange (rtNow_apart hrt (hsub Y hY) hX fun e ↦ hne (e ▸ hY)) (hrt.handed Y (hsub Y hY)).2.1
      (hrt.handed X hX).2.1 hi hin
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hb'
    exact Fr.heapish_not_clean (hrt.heapish hX j hj) (he.ok.clean_of_area hb) hi hja.symm

/-- **A block off the frame and the callee's stack.** -/
theorem blk_off (he : Entry c) (hrt : c.fr.RtNow σ' bl d) {X : Region} (hX : X ∈ bl) : NoWrap X.1 X.2 ∧
    Apart c.fr.base (frameSize + 8) X.1 X.2 ∧ Apart (c.fr.base - BitVec.ofNat 64 c.S) (c.S + 8) X.1 X.2 := by
  have hpos := rtNow_pos hrt hX
  refine ⟨(hrt.handed X hX).2.1,
    Or.symm (Fr.apart_of_heapish hpos (by decide) (hrt.heapish hX) he.ok.frame_clean),
    ProverAsm.Runtime.apart_of_bytes (by omega) hpos fun i hi hin ↦
      he.ok.not_scratchRet_of_heapish (hrt.heapish hX i hi) ?_⟩
  rw [show c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) from he.ok.base_sub] at hin
  unfold scratchRet
  unfold InRange at hin ⊢
  dsimp only at hin ⊢
  omega

/-! ## `grow_one` -/

variable {x : VecHdr} {size align o : Nat} {d1 d2 : MachineData}

/-- **`grow_one`'s precondition** on a buffer whose header is at the frame's `o`. -/
theorem grow_pre (he : Entry c) (hrt : c.fr.RtNow σ' (x.block size ++ rest) d1) (hd : rspOf d1 = c.fr.base)
    (hk : c.fr.Keeps d1) (hdf : d1.df = false) (hdi : reg d1 .rdi = c.fr.base + BitVec.ofNat 64 o)
    (h8 : 8 ≤ o) (ho : o + 16 ≤ frameSize) (w0 : WordAt d1.dmem (c.fr.base + BitVec.ofNat 64 o) 8 x.cap.toNat)
    (w8 : WordAt d1.dmem (c.fr.base + BitVec.ofNat 64 (o + 8)) 8 x.ptr.toNat) (hlt : size * x.cap.toNat < 2 ^ 63)
    (hcap : max (2 * x.cap.toNat) (minCap size) * size + align ≤ 2 ^ 63) :
    GrowOnePreForAlloc size align c.rt c.S σ' x d1 := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have hfn : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have hH : (c.fr.base + BitVec.ofNat 64 o).toNat = c.fr.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  have r1' : c.S + frameSize ≤ (rspOf c.m0).toNat := r1
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) := r3
  have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := r4
  have hbs : (c.fr.base - BitVec.ofNat 64 c.S).toNat = c.fr.base.toNat - c.S := by
    rw [show c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) from he.ok.base_sub]
    omega
  have hpw : (x.block size).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    unfold VecHdr.block
    split
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  refine ⟨⟨(by call_rule hdf), he.ok.rtPre_call hrt hd hk, ?_, hlt, fun b hb ↦ ?_, ⟨fun r hr ↦ ?_, ?_⟩, fun a ha ↦ ?_,
    fun l hl i hi hin ↦ ?_⟩, hcap⟩
  · rw [hdi]
    refine ⟨w0, ?_⟩
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact w8
  · have hm := List.mem_append_left rest hb
    exact ⟨(hrt.live b).mpr (.inl hm), (hrt.handed b hm).1, (hrt.handed b hm).2.1⟩
  · unfold stackRegion at hr
    rw [hdi, hd] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · show (c.fr.base + BitVec.ofNat 64 o).toNat + 16 ≤ 2 ^ 64
      omega
    rcases List.mem_cons.mp hr with rfl | hr
    · show (c.fr.base - BitVec.ofNat 64 c.S).toNat + (c.S + 8) ≤ 2 ^ 64
      omega
    · exact (blk_off he hrt (List.mem_append_left rest hr)).1
  · unfold stackRegion
    rw [hdi, hd]
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦
      (blk_off he hrt (List.mem_append_left rest hr)).2.2, hpw⟩⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · unfold Apart
      dsimp only
      omega
    · have := (blk_off he hrt (List.mem_append_left rest hr)).2.1
      unfold Apart at this ⊢
      dsimp only
      omega
  · obtain ⟨r, hr, hin⟩ := ha
    obtain rfl := List.mem_singleton.mp hr
    rw [hdi] at hin
    obtain ⟨j, hj, rfl, -⟩ := hdr_frame (c := c) ho hin
    exact Fr.not_own_clean hrt.own he.ok.frame_clean hj
  · rw [hdi] at hin
    obtain ⟨j, hj, e, -⟩ := hdr_frame (c := c) ho hin
    exact (he.ok.safe_frame hrt.own hj).2 ⟨l, hl, i, hi, e.symm⟩

end

section
variable [Host] {c : Call} {rest : List Region} {σ' : RtState} {x : VecHdr} {size align o : Nat} {d1 d2 : MachineData}

/-- **What `grow_one` did**: a buffer with more room, its bytes the old one's, the function's other blocks kept. -/
structure GrewTo (c : Call) (rest : List Region) (x x' : VecHdr) (size o : Nat) (d1 d2 : MachineData) : Prop where
  more : x.cap.toNat < x'.cap.toNat
  lt : size * x'.cap.toNat < 2 ^ 63
  rt : ∃ σ'', c.fr.RtNow σ'' (x'.block size ++ rest) d2
  nd : (x'.block size ++ rest).Nodup
  same : ∀ a, Held c rest a → d2.dmem.get? a = d1.dmem.get? a
  w0 : WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 o) 8 x'.cap.toNat
  w8 : WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 (o + 8)) 8 x'.ptr.toNat
  bytes : ∀ i < size * x.cap.toNat, d2.dmem.get? (x'.ptr + BitVec.ofNat 64 i) = d1.dmem.get? (x.ptr + BitVec.ofNat 64 i)

theorem grow_post (he : Entry c) (hrt : c.fr.RtNow σ' (x.block size ++ rest) d1) (hnd : (x.block size ++ rest).Nodup)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1) (hdi : reg d1 .rdi = c.fr.base + BitVec.ofNat 64 o)
    (ho : o + 16 ≤ frameSize)
    (hq : ProverAsm.Statement.RawVec.GrowOnePostFor size align c.rt c.S σ' x d1 d2) :
    d2.df = false ∧ (∃ σ'', RtPostRel c.rt c.S σ' σ''
      (fun a ↦ InRange (c.fr.base + BitVec.ofNat 64 o) 16 a ∨ InRegions (x.block size) a)
      (InRegions (x.block size)) d1 d2) ∧
      ∃ x', GrewTo c rest x x' size o d1 d2 := by
  obtain ⟨σ'', x', hpost, hraw, hcap, hlt, -, -, hb, hlive, hmov, hno, -, hh, hdf⟩ := hq
  rw [hdi] at hpost hraw hno
  have hnot : ∀ b ∈ rest, b ∉ x.block size := fun b hb hb' ↦ (List.nodup_append.mp hnd).2.2 b hb' b hb rfl
  have hone := vec_one x size
  have hsw := swap_live hone hrt.at'.2.1.2.1 (fun b hb ↦ rtNow_pos hrt (List.mem_append_left _ hb)) (.of_eq hlive)
  have hown : ∀ a, σ''.own a → σ'.own a ∨ (d1.dmem.get? a).isNone ∨ InRegions (x.block size) a := fun a ha ↦ by
    rcases hpost.2.2.2.2.1 a ha with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd ha (hno a ⟨_, List.mem_singleton_self _, h⟩)
    · exact .inr (.inr h)
  refine ⟨hdf, ⟨σ'', hpost⟩, x',
    { more := by rw [hcap]; omega
      lt := hlt
      rt := ⟨σ'', rtNow_swap he.ok hrt hk hpost hown hsw hmov hnot hh⟩
      nd := swap_nodup hone (vec_one x' size) hpost.2.2.1.2.1 (.of_eq hlive)
        (fun b hb ↦ rtNow_pos hrt (List.mem_append_right _ hb))
        (fun b hb ↦ (hrt.live b).mpr (.inl (List.mem_append_right _ hb))) hnd
      same := fun a ha ↦ held_swap (o := o) (n := 16) he hrt hnot hd hk ho hpost ha
      w0 := hraw.1
      w8 := by
        have := hraw.2
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at this
      bytes := fun i hi ↦ ?_ }⟩
  have hlen : (NativeRustcX64.bytesOf d1.dmem x.ptr (size * x.cap.toNat)).length = size * x.cap.toNat := by
    simp [NativeRustcX64.bytesOf]
  have h1 := hb i (by rw [hlen]; exact hi)
  have hblk : x.block size = [(x.ptr, size * x.cap.toNat)] := by
    unfold VecHdr.block
    rw [ite_eq_right]
    intro h0
    rw [h0] at hi
    exact absurd hi (by simp)
  have hmap : (d1.dmem.get? (x.ptr + BitVec.ofNat 64 i)).isSome :=
    (hrt.handed (x.ptr, size * x.cap.toNat) (List.mem_append_left _ (by
      rw [hblk]; exact List.mem_singleton_self _))).1 i hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hmap
  have h2 : (NativeRustcX64.bytesOf d1.dmem x.ptr (size * x.cap.toNat))[i]'(by rw [hlen]; exact hi) =
      (d1.dmem.get? (x.ptr + BitVec.ofNat 64 i)).getD 0 := by
    simp [NativeRustcX64.bytesOf]
  rw [h1, h2, hy]
  rfl

/-! ## Leaves that write into the function's blocks -/

variable {k : Nat} {D : BitVec 64 → Prop} {bl : List Region} {M M' : DataMem → Prop} {g0 g : Nat → BitVec 64}
  {st st' : MachineState}

/-- The windows `wl` of a cut lie in the function's blocks. -/
@[expose] def WinIn (E : Env) (bl : List Region) (wl : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ wl, ∀ b sz, E.regions[q.1]? = some (b, sz) →
    q.2.2 ≤ sz ∧ ∃ X ∈ bl, ∃ o, b = X.1 + BitVec.ofNat 64 o ∧ o + sz ≤ X.2

omit [Host] in
/-- **A byte the leaf may write in a window** is one of the block's. -/
theorem win_byte {E : Env} {wl : List (Nat × Nat × Nat)} (hwl : WinIn E bl wl) {a : BitVec 64} (h : InLim E wl a) :
    ∃ X ∈ bl, ∃ i < X.2, a = X.1 + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hle, X, hX, o, rfl, ho⟩ := hwl q hq b sz hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := X.1 + BitVec.ofNat 64 o) (a := a) (n := sz) (by omega) (by omega)
  exact ⟨X, hX, o + i, by omega, addr_add _ _ _⟩

/-- **A leaf that writes the frame and windows on the function's blocks**: the runtime as it was, the held bytes kept
but the windows'. -/
theorem leaf_W (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) (hrt : c.fr.RtNow σ' bl st.data) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {wl : List (Nat × Nat × Nat)}
    (hW : writesWithin S (lim0 ++ wl) = true) (hwl : WinIn (A.envAt k g st.data) bl wl) :
    c.fr.RtNow σ' bl st'.data ∧ ∀ a, Held c bl a → ¬ InLim (A.envAt k g st.data) wl a →
      st'.data.dmem.get? a = st.data.dmem.get? a := by
  refine ⟨rtNow_leaf hA hrt hm hW fun q hq b sz hb ↦ ?_, fun a ha hn ↦ ?_⟩
  · rcases List.mem_append.mp hq with h | h
    · exact frame_writes he hrs hA hrt q h b sz hb
    · obtain ⟨hle, X, hX, o, rfl, ho⟩ := hwl q h b sz hb
      refine ⟨hle, fun i hi ↦ ?_⟩
      rw [addr_add]
      exact hrt.safe hX (by omega)
  · refine hm.sameOutside_within hA.wf hW a fun h ↦ ?_
    rcases inLim_append.mp h with h | h
    · exact held_off he hrs hA hrt ha h
    · exact hn h

/-- **An edge whose leaf writes the frame and windows on the function's blocks**: `M'` holds of the new memory. The
bounds of `B` past `frameAl` are the caller's. -/
theorem edge_B (he : Entry c) {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0) (hbA : ∀ q ∈ frameAl, q ∈ A.bounds)
    {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (53 ≤ q.1 ∧ q.1 ≠ 156)) = true)
    {S : SState} {wl : List (Nat × Nat × Nat)} (hk : edgeOk2 σ A B 12 S (lim0 ++ wl) = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) (hP : PAft c g0 bl M g st.data)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hwl : WinIn (A.envAt k g st.data) bl wl)
    (hM : (∀ a, Held c bl a → ¬ InLim (A.envAt k g st.data) wl a → st'.data.dmem.get? a = st.data.dmem.get? a) →
      M' st'.data.dmem)
    (hfr : ∀ σ', c.fr.RtNow σ' bl st'.data → Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hbB : ∀ q ∈ B.bounds, q ∈ frameAl ∨ (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtD k c D B (PAft c g0 bl M') (gOf σ (A.envAt k g st.data)) st' := by
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hrsA.trans (List.append_assoc _ _ _)
  have hrs' : B.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mB) := hrsB.trans (List.append_assoc _ _ _)
  have hall : ∀ q ∈ σ, 53 ≤ q.1 ∧ q.1 ≠ 156 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)
  have hlow : ∀ j < 53, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 53) (fun q hq ↦ (hall q hq).1) hj
  have h156 : gOf σ (A.envAt k g st.data) 156 = g 156 := gOf_off (List.lookup_eq_none_iff.mpr fun q hq ↦ by
    simp only [bne_iff_ne, ne_eq]
    exact fun h ↦ (hall q hq).2 h.symm)
  obtain ⟨σ1, hrt⟩ := hP.rt
  obtain ⟨hrt1, hsame⟩ := leaf_W he hrs hA hrt hm (edgeOk2_within hk) hwl
  refine At2.next hA hm hpc hk (hfr σ1 hrt1) hal
    (fun q hq ↦ (hbB q hq).elim (fun hq ↦ frameAl_carry (A := A) (B := B) (g := g) (d := st.data) hrsA hrsB
      (hlow 17 (by decide)) h156 (fun q hq ↦ hA.m.bounds q.1 q.2 (hbA q hq)) q hq) id)
    (fun a ha ↦ ?_)
    { df := hm.df.trans hP.df
      ghosts := fun j hj ↦ (hlow j hj).trans (hP.ghosts j hj)
      rt := ⟨σ1, hrt1⟩
      mem := hM hsame }
  have hf := frame_covD (k := k) (c := c) (D := D) (A := A) (B := B) hrs hrs' hdA hdB (hlow 17 (by decide))
    (d := st.data)
    (d' := st'.data) a
  rcases ha with h | h
  · rcases inLim_append.mp h with h | h
    · exact hf (.inl (inLim_append.mpr (.inl h)))
    · rcases inLim_append.mp h with h | h
      · exact hf (.inl (inLim_append.mpr (.inr h)))
      · obtain ⟨X, hX, i, hi, rfl⟩ := win_byte hwl h
        exact .inr (.inl (hrt.heapish hX i hi))
  · exact hf (.inr h)

/-- **An edge whose leaf writes the frame and windows on the function's blocks**: `M'` holds of the new memory. -/
theorem edge_W (he : Entry c) {A B : Cut2} {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0) (hbA : A.bounds = frameAl)
    (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (53 ≤ q.1 ∧ q.1 ≠ 156)) = true)
    {S : SState} {wl : List (Nat × Nat × Nat)} (hk : edgeOk2 σ A B 12 S (lim0 ++ wl) = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) (hP : PAft c g0 bl M g st.data)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hwl : WinIn (A.envAt k g st.data) bl wl)
    (hM : (∀ a, Held c bl a → ¬ InLim (A.envAt k g st.data) wl a → st'.data.dmem.get? a = st.data.dmem.get? a) →
      M' st'.data.dmem)
    (hfr : ∀ σ', c.fr.RtNow σ' bl st'.data → Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtD k c D B (PAft c g0 bl M') (gOf σ (A.envAt k g st.data)) st' :=
  edge_B he hrsA hrsB hdA hdB (fun _ hq ↦ hbA ▸ hq) hσ hk hA hP hm hpc hwl hM hfr (fun _ hq ↦ .inl (hbB ▸ hq)) hal

#guard_axioms edge_W
#guard_axioms grow_post

end

end

end ProverX64V3Clmul.Execute.ExecOnce
