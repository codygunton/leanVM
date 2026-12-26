module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsOwn

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the pending count's push

From `H1` (`H2`), the push's slot (region 3) in the pending counts' block: the pending count
`(nbump, c)` pushed, the length plus one (`SegHeld.pendPush`), for `read b` `nbump` raised too
(`SegHeld.nbumpInc`): the machine is `readOver`'s (`push_seg`), on to `J` (`read a`) or to `M`,
`X` (`read b`, by the tag).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver readOver read_not_own over_fields)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The machine with the pending count `(nbump, c)` pushed, then `nbump` raised if `bump`. -/
def pushed (T : SegMem GPow) (c : Nat) (bump : Bool) : SegMem GPow :=
  if bump then
    { T with seg.pending := T.seg.pending.push (T.seg.nbump, c), seg.nbump := T.seg.nbump + 1 }
  else { T with seg.pending := T.seg.pending.push (T.seg.nbump, c) }

end

public section

/-! ## The model -/

/-- `readOver` from the overlay cell's count raised. -/
theorem readOver_eq (s : SegMem GPow) (c : Nat) :
    readOver s c = pushed (cntOver (afterOver s c) c) c true := by
  unfold pushed cntOver
  rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.afterOver_over]
  rfl

/-- The overlay cell's count raised keeps `nbump`. -/
theorem cntOver_nbump (s : SegMem GPow) (c : Nat) :
    (cntOver (afterOver s c) c).seg.nbump = s.seg.nbump := by
  obtain ⟨-, -, -, -, -, -, hn, -⟩ := over_fields (s.ensure c) c
  have hA : (afterOver s c).seg.nbump = s.seg.nbump := by
    unfold afterOver; dsimp only; split <;> exact hn
  unfold cntOver SegMem.setSlot
  split <;> exact hA

/-! ## The writes -/

section held

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The pending count pushed and `nbump` raised**: memory changed on the footprint only in the
length, the new element and `nbump`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.pushBump (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hlt : s.seg.pending.size < h.x.pending.cap.toNat)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 64#64) 8 p →
      ¬ InRange (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 8 p →
      ¬ InRange (sa + 265#64) 1 p → d'.get? p = d.get? p)
    (hlen : WordAt d' (sa + 64#64) 8 (s.seg.pending.size + 1))
    (hnb : WordAt d' (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 1 s.seg.nbump)
    (hcell : WordAt d' (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size + 4)) 4 c)
    (h1 : WordAt d' (sa + 265#64) 1 (s.seg.nbump + 1)) :
    SegHeld σ d' sa h (pushed s c true) pg pgt ga n gh tb := by
  -- The pending counts' block, apart from the segment.
  have hcap : h.x.pending.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have hb := SegVec.blocks_split .pending h
  rw [show (SegVec.pending.hdr h.x).block SegVec.pending.size =
      [(h.x.pending.ptr, 8 * h.x.pending.cap.toNat)] by
    simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap, ↓reduceIte]] at hb
  have hmem : (h.x.pending.ptr, 8 * h.x.pending.cap.toNat) ∈ h.blocks := by rw [hb]; simp
  have hnwq : NoWrap h.x.pending.ptr (8 * h.x.pending.cap.toNat) :=
    H.disj.1 _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hap : Apart sa segBytes h.x.pending.ptr (8 * h.x.pending.cap.toNat) :=
    (List.pairwise_cons.mp H.disj.2).1 _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  have nlen : ∀ p, InRange (sa + 64#64) 8 p → ¬ InRange (sa + 265#64) 1 p := fun p hp ↦
    not_both_off hnwS (o := 64) (k := 8) (o' := 265) (k' := 1) (by decide) (by decide)
      (.inl (by decide)) hp
  have nslot : ∀ p, InRange (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 8 p →
      ¬ InRange (sa + 265#64) 1 p := fun p h1 h2 ↦
    not_inRange_of_apart' hnwS hnwq hap (inRange_of_off (o := 265) (k := 1) hnwS (by decide) h2)
      (inRange_of_off (o := 8 * s.seg.pending.size) (k := 8) hnwq (by omega) h1)
  -- The intermediate memory: `d'` with `nbump` as in `d`.
  have hg := patch_get d d' (sa + 265#64) 1
  have hk1 : Kept d (patch d d' (sa + 265#64) 1) := fun p hp ↦ by
    rw [hg]; split
    · exact hp
    · exact hk p hp
  have e4 : h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size + 4) =
      h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size) + BitVec.ofNat 64 4 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have H1 := H.pendPush (c := c) hk1 hlt
    (fun p hp hn1 hn2 ↦ by
      rw [hg]; split
      · rfl
      · next hq => exact hag p hp hn1 hn2 hq)
    (hlen.of_agree fun i hi ↦ by rw [patch_off (nlen _ (inRange_of_lt _ hi))])
    (hnb.of_agree fun i hi ↦ by rw [patch_off (nslot _ (inRange_of_lt _ (by omega)))])
    (hcell.of_agree fun i hi ↦ by
      rw [patch_off (nslot _ (by
        rw [e4, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_of_lt _ (by omega)))])
  exact H1.nbumpInc (fun p hp ↦ by
      rw [hg] at hp; split at hp
      · exact hk p hp
      · exact hp)
    (fun p hp ↦ (patch_off hp).symm) h1

end held

variable [Host] {k : Nat} {r : RC}

namespace RC

omit [Host] in
/-- A `u32` truncation's value. -/
theorem trunc32_toNat [Kraken.Labels] {env : Env} (v : Nat) :
    ((Sym.un .trunc .W32 (.var v)).eval env).toNat = ((env.vars v).setWidth 32).toNat := by
  show (((env.vars v).setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide))]

omit [Host] in
/-- A `u8` truncation's value. -/
theorem trunc8_toNat [Kraken.Labels] {env : Env} (v : Nat) :
    ((Sym.un .trunc .W8 (.var v)).eval env).toNat = (env.vars v).toNat % 256 := by
  show (((env.vars v).setWidth 8).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide)),
    BitVec.toNat_setWidth]

/-- **The push's leaf**: from a cut whose region 3 is the push's slot, the machine on its segment
as `T` with the push's facts, the leaf's exact writes the push (`wPush c'`, the cell `c` in the
ghost `c'`) after `nbump`'s if `bump`: the machine on its segment as `pushed T c bump`. -/
theorem push_seg (P : r.Pre) {A : Cut2} (hrs : A.rs = rsFS ++ [(61, 8)])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A Q g st) {T : SegMem GPow}
    {c c' : Nat}
    (hS : r.Seg T (fun h ↦ PushF T false g h ∧ g 49 = h.x.pending.ptr ∧
      g 61 = h.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size)) st.data)
    (hc' : ((g c').setWidth 32).toNat = c) {bump : Bool} (hfit : bump = true → T.seg.nbump + 1 < 256)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {pre : List Write}
    (hpre : pre = if bump then wNb else []) {ws : List Write} (hws : ws = pre ++ wPush c')
    (hw0 : wrOk S ws = true) :
    r.Seg (pushed T c bump) anyH st'.data := by
  subst hpre
  have hw : wrOk S ((if bump then wNb else []) ++ wPush c') = true := hws ▸ hw0
  have hg := hA.p.1
  have hreg1 : (A.envAt k g st.data).regions[1]? = some (r.c.sa, 272) := by
    rw [regions_gh (k := k) hrs hg]; rfl
  have hb1 : (A.envAt k g st.data).base 1 = r.c.sa := Env.base_eq hreg1
  refine leaf_seg (wsF := []) (wsM := (if bump then wNb else []) ++ wPush c') P hrs hArsp hA hS
    hm hw (fun _ h ↦ .inr h) rfl (by cases bump <;> rfl) (by cases bump <;> rfl) ?_
  intro σc hc tbc Hd hX hk hsame hfoot
  obtain ⟨⟨hfull, h47, h48⟩, h49, h61⟩ := hX
  have L := segLoads Hd hb1
  obtain ⟨-, -, -, -, -, -, -, ltnb, hle⟩ := L.lt
  have hlt : T.seg.pending.size < hc.x.pending.cap.toNat := by
    have hne : T.seg.pending.size ≠ hc.x.pending.cap.toNat := fun e ↦ by
      have := hfull.2 e
      cases this
    omega
  have hcap : hc.x.pending.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have hb := SegVec.blocks_split .pending hc
  rw [show (SegVec.pending.hdr hc.x).block SegVec.pending.size =
      [(hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat)] by
    simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap, ↓reduceIte]] at hb
  have hmem : (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat) ∈ hc.blocks := by rw [hb]; simp
  have hnwq : NoWrap hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) :=
    Hd.disj.1 _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  have hnwS : NoWrap r.c.sa segBytes := Hd.disj.1 _ List.mem_cons_self
  have hnwS' : NoWrap r.c.sa 272 := hnwS
  have hslot : ∀ p, InRange (hc.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size)) 8 p →
      InRange hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) p := fun p hp ↦
    inRange_of_off (o := 8 * T.seg.pending.size) (k := 8) hnwq (by omega) hp
  have hnwSl : NoWrap (hc.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size)) 8 := by
    unfold NoWrap at hnwq ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * T.seg.pending.size < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hreg3 : (A.envAt k g st.data).regions[3]? =
      some (hc.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size), 8) := by
    rw [regions_gh (k := k) hrs hg, ← h61]; rfl
  -- The writes' bytes: the length, the slot, `nbump` if `bump`.
  have hlim : ∀ p, InLim (A.envAt k g st.data) (limOf ((if bump then wNb else []) ++ wPush c')) p →
      InRange (r.c.sa + 64#64) 8 p ∨
        InRange (hc.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size)) 8 p ∨
        (bump = true ∧ InRange (r.c.sa + 265#64) 1 p) := fun p hp ↦ by
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := inLim_limOf.1 hp
    rcases List.mem_append.1 hw with hw | hw
    · cases bump
      · simp at hw
      · simp only [wNb, ↓reduceIte, List.mem_singleton] at hw
        subst hw
        exact .inr (.inr ⟨rfl, lim_range (w := ⟨1, 265, 1, nbS⟩) hreg1 hnwS' rfl (by decide) hb h1 h2⟩)
    · simp only [wPush, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact .inl (lim_range (w := ⟨1, 64, 8, .bin .add .W64 (.var 48) (.lit 1)⟩) hreg1 hnwS' rfl
          (by decide) hb h1 h2)
      · exact .inr (.inl (inRange_widen (o := 4) (k := 4) (by decide) (by decide)
          (lim_range (w := ⟨3, 4, 4, .un .trunc .W32 (.var c')⟩) hreg3 hnwSl rfl
            (by show 4 + 4 ≤ 8; decide) hb h1 h2)))
      · have := lim_range hreg3 hnwSl (w := ⟨3, 0, 1, .un .trunc .W8 (.var 47)⟩) rfl (by decide)
          hb h1 h2
        exact .inr (.inl (inRange_widen (o := 0) (k := 1) (by decide) (by decide) this))
  have hagS : ∀ p, Foot r.c.sa hc T r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc p →
      ¬ InRange (r.c.sa + 64#64) 8 p →
      ¬ InRange (hc.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size)) 8 p →
      (bump = true → ¬ InRange (r.c.sa + 265#64) 1 p) →
      st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp h1 h2 h3 ↦
    hfoot p hp fun hl ↦ by
      rcases hlim p hl with h | h | ⟨hb, h⟩
      · exact h1 h
      · exact h2 h
      · exact h3 hb h
  -- The written words.
  have hmw : ∀ {w : Write}, w ∈ wPush c' → w ∈ (if bump then wNb else []) ++ wPush c' :=
    fun h ↦ List.mem_append_right _ h
  have hlenv : T.seg.pending.size + 1 < 2 ^ 64 := by
    have := hc.x.pending.cap.isLt
    omega
  have h48' : (A.envAt k g st.data).vars 48 = BitVec.ofNat 64 T.seg.pending.size := h48
  have wlen : WordAt st'.data.dmem (r.c.sa + 64#64) 8 (T.seg.pending.size + 1) :=
    write_word hm hw (w := ⟨1, 64, 8, .bin .add .W64 (.var 48) (.lit 1)⟩) (hmw (by simp [wPush]))
      hreg1 (by decide) (by simp only [Sym.eval, h48', add1_64]; exact FrameAddress.toNat_ofNat_lt hlenv)
      (by show _ < 2 ^ 64; exact hlenv)
  have hcv : ((Sym.un .trunc .W32 (.var c')).eval (A.envAt k g st.data)).toNat = c := by
    rw [trunc32_toNat, ← hc']
    rfl
  have hc32 : c < 2 ^ 32 := by rw [← hc']; exact BitVec.isLt _
  have wcell := write_word hm hw (w := ⟨3, 4, 4, .un .trunc .W32 (.var c')⟩)
    (hmw (by simp [wPush])) hreg3 (by show 4 + 4 ≤ 8; decide) hcv
    (by show c < 2 ^ 32; exact hc32)
  have h47' : (A.envAt k g st.data).vars 47 = BitVec.ofNat 64 T.seg.nbump := h47
  have hnbv : ((Sym.un .trunc .W8 (.var 47)).eval (A.envAt k g st.data)).toNat = T.seg.nbump := by
    rw [trunc8_toNat, h47', FrameAddress.toNat_ofNat_lt (by omega)]
    omega
  have wnb := write_word hm hw (w := ⟨3, 0, 1, .un .trunc .W8 (.var 47)⟩)
    (hmw (by simp [wPush])) hreg3 (by decide) hnbv
    (by show T.seg.nbump < 256 ^ 1; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at wnb
  have wcell' : WordAt st'.data.dmem
      (hc.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size + 4)) 4 c := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact wcell
  have hSW : ∀ p, InLim (A.envAt k g st.data) (limOf ((if bump then wNb else []) ++ wPush c')) p →
      SegW r.c.sa hc T.seg r.c.pg r.c.n p := fun p hp ↦ by
    rcases hlim p hp with h | h | ⟨-, h⟩
    · exact .inl (inRange_of_off (o := 64) (k := 8) hnwS (by decide) h)
    · exact .inr (.inl ⟨_, hmem, hslot p h⟩)
    · exact .inl (inRange_of_off (o := 265) (k := 1) hnwS (by decide) h)
  refine ⟨hSW, ?_, trivial⟩
  cases bump
  · exact Hd.pendPush hk hlt (fun p hp h1 h2 ↦ hagS p hp h1 h2 nofun) wlen wnb wcell'
  · have h265 : (Sym.load 1 265 1).eval (A.envAt k g st.data) = BitVec.ofNat 64 T.seg.nbump :=
      L.nbump
    have w265 := write_word hm hw (w := ⟨1, 265, 1, nbS⟩) (by simp [wNb]) hreg1 (by decide)
      (nbS_eval h265 (hfit rfl)) (by show _ < 256 ^ 1; have := hfit rfl; omega)
    exact Hd.pushBump hk hlt (fun p hp h1 h2 h3 ↦ hagS p hp h1 h2 fun _ ↦ h3) wlen wnb wcell' w265

omit [Host] in
/-- `b` not own: the machine after the two reads. -/
theorem sOut_over (h : r.s2.own r.ab = false) :
    r.sOut = pushed (cntOver (afterOver r.s2 r.ab) r.ab) r.ab true := by
  unfold RC.sOut readsOut
  dsimp only
  have e := read_not_own (s := r.s2) h
  unfold RC.s2 at e
  rw [e]
  exact readOver_eq _ _

omit [Host] in
/-- The pending count's push then `nbump` raised, `nbump` set back. -/
theorem pushed_nbump (T : SegMem GPow) (c : Nat) :
    ({ pushed T c true with seg.nbump := T.seg.nbump } : SegMem GPow) = pushed T c false := rfl

omit [Host] in
/-- `a` not own: `read a` but its `nbump`. -/
theorem sJ_over' (h : r.s.own r.aa = false) :
    r.sJ = pushed (cntOver (afterOver r.s r.aa) r.aa) r.aa false := by
  have e2 : r.s2 = readOver r.s r.aa := by
    unfold RC.s2
    rw [read_not_own h]
  have e3 : r.sJ = ({ r.s2 with seg.nbump := r.s.seg.nbump } : SegMem GPow) := rfl
  rw [e3, e2, readOver_eq, ← cntOver_nbump r.s r.aa]
  exact pushed_nbump _ _

theorem from_H1 (H : r.Hyp k) (hJ : r.From k J r.qJ) : r.From k H1 r.qH1 := by
  intro g st hA
  have P := H.pre
  have hQ : r.QH r.s r.aa g st.data := hA.p.2.2.1
  have hLa : r.LaK g := hA.p.2.2.2
  obtain ⟨hown, hS⟩ := hQ
  have eJ := sJ_over' hown
  refine hA.walk H.placed wH1 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hS1 : r.Seg (pushed (cntOver (afterOver r.s r.aa) r.aa) r.aa false) anyH st1.data :=
    push_seg (bump := false) (T := cntOver (afterOver r.s r.aa) r.aa) P (A := H1) rfl rfl
      hA hS (ghost_aa P hA) nofun hm (pre := []) rfl (ws := wPush 12) rfl wr_H1
  have hQ1 : r.qJ (gOf [] (H1.envAt k g st.data)) st1.data :=
    ⟨by rw [eJ]; exact hS1, laK_keep ⟨gOf_keep rfl, gOf_keep rfl, gOf_keep rfl, gOf_keep rfl⟩ hLa⟩
  exact hJ _ _ (next (A := H1) (B := J) P hA hm hpc ok_H1_J.1 ok_H1_J.2 rfl rfl rfl (by decide)
    (fresh2_none (by decide)) (no_al rfl) hQ1)

theorem from_H2 (H : r.Hyp k) (hM : r.From k M r.qM) (hX : r.From k X r.qX) :
    r.From k H2 r.qH2 := by
  intro g st hA
  have P := H.pre
  have hg := hA.p.1
  have hQ : r.QH r.s2 r.ab g st.data := hA.p.2.2.1
  have hLa : r.LaK g := hA.p.2.2.2.1
  have hLb : r.LbK g := hA.p.2.2.2.2
  obtain ⟨hown, hS⟩ := hQ
  have hnb : (cntOver (afterOver r.s2 r.ab) r.ab).seg.nbump + 1 < 256 := by
    rw [cntOver_nbump, s2_nbump P]; decide
  have hseg : ∀ {S : SState} {st1 : MachineState}, Match (H2.envAt k g st.data) S st1.data →
      wrOk S (wNb ++ wPush 7) = true → r.Seg r.sOut anyH st1.data := fun hm hw ↦ by
    rw [sOut_over hown]
    exact push_seg (bump := true) (T := cntOver (afterOver r.s2 r.ab) r.ab) P (A := H2) rfl rfl hA hS
      (ghost_ab P hA) (fun _ ↦ hnb) hm (pre := wNb) rfl rfl hw
  have htag : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 59)) (.lit 0)).eval
      (H2.envAt k g st.data) = r.isXor := tag_eval hg.tag
  have toM : r.isXor = false → ∀ st1 : MachineState,
      Match (H2.envAt k g st.data) wH2.S0 st1.data → st1.pc = Host.addrOf (k + M.i) →
      Eventually (step1 Host.exe) (r.Goal k) st1 := by
    intro hx st1 hm hpc
    have hQ : r.qM (gOf [] (H2.envAt k g st.data)) st1.data :=
      ⟨hseg hm wr_H2.1, hx, laK_keep ⟨gOf_keep rfl, gOf_keep rfl, gOf_keep rfl, gOf_keep rfl⟩ hLa,
        lbK_keep ⟨gOf_keep rfl, gOf_keep rfl, gOf_keep rfl, gOf_keep rfl⟩ hLb⟩
    exact hM _ _ (next P hA hm hpc ok_H2_M.1 ok_H2_M.2 rfl rfl rfl (by decide)
      (fresh2_none (by decide)) (no_al rfl) hQ)
  have toX : r.isXor = true → ∀ st1 : MachineState,
      Match (H2.envAt k g st.data) wH2.S1 st1.data → st1.pc = Host.addrOf (k + X.i) →
      Eventually (step1 Host.exe) (r.Goal k) st1 := by
    intro hx st1 hm hpc
    have hL : LanesAt (gOf (σx (.var 22) (.var 23) (.var 24)) (H2.envAt k g st.data)) 50 51 52
        (arithVal r.isXor r.va r.vb) := by
      unfold LanesAt
      rw [show arithVal r.isXor r.va r.vb = r.va + r.vb by simp [arithVal, hx]]
      exact lanes_xor hLb.1 hLa.1
    exact hX _ _ (next P hA hm hpc ok_H2_X.1 ok_H2_X.2 rfl rfl rfl (by decide)
      (fresh2_none (by decide)) (no_al rfl) ⟨hseg hm wr_H2.2, hL, (gOf_keep rfl).trans hLa.2,
        (gOf_keep rfl).trans hLb.2⟩)
  refine hA.walk H.placed wH2 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · obtain ⟨c, -⟩ := hcs
    rw [eval_not, htag] at c
    simp only [Bool.not_eq_true'] at c
    exact toM c st1 hm hpc
  · obtain ⟨c, -⟩ := hcs
    rw [eval_not, htag] at c
    simp only [Bool.not_eq_false'] at c
    exact toX c st1 hm hpc

end RC

end

#guard_axioms SegHeld.pushBump
#guard_axioms RC.from_H1
#guard_axioms RC.from_H2

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
