module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.StepsB

/-!
# `merge`'s head in `segments::run` (x86-64): `start_of(r).cursors`, the invariant

The copy loops (`wVecB16`, sixteen entries a leaf; `wVecB4`, four; `wOneB`, one) write
`B[i] = r.streams[i].next` (`segments.rs:374`, `start_of(r)`), `r` output `j`'s run, its streams
at the ghost `51`, `len` (the ghost `52`) of them, `B` the ghost `73`:

- `HeadB.keep`: `HeadB` across writes to one of the function's extra blocks (`B`); `keep_atB`
  with `end`'s block (`AEnd`), `next_free` at the frame's word `88` (`NF88`) and output `j` at the
  frame's word `176`;
- `BFill`: `B`'s first `m` entries hold the streams' words at `40 i + 32` (`StreamAt.next`);
- `StrWin`: the streams' `Vec`'s block, of the function's, apart from output `j`'s bytes (from
  `HeadB.strWin` and `HeadB.strOff`, that block not the outputs' block);
- `LoopB`: the loops' invariant; `VecB16P`, `VecB4P`, `OneBP` at `cVecB16`, `cVecB4`, `cOneB`,
  with the windows (ghosts `46`, `47`) at stream `i` and entry `i`; `CmpBP` at `cCmp`;
- `LoopB.step`, `LoopB.congr`, `LoopB.cmp`: a leaf's entries, the ghosts across an edge, the end;
- `rest`, `rest16_eval`, `rest4_eval`, `cond_le4`: the loops' ends as the walks compute them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Execute.WalkMem (memBytes)

open ProverAsm.Commit.X64 (not_inRange_of_apart')

public section

/-! ## The loops' ends -/

/-- **The entries a vector loop of `k` leaves to the next loop**: `len mod k`, or `k` when `k`
divides `len` (the walks' `(len & (k - 1)) == 0 ? k : len & (k - 1)`). -/
@[expose] def rest (k L : Nat) : Nat := if L % k = 0 then k else L % k

theorem rest16_spec {L : Nat} (hL : 1 ≤ L) :
    1 ≤ rest 16 L ∧ rest 16 L ≤ 16 ∧ rest 16 L ≤ L ∧ (L - rest 16 L) % 16 = 0 ∧
      rest 16 L % 4 = L % 4 := by
  unfold rest
  split <;> omega

theorem rest4_spec {L : Nat} (hL : 1 ≤ L) :
    1 ≤ rest 4 L ∧ rest 4 L ≤ 4 ∧ rest 4 L ≤ L ∧ (L - rest 4 L) % 4 = 0 ∧
      rest 4 L % 4 = L % 4 := by
  unfold rest
  split <;> omega

/-- A subtraction at 64 bits. -/
theorem sub_apply64 (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The low four bits of a word, at 32 bits (`and $15` of the truncated word). -/
theorem and15_eval (x : BitVec 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 15) =
      BitVec.ofNat 64 (x.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Width.bits]
  rw [show 15 % 2 ^ 64 % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The low two bits of a word, at 32 bits (`and $3` of the truncated word). -/
theorem and3_eval (x : BitVec 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (x.toNat % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Width.bits]
  rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- An equality test at 32 bits of two numbers below `2 ^ 32`. -/
theorem eq32_apply {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rwa [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans ha (by norm_num)),
      Nat.mod_eq_of_lt (Nat.lt_trans hb (by norm_num)), Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] at e
  · rintro rfl
    rfl

section

variable [Kraken.Labels]

/-- **`wAllocB`'s and `wVecB16`'s rest after sixteen at a time**: `rest 16 len`. -/
theorem rest16_eval (E : Env) :
    (Sym.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 15)) (.lit 0))
      (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 15))).eval E =
      BitVec.ofNat 64 (rest 16 (E.vars 52).toNat) := by
  have ha : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.vars 52)) (BitVec.ofNat 64 15) =
      BitVec.ofNat 64 ((E.vars 52).toNat % 16) := and15_eval _
  have hc : CmpOp.apply .eq .W32 (BitVec.ofNat 64 ((E.vars 52).toNat % 16)) (BitVec.ofNat 64 0) =
      decide ((E.vars 52).toNat % 16 = 0) := eq32_apply (by omega) (by decide)
  show (if CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.vars 52))
      (BitVec.ofNat 64 15)) (BitVec.ofNat 64 0) = true then BitVec.ofNat 64 16 else
      BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.vars 52)) (BitVec.ofNat 64 15)) = _
  rw [ha, hc]
  unfold rest
  by_cases h : (E.vars 52).toNat % 16 = 0 <;> simp [h]

/-- **`wAllocB`'s and `wVecB16`'s rest after four at a time**: `rest 4 len`. -/
theorem rest4_eval (E : Env) :
    (Sym.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3)) (.lit 0))
      (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3))).eval E =
      BitVec.ofNat 64 (rest 4 (E.vars 52).toNat) := by
  have ha : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.vars 52)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 ((E.vars 52).toNat % 4) := and3_eval _
  have hc : CmpOp.apply .eq .W32 (BitVec.ofNat 64 ((E.vars 52).toNat % 4)) (BitVec.ofNat 64 0) =
      decide ((E.vars 52).toNat % 4 = 0) := eq32_apply (by omega) (by decide)
  show (if CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.vars 52))
      (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = true then BitVec.ofNat 64 4 else
      BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.vars 52)) (BitVec.ofNat 64 3)) = _
  rw [ha, hc]
  unfold rest
  by_cases h : (E.vars 52).toNat % 4 = 0 <;> simp [h]

/-- **A count at most `4`** at 32 bits (`cmp $4`, `jbe`), the count below `2 ^ 32`. -/
theorem cond_le4 {E : Env} {x : Sym} {b : Bool} (hx : (x.eval E).toNat < 2 ^ 32)
    (h : (SBool.or (.cmp .ult .W32 x (.lit 4)) (.cmp .eq .W32 x (.lit 4))).eval E = b) :
    (x.eval E).toNat ≤ 4 ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits] at h
  subst h
  generalize x.eval E = v at hx ⊢
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end

/-! ## `HeadB` across `B`'s writes -/

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-- **`HeadB` across writes to one of the function's extra blocks** `(b, N)` (`start_of(r)`'s
`B`), the runtime unchanged: as `HeadA.keep`, `Sofar` by `Sofar.write` (the block is the
function's); the frame, the objects and the function's blocks are apart from the block, the
environments' and the kit's bytes off it (`XbOff`). -/
theorem HeadB.keep [ObPin] (hL : Layout c) {xb : List Region} {σ : RtState} {b : BitVec 64} {N : Nat} {d0 d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d0) (hbx : (b, N) ∈ xb)
    (hoff : ∀ x, InRange b N x → XbOff c tb x) (hk : Kept d0 d) (hso : SameOutside d0 d (InRange b N)) :
    HeadB c s t yp p n j es' bl own xb σ tb d := by
  have hso0 := hH.sofar
  have hpwO := (List.pairwise_append.mp hH.objs.1.2).2.2
  have hnwO := hH.objs.1.1
  have notB : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own, ∀ x, InRange r.1 r.2 x → ¬ InRange b N x :=
    fun r hr x hx ↦ not_inRange_of_apart' (hpwO r hr _ hbx) (hnwO r (List.mem_append_left _ hr))
      (hnwO _ (List.mem_append_right _ hbx)) hx
  -- the frame's bytes
  have agFr : ∀ t, t < 2448 →
      d.get? (c.R + BitVec.ofNat 64 t) = d0.get? (c.R + BitVec.ofNat 64 t) := fun t ht ↦
    hso _ (notB (c.R - 8#64, 2456) (by simp) _ (hso0.frame_hi (inRange_off0 ht)))
  have fw : ∀ {o k v : Nat}, WordAt d0 (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      WordAt d (c.R + BitVec.ofNat 64 o) k v := fun hw hon ↦
    WordAt.of_agree hw fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agFr _ (by omega)
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → SegWalk.AgreeAt d0 d (c.R + BitVec.ofNat 64 o) k :=
    fun hon i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agFr _ (by omega)
  -- the function's blocks, the objects, the environments' and the kit's bytes
  have agLive : ∀ r ∈ bl ++ own, ∀ x, InRange r.1 r.2 x → d.get? x = d0.get? x := fun r hr x hx ↦
    hso x (notB r (by rcases List.mem_append.mp hr with h | h <;> simp [h]) x hx)
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → d.get? x = d0.get? x :=
    fun L hs x ⟨r, hr, hin⟩ ↦ agLive r (List.mem_append_right _ (hs hr)) x hin
  have agR : ∀ x, RunFoot c tb x → d.get? x = d0.get? x := fun x hx ↦
    hso x fun hin ↦ (hoff x hin).1 hx
  have agA : ∀ x, ArgsFoot x → d.get? x = d0.get? x := fun x hx ↦
    hso x fun hin ↦ (hoff x hin).2.1 hx
  have agK : ∀ x, InRegions c.KS.ro x ∨ c.KS.reads x → d.get? x = d0.get? x := fun x hx ↦
    hso x fun hin ↦ hx.elim (hoff x hin).2.2.1 (hoff x hin).2.2.2
  have hBlive : (b, N) ∈ σ.live := (hH.ownLive _ (List.mem_append_right _ hbx)).1
  refine ⟨hso0.write (W := InRange b N) (fun x hx ↦ .inr ⟨(b, N),
      List.mem_append_right _ (List.mem_append_left _ hbx), hx⟩) hso hk, ?_, hH.pass, hH.passE,
    hH.site.write hL hso0 (fun x hx ↦ .inr ⟨(b, N), List.mem_append_right _ (List.mem_append_left _ hbx), hx⟩) hso hk
      (fa (o := 64) (k := 8) (by omega)),
    ?_, ⟨hH.env.1.agree (fun p hp ↦ hk p (hH.env.1.mapped hp)) agR, hH.env.2.agree agA⟩, hH.fit, ?_, ?_, ?_, ?_, hH.ownLive, hH.disj,
    ?_, ?_⟩
  · -- the saved words
    exact saved_of_frame (fun hw hon _ ↦ fw hw hon) hH.saved
  · -- the slots
    obtain ⟨it, h⟩ := hH.slots
    exact ⟨it, slots_of_frame (fun hw hon _ ↦ fw hw hon) h⟩
  · -- the prediction
    obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := hH.pred
    refine ⟨hc, hd, ha, hP.agree (fa (by omega)) (fun i hi k hk ↦ ?_) (fun i hi k hk ↦ ?_),
      hA.agree (fa (by omega)) (fun i hi k hk ↦ ?_), hcs, hds, has, fw h480 (by omega),
      fw h256 (by omega), fun ob L h24 h16 ↦ hpo ob L
        (WordAt.of_agree h24 fun i hi ↦ (fa (o := 24) (k := 8) (by omega) i hi).symm)
        (WordAt.of_agree h16 fun i hi ↦ (fa (o := 16) (k := 8) (by omega) i hi).symm)⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
  · -- the setup's words
    exact setup_of_frame (fun hw hon _ ↦ fw hw hon) hH.setup
  · -- the bounds
    exact bounds_of_frame (fun hw hon _ ↦ fw hw hon)
      (fun _ hbo x hx ↦ agLive _ (List.mem_append_right _ hbo) x hx) hH.bounds
  · -- the model
    obtain ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
      h16, h240, h176⟩ := hH.model
    have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
        InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
        d.get? x = d0.get? x := fun i hi x hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact agLive _ (List.mem_append_right _ hob) x hx
      · exact inOwn _ (hobl.sub i hi) x hx
      · exact agK x (.inl hx)
      · exact agK x (.inr hx)
    have agO : ∀ x, ObjsFoot c tb d0 bl x → d.get? x = d0.get? x := fun x hx ↦ by
      rcases hx with hx | hx | hx | ⟨r, hr, hx⟩ | hx | hx | ⟨ctrl, h1, h2, hx⟩
      · exact hso x (notB (c.ma, memBytes) (by simp) x hx)
      · exact hso x (notB (c.ra, runBytes) (by simp) x hx)
      · exact hso x (notB (c.la, 24) (by simp) x hx)
      · exact agLive r (List.mem_append_left _ hr) x hx
      · exact agR x (.inl hx)
      · exact agR x (.inr (.inl hx))
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hEG, -⟩⟩ := hobj
        obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
        exact hso x fun hin ↦ not_inRange_of_apart'
          (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ hBlive))) a1
          (hnwO _ (List.mem_append_right _ hbx)) hx hin
    refine ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits, hobj.agree agO, fun i g hg ↦ ?_,
      hob, OutsPin.agree hobl (fa (by decide)) (fa (by decide)) (fun r hr ↦ fa (heldW_le r hr))
        (fun i hi ↦ hso _ (notB (c.ra, runBytes) (by simp) _ (countsLen_in hi))) inOwn
        (linksKept_of fun i hi ↦ hso _ (notB (c.ma, memBytes) (by simp) _ (linksW_in hi))),
      fw h24 (by omega), fw h104 (by omega), fw h16 (by omega), fw h240 (by omega),
      fw h176 (by omega)⟩
    have hi : i < gs.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    have ho := hoth i g hg
    dsimp only at ho ⊢
    obtain ⟨⟨x, hO, hx⟩, hHp, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
    exact ⟨⟨x, outAt_keep hi hHp hO (hagO i hi), hx⟩, heap_keep hi hHp (hagO i hi), fx, fp,
      ctrl, tt, cp, nch, addr,
      fixups_keep hi hF hin fun x hx ↦ hagO i hi x
        (hx.imp_right .inl), hin⟩
  · obtain ⟨hdj, hm1, hm2, hm3⟩ := hH.objs
    exact ⟨hdj, fun i hi ↦ hk _ (hm1 i hi), fun i hi ↦ hk _ (hm2 i hi), fun i hi ↦ hk _ (hm3 i hi)⟩
  · -- output `j`'s streams' block: the frame's words `24`, `16` and the outputs' block kept
    obtain ⟨_, _, _, _, _, _, -, -, hg, -, -, -, -, hob, -, h24, -, -, -, -⟩ := hH.model
    exact StreamsOff.agree hH.strOff (fa (o := 24) (k := 8) (by omega))
      (fa (o := 16) (k := 8) (by omega)) h24 (List.getElem?_eq_some_iff.mp hg).1
      fun x hx ↦ agLive _ (List.mem_append_right _ hob) x hx

/-- **The loops' facts across `B`'s writes**: with `B = (b, N)` last of the extra blocks after
`end`'s `ab`, `HeadB` (`HeadB.keep`), `end`'s block (`AEnd.agree`: the frame and `ab` are apart
from `B`), `next_free` at the frame's word `88` and output `j` (at `o`, the frame's word `176`)
in the outputs' block, apart from `B`. -/
theorem keep_atB [ObPin] (hL : Layout c) {σ : RtState} {ab : List Region} {b o : BitVec 64} {N : Nat} {d0 d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own (ab ++ [(b, N)]) σ tb d0)
    (hAE : AEnd c p (bnd n c.threads j) ab d0) (hNF : NF88 c o d0)
    (h176 : WordAt d0 (c.R + 176#64) 8 o.toNat) (hoff : ∀ q, InRange b N q → XbOff c tb q)
    (hk : Kept d0 d) (hso : SameOutside d0 d (InRange b N)) :
    HeadB c s t yp p n j es' bl own (ab ++ [(b, N)]) σ tb d ∧ AEnd c p (bnd n c.threads j) ab d ∧
      NF88 c o d ∧ WordAt d (c.R + 176#64) 8 o.toNat := by
  have hbx : (b, N) ∈ ab ++ [(b, N)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hnwO := hH.objs.1.1
  have hpw := List.pairwise_append.mp hH.objs.1.2
  have hnwB : NoWrap b N := hnwO _ (List.mem_append_right _ hbx)
  have offB : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own, ∀ x, InRange r.1 r.2 x → d.get? x = d0.get? x :=
    fun r hr x hx ↦ hso x (not_inRange_of_apart' (hpw.2.2 r hr _ hbx)
      (hnwO r (List.mem_append_left _ hr)) hnwB hx)
  have hfr : ∀ t, t < 2448 → d.get? (c.R + BitVec.ofNat 64 t) = d0.get? (c.R + BitVec.ofNat 64 t) :=
    fun t ht ↦ offB (c.R - 8#64, 2456) (by simp) _ (hH.sofar.frame_hi (inRange_off0 ht))
  -- `end`'s blocks: apart from `B` among the extra blocks
  have hxpw := List.pairwise_append.mp hpw.2.1
  have hab : ∀ x, InRegions ab x → d.get? x = d0.get? x := fun x ⟨r, hr, hin⟩ ↦
    hso x (not_inRange_of_apart' (hxpw.2.2 r hr _ (List.mem_singleton_self _))
      (hnwO r (List.mem_append_right _ (List.mem_append_left _ hr))) hnwB hin)
  -- output `j`'s slot, in the outputs' block
  obtain ⟨_, gs, _, _, ob, _, -, -, hgj, -, -, -, -, hob, -, -, -, -, -, h176'⟩ := hH.model
  have e45 : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  have hslot : ∀ k < outBytes, d.get? (o + BitVec.ofNat 64 k) = d0.get? (o + BitVec.ofNat 64 k) :=
    fun k hk ↦ by
      rw [e45]
      exact offB _ (List.mem_append_right _ hob) _ (slot_in hj hk)
  refine ⟨hH.keep hL hbx hoff hk hso, hAE.agree (fun i hi ↦ ?_) hab, fun i hi ↦ ?_,
    WordAt.of_agree h176 fun i hi ↦ ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega)
  · rw [hfr (88 + i) (by omega), hNF i hi, ← hslot (280 + i) (by unfold outBytes; omega)]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega)

/-- **A block of the function is apart from the writable regions** (`HeadB.objs`). -/
theorem HeadB.wrs_own [ObPin] {σ : RtState} {xb : List Region} {d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {K : Region} (hK : K ∈ own) :
    ∀ w ∈ wrs c, Apart w.1 w.2 K.1 K.2 := fun w hw ↦
  (List.pairwise_append.mp (List.pairwise_append.mp hH.objs.1.2).1).2.2 w
    (List.mem_append_left _ (wrs_eq c ▸ hw)) K hK

/-- **An extra block is apart from the writable regions** (`HeadB.objs`). -/
theorem HeadB.wrs_xb [ObPin] {σ : RtState} {xb : List Region} {d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {K : Region} (hK : K ∈ xb) :
    ∀ w ∈ wrs c, Apart w.1 w.2 K.1 K.2 := fun w hw ↦
  (List.pairwise_append.mp hH.objs.1.2).2.2 w
    (List.mem_append_left _ (List.mem_append_left _ (wrs_eq c ▸ hw))) K hK

/-- **An extra block's bytes are outer memory.** -/
theorem HeadB.out_xb [ObPin] (hL : Layout c) {σ : RtState} {xb : List Region} {d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {b : BitVec 64} {N : Nat} (hK : (b, N) ∈ xb)
    {q : BitVec 64} (hq : InRange b N q) : Out c q :=
  out_of_apart hL (x := (b, N)) (hH.objs.1.1 _ (List.mem_append_right _ hK)) (hH.wrs_xb hK) hq

/-- **A block of the function is apart from `B`**, the last extra block. -/
theorem HeadB.streams_off [ObPin] {σ : RtState} {ab : List Region} {b sp : BitVec 64} {M N : Nat}
    {d : DataMem} (hH : HeadB c s t yp p n j es' bl own (ab ++ [(b, M)]) σ tb d)
    (hK : (sp, N) ∈ own) : ∀ q, InRange sp N q → ¬ InRange b M q := fun _ hq ↦
  not_inRange_of_apart'
    ((List.pairwise_append.mp hH.objs.1.2).2.2 _ (List.mem_append_right _ hK) _
      (List.mem_append_right _ (List.mem_singleton_self _)))
    (hH.objs.1.1 _ (List.mem_append_left _ (List.mem_append_right _ hK)))
    (hH.objs.1.1 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))
    hq

end

/-! ## `B` filled -/

/-- **`B`'s first `m` entries are the streams' cursors**: entry `i` (at `bb + 8 i`) holds the word
at `sp + 40 i + 32`, stream `i`'s `next` (`StreamAt.next`, the streams at `sp`). -/
@[expose] def BFill (sp bb : BitVec 64) (d : DataMem) (m : Nat) : Prop :=
  ∀ i < m, ∃ v, WordAt d (sp + BitVec.ofNat 64 (40 * i + 32)) 8 v ∧
    WordAt d (bb + BitVec.ofNat 64 (8 * i)) 8 v

theorem BFill.zero {sp bb : BitVec 64} {d : DataMem} : BFill sp bb d 0 :=
  fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- `m` entries and `k` more are `m + k`. -/
theorem BFill.ext {sp bb : BitVec 64} {d : DataMem} {m k : Nat} (h : BFill sp bb d m)
    (hk : ∀ t < k, ∃ v, WordAt d (sp + BitVec.ofNat 64 (40 * (m + t) + 32)) 8 v ∧
      WordAt d (bb + BitVec.ofNat 64 (8 * (m + t))) 8 v) : BFill sp bb d (m + k) := fun i hi ↦ by
  by_cases him : i < m
  · exact h i him
  · have := hk (i - m) (by omega)
    rwa [show m + (i - m) = i by omega] at this

/-- **The entries keep** under writes off the streams' words and `B`'s first entries. -/
theorem BFill.keep {sp bb : BitVec 64} {d d' : DataMem} {m : Nat} (h : BFill sp bb d m)
    (hs : ∀ i < m, ∀ t < 8, d'.get? (sp + BitVec.ofNat 64 (40 * i + 32 + t)) =
      d.get? (sp + BitVec.ofNat 64 (40 * i + 32 + t)))
    (hb : ∀ i < 8 * m, d'.get? (bb + BitVec.ofNat 64 i) = d.get? (bb + BitVec.ofNat 64 i)) :
    BFill sp bb d' m := fun i hi ↦ by
  obtain ⟨v, h1, h2⟩ := h i hi
  refine ⟨v, WordAt.of_agree h1 fun t ht ↦ ?_, WordAt.of_agree h2 fun t ht ↦ ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs i hi t ht
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb (8 * i + t) (by omega)

/-! ## The streams' window -/

/-- **The streams' `Vec`'s block** (at `sp`, `N` bytes, at least `40 len`): one of the function's
blocks `own`, apart from output `j`'s `584` bytes at `o`. -/
@[expose] def StrWin (own : List Region) (o sp : BitVec 64) (len : Nat) : Prop :=
  ∃ N, (sp, N) ∈ own ∧ 40 * len ≤ N ∧ Apart sp N o 584

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-- **`StrWin` from `HeadB`** (memory `d`): output `j` at `o` (the frame's word `176`), its
streams' pointer `sp` and count `len > 0` (its words `8`, `16`); the streams' `Vec`'s block is
one of output `j`'s (`WalkKit.heap_streams`), so the function's, of at least `40 len` bytes, not
the outputs' block (`HeadB.strOff`), so apart from it. -/
theorem HeadB.strWin [ObPin] {σ : RtState} {xb : List Region} {d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {o sp : BitVec 64}
    {len : Nat} (hlen : 0 < len) (h176 : WordAt d (c.R + 176#64) 8 o.toNat)
    (h8 : WordAt d (o + 8#64) 8 sp.toNat) (h16 : WordAt d (o + 16#64) 8 len) :
    StrWin own o sp len := by
  obtain ⟨_, gs, _, gj, ob, obl, -, -, hgj, -, -, -, hoth, hob, hobl, h24, -, h16', -, h176'⟩ :=
    hH.model
  have e45 : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  have ho := hoth j gj hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨⟨x, hO, -⟩, hHp, -⟩ := ho
  have hv0 := hO.run.streams
  have hblk := c.KS.heap_streams _ _ _ _ _ _ _ _ _ _ hHp hv0
  have hv := hv0
  rw [← e45] at hv
  have ep : x.streams.ptr = sp := BitVec.eq_of_toNat_eq (hv.2.1.2.symm.trans h8.2)
  have el : gj.1.streams.size = len := hv.2.2.1.2.symm.trans h16.2
  have hle : len ≤ x.streams.cap.toNat := by
    rw [← el]
    exact hv.2.2.2
  have hcap : x.streams.cap ≠ 0 := fun e ↦ by
    rw [e] at hle
    simp at hle
    omega
  have hmem : (x.streams.ptr, 40 * x.streams.cap.toNat) ∈ x.streams.block 40 := by
    rw [VecHdr.block, ite_eq_right hcap]
    exact List.mem_singleton_self _
  have hK : (x.streams.ptr, 40 * x.streams.cap.toNat) ∈ own := hobl.sub j hj (hblk _ hmem)
  have hne := hH.strOff.1 ob gs.length x.streams gj.1.streams.size h24 h16' hv0 _ hmem
  have hpw2 := List.pairwise_append.mp (List.pairwise_append.mp hH.objs.1.2).1
  have hap := pairwise_apart hpw2.2.1 hK hob hne
  have nwO : NoWrap ob (outBytes * gs.length) :=
    hH.objs.1.1 _ (List.mem_append_left _ (List.mem_append_right _ hob))
  have hOw : 584 * j + 584 ≤ outBytes * gs.length := by
    show 584 * j + 584 ≤ 584 * gs.length
    omega
  refine ⟨40 * x.streams.cap.toNat, by rw [← ep]; exact hK, by omega, ?_⟩
  rw [← ep, e45]
  exact apart_swap (apart_win nwO (by decide) hOw (apart_swap hap))

/-! ## The loops' invariant -/

/-- **The copy loops' invariant** at entry `i`: `HeadB` at `cAllocB`'s memory `d0` with
`start_of(r)`'s block `[(B, 8 len)]` after `end`'s `ab` (`B` the ghost `73`, not null; `len` the
ghost `52`), `end`'s block filled (`AEnd`), the workers' lines off the blocks, the blocks' bytes
read by neither environment nor the kit (`XbOff`), the streams' block (`StrWin`, the streams at
the ghost `51`), `next_free` at the frame's word `88` (`NF88`) and output `j` (ghost `45`) at
the frame's word `176`; memory since kept and changed only in `B`; `b = bounds[j + 1]`
(ghost `50`); `B`'s first `i ≤ len` entries the streams' cursors (`BFill`). -/
@[expose] def LoopB [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) (i : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ (σ' : RtState) (ab : List Region) (d0 : DataMem), g 73 ≠ 0 ∧
    HeadB c s t yp p n j es' bl own (ab ++ [(g 73, 8 * (g 52).toNat)]) σ' tb d0 ∧
    AEnd c p (bnd n c.threads j) ab d0 ∧ LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧
    (∀ b ∈ ab ++ [(g 73, 8 * (g 52).toNat)], ∀ q, InRange b.1 b.2 q → XbOff c tb q) ∧
    StrWin own (g 45) (g 51) (g 52).toNat ∧ NF88 c (g 45) d0 ∧
    WordAt d0 (c.R + 176#64) 8 (g 45).toNat ∧
    Kept d0 m.dmem ∧ SameOutside d0 m.dmem (InRange (g 73) (8 * (g 52).toNat)) ∧
    g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ i ≤ (g 52).toNat ∧ BFill (g 51) (g 73) m.dmem i

/-- **At `cVecB16`** (`2363`): `LoopB` at entry `i` (ghost `74`), the windows (ghosts `46`, `47`)
at stream `i` and entry `i`; `len ≥ 17`, the rest after the loop (ghost `77`) `rest 16 len` and
its end (ghost `76`) `len - rest 16 len`, `i` a multiple of `16` with `i + 16` at most the end;
the direction flag clear. -/
@[expose] def VecB16P [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  LoopB c s t yp p n j es' bl own tb lines (g 74).toNat g m ∧
    g 46 = g 51 + BitVec.ofNat 64 (40 * (g 74).toNat) ∧
    g 47 = g 73 + BitVec.ofNat 64 (8 * (g 74).toNat) ∧ 17 ≤ (g 52).toNat ∧
    (g 77).toNat = rest 16 (g 52).toNat ∧ (g 76).toNat = (g 52).toNat - rest 16 (g 52).toNat ∧
    (g 74).toNat % 16 = 0 ∧ (g 74).toNat + 16 ≤ (g 76).toNat ∧ m.df = false

/-- **At `cVecB4`** (`2413`): as `VecB16P`, four at a time: `len ≥ 5`, the end (ghost `76`)
`len - rest 4 len`, `i` a multiple of `4` with `i + 4` at most the end. -/
@[expose] def VecB4P [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  LoopB c s t yp p n j es' bl own tb lines (g 74).toNat g m ∧
    g 46 = g 51 + BitVec.ofNat 64 (40 * (g 74).toNat) ∧
    g 47 = g 73 + BitVec.ofNat 64 (8 * (g 74).toNat) ∧ 5 ≤ (g 52).toNat ∧
    (g 76).toNat = (g 52).toNat - rest 4 (g 52).toNat ∧
    (g 74).toNat % 4 = 0 ∧ (g 74).toNat + 4 ≤ (g 76).toNat ∧ m.df = false

/-- **At `cOneB`** (`2430`): `LoopB` at entry `i < len` (ghost `74`), the windows at stream `i`
and entry `i`; the direction flag clear. -/
@[expose] def OneBP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  LoopB c s t yp p n j es' bl own tb lines (g 74).toNat g m ∧
    g 46 = g 51 + BitVec.ofNat 64 (40 * (g 74).toNat) ∧
    g 47 = g 73 + BitVec.ofNat 64 (8 * (g 74).toNat) ∧ (g 74).toNat < (g 52).toNat ∧
    m.df = false

/-- **At `cCmp`** (`2437`): `b = bounds[j + 1]`; the direction flag clear; `HeadB` with `end`'s
block `ab` filled (`AEnd`) and `start_of(r)`'s `bb` (`B`, ghost `73`, `8 len` bytes; none with no
streams); the workers' lines off the blocks; the blocks' bytes off the environments and the kit;
`next_free` at the frame's word `88`, output `j` (ghost `45`) at the frame's word `176`; `B`'s
`len` entries the streams' cursors (`BFill`). -/
@[expose] def CmpBP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ m.df = false ∧
    ∃ (σ' : RtState) (ab bb : List Region),
      (g 52 = 0#64 ∧ bb = [] ∨ g 52 ≠ 0#64 ∧ g 73 ≠ 0 ∧ bb = [(g 73, 8 * (g 52).toNat)]) ∧
      HeadB c s t yp p n j es' bl own (ab ++ bb) σ' tb m.dmem ∧
      AEnd c p (bnd n c.threads j) ab m.dmem ∧ LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧
      (∀ b ∈ ab ++ bb, ∀ q, InRange b.1 b.2 q → XbOff c tb q) ∧
      NF88 c (g 45) m.dmem ∧ WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat ∧
      BFill (g 51) (g 73) m.dmem (g 52).toNat

/-- **`LoopB` now**: `HeadB`, `end`'s block, `next_free` and output `j`'s address at the machine's
memory (`keep_atB`), the streams' block. -/
theorem LoopB.now [ObPin] (hL : Layout c) {i : Nat} {g : Nat → BitVec 64} {m : MachineData}
    (h : LoopB c s t yp p n j es' bl own tb lines i g m) :
    ∃ (σ' : RtState) (ab : List Region),
      HeadB c s t yp p n j es' bl own (ab ++ [(g 73, 8 * (g 52).toNat)]) σ' tb m.dmem ∧
      AEnd c p (bnd n c.threads j) ab m.dmem ∧ NF88 c (g 45) m.dmem ∧
      WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat ∧ StrWin own (g 45) (g 51) (g 52).toNat := by
  obtain ⟨σ', ab, d0, -, hH, hAE, -, hoff, hSW, hNF, h176, hk, hso, -, -, -⟩ := h
  obtain ⟨hH', hAE', hNF', h176'⟩ := keep_atB hL hH hAE hNF h176
    (hoff _ (List.mem_append_right _ (List.mem_singleton_self _))) hk hso
  exact ⟨σ', ab, hH', hAE', hNF', h176', hSW⟩

/-- **`LoopB` for other ghosts** that agree on output `j`, `b`, the streams, `len` and `B`. -/
theorem LoopB.congr [ObPin] {i : Nat} {g g' : Nat → BitVec 64} {m : MachineData}
    (h : LoopB c s t yp p n j es' bl own tb lines i g m) (e45 : g' 45 = g 45) (e50 : g' 50 = g 50)
    (e51 : g' 51 = g 51) (e52 : g' 52 = g 52) (e73 : g' 73 = g 73) :
    LoopB c s t yp p n j es' bl own tb lines i g' m := by
  unfold LoopB
  rw [e45, e50, e51, e52, e73]
  exact h

/-- **A loop's leaf**: from `LoopB` at entry `i` (memory `m`, the windows at stream `i` and entry
`i`), a leaf (memory `m'`) that changes only `B`'s window's first `8 k` bytes and stores `k`
entries, each the streams' window's word at `40 u + 32` (`hnew`): `LoopB` at `i + k`. The
streams' bytes are apart from `B` (`HeadB.streams_off`), so they and the entries filled before
stay. -/
theorem LoopB.step [ObPin] {i : Nat} {g : Nat → BitVec 64} {m m' : MachineData}
    (h : LoopB c s t yp p n j es' bl own tb lines i g m)
    (g46 : g 46 = g 51 + BitVec.ofNat 64 (40 * i)) (g47 : g 47 = g 73 + BitVec.ofNat 64 (8 * i))
    {k : Nat} (hik : i + k ≤ (g 52).toNat) (hk' : Kept m.dmem m'.dmem)
    (hso' : SameOutside m.dmem m'.dmem fun q ↦ ∃ u < 8 * k, q = g 47 + BitVec.ofNat 64 u)
    (hnew : ∀ u < k, ∃ v, WordAt m.dmem (g 46 + BitVec.ofNat 64 (40 * u + 32)) 8 v ∧
      WordAt m'.dmem (g 47 + BitVec.ofNat 64 (8 * u)) 8 v) :
    LoopB c s t yp p n j es' bl own tb lines (i + k) g m' := by
  obtain ⟨σ', ab, d0, h73, hH, hAE, hlo, hoff, hSW, hNF, h176, hk, hso, h50, hile, hf⟩ := h
  obtain ⟨N, hK, hKN, -⟩ := id hSW
  have hnwB : NoWrap (g 73) (8 * (g 52).toNat) :=
    hH.objs.1.1 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hle64 : 8 * (g 52).toNat ≤ 2 ^ 64 := by
    unfold NoWrap at hnwB
    generalize (2 : Nat) ^ 64 = M at hnwB ⊢
    omega
  have hKB := hH.streams_off hK
  -- the window's bytes are `B`'s, from entry `i` on
  have hwin : ∀ q, (∃ u < 8 * k, q = g 47 + BitVec.ofNat 64 u) → ∃ v, 8 * i ≤ v ∧
      v < 8 * (g 52).toNat ∧ q = g 73 + BitVec.ofNat 64 v := by
    rintro q ⟨u, hu, rfl⟩
    exact ⟨8 * i + u, by omega, by omega, by rw [g47, addr_add]⟩
  have hwB : ∀ q, (∃ u < 8 * k, q = g 47 + BitVec.ofNat 64 u) →
      InRange (g 73) (8 * (g 52).toNat) q := fun q hq ↦ by
    obtain ⟨v, -, hv, rfl⟩ := hwin q hq
    exact inRange_off0 hv
  -- the streams' words, apart from `B`
  have hsK : ∀ v < (g 52).toNat, ∀ t < 8,
      m'.dmem.get? (g 51 + BitVec.ofNat 64 (40 * v + 32 + t)) =
        m.dmem.get? (g 51 + BitVec.ofNat 64 (40 * v + 32 + t)) := fun v hv t ht ↦
    hso' _ fun hq ↦ hKB _ (inRange_off0 (by omega)) (hwB _ hq)
  -- the entries filled before, which the window does not hold
  have hf' : BFill (g 51) (g 73) m'.dmem i :=
    hf.keep (fun v hv t ht ↦ hsK v (by omega) t ht) fun u hu ↦ hso' _ fun hq ↦ by
      obtain ⟨v, hv, hv8, he⟩ := hwin _ hq
      have e := ofNat_inj64 (Nat.lt_of_lt_of_le (show u < 8 * (g 52).toNat by omega) hle64)
        (Nat.lt_of_lt_of_le hv8 hle64) (add_left_cancel he)
      omega
  -- and the new ones
  have hall : BFill (g 51) (g 73) m'.dmem (i + k) := hf'.ext fun u hu ↦ by
    obtain ⟨v, h1, h2⟩ := hnew u hu
    rw [g46, addr_add, show 40 * i + (40 * u + 32) = 40 * (i + u) + 32 by omega] at h1
    rw [g47, addr_add, ← Nat.mul_add] at h2
    exact ⟨v, WordAt.of_agree h1 fun t ht ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsK (i + u) (by omega) t ht, h2⟩
  exact ⟨σ', ab, d0, h73, hH, hAE, hlo, hoff, hSW, hNF, h176, hk.trans hk',
    (hso.trans hso').mono fun q hq ↦ hq.elim id (hwB q), h50, by omega, hall⟩

/-- **The loops' end**: `LoopB` at entry `len`, the direction flag clear: `CmpBP`. `len ≠ 0`:
`B`'s block has `8 len > 0` bytes. -/
theorem LoopB.cmp [ObPin] (hL : Layout c) {g : Nat → BitVec 64} {m : MachineData}
    (h : LoopB c s t yp p n j es' bl own tb lines (g 52).toNat g m) (hdf : m.df = false) :
    CmpBP c s t yp p n j es' bl own tb lines g m := by
  obtain ⟨σ', ab, d0, h73, hH, hAE, hlo, hoff, -, hNF, h176, hk, hso, h50, -, hf⟩ := h
  obtain ⟨hH', hAE', hNF', h176'⟩ := keep_atB hL hH hAE hNF h176
    (hoff _ (List.mem_append_right _ (List.mem_singleton_self _))) hk hso
  have hL0 : 0 < 8 * (g 52).toNat :=
    (hH.ownLive _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton_self _)))).2
  have h52 : g 52 ≠ 0#64 := fun e ↦ by
    rw [e] at hL0
    simp at hL0
  exact ⟨h50, hdf, σ', ab, [(g 73, 8 * (g 52).toNat)], .inr ⟨h52, h73, rfl⟩, hH', hAE', hlo, hoff,
    hNF', h176', hf⟩

/-- **`CmpBP` with no streams**, from `CmpP` (`steps_walk`'s leaf at `cCmp`): no block `B`,
nothing to fill; output `j` at the frame's word `176` (`hO`). -/
theorem cmpB_of_cmpP [ObPin] {g : Nat → BitVec 64} {m : MachineData}
    (h : CmpP c s t yp p n j es' bl own tb lines g m)
    (hO : WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat) :
    CmpBP c s t yp p n j es' bl own tb lines g m := by
  obtain ⟨⟨h50, hdf, σ', ab, hH, hAE, hlo, hoff⟩, h52, hNF⟩ := h
  refine ⟨h50, hdf, σ', ab, [], .inl ⟨h52, rfl⟩, by rw [List.append_nil]; exact hH, hAE, hlo,
    by rw [List.append_nil]; exact hoff, hNF, hO, ?_⟩
  rw [h52]
  exact BFill.zero

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
